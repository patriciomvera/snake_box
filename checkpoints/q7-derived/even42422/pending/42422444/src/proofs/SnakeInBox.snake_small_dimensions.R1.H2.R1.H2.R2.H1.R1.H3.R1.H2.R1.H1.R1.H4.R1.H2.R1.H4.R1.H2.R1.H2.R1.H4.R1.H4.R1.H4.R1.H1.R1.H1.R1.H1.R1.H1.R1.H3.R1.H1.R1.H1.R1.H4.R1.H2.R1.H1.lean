import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34550 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 7453250302382673575962) (lf 90117)) (node (lf 10846928735012546469922) (lf 139648446742556) (lf 8191327257303536304202) (lf 10846928735012546469922)) (node (lf 8486430125394151096454) (lf 8043618185729653817398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 1103503968992739416) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 1026906486276390940) (lf 1071944679627227168) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 981886979388424232) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 1144016568389992506) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 7674611223571009454092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670533) (lf 16644137080) (lf 7674737338654227218470) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 837764095133827116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 125351037239372) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388927) (lf 738671709728833556) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506840682637) (lf 1026937269984591883) (lf 999903583229689918) (lf 121506840682637)) (node (lf 35738356162593) (lf 125356808634426) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612367) (lf 1103496267847827476) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457325) (lf 828753600967917590) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3342697) (lf 6125057710773940551712) (lf 1204359)) (node (lf 57727649128487) (lf 1026906483658948636) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973286981) (lf 954863182198439990) (lf 5973286981) (lf 5973286981)) (node (lf 15235375275) (lf 7453151215494289850380) (lf 15235375275) (lf 15235375275))) (node (node (lf 9961593105864873607178) (lf 125351036780555) (lf 765702103586127908) (lf 9961593105864873607178)) (node (lf 35737416622125) (lf 1035937872303685672) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912791167120) (lf 9371900858127027437632) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007269) (lf 7969849200743446724620) (lf 2007269) (lf 2007269))) (node (node (lf 2214780949) (lf 1026920777309929483) (lf 7969786166841337839658) (lf 2214780949)) (node (lf 11585104749883086422042) (lf 900814489917128748) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 1035944469373648980) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 891813891221798932) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 119853210615819) (lf 1071967774337515594) (lf 6375596055)) (node (lf 869299194305052832) (lf 13422477384) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944727638820388896) (lf 1103492970118201376) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244351) (lf 7969786155846221561878) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 7305703374689027883040) (lf 2483134469)) (node (lf 12550791339) (lf 11543085096) (lf 12550791339) (lf 12550791339)) (node (lf 99739700883462732043010058) (lf 1026920777310273590) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 8781325796003048243212) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 270353) (lf 12214919222) (lf 8191210142822503530532) (lf 270353)) (node (lf 3959840803) (lf 136347495612456) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400518164) (lf 1026930672914759752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590957989897410068490) (lf 1026922978950807610) (lf 7969930282029413957674) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 1026915279752052780) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253801626) (lf 1144039658134208598) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 8191291198819703324692) (lf 3326223) (lf 3326223))) (node (node (lf 12886220956) (lf 1144050653854679160) (lf 972881980096708670) (lf 12886220956)) (node (lf 15235375299) (lf 119860995244116) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280644) (lf 1103490771766001706) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 7674737329858134196246) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899282961) (lf 3506559) (lf 7453376406470775062560) (lf 4899282961)) (node (lf 103915728511141) (lf 704552) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 1035930175722324026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040730801) (lf 6493992581253686394892) (lf 16040730801) (lf 16040730801))) (node (node (lf 1812127763) (lf 1106006) (lf 7674638259462424887334) (lf 1812127763)) (node (lf 101717107957927) (lf 119858310889516) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 1117002666804510792) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007675) (lf 6125039689778361270292) (lf 1007675) (lf 1007675))) (node (node (lf 85837127537679366701088780) (lf 981894679258415176) (lf 7969885249331675054128) (lf 85837127537679366701088780)) (node (lf 96114251522628260181950494) (lf 12214435894) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832803997) (lf 666609718516678668) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 7969714098252183502870) (lf 3490077) (lf 3490077))) (node (node (lf 15235080355) (lf 774704902915325980) (lf 909835983359918150) (lf 15235080355)) (node (lf 954873085387358340) (lf 139652607492186) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798886) (lf 1103503967247908926) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 8781623039076013375510) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 7453277323980437848090) (lf 155659)) (node (lf 10847144912193109418018) (lf 7379562406379015110684) (lf 972891875701358672) (lf 10847144912193109418018)) (node (lf 1646665) (lf 7822284278442500816950) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 134705073422430) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293049477) (lf 1105960) (lf 7010510435711887654948) (lf 95118293049477)) (node (lf 11879702695) (lf 900825483422728232) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 900825484362317888) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 8781415867995595816972) (lf 2007219) (lf 2007219))) (node (node (lf 116558232961156) (lf 837769595577647158) (lf 7969930279830390702118) (lf 116558232961156)) (node (lf 136902151184567) (lf 7379562415175108132908) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901717) (lf 1117018059967332428) (lf 8120901717) (lf 8120901717)) (node (lf 140204243271870) (lf 7010510426915794632724) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 8117414157133615939732) (lf 119855827861590) (lf 936856486981271620) (lf 8117414157133615939732)) (node (lf 1441187619047604256) (lf 109964048269376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17047478478) (lf 1103478675795738646) (lf 17047478478) (lf 17047478478)) (node (lf 3244337) (lf 8191102048734865047574) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3285391) (lf 8191093047033168429088) (lf 1335435)) (node (lf 7046766629) (lf 9150539909450900865052) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1116992771199696950) (lf 7047159881) (lf 7047159881)) (node (lf 15168258218) (lf 666609717644263436) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695889) (lf 139646432772107) (lf 7453277329477995986980) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 125351037075496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 1144019866924793920) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 8191246158425383026700) (lf 8121147495) (lf 8121147495))) (node (node (lf 729111) (lf 1144014369970962486) (lf 909828291207708714) (lf 729111)) (node (lf 105015911276715) (lf 954857684640301100) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 9371972926716181774420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 101165002719252) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293663) (lf 1144034161180262490) (lf 1071971072872398928) (lf 53330676293663)) (node (lf 4765294659) (lf 126457259802696) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1103503965234642976) (lf 1876195) (lf 1876195)) (node (lf 3375425) (lf 891813891356016662) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 882806692772347936) (lf 11074117765)) (node (lf 26941055131685) (lf 954857684640038952) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198019) (lf 9371981917422762115126) (lf 13893198019) (lf 13893198019)) (node (lf 1958063) (lf 828747003226963980) (lf 1958063) (lf 1958063))) (node (node (lf 5436088337) (lf 12482723851) (lf 8781541981979301953572) (lf 5436088337)) (node (lf 12282388627) (lf 126450683084840) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 954873078608461896) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 828744804740546580) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 900825487650652224) (lf 855785096081817648) (lf 120409073868947)) (node (lf 35738356244535) (lf 1026915279752134700) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 1026940568519573594) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 8781623037976501747732) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 900805692213231644) (lf 8781541999571487998020) (lf 2617548835)) (node (lf 55530505183301) (lf 136353669906516) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304034852) (lf 1103490772168654896) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195211) (lf 8781541974282720559126) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 10470088732) (lf 891800694129475616) (lf 106507)) (node (lf 792728653582860428) (lf 15435874344) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 954865382027067450) (lf 5436465227) (lf 5436465227)) (node (lf 15973613744) (lf 738667311682322444) (lf 15973613744) (lf 15973613744))) (node (node (lf 14161191059) (lf 14630469643) (lf 855785095410728998) (lf 14161191059)) (node (lf 135802505339063) (lf 136350985551916) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 981901273039798348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711434936395595868) (lf 7010483405318030360596) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 88521223397525) (lf 1144024264971190283) (lf 7969903263730184568880) (lf 88521223397525)) (node (lf 106115691372719) (lf 12214599734) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034767) (lf 720652914447876108) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 6125057705276382412822) (lf 3227943) (lf 3227943))) (node (node (lf 55528357437477) (lf 100066027552796) (lf 936857581124190278) (lf 55528357437477)) (node (lf 1630279) (lf 17046683744) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 1103503967650562116) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539285) (lf 6125039693076896153626) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 8191210137324945391642) (lf 548899)) (node (lf 1035923583015338118) (lf 900805692481929244) (lf 999917871512141912) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 900819986133090358) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139051561) (lf 6051198665889813790732) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 774704907479523466) (lf 100059182333963) (lf 8191102056431446442020) (lf 774704907479523466)) (node (lf 12819226795) (lf 1026926274868150312) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 8486403099391829803072) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 792710507210866700) (lf 1859795) (lf 1859795))) (node (node (lf 5838659603) (lf 954863182198259723) (lf 8191327237512327004198) (lf 5838659603)) (node (lf 16644513974) (lf 864785692898099244) (lf 16644513974) (lf 16644513974)) (node (lf 8120901705) (lf 116554675699796) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 6494019607249497178132) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 6443155467) (lf 936857586492899398) (lf 2214846491)) (node (lf 106115691389105) (lf 119859653066816) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 1103496267982045206) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 7305676347593705472022) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3359091) (lf 828753601639006240) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1116978477548617756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013063) (lf 8412670160794827784246) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315497005) (lf 6272568601973985820684) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 819749693805658123) (lf 882806693040783396) (lf 1695879)) (node (lf 12953460911) (lf 116554675683368) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 1026926274868412480) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 909804097522712588) (lf 8523800663) (lf 8523800663))) (node (node (lf 729121) (lf 954865381221548043) (lf 7305766430581369323562) (lf 729121)) (node (lf 855787295844221082) (lf 1116987273641558060) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733439179) (lf 1035947767908483158) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260685) (lf 882786897804951572) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777233) (lf 126452897726560) (lf 122058139566174) (lf 53328528777233)) (node (lf 13356277955) (lf 704588) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1103478676869480486) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 101165136936982) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 972878685319921696) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 1116987273641295912) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921925) (lf 864793388808405050) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 8191048000041778364428) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 12886040640) (lf 8191327236412815376420) (lf 14026940557)) (node (lf 1499191) (lf 1144040757645852712) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 109957605933128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988130267224) (lf 8191029990041315360788) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 981886983751221386) (lf 105562176667712) (lf 972878686393663536) (lf 981886983751221386)) (node (lf 69823350956087) (lf 9150611975841031946284) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 9372063002007264231514) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 7453178242589612261398) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 85768349745180) (lf 8191291225207982391364) (lf 6644097059)) (node (lf 117111478853827) (lf 15301640278) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 134701986414640) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391821) (lf 909809595080851478) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155211) (lf 864776894657298443) (lf 909815092638990368) (lf 1155211)) (node (lf 1433647) (lf 864791188308672552) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 9371900854828492554298) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 7453232280287582666764) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1138784) (lf 936849888703545382) (lf 12013756563)) (node (lf 105015642841255) (lf 819749695282135084) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 1117009263874179148) (lf 66526426882133) (lf 66526426882133)) (node (lf 16376365244) (lf 7969714097152671875092) (lf 16376365244) (lf 16376365244))) (node (node (lf 103914386186389) (lf 125353654517836) (lf 8191327243009885143088) (lf 103914386186389)) (node (lf 140200551866551) (lf 139650191573046) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690001951) (lf 1103490769752735756) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457321) (lf 7231862349700968775702) (lf 3457321) (lf 3457321))) (node (node (lf 125355869642914) (lf 10469605404) (lf 8781623065464292442182) (lf 125355869642914)) (node (lf 12027736546106405347394) (lf 136354877866086) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407143297191) (lf 1103500669249847366) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539287) (lf 7674566195271317061658) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 7674737332057157451802) (lf 1204357)) (node (lf 26940786663461) (lf 9150485866255372320796) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047028807) (lf 900819987475267638) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757233557544) (lf 828743704692031500) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 385035) (lf 116557292929064) (lf 828755800930730020) (lf 385035)) (node (lf 16040583343) (lf 954873077803057192) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 105559559340096) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991349) (lf 972878683977744396) (lf 991349) (lf 991349))) (node (node (lf 10256777044239291965458) (lf 100064886964278) (lf 8781650069469870669862) (lf 10256777044239291965458)) (node (lf 34638576050203) (lf 9371810775139363586092) (lf 34638576050203) (lf 34638576050203)) (node (lf 16644776148) (lf 8412697198885266473044) (lf 16644776148) (lf 16644776148)) (node (lf 3350935) (lf 7969786154746709934100) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 136348502523990) (lf 1071965575314260038) (lf 2080595991)) (node (lf 106115557171361) (lf 136352327729216) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944728738600517712) (lf 134702523744288) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 8191120063133374562326) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3375481) (lf 8191102054232423186464) (lf 172037)) (node (lf 11745468587) (lf 1116978477548699676) (lf 11745468587) (lf 11745468587)) (node (lf 118760746303684) (lf 1035927976699150390) (lf 118760746303684) (lf 118760746303684)) (node (lf 1648386740300070958) (lf 7305586270103599759372) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 139277) (lf 94567328825388) (lf 101166076461092) (lf 139277)) (node (lf 12953460881) (lf 1144030862041055272) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400632900) (lf 9371972915721065496640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 999876090070286348) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 981886979388424203) (lf 7674737340853250474026) (lf 50031738724379)) (node (lf 12953559227) (lf 954857685445673004) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 136347495694422) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 891794097059708948) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293649) (lf 139647305891936) (lf 891817186803892286) (lf 53330676293649)) (node (lf 13624729795) (lf 15435874380) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1103500667102363686) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7674728322658879438870) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598021) (lf 3359103) (lf 7305793446681575456800) (lf 598021)) (node (lf 97318390292645) (lf 12885426216) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 900822185827434554) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 6493974566855176880140) (lf 16040911023) (lf 16040911023))) (node (node (lf 936845490254913676) (lf 1138764) (lf 1071946878650482724) (lf 936845490254913676)) (node (lf 11437512784544503578646) (lf 109962706092076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834291348) (lf 9150566955237920948296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521802424) (lf 7305604288900155785236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51129505521691) (lf 1026926274868150283) (lf 7969849220534656024624) (lf 51129505521691)) (node (lf 69823216672815) (lf 9372062976718496792620) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820701) (lf 1144040757645852768) (lf 6241820701) (lf 6241820701)) (node (lf 3326235) (lf 828750302432985110) (lf 3326235) (lf 3326235))) (node (node (lf 12013838499) (lf 1144000075715117084) (lf 999906876395864132) (lf 12013838499)) (node (lf 117111478853765) (lf 14630518874) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 12349038696) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 936831192845123606) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 85767678558219) (lf 8191327234213792120864) (lf 1155085)) (node (lf 7449485359) (lf 1035927976698888232) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1144016568389910586) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 828755799320117260) (lf 1007699) (lf 1007699))) (node (node (lf 5704425491) (lf 15435874315) (lf 1071957877524906022) (lf 5704425491)) (node (lf 135802505322663) (lf 7084387488397454164012) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 136347495612492) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544902529086) (lf 6493992585651732906004) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521223348365) (lf 981901273039798283) (lf 882809992917844030) (lf 88521223348365)) (node (lf 1144019871287689390) (lf 116560715481146) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825364451407) (lf 1103469879568367636) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 7969732112650693017622) (lf 3260715) (lf 3260715))) (node (node (lf 125355869642884) (lf 10469769244) (lf 7969930299621600002122) (lf 125355869642884)) (node (lf 127007083520195) (lf 7379535399074901999670) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 1103512764146368586) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473755) (lf 7453223280784909303834) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 7969759136447480545306) (lf 155653)) (node (lf 10847144907794660253730) (lf 8412535038512355262492) (lf 972888577166475338) (lf 10847144907794660253730)) (node (lf 1035937878814244998) (lf 837769592691966006) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 134704670769240) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 1035913685531148316) (lf 6272640672762163413028) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 1035930175722176552) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 9371972912422530613306) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 7969759128750899150860) (lf 2023669) (lf 2023669))) (node (node (lf 85771907383428) (lf 17046757502) (lf 8191246172719034187814) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 8412553061706957799468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 126450683084876) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310257855) (lf 6272640663966070390804) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 103914386137229) (lf 1026937272601968724) (lf 104465953521726) (lf 103914386137229)) (node (lf 175926223028272) (lf 126456320278586) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967062734) (lf 972858891627593748) (lf 14967062734) (lf 14967062734)) (node (lf 3522861) (lf 7305658333195195957270) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3162479) (lf 7010501426313609642016) (lf 1335431)) (node (lf 7046766631) (lf 1116978477548535836) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 100061330112566) (lf 7047028805) (lf 7047028805)) (node (lf 15973761226) (lf 7674512144379207122956) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187979) (lf 126452897726504) (lf 828759099465662500) (lf 1187979)) (node (lf 35737416622121) (lf 116553870311464) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 981890277923536960) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 8191210129628363997196) (lf 2007253) (lf 2007253))) (node (node (lf 188437) (lf 1026920779927552054) (lf 792726999885283370) (lf 188437)) (node (lf 105016045559979) (lf 8412616112101741101100) (lf 105016045559979) (lf 105016045559979)) (node (lf 52233044189211) (lf 1117009263874277460) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178761) (lf 936849887495585812) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 119856096346202) (lf 972891881070067792) (lf 6375858207)) (node (lf 869299194036617376) (lf 119860189937736) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859683) (lf 936836691275677728) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 792716004769005590) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 7969786161343779700768) (lf 4630618117)) (node (lf 12550758563) (lf 819749693805658152) (lf 12550758563) (lf 12550758563)) (node (lf 12175202411205714526218) (lf 1144014369366736950) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1958119) (lf 6051225687487578062860) (lf 1958119) (lf 1958119))) (node (node (lf 401425) (lf 12214255627) (lf 7674737337554715590692) (lf 401425)) (node (lf 3959840787) (lf 1026940568519524392) (lf 3959840787) (lf 3959840787)) (node (lf 121510599237843) (lf 1117002666804346952) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114783927) (lf 6051207677487115059220) (lf 17114783927) (lf 17114783927))) (node (node (lf 102814874558611) (lf 1116994971498381370) (lf 972870984980430890) (lf 102814874558611)) (node (lf 12684992669) (lf 1116987273641639980) (lf 12684992669) (lf 12684992669)) (node (lf 990912328639266970) (lf 1117019159478976598) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 936830093333495828) (lf 3162391) (lf 3162391))) (node (node (lf 105563922071696) (lf 774704900767809564) (lf 7453376426261984362564) (lf 105563922071696)) (node (lf 8338874188302428700867) (lf 14227865684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 134701583761450) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 7969885235038023893014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598057) (lf 3539327) (lf 7674737335355692335136) (lf 598057)) (node (lf 97318390243469) (lf 14630469672) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 1116994970222952506) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1949904) (lf 828752500785184780) (lf 1949904) (lf 1949904))) (node (node (lf 10134659219) (lf 704523) (lf 7969786164642314584102) (lf 10134659219)) (node (lf 101717107957911) (lf 11543511084) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 8486529204579442917448) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007725) (lf 6272613642368306118676) (lf 1007725) (lf 1007725))) (node (node (lf 10478164982626875818004) (lf 109960223260744) (lf 8191246178216592326704) (lf 10478164982626875818004)) (node (lf 106115691405495) (lf 116560447045686) (lf 106115691405495) (lf 106115691405495)) (node (lf 121510666338460) (lf 1103463281961631756) (lf 121510666338460) (lf 121510666338460)) (node (lf 3522845) (lf 8191075027137100775446) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 774704904257503260) (lf 8781560015069509140550) (lf 12013887651)) (node (lf 1026930679425286276) (lf 15301640288) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214755541699262988326) (lf 134702925938750) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391829) (lf 999881587628425238) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 7969786158045244817434) (lf 286731)) (node (lf 127005875298467) (lf 864776896133988380) (lf 8781623070961850581072) (lf 127005875298467)) (node (lf 44535120453701) (lf 864791189785149494) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 5534689831825006821388) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 6346382602072256233604) (lf 327691) (lf 7305658340891777351716) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 954868679756480552) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 8043681241621995257920) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 828759097855049740) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 864791193073483830) (lf 8191291208715307974694) (lf 954848892909928580)) (node (lf 12886417590) (lf 864785691555921964) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769417) (lf 1144039658134208588) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204243140798) (lf 7969741118750436147220) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8117414157133615939724) (lf 119852807929867) (lf 972885284000301124) (lf 8117414157133615939724)) (node (lf 175926222913568) (lf 12885524544) (lf 175926222913568) (lf 175926222913568)) (node (lf 139652943790286) (lf 134702523662358) (lf 139652943790286) (lf 139652943790286)) (node (lf 3309873) (lf 747680008495218710) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3309935) (lf 738678306798600224) (lf 1597579)) (node (lf 7046832169) (lf 9371900838335818137628) (lf 7046832169) (lf 7046832169)) (node (lf 99135754527527676485877828) (lf 1144014369366573110) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857051963562) (lf 8781316788803793485836) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433739) (lf 11543830572) (lf 7969786163542802956324) (lf 1433739)) (node (lf 11215841098488869093392) (lf 126450682921000) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698586323) (lf 981890278326222912) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 891789699013197836) (lf 8121147479) (lf 8121147479))) (node (node (lf 270357) (lf 1144014369366392843) (lf 936849888971980842) (lf 270357)) (node (lf 105015911276699) (lf 94563771973676) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 9371981933915436531796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 7969849205141493235732) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 1144034160575987723) (lf 999917876880851032) (lf 4362346525)) (node (lf 5033730115) (lf 136352864600136) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 134700912672800) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 936849887629803542) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 891813892027105312) (lf 13221601413)) (node (lf 26941055131661) (lf 94563771711528) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698537163) (lf 9372062982216054931510) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 7010456379322219577356) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 12483387450) (lf 7969903257133114802212) (lf 5436219409)) (node (lf 12550824099) (lf 136347495694376) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 8412670170690432434248) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543863466164312) (lf 7010438369321756573716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 837755303000948874) (lf 105558217064459) (lf 891813893100847152) (lf 837755303000948874)) (node (lf 35738356244527) (lf 1035922479141093420) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869909) (lf 8486529214475047567450) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 999880488116797460) (lf 3424537) (lf 3424537))) (node (node (lf 2885984291) (lf 85767007567900) (lf 7674755369545411149892) (lf 2885984291)) (node (lf 55531042054213) (lf 139652204838996) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1103492971191943216) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 7674755344256643710998) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 10469212171) (lf 8781541979780278698016) (lf 221195)) (node (lf 846773498580123788) (lf 16643981352) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 8412670162993851039802) (lf 5436465223) (lf 5436465223)) (node (lf 1704112) (lf 6272640659568023879692) (lf 1704112) (lf 1704112))) (node (node (lf 10403111059) (lf 14630871130) (lf 882806693175001126) (lf 10403111059)) (node (lf 101717107859607) (lf 139649520484396) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 116554675683404) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 7231844334202947633172) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397517) (lf 9328836684) (lf 8781560002974881234992) (lf 88521223397517)) (node (lf 140200686117047) (lf 125356540198966) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701915) (lf 738667312957390860) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 6272631657866327261206) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 102265050841116) (lf 8781587036667273412678) (lf 125905692565667)) (node (lf 47833655337027) (lf 126459138850916) (lf 47833655337027) (lf 47833655337027)) (node (lf 127008828350631) (lf 134703328591940) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 6493974574551758274586) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 9518817198302440800260) (lf 3424613) (lf 7674728324857902694426) (lf 9518817198302440800260)) (node (lf 1035927981061849222) (lf 900805693824106524) (lf 1071975465952804952) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 7822320307239519846454) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 6124985642184786214924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 774704907278172292) (lf 102258474024971) (lf 747687705076613156) (lf 774704907278172292)) (node (lf 16040452267) (lf 1035933474257109032) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 9371846814931498893376) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 855785093665898508) (lf 1859763) (lf 1859763))) (node (node (lf 3691241495) (lf 954863185889493046) (lf 972868785957175334) (lf 3691241495)) (node (lf 136352328261814) (lf 8412580083304722071596) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762026697) (lf 1035944469373567060) (lf 136903762026697) (lf 136903762026697)) (node (lf 3252619) (lf 7969759133148945661972) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 9328918614) (lf 972886383511928902) (lf 2214846487)) (node (lf 106115691389089) (lf 12885688384) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018337) (lf 972859991139221526) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473719) (lf 7453250300183650320406) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7305658338692754096160) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 8412697168098940895260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311039013061) (lf 9371900852629469298742) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 6493929530858903093260) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 837764098019508268) (lf 891813892295540772) (lf 1695919)) (node (lf 106114751766673) (lf 1026937269984591912) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 1035933474257371200) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 8781559983183671934988) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261056276323024916) (lf 954865384912748602) (lf 7969849217236121141290) (lf 1261056276323024916)) (node (lf 855787295844155546) (lf 1144008871808434220) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510733373595) (lf 1144034160575987798) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 7674737328758622568468) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 136347495694347) (lf 7453376422963449479230) (lf 53330676293661)) (node (lf 13624713411) (lf 14630469708) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 134702523793446) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 7969849206241004863510) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3473789) (lf 999900283084193824) (lf 1237127)) (node (lf 11068532859376786292748) (lf 1144008871808172072) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921869) (lf 8043645209526441345082) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 8781343810401557757964) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 13422878792) (lf 8781623046772594769956) (lf 11879587985)) (node (lf 34638307581975) (lf 1144050653250650152) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 1035937872303800392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775325369) (lf 675621314945531924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286173) (lf 105558888153099) (lf 999900284157935664) (lf 1286173)) (node (lf 69823350956063) (lf 9371972904725949218860) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 1035953265466703968) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 7969687076654419230742) (lf 3244315) (lf 3244315))) (node (node (lf 6644129827) (lf 1026906483658653724) (lf 936856481612562500) (lf 6644129827)) (node (lf 125907571876035) (lf 15435874390) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788124324) (lf 134703731900490) (lf 134155788124324) (lf 134155788124324)) (node (lf 3457357) (lf 8781559988681230073878) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1269899) (lf 900805696709787676) (lf 7969930276531855818784) (lf 1269899)) (node (lf 3288719403) (lf 100060658843688) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 102261024538682) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 8191102043237306908684) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 15301640203) (lf 972878685722574886) (lf 14161240211)) (node (lf 105015642841239) (lf 8412535047308448284716) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401685) (lf 1144030862041055308) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 8191075026037589147668) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230805) (lf 139646433067019) (lf 972874283515314224) (lf 121506572230805)) (node (lf 140200551833775) (lf 105565599039546) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701903) (lf 936825696159399948) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 7305649325995941199894) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 116558702215196) (lf 999907975907491910) (lf 1026915284114751620)) (node (lf 12027736550504854519879) (lf 139653412798566) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 135805189808295) (lf 999907976779907142) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 720660609754202138) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 891797395594592282) (lf 1335429)) (node (lf 2751782949) (lf 9371846795140289593372) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852101) (lf 8412616117599299239990) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040878283) (lf 7010429357724455305228) (lf 16040878283) (lf 16040878283))) (node (node (lf 647179) (lf 9060401192) (lf 7010528450110397169700) (lf 647179)) (node (lf 8781505959783715651750) (lf 109956934729768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502259728) (lf 1026926274868248640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 999900281742016524) (lf 958565) (lf 958565))) (node (node (lf 100065692762246) (lf 981884783653765174) (lf 1071947978162110502) (lf 100065692762246)) (node (lf 11585104751532957909034) (lf 900814488574951468) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354006204616) (lf 8486484175180238897236) (lf 136354006204616) (lf 136354006204616)) (node (lf 3449251) (lf 792714905257377812) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 139647037456470) (lf 936859785516154954) (lf 4228112411)) (node (lf 106115557105825) (lf 139650862661696) (lf 106115557105825) (lf 106115557105825)) (node (lf 106389051217826615441096736) (lf 101165808181280) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440955) (lf 7305703369191469744150) (lf 3440955) (lf 3440955)))) (node (node (node (lf 303109) (lf 3408249) (lf 747685506053357600) (lf 303109)) (node (lf 102815948431523) (lf 1144000075715575836) (lf 102815948431523) (lf 102815948431523)) (node (lf 118761216090310) (lf 1116992771199778870) (lf 118761216090310) (lf 118761216090310)) (node (lf 1648378493358686254) (lf 7453160222693544607756) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 2214731789) (lf 94564442800139) (lf 7305766427282834440228) (lf 2214731789)) (node (lf 864788446912544912) (lf 6443155496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632852) (lf 954873077803089992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800375) (lf 8781650055176219508748) (lf 17114800375) (lf 17114800375))) (node (node (lf 85231410240267290920763402) (lf 981886982677020730) (lf 7969885246033140170794) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 8412670155297269645356) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 139646433230934) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 8781541973183208931348) (lf 3244303) (lf 3244303))) (node (node (lf 106113677893777) (lf 1144039658134208523) (lf 8781541996272953114686) (lf 106113677893777)) (node (lf 14161600707) (lf 16643981388) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264581) (lf 134701315325990) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211591) (lf 7969876227838769135638) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899282949) (lf 3383707) (lf 7674728328156437577760) (lf 4899282949)) (node (lf 97318390292621) (lf 13422362664) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 9371846811632964010042) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 7305631306099873546252) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 14228185172) (lf 828755801064947750) (lf 1204243)) (node (lf 11437512780695877238806) (lf 11543347244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 9371927884122838220872) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905573990584) (lf 7453178241490100633620) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 15944730714125) (lf 1116998269764829248) (lf 7969876242132420296752) (lf 15944730714125)) (node (lf 69823216672799) (lf 102266795671606) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241755165) (lf 1144050653250650208) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 7010483406417541988374) (lf 3375389) (lf 3375389))) (node (node (lf 15235063971) (lf 94568469331996) (lf 7674755370644922777670) (lf 15235063971)) (node (lf 125907571875973) (lf 125358956118106) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 1103489673596534846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 8781587010278994346006) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42334217805837) (lf 85771235803164) (lf 972865487422292000) (lf 42334217805837)) (node (lf 3154468903) (lf 1144014369366392872) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 8486484160886587736122) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7010528436916257636364) (lf 811091) (lf 811091))) (node (node (lf 5704491029) (lf 15436177510) (lf 7305766428382346068006) (lf 5704491029)) (node (lf 135802505322647) (lf 7379535393577343860780) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 139646433149004) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902398014) (lf 828752501322055700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 103914654638229) (lf 981901276328181844) (lf 891817192172601406) (lf 103914654638229)) (node (lf 1144019871287656622) (lf 12482953274) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 105784551419033653416149022) (lf 720657312494387220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 8191093041535610290198) (lf 3309867) (lf 3309867))) (node (node (lf 30239321546787) (lf 125354795368476) (lf 8191291228506517274698) (lf 30239321546787)) (node (lf 127007486189767) (lf 837769591349788726) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108012517094375590) (lf 1103500669920936016) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 6272640667264605274138) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 8781415875692177211418) (lf 286725)) (node (lf 10847144912192706764834) (lf 8412553052910864777244) (lf 8781623067663315697738) (lf 10847144912192706764834)) (node (lf 1035941177416278150) (lf 8412553067204515938358) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57731273498665) (lf 1103512765085892696) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95117487743109) (lf 1116978478555529244) (lf 6494001601647080685604) (lf 95117487743109)) (node (lf 7449600047) (lf 1116994970222805032) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 9371981919621785370682) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 8191120057635816423436) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 17046683659) (lf 8781541983078813581350) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 8486340038001930223660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 136347495694412) (lf 6510288981) (lf 6510288981)) (node (lf 140203773386943) (lf 6494001592850987663380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6936696433977169445004) (lf 1035944471588290644) (lf 891820490707484740) (lf 6936696433977169445004)) (node (lf 175926223028256) (lf 136351925076026) (lf 175926223028256) (lf 175926223028256)) (node (lf 17047478490) (lf 720658411603361814) (lf 17047478490) (lf 17047478490)) (node (lf 3178801) (lf 7674593214670058078230) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3244399) (lf 7231862355198526914592) (lf 1597575)) (node (lf 3288670245) (lf 954848889352650780) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1026920777310109750) (lf 5973352521) (lf 5973352521)) (node (lf 15973761194) (lf 7969660049559096819724) (lf 15973761194) (lf 15973761194))) (node (node (lf 1187975) (lf 136348502523944) (lf 7010555471708161441828) (lf 1187975)) (node (lf 35737416605737) (lf 5771984936) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 105559559422016) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7453376395475658784780) (lf 2023543) (lf 2023543))) (node (node (lf 270359) (lf 1035927978913873974) (lf 855785095679164458) (lf 270359)) (node (lf 103916399648923) (lf 8486403088396713525292) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 1144030862041153620) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 972878684514615316) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 1026940568519524363) (lf 999913478834339920) (lf 1318945)) (node (lf 869298094524989600) (lf 13422559304) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6913040483) (lf 1103496268653133856) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 855785094336987158) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 792721502327144480) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 900814488306286632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500821782538) (lf 8486529194683838267446) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2089199) (lf 6125012663782550487052) (lf 2089199) (lf 2089199))) (node (node (lf 663569) (lf 12214951990) (lf 7969885242734605287460) (lf 663569)) (node (lf 12550856883) (lf 1144034160575987752) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 1144024264971223112) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 6124994653782087483412) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 1144016568389681163) (lf 8781623050071129653290) (lf 120407060603027)) (node (lf 864795044787617948) (lf 1144008871808516140) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999919527894007962) (lf 1144040757645852758) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 8191327227616722354196) (lf 3227927) (lf 3227927))) (node (node (lf 12886220944) (lf 10469310492) (lf 7674737355146901635140) (lf 12886220944)) (node (lf 1613893) (lf 125358553464916) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 1103486374122078256) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3457353) (lf 8191246163922941165590) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1188989886728896516) (lf 1105931) (lf 7969885240535582031904) (lf 1188989886728896516)) (node (lf 103915460010125) (lf 786472) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 1144016568389828666) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1949872) (lf 7305649320498383061004) (lf 1949872) (lf 1949872))) (node (node (lf 10403094675) (lf 1138774) (lf 8191147093527231856678) (lf 10403094675)) (node (lf 105015777091751) (lf 125355869110316) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 9150620998433449492552) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007709) (lf 6493974571253223391252) (lf 1007709) (lf 1007709))) (node (node (lf 10478164982626875817996) (lf 1035937874518523976) (lf 891809490222497840) (lf 10478164982626875817996)) (node (lf 106115691405487) (lf 12214517814) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 666609718919331852) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 720658410730946582) (lf 3162407) (lf 3162407))) (node (node (lf 15235113123) (lf 8412490002516081475612) (lf 7969930297422576746566) (lf 15235113123)) (node (lf 1026937276495052932) (lf 15435874400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118569510) (lf 1103500669115629636) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424597) (lf 1071939182069088278) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 909828290133966874) (lf 548875)) (node (lf 127005875364007) (lf 8486367050803601473564) (lf 999913473465630800) (lf 127005875364007)) (node (lf 57729259987013) (lf 8043645207327418089526) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 5682263784414951669772) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 702640716170477700) (lf 1138728) (lf 7674593222366639472676) (lf 702640716170477700)) (node (lf 16040468655) (lf 981890277923356712) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 900825485033406528) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7305703363693911605260) (lf 2023635) (lf 2023635))) (node (node (lf 116558702747780) (lf 900819990092513334) (lf 936839988938145830) (lf 116558702747780)) (node (lf 136352328261814) (lf 864785692227010604) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288969) (lf 1144040757645852748) (lf 6510288969) (lf 6510288969)) (node (lf 140203706269886) (lf 8191102047635353419796) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8117414155484147122316) (lf 119856096297046) (lf 107764488405060) (lf 8117414155484147122316)) (node (lf 106115691421873) (lf 116561118134336) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690051161) (lf 101165137092630) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359031) (lf 8781397859094644441110) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3342703) (lf 8781388857392947822624) (lf 1335443)) (node (lf 10920940892388331929636) (lf 85768350122012) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912455614661) (lf 954863182332723254) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 5682272791614206427148) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695883) (lf 11543085067) (lf 792723701350400036) (lf 1695883)) (node (lf 11215908654132681310224) (lf 139646433067048) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916739) (lf 8412697187890150195264) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 8781541968785162420236) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959253) (lf 102259682131979) (lf 972878685991010346) (lf 5972959253)) (node (lf 105015911211163) (lf 981879282807177260) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 9372062998708729348180) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 7453367392674450538516) (lf 3195149) (lf 3195149))) (node (node (lf 6509830173) (lf 1144034161448697946) (lf 118759604682840) (lf 6509830173)) (node (lf 6644342851) (lf 139651399532616) (lf 6644342851) (lf 6644342851)) (node (lf 15369789603) (lf 134702523777060) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 972878684648833046) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 909828290536620064) (lf 11074183301)) (node (lf 24741897609229) (lf 1026915279751708712) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 7379562422871689527354) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 7305604284502109274124) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 12886007872) (lf 936838889426518052) (lf 10805715085)) (node (lf 12550824083) (lf 1035953265466703912) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 8486457146985404858440) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583272) (lf 7674521155976508391444) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 981870491076804746) (lf 954868683179196480) (lf 909828291610361904) (lf 981870491076804746)) (node (lf 35738356244511) (lf 1116987273641721900) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869901) (lf 9371972930014716657754) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 6125012669280108625942) (lf 3522841) (lf 3522841))) (node (node (lf 2886000675) (lf 954848888546983964) (lf 909834883848290372) (lf 2886000675)) (node (lf 55531042086981) (lf 14630469718) (lf 55531042086981) (lf 55531042086981)) (node (lf 134155788370116) (lf 1103500667773452336) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293515) (lf 7969903249436533407766) (lf 3293515) (lf 3293515)))) (node (node (node (lf 352267) (lf 10470121500) (lf 7674755349754201849888) (lf 352267)) (node (lf 846771849111306380) (lf 17046683688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 8486457139288823463994) (lf 6376005711) (lf 6376005711)) (node (lf 974965) (lf 828753600296828940) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 1106016) (lf 891813892429758502) (lf 12013723795)) (node (lf 135802102669479) (lf 7084369473998944649260) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1026937269984591948) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007229) (lf 7305631310497920057364) (lf 2007229) (lf 2007229))) (node (node (lf 121506840682651) (lf 119852807847947) (lf 936845486496284720) (lf 121506840682651)) (node (lf 140200686117039) (lf 126456051843126) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001999) (lf 747674512212148236) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 6493992586751244533782) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565637) (lf 105563585773596) (lf 8191327255104513048646) (lf 125905692565637)) (node (lf 56630687899719) (lf 136354743648356) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 1103492972668338246) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424599) (lf 7305631313796454940698) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 882790196339834906) (lf 1106053)) (node (lf 1035927981531652230) (lf 8412616103305648078876) (lf 1071978764487688286) (lf 1035927981531652230)) (node (lf 5436416071) (lf 900819986804178998) (lf 5436416071) (lf 5436416071)) (node (lf 13282128667113555558440) (lf 6272559594774731063308) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 253969) (lf 105562176487464) (lf 8781397866791225835556) (lf 253969)) (node (lf 12819226791) (lf 1116998268757737512) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 105558888251456) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 891813890684928012) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 100064618528822) (lf 8781623047872106397734) (lf 5838725143)) (node (lf 16644571321) (lf 8486367059599694495788) (lf 16644571321) (lf 16644571321)) (node (lf 136354006204616) (lf 1117009263874195540) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260675) (lf 7231916391796985692180) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 125353654517846) (lf 999907981276201030) (lf 4228128799)) (node (lf 106115691323553) (lf 125357211287616) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 134700241584150) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 7674611229068567592982) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3424627) (lf 7674593220167616217120) (lf 1089541)) (node (lf 10994520702000933650442) (lf 1026906483659112476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 972891882211819716) (lf 100062001283126) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69826438291535) (lf 7010438364923710062604) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927837190414745734) (lf 900814488306286603) (lf 936849888569327652) (lf 927837190414745734)) (node (lf 12953460909) (lf 1035944469373550632) (lf 12953460909) (lf 12953460909)) (node (lf 981901281160872082) (lf 1144019866924875840) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 972854492306014220) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 102260353220619) (lf 7969876238833885413418) (lf 1269787)) (node (lf 846779546229620890) (lf 954857684774584364) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066955) (lf 125351037239382) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 7969885233938512265236) (lf 3326221) (lf 3326221))) (node (node (lf 4362346513) (lf 139647037456480) (lf 7674737351848366751806) (lf 4362346513)) (node (lf 14161584323) (lf 786508) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 1103489671985922086) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 8191210135125922136086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3506557) (lf 7305766425083811184672) (lf 1368199)) (node (lf 11068532857727317475340) (lf 12214255656) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551710789) (lf 864793389479493690) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718439) (lf 6051252709085342334988) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 13422911560) (lf 999889284209819684) (lf 14027071633)) (node (lf 11437260579116744491030) (lf 100067101294636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9002984002601856041108) (lf 1117002666804428872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437720) (lf 6125012668180596998164) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18143888236565) (lf 981890277923356683) (lf 101166881767472) (lf 18143888236565)) (node (lf 69823216705591) (lf 9150620983040286703660) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321693) (lf 1117018059967332448) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 8191048005539336503318) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 1035913683047612444) (lf 972885278631592004) (lf 11208532131)) (node (lf 125908377182403) (lf 16643981398) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 134704671424600) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 7969930271034297679894) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1400971) (lf 85767007469579) (lf 8191291205416773091360) (lf 1400971)) (node (lf 3288719399) (lf 954863182198259752) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 1026922976333447226) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 747674510937079820) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 15301959780) (lf 999900283486847014) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9150404810258172526636) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 6443155532) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 720657311219318804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914386186381) (lf 116557292945492) (lf 8781623053369664536624) (lf 103914386186381)) (node (lf 864796144299327662) (lf 109963645616186) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825498701855) (lf 999876090942701580) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 7453223278585886048278) (lf 3195179) (lf 3195179))) (node (node (lf 125355399856260) (lf 10469687324) (lf 8781650087062056714310) (lf 125355399856260)) (node (lf 12027736550504854511682) (lf 139654620758136) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1108016365720846534) (lf 1103512763877933126) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391835) (lf 6272631660065350516762) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 7969930273233320935450) (lf 1597573)) (node (lf 57727112241189) (lf 954848888547278876) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 9150485880549023481910) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040878251) (lf 7231790286609372577804) (lf 16040878251) (lf 16040878251))) (node (node (lf 647199) (lf 9060483112) (lf 7305676355290286866468) (lf 647199)) (node (lf 1450033) (lf 109957605818408) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1116998268757835840) (lf 14027448521) (lf 14027448521)) (node (lf 958549) (lf 101164465848332) (lf 958549) (lf 958549))) (node (node (lf 10134634630) (lf 100064618610742) (lf 828759099868315690) (lf 10134634630)) (node (lf 11585104751532957909018) (lf 7822320301741961707564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16644776136) (lf 9371927890719907987540) (lf 16644776136) (lf 16644776136)) (node (lf 3514795) (lf 855785094202769428) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 139646433148939) (lf 972888582535184458) (lf 6375596059)) (node (lf 106115288670369) (lf 13422395464) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517664) (lf 1103486373048336416) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506491) (lf 7453277321781414592534) (lf 3506491) (lf 3506491)))) (node (node (node (lf 565253) (lf 3424633) (lf 828755800662294560) (lf 565253)) (node (lf 11611234467) (lf 8486529180390187106332) (lf 11611234467) (lf 11611234467)) (node (lf 118761216090308) (lf 1144014369366655030) (lf 118761216090308) (lf 118761216090308)) (node (lf 1648386740299874350) (lf 7674521151578461880332) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 3288473613) (lf 1026915279751708683) (lf 7674701308757696561188) (lf 3288473613)) (node (lf 1466419) (lf 125351037157416) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 109956934762568) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130791) (lf 1071933684510949388) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 102263910301754) (lf 8781541985277836836906) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 9371900847131911159852) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867210) (lf 1035953265466703958) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 7674755343157132083220) (lf 3260687) (lf 3260687))) (node (node (lf 105563922071696) (lf 1144039659006836836) (lf 7969903271426765963326) (lf 105563922071696)) (node (lf 15235342531) (lf 17046683724) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971973) (lf 1103478677137915946) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227975) (lf 882787997316579350) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335889) (lf 3408255) (lf 8191237162221244547104) (lf 335889)) (node (lf 103915460059301) (lf 622632) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132727140365) (lf 102260353368122) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718383) (lf 7453205258689818394636) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 14227767307) (lf 828759099599880230) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 116559775957036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106488855) (lf 1026930672914923592) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 7674539170375017906196) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 1144019867529101376) (lf 7453376415266868084784) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 105565330604086) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 9371981942711529554020) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 7305631311597431685142) (lf 3391773) (lf 3391773))) (node (node (lf 11476983971) (lf 6862963500321660567580) (lf 7969903275824812474438) (lf 11476983971)) (node (lf 125908377182341) (lf 126458467762266) (lf 125908377182341) (lf 125908377182341)) (node (lf 56631493189671) (lf 1103492972131467326) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293521) (lf 8191327228716233981974) (lf 3293521) (lf 3293521)))) (node (node (node (lf 80999653353768227677749252) (lf 981870490002604060) (lf 8781623044573571514400) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 864793387331960872) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 1026922976333529146) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 7305676342096147333132) (lf 811059) (lf 811059))) (node (node (lf 5704425477) (lf 16644104312) (lf 7969849215037097885734) (lf 5704425477)) (node (lf 7010591510958326464662) (lf 837764093791649836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 119853210615884) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544365527102) (lf 7674584206371291693076) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 121506840682645) (lf 116557293027412) (lf 909831590682116158) (lf 121506840682645)) (node (lf 1144019321196298414) (lf 119859250413626) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 105785658228184424664121374) (lf 1103478675661520916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326251) (lf 738672809240461334) (lf 3326251) (lf 3326251))) (node (node (lf 56628540153895) (lf 126454307012636) (lf 936859780147445834) (lf 56628540153895)) (node (lf 127007486173379) (lf 7822257256844736544822) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720617126) (lf 134704133898320) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 828753601236353050) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 7305703371390492999706) (lf 548869)) (node (lf 10847144912193109426215) (lf 9371783744745506291740) (lf 8191327260602071187536) (lf 10847144912193109426215)) (node (lf 1035941177349128326) (lf 7379562420672666271798) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 122053643272286) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293082253) (lf 1144000076588236828) (lf 828753601907441700) (lf 95118293082253)) (node (lf 11879702699) (lf 1144016568389681192) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 9372062984415078187066) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 765688909446594572) (lf 2007251) (lf 2007251))) (node (node (lf 116558702747794) (lf 837769590141796363) (lf 7674755353052736733222) (lf 116558702747794)) (node (lf 9076653868811560468630) (lf 9371783753541599313964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1035953265466703948) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204243271902) (lf 828753600833699860) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8117288054694580748428) (lf 1144030862041055243) (lf 909834889216999492) (lf 8117288054694580748428)) (node (lf 1441187619047604256) (lf 139650460008506) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 139652943790286) (lf 720658412006014998) (lf 139652943790286) (lf 139652943790286)) (node (lf 3211569) (lf 7969741119849947774998) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3260783) (lf 7969732118148251156512) (lf 1204363)) (node (lf 57727649128485) (lf 8412670146501176623132) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047094345) (lf 1035927976699068470) (lf 7047094345) (lf 7047094345)) (node (lf 15973564586) (lf 8191020978444014092300) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433745) (lf 139647037456424) (lf 7305703376888051138596) (lf 1433745)) (node (lf 35737416572945) (lf 6443073576) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107603027) (lf 1026926274868330560) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 7969885229540465754124) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972959255) (lf 1116992772206690358) (lf 891813892698193962) (lf 5972959255)) (node (lf 103916399583387) (lf 9371846803936382615596) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 9150611997831264501844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 999900282278887444) (lf 3293449) (lf 3293449))) (node (node (lf 35736342749213) (lf 1117012563415990362) (lf 114361558171728) (lf 35736342749213)) (node (lf 1597507) (lf 125357748158536) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 972865488697360416) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 855785095008075808) (lf 10000375941)) (node (lf 1417261) (lf 94563100622888) (lf 1417261) (lf 1417261)) (node (lf 12175256455500754599946) (lf 9371972910223507357750) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958095) (lf 6272586616372495335436) (lf 1958095) (lf 1958095))) (node (node (lf 3288604689) (lf 12483354682) (lf 8191246171619522560036) (lf 3288604689)) (node (lf 12282388643) (lf 125351037239336) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 954873077937373256) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050661371723958) (lf 6272568606372032331796) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 120409073885339) (lf 1144016569262653498) (lf 999892582744703018) (lf 120409073885339)) (node (lf 1564735) (lf 8412697176895033917484) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1144050653250650198) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 972858890352525332) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 864776894657396764) (lf 891820485338775620) (lf 1335331)) (node (lf 46734412161093) (lf 126458065109076) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 1103489672657010736) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162443) (lf 891795196571336726) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 85771235426332) (lf 8191246169420499304480) (lf 1138699)) (node (lf 846773498580123812) (lf 15301640232) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 954865381355978810) (lf 1695823) (lf 1695823)) (node (lf 15973613744) (lf 7969732107153134878732) (lf 15973613744) (lf 15973613744))) (node (node (lf 12013707411) (lf 14630838362) (lf 792724800862027814) (lf 12013707411)) (node (lf 105015777091735) (lf 126455380754476) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 9372062992111659581512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 893021) (lf 828750302298767380) (lf 893021) (lf 893021))) (node (node (lf 10478164982626875768844) (lf 1144024265575612488) (lf 8781541988576371720240) (lf 10478164982626875768844)) (node (lf 140200686117051) (lf 119858981978166) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034775) (lf 720652914045222924) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 8781370837496880168982) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 9150359765465805717532) (lf 8191291226307494019142) (lf 1351717)) (node (lf 1026937276696404100) (lf 16643981408) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143526599) (lf 972885279906660420) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 6051252716781923729434) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 999900282681540634) (lf 286739)) (node (lf 819750800901554310) (lf 9371810766343270563868) (lf 1071971067906293840) (lf 819750800901554310)) (node (lf 4899528773) (lf 864791190456238134) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 5903624713299868942348) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 774698310208405636) (lf 100064618266664) (lf 7969741127546529169444) (lf 774698310208405636)) (node (lf 11745452199) (lf 105559559241768) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8412616123096857378880) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 7969786150348663422988) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 100060658843659) (lf 8781587019075087368230) (lf 1237015)) (node (lf 136352328261814) (lf 8043645201829859950636) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967257) (lf 1144050653250650188) (lf 8120967257) (lf 8120967257)) (node (lf 3187075) (lf 747678908983590932) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615890572) (lf 9060483158) (lf 909835988728627270) (lf 8117414157133615890572)) (node (lf 106115691421857) (lf 12885606464) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690051105) (lf 1103489670912180246) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 6494019608349008805910) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3482023) (lf 6494001599448057430048) (lf 1597587)) (node (lf 1400875) (lf 1026906483659030556) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 954863183003811894) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693613) (lf 6051207673089068548108) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433735) (lf 11543863340) (lf 855785095276511268) (lf 1433735)) (node (lf 11879702701) (lf 116554004594728) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 8486484164185122619456) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 7969903243938975268876) (lf 8523800679) (lf 8523800679))) (node (node (lf 729109) (lf 102263910137914) (lf 999900283755282474) (lf 729109)) (node (lf 855787295844221098) (lf 94564443062316) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350219) (lf 1026940568519524438) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732817) (lf 125351037239307) (lf 1071975470918910040) (lf 35736342732817)) (node (lf 5033746499) (lf 14227767372) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 1103492970386636836) (lf 1892579) (lf 1892579)) (node (lf 3473729) (lf 999900282413105174) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 936849888300892192) (lf 13221666949)) (node (lf 26941055082509) (lf 1035922479140667432) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982089117834) (lf 7822284280641524072506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 7453178237092054122508) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 12885426187) (lf 8781587017975575740452) (lf 11879456909)) (node (lf 837769598262853778) (lf 1144039658134208552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 981894675970048072) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583256) (lf 7969669061156398088212) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 981886983818403978) (lf 954868679756480523) (lf 936849889374634032) (lf 981886983818403978)) (node (lf 69823350956091) (lf 1144008871808598060) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869853) (lf 9371981937213971415130) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 7010456384819777716246) (lf 3162395) (lf 3162395))) (node (node (lf 3422871587) (lf 85767678656540) (lf 7969930296323065118788) (lf 3422871587)) (node (lf 97926681079912863791333380) (lf 786518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788370084) (lf 1103503966308384816) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342667) (lf 8191264178321450680342) (lf 3342667) (lf 3342667)))) (node (node (node (lf 614411) (lf 837755296490422283) (lf 7969903254934091546656) (lf 614411)) (node (lf 846773498580074636) (lf 837769590141796392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 9150539925943575281722) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 7305658327697637818380) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 786443) (lf 909828290939273254) (lf 14161207443)) (node (lf 135802102669463) (lf 7379517379178834346028) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1035944469373550668) (lf 48934106603593) (lf 48934106603593)) (node (lf 1810621) (lf 7674566191972782178324) (lf 1810621) (lf 1810621))) (node (node (lf 86322065875085) (lf 6443073547) (lf 8781587024572645507120) (lf 86322065875085)) (node (lf 105015911309487) (lf 136351656640566) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701911) (lf 1103478675124649996) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 828752501456273430) (lf 3326247) (lf 3326247))) (node (node (lf 94569074278532) (lf 109961632350236) (lf 972886378143219782) (lf 94569074278532)) (node (lf 12027664488512367419458) (lf 139653278580836) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135805726941351) (lf 1103496271203270726) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 7453205266386399789082) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 7453376403172240179226) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8486403079600620503068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 8043681236124437119030) (lf 5973286983) (lf 5973286983)) (node (lf 13282196222757367775272) (lf 6493920523659648335884) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 647185) (lf 109960223064104) (lf 6494019616045590200356) (lf 647185)) (node (lf 16040452263) (lf 109956263641128) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 981890277923455040) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1108019663920054450) (lf 936849886958714892) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5838921751) (lf 100061329932299) (lf 999890383721447462) (lf 5838921751)) (node (lf 1531963) (lf 9150449846254446313516) (lf 1531963) (lf 1531963)) (node (lf 14564360392) (lf 981901273442500692) (lf 14564360392) (lf 14564360392)) (node (lf 3318163) (lf 7674638249566820237332) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 126452897726550) (lf 108864000032838) (lf 6375612447)) (node (lf 106115557171377) (lf 126456722931776) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332555800609) (lf 1103478676466827296) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359035) (lf 7969759134248457289750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106501) (lf 3252619) (lf 7969741125347505913888) (lf 106501)) (node (lf 102816082665643) (lf 1035913683048071196) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362699792580) (lf 1026920777310191670) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826438291503) (lf 7231799293808627335180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187857) (lf 94567328743468) (lf 972878685588357156) (lf 1187857)) (node (lf 11879686289) (lf 1117009263874179112) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 8486529200181396406336) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 8781623033578455236620) (lf 7986798647) (lf 7986798647))) (node (node (lf 50029859676187) (lf 102263910219834) (lf 7453376411968333201450) (lf 50029859676187)) (node (lf 855786745484361882) (lf 8043735273822407524396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 126450683084886) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 8191246162823429537812) (lf 3162383) (lf 3162383))) (node (node (lf 6510092321) (lf 139646433230859) (lf 7969885257028256448574) (lf 6510092321)) (node (lf 15235326147) (lf 15301640268) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 1103496269055787046) (lf 1859747) (lf 1859747)) (node (lf 3227973) (lf 7453367393773962166294) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1630343) (lf 3539325) (lf 7674701306558673305632) (lf 1630343)) (node (lf 11068532859376786243596) (lf 12482723880) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 42336231399437) (lf 8412580091001303466042) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 6272613637970259607564) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 622603) (lf 8781650068370359042084) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 105564659515436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 981894676372734024) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437688) (lf 7010456383720266088468) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236557) (lf 105559559241739) (lf 7305766433879904206896) (lf 18143888236557)) (node (lf 69823216705567) (lf 9371981911925203976236) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 1144039658134208608) (lf 6241820749) (lf 6241820749)) (node (lf 3293467) (lf 6125039690877872898070) (lf 3293467) (lf 3293467))) (node (node (lf 11476967587) (lf 1116978477548240924) (lf 8781623064364780814404) (lf 11476967587)) (node (lf 125908377215173) (lf 17046683734) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 16443179112) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 8191291199919214952470) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1663115) (lf 954848888546885643) (lf 936836690403262496) (lf 1663115)) (node (lf 4228259887) (lf 100062001020968) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1035930175722405946) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 8781397853597086302220) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 15436144742) (lf 101166210678822) (lf 1220629)) (node (lf 105015642742935) (lf 9371765739143089799212) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 126450683002956) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529118) (lf 6272631656766815633428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 121506572230797) (lf 116557561380948) (lf 1071953475720249392) (lf 121506572230797)) (node (lf 1144019871287689398) (lf 12482871354) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 69825364451415) (lf 1103464382010146836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 7674584207470803320854) (lf 3244331) (lf 3244331))) (node (node (lf 1026915284114751620) (lf 119857237147676) (lf 1071965570348154950) (lf 1026915284114751620)) (node (lf 113812943986883) (lf 7084387493895012302902) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720846502) (lf 1103496271471706186) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 6493992588950267789338) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 936833391868379162) (lf 1138823)) (node (lf 3288670247) (lf 85768350040092) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 9371846809433940754486) (lf 5436416069) (lf 5436416069)) (node (lf 16040681643) (lf 7305577262904345001996) (lf 16040681643) (lf 16040681643))) (node (node (lf 647215) (lf 6442778635) (lf 7969759141945038684196) (lf 647215)) (node (lf 26941189365801) (lf 1026930672914726952) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027399313) (lf 1144019866924712000) (lf 14027399313) (lf 14027399313)) (node (lf 2040053) (lf 7305766414088694906892) (lf 2040053) (lf 2040053))) (node (node (lf 12215050374) (lf 100062001020939) (lf 7305703380186586021930) (lf 12215050374)) (node (lf 11585104751532957843482) (lf 8043681230626878980140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354006204616) (lf 1026937269984690260) (lf 136354006204616) (lf 136354006204616)) (node (lf 3547567) (lf 882806691967041556) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 139647305891926) (lf 111063023288394) (lf 4228112407)) (node (lf 869299194305118384) (lf 116561655005256) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738332016672) (lf 1103489671583268896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522875) (lf 7674638250666331865110) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 7305676353091263610912) (lf 1409392645)) (node (lf 12550774955) (lf 9372062967922403770396) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 8412697182392592056374) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 7969669056758351577100) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957261) (lf 1026915282369413164) (lf 7969849213937586257956) (lf 5435957261)) (node (lf 3959873587) (lf 126450683002920) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 109957605851208) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130743) (lf 5682272796012252938260) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897477251082) (lf 1026922976333217803) (lf 7969903260431649685546) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 94564443144236) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867162) (lf 1117018059967332438) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 7969903248337021779988) (lf 3293455) (lf 3293455))) (node (node (lf 10805805200) (lf 1117019160485757030) (lf 7969930293024530235454) (lf 10805805200)) (node (lf 14161633475) (lf 14227783764) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1103489672254357546) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 7453376400973216923670) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598033) (lf 3441023) (lf 882793494874718240) (lf 598033)) (node (lf 95119232770189) (lf 14227767336) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 1026922976333365306) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452495) (lf 7969714092754625363980) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812111379) (lf 14228217940) (lf 7305703377987562766374) (lf 1812111379)) (node (lf 105015777091763) (lf 11543429164) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641470535) (lf 1035937872303882312) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 6051252713483388846100) (lf 1007707) (lf 1007707))) (node (node (lf 51129505521677) (lf 109960223178824) (lf 7674737344151785357360) (lf 51129505521677)) (node (lf 96114251527134608588390430) (lf 109963377180726) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853149) (lf 9372063008604333998182) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 7674566193072293806102) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 7084324429206577840156) (lf 8191264204709729747014) (lf 12013854883)) (node (lf 1026937276696404162) (lf 136354072559706) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029808136231) (lf 1103500668712976446) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 972859989864153110) (lf 3342673) (lf 3342673)))) (node (node (node (lf 81000833945388945089052676) (lf 1026906483658555403) (lf 999887085186564128) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 102260353220648) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 1116994970223116346) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 16643981323) (lf 855775195645329446) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 837764094462738476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 1026940568519524428) (lf 8120901719) (lf 8120901719)) (node (lf 140204310388959) (lf 7969732111551181389844) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103914654638221) (lf 116557561462868) (lf 936853188446388286) (lf 103914654638221)) (node (lf 1581121) (lf 12483035194) (lf 1581121) (lf 1581121)) (node (lf 105785658223678075989245982) (lf 134702523645972) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391789) (lf 6494001593950499291158) (lf 3391789) (lf 3391789))) (node (node (lf 56628540137507) (lf 136349911810076) (lf 8781587038866296668234) (lf 56628540137507)) (node (lf 927851487757353094) (lf 837769592020877366) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 1103512764549021776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 7305676349792728727578) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p34550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211c3a75393805e0f929c8c07327154e3e072803282370154175811aa60702a42c5477588264c0a39ec7750469028639e80a0a71b035c23f80b4a717035c9c4c48101694e1e20a8498a70b0dfc0e252bd8f721c8a39bc0a1257a1cda9c1c06f0e2e4d929c0c7510f754dfe1d784468e331c64050537d84f64b7a9bdc0d726f11f2642487c8a6f301d414380b4a6ef028439b88470e4601940029356a6eb0adc05a537381a606fa9b8c00707dd4dbe02a828901694db620f8496a6d7066c03580e105a64bda9b4c5b903e54d9e01b80808e7f028439f8801105618fa9adc0c308e24d6a935c21f24d54d9623483af082a0fc2935d26b25bd4d8e06184770bb64d6a39dc0a10e764d8639280648e831d04050535f8dea0d82924c59524914d7639287daa6b708ac20c8712a6b31cdc050535783f2080a935d26b055920ce42788330d0129be1a78a6ea6ab01340815353856a0e829a8c31906b94d3e3928788a69b0e0415647198e32081a1afc6f506bd1e8e41487a2a6971d143a9477b90021dea08ec05301c604723dbc8370f6d4d260eb826aa68f038c970534580a604723e1c7a70f854d0e0eb81ee8e731ce405052498142126c9248736a6830a34331533fa6520e2a99ec0cf05754bc60ea92f0a6771b24188533980a6046a118c31904614cde2a484a90ace14a299ac5671aad4b5e02a92d6a6670a2c1bc531f8d324c7a998c2a507154cbe1a78382a65b21743ccc84f0f311de64148778a6570ad40f747358fbe1e9c39a43ff80ae11fc1d883fe8e671dec4008732a5e701c4067826325e54ca641e87aca64f0a2410753258d9a4c8e374883b109e21323b8c82f0ee11dae029876a8e3b1c743f352d785124b5a990d27b0b394c7e35386cca63b21743fac84f0fe94c6e3198664907b20fc41e53198e7e0282956c7ef101a21823f1c84f0fc51e5e1c192ad0f2d1bee358856f0df54c5e3009234a62b0afc1aa831c90b3216c42c92c0a627120c05a52e180a64b82974c2330eeb028497487748ee7211c3b95311839a177c104530f906e1da2986c2e7023d1c9641b8724823f014c08f52f781424bdc08c530b90b61e5a3c3c0d50389023e038808e8e5b1e1c39653098eea1e1e3c382aaa60f21243965305a5b60aaa390c7210df54bd634c872125814bce024808a8edb01b40e692ff04661d9c3b2c8490ee91c6697a87688e2f1f0c05087190e811c3e3b2876d0e1e1c5c39187c125e51ef639d80a08e27028439b873b0e1e1c4c39187bd25e74bcc032530381420fc439d9301906e1ef297fc1cd04054bf61d784e507e90aa603e82a90e5a1e1e4248786a5f701dc97cc47d01691d1641b8744a5ef1d1497ac8370e751e2e38b878aa5e7001c1f84743908e1d0a978c29500aa0b9410752ef90521d52976c07101194b969728764a5d7211c3b2475190921d423dcc8470f714ba64248738a5cf0e541bc414f80e6053a3b5c0e302351d1e3a388290ed54b964238722a5c71c5c3b652e185ce046a0fcc76d01421c5c39f41f183e2006c0fc415180e6054296fc1cd040105460758150a5bb0aa496dc0a10f0a211c39b52d9814e0df296bc1d5041d4b5691486caa5a7015c1d88402a5a30074967c03103dd4b3637c872190b21c84425c84b0dd14b2e0398150a593122c2c5522b8d4e48aa3cac64b0e111c7e38f8794a58f077c0f086968dab1a7c28986d48e3b1c7442152c58d461bc2961c555035a1672960c6a7253d4a4694887968e3720f438d87ad07054afe14e8382a57b1c3c3eb8498a57703540e152b98d6a0fb427352b78166162295ac6bf0d3e0c2436c52b390161c743d88384a5634a8c2ce52afa4b200ca956c7210f514aae35986faa55306dc1c252a78f521e3642d878ca54b1664951c7e3109e201a950c1b307094a7e36e86faa53b124433146cf8d321b3a94dc4a525094a6608b82d8906b20d434047e5907e1f923f9c7f310b61d6a94bc6bb0e114a563fd880d0f394a4e42d87f2a523216c41c528f81a60aea946c69f0da94a2e38d879105b14a263f087eb90b61faa943c2b9056202d2942c6b909f24a0e08b84e8a5030d04378527f8522091293ec59924f720f441f88088b9b1a842e652798d660d4416b52778d3a13bc25284b8a4eb006401783e0a4e707640eb8334a4e3075c12e8244a4df0d9c19852478772491a936c103005a07d2935c765108e1e12934c33b0669499e19f86f0a4cb02a40df526380ae0ffa930c7bf24bf20a43a3525d815a02c4019525b8dd2204c41f8850a4b307640ed8696a4af015c24283fea4ab1aec2c2525380ae1b5435e8406a4a3198c335828d249f123c05a4f458902160a79bcf451da2137479b524d814a070a36dc69f0db5492e34f86bb0db1492642387d6a48f01dc242844ea48301dc1d99240a48b11fc02b842d07621002921c4810b0d490623e844ea47f1ba41c1884d109e1eaa91ec6ad0a1e1b3a91dc3430de148e629386e90fe6216c425523783ba091291ac6990d9a170c919c83b1023213c40852318dd21e044178852a45f17c490d522d8a9214a2915c6cd0df248a641c922790b62162912c6990d5613fc36752238d32184c28586d0a4431a6435686cea43f12b42578032a43b1b8415f83490635486e0ee828f042d48662a486df0ace12a4293521789ea125421546cb8d321b2a215c3ed0855) (ReplayFast.packedGroup 6 0xcc2a2fc06b00d251760d98164a8b74cdca2cc7f728af20f43675455894e14b2a29c7c126024b8c3de800b0405514603784751019513e03880cd0169513600c81eea8970ec42179262a023012c9764fb586320d827aac04d03e93d3e7a781991f693d3e7aa8f4f034240427aac19f0336068c7aa4fb5833a066c7da54498456511e1d78419257b0fc495e8064a88b122c29b8582a71303549c4544389ca214c9308118a88309dc1c0835ca87f1a840fa543d807a030c115842300c950ee2d78622a87309dc1c093190f4a0d72759ceb30bbe3a92a1bc0eb029550d62eb863aa8671a5c92c80330b5607da399c27b039a1cca0a7c14b029e03cc29e543184c21bc2a17c04b011d0c1613d81cd06320b4c182542d872a0712a15c4312672507c9ea5429807601929a8c5b726a1509e2908582a3f712042c451dba3f611b423b91daa3f747ec23591dea84b179c2f68696a7cb10c49f254238ac21bc2a10c6c30e0d507e17182ef283b0ef41dd86968e7b01b413e83190e79506e9728202a8334d8c1f0439b87361bc2a0bc1090ac2062aa0ac2d126710c161828234a8270a2c0698395057550469728200a81f11b4406540d905e502e0168102a8130e5c378540785a2047aa02c71f05b1500e32d8706a80316a42e653ff8c8a189a9f9c37906f60cf49f953bf84f6073403687bd26324c3c3bd93bea7fb014c05a53fb81661282007c31904fa1d3c3b993f7001e08d29fcc04725d94fbe067804927dd4fde18c819b02754fd61bd93f3858a0cd29f8c28b27154fbe131808ea7db16bc31453eb8c8e02d29f4c34304d94f9e0299398a7cb4d1401792628e230ea438853e38916101a9f0c2750bb218ea927c299249d4f7e2458404a7bb16a431453db8762122c9315201a40a11ec90053d982f605f437853d788b601fa758cea50bb63ac29eac47f24c54f4e23f84a084cb099437853d18762498a9e7c03107c54f3640687410e461f0c9b88064a7971a7c3784f5182463d429e4c4e502314f1e93981eea78b200431e53c38762101a9e0c55b26d54efe100823505a24ef618b8374a777175420353b980924bb29dbd25903ed4ed603292e526f94ece24683b108014ec634f830e860b0c143bb53af87520fc29d6c47f080d4eae1c9830aa7530a649d3c48d01694e963828588a7471c1414c837a8b8f496c2e353a1805a07da984c27326114e3620484a0a70f01249c1c0d125d94dfe1d883e2a6db0344047473380fa1ccc119536b8dd24d9e3d98384a6c70edc1da8696a6b70674406535982fe0604378534d84e609240e59309a61208ca98ac85110161662020c0bd0082093c15452fd81aa1282396c72d00f94bd60719354860b4c3c9be408d808e05e404642fd85fa1a3c18242a980d20aa2390c6dd0e414aae0659386a4db01bc9ad526b84ea4d8a929c471270548b613a926a846301b4118522b818a4db242dc2772699215e037937e90ab0a049b5485388e64bf2427c6dd25e9213636e922a90931a7c9294847809a49b241fc057271920de03493668edb09ec3b648358dc24c52417c04d03dd20b636e92aa8a571b7c29545278dbe149a2e2c69b0b89171e34d85c6827701ac09d408180d20202119c06d046504f6035813c828301ac0a0407d80d201f2221c06f088504fe035813e888301bc220444580de111203fc06900fd020e0348082897b1a7425e44c18d3a130225fc69d097d12ee34e84ba846b01b411a444780de111a366c6990d991bde36e86f686371b8418d452d8dbe14b2294c6df0a5120ae36f922c86431b84190431f8dc20c7a18ec6e106391b4634c86d089731a7425c46f98dba1be237ec6dd0df9172634d85c88b831a6c2e045c38d36170a414c83f10691fb641f87ec8f2320fc3c8474b907e1d2a409c83f1025208e427884c8fa3213c3e8477f909e1dfa3aec84f0eb9207641b881c901b211c9ac47c7908e208a3dac8470f8d1ece3da87b28f3f1ed43cf47838f6a1e0a3b1c7b50ec51d363da874c9017203440547fb901a1fea3f7c80d0fdd1f9e40687e68fab20343ea4761901a1d8240dc82f10351f4e41787d28f8b20bc3e24815905e2052340c85b0d011e9e3d3882c90431e9c41048038f4e200a3efc7a70fbd2006400882a903f200440f47ff90521ffa388c8490e211ba642b86e890a32154374484d909a1ba2418c8530dd11c5642886e88d0320c434040138e2a004a388c71100254e7e18c819b04fa0d729cbc191272d4c9e02a9326a66f1b7c99b46fb8dba1bea9cec6bd0da949fe03a927ea4e301d4938444f80ee113a049c0710125173e35085cea45f0154917420f80aa083a10bc055042d084e02a821284230154108421580aa0852122c075048948de03a923689a71a8c269440180ae1002045c0710115024603880908ba71a842e945d18d42174226cc6a309b1135635184d489a31a8c26844d78d46135a36bc69f0dad1b6634f86d8829b01cc0a6414b80e6052a201c0570805101602b8404a7371af494652578772495a90dc05524354e6614c9312a72f01ac06f815502754d462da80328f0320bc3c04187867e099a0c2c1870dde0612046c071019a0232203c057080d4b7e19d83328ef3191438647558ef21d523d2c8010f491da6140819b26a21da496f53958502066c18c92df06c21da63b488370f411f3e3d387ce8e9f)) (q (ReplayFast.packedGroup 6 0x1cca9c8561031622e42c18e9b201e44bc18c824b23020e548a9487b910e21ec462888704ca25ac0568073131a160c4bf48c584ca246413288870dae1aec4c689930ad6267a443c265110e23142b289b9135a26524dcc07700e6157c2a0497b92f638f42288e3692f7114c22b8fb8918b0994462897b135b1aec36b497b84ca54ac05680ab06fa16244bd49a38d7a1b5a4bdc07500e6403c8c08319022e3e62443c8c504ca02b4055807312d6160c4bd86bb06fa2654807918106aa54a409c8886932b26544d1856f135926562b385771371260e08b8fae92ff04e4807497b84ca1b5a4b8c029041d25ae13289198dae02b403b80730d1a1aec2c48544922753942ce487d90fa23c2457c7e7097122060388027002e01cc084818c90fb22bc48988c5123254e434c86e100ee01d4491887d0a9248f441d88230c5e4f7444049238ac20d049624919918a1a6403b80731232151c2a8854912f648f42a08543107225dc2b284a312371fac94249198dc2246c2818918923701dc03a89710c5e4f744c149198d321b84910883b11d6208a489c8af0d321b842aa892312d6546c489884b2a724a4c48d8139266e24624b5c9230aaa22bc34c86e1132a18bc411883b12d6488427b897692d722bc34c85550dc22654317882310761ba43cf82bf2a7225ac18e8139244213dc4c6496baa720d1c4b5813912fd25ae1a3953912d625fea9480ad0b061de24b5c355068e54e4a9588af0aaa1a6437089950c5e212c94980ad015601c40148073266e267c2c1870b0d82085c4bf807b12d5265635685550d321b8403b807511d6208c41d86cf09ee4f744ca48eb8c6223aa491c555115e1a64370807700ea140c45f90890d5a1b3c41d88391046489c31795230c4e26f4491909b8c661be2844c5030aaa1a64a8d882310761b3c3558918a107190c33248bf80ee01d49ee48b7916e01dc03a862d27ba22fa7a6c071002e01d401481f504d93916038807504d5390e19f807100ea0ad41354937a44213dc49b494180ee01d431793dd128138b640093189247248c1aa89bc92ff38b472282d31c950996132831092e31a64489897f264648f2475c07700ea18bc4b84265aa5602ac03b801700ea00a434f820f11d60d047fa839d07262314465888d04ca07bc4578e4303d24f7447a4e4380ea390a132c39d068201d41324e439c863d3418c9089043e42927a6d09b1ed60b4c84148fb894e12ea475c0ab0052083ca95953510da2314a9c88cb111a23ac09c88fb022e239247dc0731e9a07f403188fb273a2352a9cc07700e61574a975535aa6a237e43680fb11bd54d6a9a886c9e573cac09482d31e153cae0948f2aa5331ae494c5535804e005c08180a3037e54d44785537894a13cc25d5535815600a4107888d035a54ce77082231de954c62ac86b9022e13cc07d84e9251212eaa0bc5530e293fd60388027002e01cca0b81849c8701c403a80731c863fd41258ff6aa5f12ac2a1552d802e00a40f7552b804e4ce2a1fd43f04d9205641888150b8154a64d683551235511e2389446aa4f005c01481f4aa4b0b6438f86cc92e34f744b8552380ee01d49ff551f8d5a547a945d28b10bd548638f82d8aa3f0b64367871f8e3e2112a8dc07700ea18bca8d551d8ad614a2a8dd3dd124520a6414885ea91b523438a5519a96e12e2a8bc6450ccd545640888230cee170aa89c28f03ba0842a88c423045216fc54f550d85125432559cab315460f2454c41e383c6079434b550f80da09cc98c550d83aa0842a85c0d3073a0aeaa84c22b21ed541e14081a30f79096e067825b011d5416196814aaa071abc37c550181a602d2a7fc48d080953f614394fca6d3091c9b454fd84b253ee0eb824490b3216441c54f9a4661b32a7bc45308a23872a7ad323244153ce71281291c1553c698e8528a9df113c31542dd81aa033471142d585aa19d416e54ed884a107c7dd54eb809a0422a74c5f1042d04ee0cc80e10275539e14582baa6bb4d7424c54e590162142a71c075052202d2a70c0f12595537e0288032a9bb1b1434b54db84e6072c1248232a9b311e42eb83f0a9af03ac99c54bd890a52f2a6ac32d05220dd2a69c32d24fd5346067808e84cb099c135818104c9533e1b182c5065d5336914929ea997489c37b54c98b4a170aa63c4a509da12eaa62c80b10c1530e35f86d6821b03940a54107821a006408354c189561342a5fc29324e152f61dc840087cf1a7c91d43df87be00741f354bb87660f82a5cd28d0d16173aa5bc7e710a152d63e98462a96715ac2a4859ca963157425584d2a95f1f8c40885c10cf612e2a56c557079a118aa55c4ab09ad52a61a7831ea94f15bc27b859c876b1a442e785cd00a20ed41f054a5847e49a2a51c5650a7d528619e86f0a93f16a4311549d8d121bc2a4dc347066152562af9494a9331d844285497900e1662a4ac1470a7d524e1eb85cca92315ac295548f8fce210c367548d8fca12eaa45c67f0641522635386cea90f0a441bc5485836e1682a41c10109ad52062d685ab0065517e2aa945ea8ff12ac29e5375855e4dd2a3ec33b0de151562a59454a8f7194c05a5479a6520e12a3bc347070951d611f8624a8e71ba433786cea8e316a42e7546fa6461b2aa36c23f065d51ae1b39464a8d30ad43335467868e51963228708a8c74c8c36754618e06) (q (ReplayFast.packedGroup 6 0x422c11290dea06f23040fe88f6a04f4d3c1554fd79ef204948134f4b87464a3236ccf87024a40da1c4c6d907460e249464963825e3b1248ec1291ed1226e44d898f0a1a257a44dc4f909fa258a1d1c0b107451b6636c838900aa014c44d8fdd22223d2c184891d2ae53d2e1c4889b00a63f7405281c51307049483c491d8446484244dc1291136014c05281c502623d8a44dc05500a604a47c4838911361b64184939b09f224744d881fd1139226e1c486d913063d2c184889b122a07f49cd89969e97263c4a88f4b014a014c0db81c51ec53d2e1c48951131e02940e281b7025241e24c1c05300aa44440948f888db30e2436c805300ae01548d591951f5e43d426e928d0d7a1afc4cb891503fa226a36cc0b10db124ce05891ab0db31b641d1c6bb0b110e2605883890b120e8a485c90b024a04ac764490b9dce048c7ac48a784121d1c08c488f8042005408443a387460294029890b0da6223c0e283092ace3f5c4999572911f0e8c02a8053111e229c7c4488f80ae223a485c3a30162029425091a4912f0494829488f824a223c83f90670832225a453c05700a63f8c7e284190446225a1d1c3890162144c2c483a3111255ec0298f4b04463f8a44ac89d036e22521d1c513071202c42c4957b0d3e015ca6189a31306442c90a86612afa0e8c45381fd1216223a1d1c0af07460e9419c837caafb029402981c5037e0d04378817d1e4f3ebc0918f26930702c42c48053124a260c4cb4f4baaf602940108015024604947a581c502123bca7a5c021002a0c24ab9810904463d2aabdc05500a6008400a8f89024604247865119a42a445c88185d72231485690a91f30bb247d290ac5db0bbe4852885c05700aa48348f385db2215532ea658804aaeb015c8ca540587064cae3d98862a2a7157c0a38188921724740db890aa06b55a4942494992c606dc4a44965824a04ac766459b931e06dc4a84389935a13ac02b80530b360e241848965112e40d4ab98fc108323f6281ac59b2acd40be184957292cb26b4275859b07120c2435d80b1014a1284499c015004655d40fa956d00aa014c031890d12ca07f48868f8504560494870839d20690e2681783891266454a94dc6f10ac20f82499c1b712650e2605281c512660e248a9c06312910e2681a859f101e1ecc1c4493380c6258a1c4c05522a640ec499821f0711454e02a822b11560e261c48661068e4a5a817c0a5038a015c44e8897112a06dcab39063083241da2cdc9ad09d6144c2cd88889267015482248ab844608ac817488f80aa40e4111907e8b37223c35d869f11560c24499859b11da06948a9836706720e828a9c1a5035a230447088db118e21a408b82bf0d7212941a0928507421fc41a394048b371a7c35d88ab0612236c47685510b3620243f688c125362382455c0a5038a4cac4668021002a0424abb88db0162454c47685510b36203c3d9838526620d1c455870b0686160cabcc55f0de155de02a95329e373c6c1118f0492fb01540298371058a0c1a447c0a500ae10dc4478309038a22249959034929b25f40db894ca65723b40db88cca06b015481a822320ed223e1e2932b1136227444c888f2ae61ae42a884a5251313a494484b8a65755d4335801500464cac185557580aa55d4114908d84464232abac055221a086c86655739136045c4475571843e086c851556f80ae015432585fcaadb015c02a956b8b4e17eaab4c7eb1009559e05880a5094124ce3309566914f225444d889d016202bc36b86bf0d76223c453837b0b120d444995567a52e1aec1c886d6aacb14cc227543f8dda50faab1c61f0c4217d2a20c1952881558613a9356aabf1c3c10152a7a54e0e12aaec2c506760cc2aadc1c92ab30a0c10155578ac21342aaac4972aa74d843ed47b78f6e1f2aaa8c48d08014116822821f2075553e05481c4aa9b195caa5c5af0be955261d9844eaa8f037c0ad813caa8b1b0c38445378a6e4b2aaa1d2c7041d1f36221863b10021f32aa0c52502814d7e0d1828526bd54fe0cc80e1023154f60d09318aa770e4c1cc832eaa6b0f0434b55298a72491aa8dc27b0411533e0779338a97f067c08c54bb8406506ea0d876e8efb08cc3be941b8f4e18ea716ce2d0c754fb60db93ada8f21b42086c17102194e4e09a831ca58b0ce4a67515390d203ec46d508980aa084401480b4a01f20ec40885c08fe71fcc0b24f998d764a3274dc3390de138f632586c10e0d38de35486ca88bf18c422f499f8c5a267a4dec439275a10f24dcc6c306d61c2a4cfc3c90c1a17024cac6a70d95264e2d493dd297e188a4c6c5a70b9925fe2e785cd00a252ea4b5c63100f620c43e98464928f15242b5852692870f4c1ed8032928300649c9493d86a20e1249dc04b012524de03b807527d924ce2b791809213390c43d48b3a836019243dc87b12d6250c34c89091166250449e8937126620ec41186dd2a46251a499c5510a9224cca9c893a92ef1a64285855528c525ae13288c5918a1b5a48cc7e10fd613a2462c07700ea1a2c314487d8ab203eca9b47958d821e5243dc87b10fa240245cc24f1cf1221e0f485c890f7099444388c510f624641a086e11172264c4bb88eb0a0a154434e807100e625ac48984a7034a26342af818a92d7154434e807100e6244c42881a50fce061407b84ba92330d04056807100ea) (ReplayFast.packedGroup 6 0x57de34c869d179157d6411883b263d57ce2ed92d4abe31b7441195ef90762652469c1d111a557b641d86ca82c706cc0b155eb8a0213b45d055e9886217e2af3c6bb0e154cb699686f8abcb1b743539462a6474c8c36855e38d4e1ab45b855e18a02140c5d5558b89ee518aaaac0c52aa91f3623a87cc92d7156c4b553ed8a1e4fb2a24c47128911cf60cd873c855302f415450458c02562a455c8ab2089577e06582aca8870684a214fb584fa3ed2a1ac47928694aae23792aaa4a70314929522d818648b2ad3c4912b4d50b6069942caa830674aa053d7817e4f5aaeec28b2a0154c62529530a9231524a48423184fa08c242dc0c710b5576e23a844690af11c442b531184fe4c42426c699109956de2ae95c883bf077cadb40bb807e02eaaecc0eb268953a614b94e8abaf0d4441654c78aa2531a41bc0b9106d49be19c926ea47b1a6491e432385220c8a91bc28f246d57562ef955eaba7051cae8c53f0d2a0cd2ae7c48b2895573636e8830ab971b7436f89aaab93051cad055c783aa083aae2c52d0952238aae1c1e911155706346928cab7f0dacaa255bd8c0a07a431794c8ab770a2410a55b9805a00640fa55b785c2084a7b3c1d5042508167b38204ab6b1a4c2fd55b3834a167aad8c39d2b2d56be0688090aabf3d9caaf55ad891e1c142c3551b839a546aad5c04d021556a635a86ab0d62357aad3c4152349569636285a70be92a5e1e683cb152d14de0798536ab47075c0f955a1895614faacfc69726c656762d98032a5ab1a9c96a86f6ab370df41bd83390669422e079853b25950576845821f02b950861bc942106e9566624385390b0d276e4e289db03d227eaacbc0d3038956560ea8216ab2708fc133559185120842ac7c4f309f213fc691558d8c5a1702ac5c6a90b4a403c366557b814a05a40df55598c5a48d2944c5df2ab107460e8928900a6105420c957b1fb156262a584a70971561e37b92290d9d08660e48218ab0b1c6c36854e5a9ca1682938c6430bf10c8e1919270ab0707bc2e8558185a25352447c63f0722223aabfc4b50d2d074609181d0aacf202c3d8538d8d1a1a5418345238a4604f2944c40903a2559c091805700a64a228d2d1a5083e108c8f452899f82109c7e3415d8436429a05dc15d017601fa447c6f306f5074605881d1014a4e320e8c1d10846107c447805723d1074644781d100ae55ec8d2d1c5084e471a447c419082a103c0e884090162029425091d283a34a2420480b1014a009400a888f07c213340e8488f80ae55ec8d2888f251155f638e86d0a3db1aac3674417882e47b2944d57b082e4a22abdc4092acd55de0e69356aae741ec0928fde882f105c20c841524114bfe13d92feaadf08bc90e556d90b24c7a9a7d30f0405086610c9560a57b051c162833092fb1b0c4be48fb8a9623ea447c4cd111d416e092905aa513015c8f6d1ed084a109c8f751eda3ca10a48f451a59e66109c79c45fd90761f8c26041d1882a17f20e7c1d1039e1a022eec5dd0d9646163408838a2a71c7436548a583fa2292824c6f30b1140de2d385ce910b22140d9895a9eb71f243b34e4d8b4a17022fec41909423d0a2fcc5fd0d1617e24c7c429082e465a4c2cfa7024a41224bac40f232d253620791889293449c125914a923324647f6815b1cb524660ae81551c99227635086f091371a9c37b48998d8255ba387c34f2581166e0e28984897b045c1d1c1fd1f010e2644d90370712144c46943898b361c3c0918125074602940e2889b09d60e2424880570042005428b8437078a227425e81092aee226225ec4a5097a1f8c4038894913b008400a81092aee227244ac5510b391c3e2cd8123024a40dc44d84eb0712124402b895f131e144c21b8975078a15442ce92a30981166e81b83a3014a071444d84eb0712124402b88950e1e25240958513086e25341e2859b0d72129448c84bc8e1f0314058805700aa014c7b18f651eba3d5c2c4822308d6176c3878f671eb6080a7b3c011000a4af244ac389018a40dc1d180a5038a226c058805700aa014c44a8f631eca3d747ab8589044611ac2ed870f040e3d6e14182811ece1c147ad489580aa014c0108015129204ac28981091da63b141118894a06f0e8c05281c50712015c0298427082a3f1c0929068a05f0cf48a948878c5e221a7a5c33f056a0e924c2c053121524962a48720921b105420f91848747226c1c4849100ae01540298021002a24cc4868513086e0f141d186d3021222244c28f4b045624947c54f4b80aa014c7a58ec51efe04ac1ce8f569e97015409281232aee0e747824f01868255e24c2c9331136243428980570712124421b83c50746222436989849363157c93349858042005408480530446087c4928fa31da60e740958f64924b008400a8109124a01540918f0e924b55cc01080150212008c492956d03ea048c10d8f00924b40dcab943a3913613ac36b86a50d7a0e8caba957b124a176c8d84925924a26144d889970aa2129408b928892671afc18486d6921b0e24469890d082a015c029842700c640bc7e3490d87121b5c1d184152ae9226e1c4849100ae014c44d8f4b12664ad421d928d121a0e8c4af81171fb924ce8d2889b061624ca8d2c6bf25193d2e44d83891e96015c20a91eca217129425c4f6989ba3da244dc3890922015c21d889aa117)))) (q (q (ReplayFast.packedGroup 6 0x26b618589aca74301349d05751854a0942a65c1231f412066a65859c8f071e0c40c574f83fa1782ba6c4870b054e9e02b93a6aa5f15840a3952eae971594a3b95e6ae93051cb8356df8952159cb6f9336ae8f50742035745879a5624b1885c8a96b52d43fc5743852e550aba0c5cd00a207ba663c50d09f2331ab0cd61909e63342914c6cf24521be2a2dc6ab28b540d681a8598ae7f5b7490c573d82421672af2c6992bc95cee4119663900e2174b3154978a92525c293568d836e5a343745739a52614a2b9bc1b712255cd628b86daae670f1c24a8501254a56223fbc7f70fca5622b31c6b10ade598ab98c04b03194a16254856725095cbe4a185cca59f4b3c1f0572d85ca0cbab95d70f0a855ca62bb8cf4a4ef154c2a88baea2a71aac8a99276ae4f154cafa5725878a173267ec1b7071533a667e8ce8ae47159471e4013a5de004ab90c3c72b1149f693e86ce9a2f006c01883e099d3345c2a9854919d1345e675854d1a2d54763399518a9bb1a842d394dc997732ec2a98cc8956b129ca8e4a99956a181c3048a98956b33343098ab49a4b143c692571f854a0e0ab8ec073003e5c02b04c5512c115a26165832eabc35a24af0850f2b1e3452b44d71f2d125c72b8fcd111a4613ec66457178a925c5ab8ecce109de34e2624c6a70d5a1aa4624571ba68a0bf2b8cc4f717415c5e99b8567292d5c5624384892d055c4e35686ab16c95c4628e84d0ae1f121c2c4570d8a1a13e45d0570bae162f842b38bd6ae1715bc2b58bccae13143c27f8bceae0f0cf4b7957058d324c8ab81c5530a922ecab80c331066601d416556ff80e601d419956fd814607147fa56fb89fe144466842cb85960b3401956f980e601c40c656f78d9e5bd635686ab18155bce0c4818d019a0712a39c84528e55bc630e8696addf0d9c385445f892a117ab76c567292e4862b75c68d098a4a32a02d4050df15ba62fd85f72dcf123493152d58ade13dc96a56e5a4b207bab71c2c506e20cbab4bc6df2d2d5b862b792c2adbf1fdc3f69284adbb1fb43fb56db8c5a21420b1c55502c5590e2b59642adb30d4437d56d785121992b6ac5770ad634e2b69cbb50a9a2f62b68c60f14d15b3e5ed854917c55aae34796aaa9eb1a64a7a8c46ad9b1a64a3156cb892a1662b64c21f21e15b1eb638c990a9a32aab63c5490aa6325ab62c60d15115b0e35486ab1a8951be34c946ea7eb56e49fa56c18d260cbab5fd3210d9d5af62ae84ab09a252c4b5dc3b3009e0f8aa2ec07b28b95ae692b85f88b2f0d44b5c85970b1a0e14995882cad730d44910963b1072163c913882cad6f156c4e8559f8d8a567ab5ac1b312795aceb598bb50ab627e2b59c5530aaa27c2b58cbb70ab627eab57c55d09565ab6028804d09ad5aae2b587f710be5244b54d2c1293704d4a4d56a78d3e0b1435f86968e371c6c36656a5a4fa2652b51c4a91a2922be3178822902f22bc40b564bac961b2ab50c54b0aae33fab4fc8010f81598e37b96630b315a7631683cd2a315a6e28083cb09715a6640987acad2f129ca8c5695879a52bab49c5771a6933f62a585570aa233f2b48caf7022e2d129fac14d27ea0ccab30d661102d5a3e2b786f6a62f16943549316ac37140c5f252bf868e4afa9a0d3410cd51fbe40587ef0fce1ac4252856f2c355a363d99330ad171afc28b928cad1313c42838cd0aa331a74a8c56878d3e3a6ab42c1170fd21d3409956838d761c1ab40c6b70d361804992567f8c66198ab2dc6a92cb559f6248967b8c66199ab3cc29d0cd1574e2af833d2ba554d61df9534acef40dc2fc86692b4a4b5a1e0c031003a0f02b3ac56f15bd59ce06b82baace30cf40a3853f0d0e1bc2b2cc29d2cb1560e19c82c506c60cc2512c4a30975287e91882548fab01ec42887d508c50f061e083b32b05287650f9671143a154c51256718aaa156c6754a1f8aae15442ac8a1eacdf06cc9b5566d86a24daab35c29d04cd38de3008e36acd313c45e7566780924bb4068866aaccb13b467c43878ec61ecc0d9833b24d20cbc09a834728ba0e1c03c829d04d5598e319929cacc31f9c26055efa95e57bab2fc3470e19582e23e960aacbb12cc0a4853eacb718043665659892219aab2bc62d208959561b896538d861c2a6aad4b7098134fe69f8d54aca315bc4895367a6ce218a9fac14d27e9593e0a69268ac9b496c2e1564b90761fd490c4acd8c26181c566564980ee487c26884d3076603fc0195647a98a1662a72c6dd29c959162ce927b0d954e3e03b84d109a60ecc9c756438ade34baa2bc6a728ad590619f93caac7f1a6434d8becac7b07444b3563b86a257f2b1cc69911f9562e355958aaacf559c1c554978fea525ab1bc02f003a042299fd33f0d9d34fe2768d3eac6b1acc1a886f8ac6719c43655295a52a5152b18c7e7102d58be36085feac5b0f04b15c3b30b9958a60f281d70b9d5166353850328b25872afcd5f910bd589e180962581d60532afac6dd2be9588e41d86d0ac43169cb0f5499a932059ab0fc6bd0be958762538946ac3712e4273840b0b3158662778bceac2f52bc41d56158ad655b2b09c60d2ad958460658736ac1f00740fa560d8d061bc2b05c4890ccd582628184c0ac0f0acc1375605a4f61b42b01c8590d9d58063558bd6abff1a9c3588bd4abfb51e491055fb83da1742afcc83d263d) (ReplayFast.packedGroup 6 0x42661a7971e9173447445c90989d3344b48a8824b1d313a3e35094a09d0701dcbe94a5194a6184c5934a4594a254845224e679cce4484747824d2155399e7338249049e3a0a733ce670496427abfbc34f06395fd62d4897f16015fce2a885a0afe30c54ab857ef814602ac15d57ed86922dc2bf5cbad0c26181c568579f828a5e7abf4c5890a815f1605997c4afcf0a1c1468624afcb16a481b86432fc753f43124b018b52173cbea8b00afc34d0cbe757dfa8e25f76be797dba6865f662d497d4af8b02a415d53d786821a84a1197c48087010c9eb57c586821a84be286f0af9b2c14bee97ccae835f6ca3841d98d260764ba057c5afb206ecbe297d6afbb191cb05949eafb30d0435097d9056a3d2c1d085a906220ba416f83b50d2d5f6e2d4897f16095f66a38944d29d651c4a2697d90abe098cbd3544d805a5132becc3412fae0ad47a583a106c60c42bebc5a90abe51c4be793432fab01442e657d3876600cabe8d60b089d57c634c95f0af935f2477881251d9d5f3e2d486250c52191cbe6c3c1089d5f2e15a826eaf93048c0958f60a3b711cc8ed57c787c216ac2e757c5856a47babe1c34111395f061df844eaf7f16a4a24571189565c42bdcc1770de15e26ad497888e570a54108426384c61cacbdc804903de16b42e657bd869e0e12bddcae92e3e29aa582c5a9293e18a40eb8b0484c7021c39582630ba55ee639585d2af4b03fcac3c1432e0d30766098c190a063072522ca51148954863048b2484c7098c8f74bf98d4e5484a444a7d8d8a4a6c34b4a71869e2fe2537ca7d14de29c2ab8d5872ae2421ab7dc50f2df544ce25597a4a17f456485f824922655e8e18194d181de1a5a85bc0a706f12d568a890b7049244b2395c04b0e565344bd14a5194a2184c5aa57b3a3e6105490657a38e565ccc3354b558c0e293a528cb550c162942582c6290c920912580c5a90c524d0c2e74afb95f62c145808aff242e2bf2bd0c6991892518aa66c6a7132a0d1ca66529b858e4a6ab99c04b26d9561e11297b2a8935e8c312529b859200ca914c48109411cae3958263010e47be8f7866aa42b485488150e5844608ac8724a7d86a20d5453e5203852e08428f7c4a1090619928aac6a7245141eeb858ba49d6b1a9cac34d4f8aa612542d0472b80960d0c35085cf0b564a6a041c6470c865e8c30f823d047201d401285a9048e020c2e685cf29fa097c395866b0866339e94689b58db61afc18549a9936a26a42b3899a8e571cac6738211062a5ea4bd64ce78b9a084439583d71a9e0c5428c8e9922a246748799193017a176c01b94488e5718cc10885cd07ae054c67397a1062a467c74e915521ee1cac92291a708a6087c553850515451cae395849f0169339e2e68d4f19cd357e8aa821f21ed353e1e9840699cf054c18a91ad08661caa041c3430c8e5e8c01285a901064f2ca38856129fa097c2e6866b24ea2b1625080d5259653ac0c24a99895215dc95c40838d420d0ca1180828bfb158490f803301fe134a041c6470c865e8c30f823d047200942d482470b9a173c12f82110a2a5784674805107c20ec41d394fd24ea0f140a98083153219ac25080d52596061407b85fd19d22eec5f38bc917be2eacbda97328bfb1a9c2fe4a9995322b4c673860b1abd2a6654c8eb52b122b143048d4e9d6b1f9c4218be9175a488c5364083a2263ad48b991ef240609d403480bd08e2020c22992090942035410f948720f64c140ca91c08bfb1b3c2fe8a98a65b0d3c996831eaf6f0d3c1a88bfeaf6b5b545ef55eb869e0c6a663d5eb198d5eceab890dcaf630b3c9b14c4f809e0422604cc4f06aa3022bd7c79110bd5eae35f97aa81cf039c074869698771a9c61d57adae1229aa395d19f0e560ebc8cb57ab85920bfabd4c22b04464372395d19f232e455474e91a708e202f4229808388861cac04157a7a5960612bd2c55f0a795e8e1a185a90d4218a424485cd076655e422757a191da231c48188cd11ee0d3ca8188630f664aa2a4bc56b292d1cf60e6873caf3f12cc29f579d862a5c6abcdc6a91a895d96366931f2d8557460fe8b5a804b0d0c2d4823f0c4a0094afc81470abe574419982990e0a4fcab15c3512ec957e62d4823f0c4a18a4244962b089d26c6afc889a804b1a844d8823f0b5218a4312848900ee113c012823f2f2e192405a579986ca02d2bcbc343010e0acc1355795975a13ec5eb5793894e152cb9c57919912045c603578f8c1a183c52d578d828e150abc5c68d09a15e263578d42af0f029c1bd52838aee4a0abc2c28b06f55e0e36285f6af030d441c1528389524a0abbfc30b0dad5ce6b9c884aaefb1ac495686f68f071e0c12b4c3b8d621acc61d577ba6561be29b3c35126ce58d2b51c4a72d455de62b084d29a6b13fc69a558b8d32562abbbc553176d567608b8d8c8b6316c4ace57758aee5aa2bb9c6b1022e575c956d2ad09d15dc625396a9907620e43fa92272d5214a2b01c6a72c055dbe09a945aa8af1beca2b885eaedb13dc2818b34aed706dc08b8f58a8b713dca2d57698c1e29b2bb3c77f0f555d962a8856b156a4c74416576381961262bb0d6312b115d7e3258e3d0cca4fc4331472b8f6a1caabaec27926095d6e300860f15915d662ab8bb4aeaf0f345dd5755879a0f2c65f575381421ffc2bd54f18d6212a42bb94f1253d)) (q (ReplayFast.packedGroup 6 0x4cacbde42db85b6225c4a8859b0712221448a86c31149249e347868d028e525419e9460914b249c47680a500a6229248ac2db112e166c05885890712254447680a5038a06dc18a9052910b225c2cd83891331166e16d889712a223b4057805700aa22144cc86bb0d7e1af41bd8915132e266c1a881d112be166c8db90fd0bb647022cdc2db014a008400a85130da604242cd48a5838a0c3cbb548859252225c47689c10d860b6c36089bf0d1a0c3449388ed0ace269c2b280af00ae015402988a51f5243b4169980506ea5254442924d2095229602a805309ca22947c0492985b6225c4a886bf11da15bc35d8929014a014c0e281b7022e3d643698f6092a323b44ad83890d7625742b78950912f0b6c46688970aca23b434689a91182488441d88450f321eccc00890311c2159c4739393068e1de29c9d807292a157c463853f057e4e4ac03d2a110d1601602b80531f4a13948bd580191da15bc47049a98d8626a447057498aa6208a786c0cb0715225e16d8f0d0de602940e286c90162014c2c49749061e225c7d757499e1a0b6c36480550042580cabdc3472f393c364708f0d0d86240a786c8ed05b602940e28f0ca66f157cba44f0d8d920c3c7865163828e440e19e83309e1b014c466976b1181246e90c88f7887e188a386c50f11d9179624894688bc304e499b42db91c223b448d8f0d3002159427b86a50d9e210441c881b0f1a17948b186c311821b0447b86a505b60b5433e83470e1a18ccabd85e08bcb1a9436088f70d8623042b284e5220613dc36788390f1a210440d85e5068e0d9c46395f3857e0b5a2f2c70d0c661794abdc6091111246e78686c31182238402b805500a6458c48d81171f0555d625284e6923723b4c008f0d22c61b0c46088e109ee1a9436788390f1a246c33f84e105b5246e47086a5300223b427b8f0d0d862304367891b1071458e36188c10d8223dc881c1fd11113c3647688e10162015c02a80530b12240c2b78f0d1f8a440caba812520ce22241ce821f22c53c3647688e1120615bc0588589300213dc364868d00aa014caf98f89300a2654421880b11da2384481856f00aa014c05885891f12444428c8123024a3c3481c859d099655ec2a4853f11cd601647089030ade13dc08b88c11d6a1b142eb88f6abe7015c02a95f311ee17e43198eb4abe7177caf9580380a60b4c7d7580191da23f447083890d7626a62b789029313103c8e9496791da26a42b7856b1311257e4af856f12cd5ffe2b09280938327042b78998922b24542b78928a4b7496cac657fd8aa2140cb5f57fb857e0d2416b57f9856a1992bfac83b2fc31f8c88557d780ae015402986c527ae1a4c183546d867651b2b60d475047e5b02be9c3c5092210dabe8c3d713195f3e2f89202abbf09e4aef4fb583363ed28edc56523b55e362af978cab270cecac9579f8abe5e7aa60c55d29813cae0918f2aa8730654a1c48af8d3622baa62c599298a4a7a6aac69d1aa9545634d9514af9b153438a57c78d761c1c14c95e68a5312a409c8528af77013c1f057a781aa4c4aa3cd4790d9951ee328947aaf4b0a34a80579b836615542ce57959e4a048c7d6485990b22652bc4c56b1059581e0439606ae4f189491b85feae3b0ba434b57118d1a1a3c07a53f3867a01cc03a80ab27e65c72b81d7032da516ae2d583d50b995bb61a78720ad8f5f1c2e956978a965a5ab1ec34f16e95876349868b0601518e3539788a89317bc34b4cbb997615442ab8cbea7af1b142fd51338aa6562a22fc4ab095e4b2a041c0830ac21a8491d845e958b1584bd28032889316b40f585ce8107117c1a186a101061bc2131c0a70389020e9eb845f04c658742af963d0b525124a31913301061124a7e802f158a199ab1ec5d324ea313cb1e9549226558f6aa797a6ac3b009422f55d3843643a2ad4c0a70166128433455878b5a173aa90c03302865c02a31c55f289244cca7e97d0a86756a4bcd51338106527a896c56f26291fde3fb961c9d1f143c6754c9185de1a5a3d4c6091921117e22f87a92f2a2fd23d4c45d27ae1ea4b7d845e88bb5f5c747442b88ba10aa88ec2490705291656e855715b5117e9eb97f5148a5f5c22f963d131a0f741ea85a70c86447457d912d293d31662a98be894a31524b764a45afea16a45288a450ba1294622f97f52fae0f141ee8e8f18b22fd452884ab2a7216a4b1e86a10b9e51340ec94330d4a2fa45de86990c62154ca318b458dc22e1a528cb59166629445a78b57164e1b4442087c516893166bfa83dd0b525f842e74b45a42e2d1222fd7f508be2c564c690370b4e0f749a18afb8c86189222fc45f27ae5f5c74787a997322f9c5c2834f2f761ea491386fb17a9117e22f85a90ba25fd4522d7d715f5117e9eb97d72fea3a3c522845f07ba16a42e793430c4a18cc75a9155069e2dfc2b78b1514fe184c62c4b158d322ddc318972688bf0f149eb97d72fea2914a44883b107a1a6436e845f087e527c3198eb50aca44ccb6387150c622e2a22fcb930fa22e2c5c4855308bd29162d48a450ba22bee74797112f9e53f4be64a45948a522442087c50b520f141ee8b150b9e4d0cbf086250c663ad48aa85652ba60d3c57d512d80ee090c2fe8e83099a561a58acb0b16122c545889217161944762d490370c862c1431292372d71427e03980750669) (q (ReplayFast.packedGroup 6 0x24a649483f2b01b08fc962580b885a37aac04c5a51029601e0eb859eb00b1ab4a3c58038a1e3482b7cc0f70dd61bb435196f911bd600624f866aafeb193c33249b9819626e2be9c6c5060d5ec62d78624af4b08fc12181f2ae9f1adcba7576b8c8a4cee331933b0cc95d2e47e95bb0cc95d1e87b8fb105a6460ab5fc5af0caa1892b35c349243a0e0c117966aad3f10fca1d56398d46582e1a19422abe70c0cbd19344abdf52bcaf653cf80364f3aaeac047006603fc04955a18caa56faacac48f2f4951861aa86ad0c124f2438f931ea8af0f1c2ab862d0c1a57ba9e4c1fd2be5439e873821f043642b2873d093044a439a9c9c2eb0ed54e2e01880290046006c19e9688a6c307547aa53538d461574378533bad064fc494b52ad8ad6226a44bc4a50d621bec2b784ed25591ede2b08896879f0eac22187b7079d4c8e024936ca5f3013c26852db86aa0afc18d4afb8b5e2bea963c04726d903a607280e90a7d4a2e2b084d6a4d7190ca1d524d80ea0a4cbd351ff8502081a8e0c4792ba946de05c8064a32b1adc0fe97faa0cf11fc2024797a43a0d243cb5065a65624f20abc1571c3d3bb601793d482af3bb40ab8ed8a0a707a45f64ad596d607a456a497192e202d281cc131024a3e82817c131024a3eb27d7c21504220bb49634fa98b523ea2070c0e102793ea6bf3938a9ec7078c1224f61890e55227abc3af0a4a111a79bc52102993bce1db83e29da7078c93f4ed1871a1bc26c2c5a90cc21892527c1251da528ee11185db2abd0ffe21683fe941f1ab43558c14941b0afc18e4a0b8f16216a4e0caab00f6293a46dc05100660f5446d49bf80da01ac72349b984f24b6caef43059c36382c7068e13060a38524d4c031005e5ec24d3c1211c31266e13982ac933328dc0db8a0c932f0774147820e930712141dc840692fb1764aad876f104218524b3c00d00224d5a4afc56f12bb06dc0d68a0a92a3254465a81ad141d25460db81ab147524a6b4f863a922b11ec2378598920711ec32048fd852e0852476c0c3204e0192473c2972b291c76885871d23d92386234849891b701440fb48d3841607ba466c4f728ad13062ac80fb098120a6414929e8fd31fa43f187b3100e0e2cb2c85a0918f121c22748c18d8a22962d785f6912f487c2684889ac16191c31148698dde134a432c44d0a791c4634c855b2be91c3619f93528bbb1a642ad93228b3f014474144e39f3213ac41189130f565d2a270c4f12fea52221d6c47308da11ec8ff438f80e6035497c436b82de05321a6d2c70425077e0ef84072e8e00c41768212869701d414780b485b711c41d783ee85b310b49ed41e5848a079431141d3871e1bc20e8c1a12791073e2d4862481fb191433240f98c8a1892058c55d2b41004e00988e0802b157c9e5401380260054168870d11da014c27c81171f5a3e641884013802a1ae4168870d05b623b405784eb01620e242b285710ace1c2c1a3811710ca234c47389510a26236c34e8551094a07441ba88c7039e1b8415f878f10661e643f194c7221603f407d80f9075a0c7418d813d03a6004a0e8c2db11da0294b7781c5119a40bc0db834d300d02c600a82d1022e02c20e7c70b2dde0d1c46382bf05b10446061806481630154029831111123e041118fb0802b230400a8565071223b405888cd00aa00840db88fd244a21143d9957b070902c600a85650162160c38688c107120b6c476805500a60dac183868909f223f4912884310164b0c7808868802b1c3400a89b9118100563868111039e23b416d80a5038a13e42b6857103a2015c02a805310ca2304466897d036e231c37084e1002a36147ae834d09c6137c1c2838b068e0d2c10f926b0186579c183955f11fa0af42ee4015836e1384432856d0ae2074402b8021002a1394091834d1dda0e141c58109099a0d2c10f80c320b21ef401e936089c3015c02a80531eae1394819434d91a613e402b87ab0f5a1ec43f1883d1016489447e851311b6154488597d30b41073e47684f9014a23044dc88cd038a06dc02b80531ec2139483241118e1a0b6c47680a500a613e408888a51fba049483c81c507261c2a088c3890e1a146447684f9071258e4052805700aa014c47e8865118247b435589b912fa20e44218845119a0714463880b0f6606dc48a86e1267e0e147b1859f2072419c266827701860d34270811108d6417439c81cf007a1c42386c2db11da0154029870d09d624a436488e123da20e442192271016240c2b786fb068e146496186a310d2158444b88c1060e0b14463834f2502233244bc8ed01621624386892911c2240c27591ed1072489c44b892905a24cea44bc0550ade225c37d495b8b5e51d24a8c021002a144c084492991c223b447e89030ade0e2248ac053122a3bcc0928ed0922b048c0958f62910b1ac494586fa8e1b2214058858911da015c02989030e1a2454470470d8e1a23b449484f905b62542494c903110a02c42c482db125225469468998925323b402b8053122b15bc7ee81231e6d22164818021002a042444288e0912f600c87a4885910a259c0588589112d229602b80531f5e46ac26e9194912f1ac41c488ed00a623f447384f70a923f7409296be910b23b4058858900420054255855d0a7e60041c488e111fa13dc08180531fba05a44c142db91da0b6c27c88e08b37) (ReplayFast.packedGroup 6 0x389c71581d31305537e9b194deaed73864b37c2eb1c15577e7059577abb23832aa9c5db1c5154a616e8415044a00eca5d54d9a672382aa5dc0c500c950d6710941b8c3e38529f4c0cb09354d2e1758e188efb09fc3be52c9932e4a461728e18a3ff495c70f51a58e824d5c3e78011088d18e6379865b0c7238aa873c06d2aed3faea6a8e0c9cab08847144d6581960a0c10f841523813586a0d92fe9253176411082751226002ca5d491384ea38b2459c5d9103a3faa1fcce230baa09d440e801f053a358c9bb846b08de11b470f8e2b1c4e015c0e98e0f01b2493c70d81251c160fe492b481d8002002c45941d38baa015c2f88e131c5209d4110801f0c9e4e2471184270ae238840e992568ae301bc234937683a738a471184270be2384c11085d51ac6207470d83f91c16074c1698e1d23fe4b94a1e43f987f2007c11085e70baa015c2b882d123fe4bac3918065006a4d140778a7c903b122c9d242f385e6047a0e9c5f11c2638a402b801f2b2a385c11085e70bda358c72a95290c3e0c1414c870503a60dec1bc82c50d2e14d49644571a672533c07694248353439c0d4822b2bbd06a611585d7082609e423581a907e21f044009434835309e42eb841308d624a413c85d708d606a4412863a8353003413c80cb21ce0aac2eb841308d635846b2881d0c2a185c31794350f4e1f1c3a087d72ec6126c2a981a90ae213dc48950e784f21e143e39434827754fc9a5813aa07b165481e4f598c5e18b45994ec18a12143c68f4c7f98de141463f4c0586a20d3c6024c55a0a204a47ac4c47a442311a607cc0f06aa3152719c129025e04c47604e2f9c5e09341248e329c5f38bc1258f6ca15353dc7974457a1523cf422b8e22a153116c2288e20a14b0314aa988e087530ea4a6c509f8c86198a84bc48d2f9e17c40188406a10b00742005021a0421262832c45111c240863ec87c908853fde02883e48217013c08548e188a223827f5c28304464dda7f4c1251b3135fe34f83151afd3d86c09869f0d463d8427684f717913d8634f8f61301d3f9e24684069a87350c3078abe9ec313c45f34f1d8e6a126278dc27f0c793c2635e88a58c862292782cf032172086c87b4f03844608a48434ef9ab76265c57d4d5faf52357a774c0fb14013b960ec81f09807088c8104a8f869e0d4460149c7951e06dc0d689c6951f2a3c0d589d09dc703541cc81c4918b3c6c462821f1e1d3b8684290e694e30d445384ca1986631c41a48ca0995331e461e8349195139864b891fb1cc13b7e31882549dbb12a42734ed9afce3b5e32486649dab25c45d64ecb974a154c5ce4ec78c5a2c6a762c1b72ace167275fc341020d3986331864712e2162272cc97f07bd39562978f609c8b10648f34971aa4619141c4d76b2d0615941c444bb894a13c425d4961a4424a4490e49098d4e4b32475c86d0d26552a46fc07100ea4fa200fc8bf003e223430788f4916f23ac45b48d1a0ca575a465c0ad00ee01ccbf4401f803e02b40158937080d2316111822b1e09220e126824b1df121b619c909e90cf1a3c34985f4904300dc30c91b710421ca2232c07b08c91dd62aa966e8e2f048c78e42bb806e0aa20abc4192349007e0388027002e01d40148901003e231435f888d044621b474a82bb1c8a4f2c13686d7251a07d4acb8ff502061c5c465877502ae237c7818ee106323c2409282e71d89055e4468223118a1afc00f886d0576391436b95971fea005c013810327964a34014807500e209b40fa87170eea3a54ab588cb00e654e4289886702ae04e420c89608eeb01cc7f4812b1da91c5e00b80271fea040c0558e9500ee01c4033802900e6084417582e50baa56944c686610992237c46588830e2e383476d8ed71dba3b6475f8471075e067c13e87748e2f220c18c8716910701d477181251d8d1c5e77481251d950aee44688c5003e028c05582bb045208ac03b807100ce005c03a802900e607bc44190a321523fdc8538e61212e084417582e508e20ebc20c80b90baa3db485283f1033209f438b486d911a08a411588c50d7e007c05580a3002e01d401480730dae242443682bb03de220c7fb909705ca0c64852486d8456028c0388027002e01cc1a18103037a25c413088d110da06ac7728e5902b63faa4b8c0a3037a234400b8027020608a4038807310da06ac72a8fe702b63b7a484c9091292232a484c0ab0052220c49b8210918b231400f830a910702ac051801700520aec0f79084803f24cc484801f015a028c055893312e2005c03a802900e64e041b3959b0d1e1b5c1c8888303de2234842c223045608a48424e95858a427a4a4c07500e60b14934491992923a520abc91902ad220e03880753051219e43388830c1621cac14c33b04d556d634795b4b04f20843b758259c2216fc70e582386aa1c82aa5c07700ea18a23bac0bf0ee94e0603a807327014b7e03a807325bd4e0619c833290a7214c9c095408c971b04325954a859f00c401782ceaf871584be1423b8676608c11d9688b04700cc0a49700b04316a4017823f059a51d49ee92690912052422755fb87ba57eac0fc23f0676564c136981d819e4bb2bbdc34f2ef65ef2c0dc55510455d5ebab8bc8b03312349fe58178d3e1a8c28d58138d46604c5df58158a72160ac09c505179d60465328be303d22b8ac07c6a31785))))) (q (q (q (ReplayFast.packedGroup 6 0x101a39ec0eb1c1a06c40c88e170516386c1438e1506320a2470981cd0566240a16cc5eb080d06460c88e131c320bac08f41919caa030c16c8e2708f6064230ac8b31c510b6606182b3005e0064016873d08de11e49308e231c3e17549ea82d908123874714943d12fa1c9c3c5881f05564da430a473d8186064604a80eb1c1a01ac15981b1016600bc0c88e1f0bbe1cf20c8c40724c617542049376812b06c405980a701d638341598021004e025404e819d0322066c7138e0f1c36493caee82951c56385c709821f1eae387c8e08d65081248a47114f57a75238a23ffce210baa260a39ed4070e3106c60d8982d1c3517ce233848d091e122470f8e271eae38820d8c0eb1c1a01ac159819b036215f42f98467091a123c24487411c3e389c71087cf1ead17ce0d8857d01d638340cd85f31c2601ac07780ed0566358c39e85d5284a387c7148223269638543ff861f1c4e388423b852523494d2e15981cd06324bfc4d3c76712071d9411a47ff8caa162239ec1b10afa03ac70685f31c2600bc3ff873d134e388239ec02f0362240c7f38e1f0afa03ac706806b0566066c2f98e1301da03bc3ff87410f9e0ebc6b184470a424d2c34b861d0e794d2e37f858a920706c42be80eb1c1a01ac159819b0be6384c01787ff0e821f3c713934b1c42149422383af12054d2e70689a78c3e1cf639e8e148fff1ffc713847712073f9c70f47ff8c8a16222bec021004e02dc06280b50906388a0d8c0eb1c1a066c2f98e130566036c01080271c56269c05b80c5016a388c23f84811c3e389c2ef86f50362209c48141b1818a388c2408e2708fa3884292809725de1ffc09e857d02a606c49328e0e934f38ac4d380eb1c1a01ac159819b0be6384c930931910024d2c713937b27c71764714537b8dea0acc481534ba4c200bc9f18e1f1c32047c2f98e130bbe03ac706806b0566066c98c92e301de03b400c8d6305a20bbca8d82090e321a5c70a81c91caa384470b85a92f4a53f2930c47908ea60d24d3c9a70d8a047a4d3c0ef01da358c2d786968be74d2c4d345eb8bd617cc34b42b384e200b41599261041d49fe16e9836a4c349fc71592611c3e0acc04f80db004e358c16882c926f6175432a865705f638a407784b31c16162c71381d128861d2471087c30c3e614c70a84132de2388a9bdc2b304e24b9e0168210a4ff0acc138802d041e0a1493f8e1aa4c30acc930985b056600bc14298471c5549fe94882b2a4c30acc13889a7805a083a380d5411c41046608c926105b51116a218e0a85f717a4a2442b39c260a0470d82fb050638ac15993a51c4d0ace709827b1c2a0a0c715861f1c420a0470d82b3065a383418b82751c2e009c17d80212bba383c9bd8e23013e036c29295410eb21f3c2238445075e53dc70f944b30510ace70982751c2e009c13882fb0502386c01095dd1c1e02d413d8e15050638ac0168d6324fe0acc1ba948705921c04077983a85f7384c13d8e1504ea385c1408e1b050638ac1388d63308a61bc1be92e706f20b2470783910c3a5e8c17d89a71c1561be1418e2b091238842468e1f075e123c713827b1c2a0a0470d809f01b60c5c1968e0d0a4a55043ac87cf088d6116141865b1c554dee1418e2b09064deab78d84504f6384a380c7012de161ae383868b0c45577e0d0819d2bbd612e9a28e0aa493065c924427f8bb20a0c11182030ede1f7c3d3984a804700b4a6c846f018a1754c3580231c26077470a806d04fe38b2011d86b0052008cc37806d00de38547108287090a61c6c1c80b4b0df0a0c23780c5038e1ef498c930f100208241698e191c360a2c447586d86f61bcc31f586b8052008c0d08193033e389c7078e1b09165772a9fc28309ca177ca9f5869884e38a2abbce1b033e382c0cd95768223087c0884c91859203bc6485313851a4c4ac33c2231c5122ce1118283116561962d7861f0bed618e30f8e20b0c317c4c2fc43120cd617613c82acb0b74a4470d585985d6571ac2bc47908de11d470f8e231c4261562189256b0a713941f95851801a38541fa85d52a25613e4cb806d1c2961362169262a7c30b4410753a980ae007c05a94e304e20a541458e151c26385c0e693a904061dbc3d393e0b0970a0c1118467091611fc242863f1c4e388c7108427018a15c42ba849ab093031439d58478be23f9ac21d8391c2d4b2600f98431c3661149648e14b08709dc1429842b08b09cc13f98439c2e38ac06b848326dd081620c82230bb60812c20d4bb0452384470c982585d64b5a221c0d327f90eae23483ab0885606614b981892fb3844c12897cb07f10242118401076238729d4c01f0bb6176470f93a91c5560f62ea828f1c2a0a2470b82971c5609c4a8788010c7e02cc37986f50b12389a453c0090016229aa9fc2090e8e54fa17bce0b05ee386ac1dc1251c15534607694d0a5cb4b94032583981a660de0928e0eb06b38844c18e1ea7470e449d15833824a5362c18c4e529b160be3dc9291245e486c70f85d507e61064714582da61a3862924c46d249160ae71182dd0862383cc14c1311c494bc670c92f11c21604e00f8e28b01f01b413e87bcafd3025c04e846b08d211b42378e1f1c42389c7158077130656540e98e16a6f709d413d8e1726f63852be7c48327495ea604b809d05ba034c235846908da11bc70b8e1f1c42) (ReplayFast.packedGroup 6 0xc6404a8413028211dc2908e270cba162a3abc0f51c26017470581990322387c15985df08f2214c4478e1701861d5c169899b1c35223e42980b30322387c07a8e1300ba382c0cc80db050e0a2c70a8e1b039a0c64169953f2622389c3b38751284e0502429c1911c3e03d470985df00ba382c06d8021004e22cc44780b7018a030c32080b51c46385c169848108fa386c70c8e271c420e449de8852911f064470f847901ea384c2ef805d1c16066403582b326321d0497187c30eae223c70b8e552512004408b83f4911f017470580f51c261d5c70c82d31c36064470f847903320acc0359319100222cc2ef888e8eaf064470f847900ba382c0cc82b300d61d043e1931925c603d470985df0eae1c62459c1911c3e11e407a8e130bbe0174705819900d60acc168864126321d0438c92e30f861d5e104801100c60fc2320c1911c3e017470580db0042009c05b80c5016a388c240847d1c4e510c71040f5805a03d432080c32b22385a320c0f50c8200b4459828f052a0a2470a8e1b1c2e1d5c20948b381ea4b9a320c1911c3e01747058021004e11e42358e2b1c460a5cbd3983681eb00b407a82952522083a07ac0f51c51104e02e8e0b00d6066406d82b326321e9439c875127ee0c649cf815328720dfc0e08e0e81eb386c09a81911c3e01747058021004e03d414b84130bd3119c235927f0169104e02e8191026a03d414b857d0bd21754705819900d6387c15980db005e00640108027005a358c98c874101421e943e1925f0c820744713848f016a49fc20983f1075e388445986f30b1612cc53e820e91673ed4a0d40f5ae22219c2fa869101e918e623f8e22836303c407985ea832306c402e8e0b022606447099867005e009c02e8e0b03620b4c70d82b3116617544d3899b05a238647f58e17072220fc71180c506f6439c70a94d51c1a01ac9bb93190812200431c92629fd7269c45985d5056600bc061821f1fd612349318409103a4dda7f5c2b30186269c45985d5043e439c70a805d1c1606c41698e1b05a238ac489904900d60dfc7f550498186244c156800b269e1e224cdc28b0522385c70a80c3043e439a0c8c9a703620b4402e8e0b005a4c9c4cb820f1c52385c70a8295018608ac70d819f0322543c1a4878b1335269e23381b105a201747058021004e00b4a79812530ae383c71594e91c260b4c70d82992f5202d24bece1b29c63852481c05d1c1600840138902916700bc459840692074fc406b8e1b26de0b4c70948b383620b4402e8e0b005e00b40598467091611fc24682171c4e388c7158e130342031420184090c2906c602e8e0b0566036c01781b108ce122c242847f1c4e388471181a100de03143a092f70fbe136c71288b30806102421788e11c3922ce0d8848b1c4e01747058467034211fc71180c501b60acc2428e2100de4bdc3a087df263220042468e2b0baa38a4213849b0ade18fa0d8c02f0362498a3d0c2311c390b6610f8111000a08020d8c05d1c1622cc70d87a1013a06840cc81b11c4e383470b80f101e60b64709821f056600bc6b184070baa50941038e2b0ede1e9c824863e85b30a5416c47a19166386c204805d1c160acc0178021004e101c2ea94f3024a10c47078e231c52577406297e90f4122ce204805d1c160acc0178021033e101c2ea94f3024a10c47078e231c525fa406281b10f430c1470987778be219a2182c223103a1c620d8c05d1c160acc017830505120a2c1438e131c3638540cf806d03621ef40628e2324c610c4a7947478e8e546a182c05d1c160084013987085b30174705802d1ac606840cc8e271c1a511407885eb0421064602e8e0b004e064470b82d91c260c14c1c936e8e7b0a24320c02d27c10c160c88e1705b2384c144805d1c16067c03682b3005a119c245848d01424c647138e2b0f4620049af86f505a219042ea821685b30174705819f00da0acc169830508ce122c24680a11c4e38ac3d1935e83230174705819f00da0acc01781911c1a0b64710873d1c260b4c3bb81b10f421ef41ae8361288211a4239837f0de6383c7118e2725760514921477788ce122c246950f1c4e1ddc715473d8322383407980f100ba382c0cf802d1ac617ac39e80b308ce122c24682172a1e389c71582d10eef1e949af473d9ac6064470680f101e617ac45942d98322383407980f1005e358c242873d05b2384a39ec485060b017470582b3005e073416981b10eee08d20d8d30f2776546a0c8c05d1c16067c1a3822f01b604d40c881410a421cf40d88e131caa0c1239ec48b090a389c2928e2083630acc02e8e0b033e06c4a878801005e1cf471588b30baa18ea3abc2d1042506c6017846703621cf62f88406836338ac23a92471c41064602e8e0b033e01b415992ef0142025470981b1032108c6a1e8e2883630a5c715985700ba53ca0c8c467005e008401380b5080e17c4715846f3056498a04ac7570f4a1dec3a9930f039a0b4c1188201054a4e7a02ec1b100ba38ac14b8e13012a0a4c70a828d1c2e087ca03937c812b06c402e8e2b052e384c0758e0d0532386c1498e150632073415989a680bb06c40c88e17050e0a2470a8e130e7a1d9c02e85d530ce4bfa02ec73d0ece06c40c88e170512384c0758e0d050e38540e6809500d60acc93087391206387c02e9288920706c405988b3805e)) (q (ReplayFast.packedGroup 6 0xec41dc8e1d1c42107447042f788d6102c9d742279c2e030c10881d503ba384470a822726990ace0d081a305ed08261598e2708da0314a868e11007608242428e211c52109c1148065214a1ca470e87df0762126c2c88e25085e100a104c20921110ace24584070566389421280c5074e0ec41dc8e1d1c4211a483242b38916573cc348e1d080e260c01e802b1c4238a410b8e170456429210bd36f041356ec103c0d31c1e07e670c82eb3075070e13a800d0e4a4c3c16c941529e50646248821f04ea030c2ea85711c420fe4714414588661282079c00d268903060608e0f0186385c0628e231c3202561ce878680bb01541a58e150e4e1e2c39187c7003e02d49b78297052a385c7158e1b018608ac23a945130ba0d4c78d402181ae4c4a006c02f0322387c04a8e0d001a119c23b84711c4e0be4710400d842e384c0068e270322387c01080c5018603cc7118e170166240c14682870b0638ac70a85df2a363d6c2be40218322387c02e8e0b042e384c0068e27012a3834010802703f2064c0cf8e0f1c36104c71581452712388c6b28e172a020e54aa74145814e02cc2c4858306da05140e141f9842e384c0c88e1f0412386c0fc828b05220a6470b8e151c5601b40e685df1caa55820fcc1f9088e081c71541f9842e384c0fc8e1905a2082470d81911c3e003471382b30e821e9caa983f11caa385c9d1839130da38aa1f8c2171c26025470682b3005a439c9ab8e1503920cb4a6994d51c2253f4123837f25ba385a0fcc1911c3e085c0fc8e128413064470f805d1c16085c70982d303f307e471584472aa60acc10b8e1330ce1c620fcc1f9042e384c0068e27012a38340c88e1f056600842ef82070f7a1c64980930f1caa082470b801127220fc420a8e22840f064470f82171c26177c319800d1c4e02547068021004e01b403788f91c2a38842438539016a4c0c310962e83f3085c709800d1c4e025470681911c3e02cc0fc806d00de385471082930a7238ac2c586210bbe58bc47c41f983f2385c10b8e1305661ef498782071c560a4c70a821f26f9081e0c88e1f0566177c72a820683f3085c70981911c3e0acc14682871c5638542ef806d03f2546a2bec0951c1a064470f85210a72215c7104217842e0a3c70a806d05660a2470b80c300ba382c14a8e1b033e1d043e780b3001a389c04a8e0d0322387c1fa85831c42148442b42178afa085c0c88e1f00ba382c06d802d082a4b9c2ea83f30f7e497c10782d1297e616a2bec217001a389c04a8e0d0322387c02e8e0b056600b408a83f51c4217a49294413891e4e921fac48730290be629c844e842f0034713805d1c1600840138e23271260da079c021004e02dc06280b50902388a006c02d0826384c2be829527c2104c709857d052a017470581a10322387c27280951c1a03cc07882b301b600b46b181d10e921f0c2bf92f700da01bc0068e151c420fd42ea82170c420be434b457f805a17ca2bec4131c2600b470d857d0afe030c70b82890be719042f4c5d5042115fe70d857f0322387c06d805d1c1615f40e887490f861d142098e130342139404a8e0d01e20acc01692f7301e003470a83f5051e175422382171c560c0436186f5133915fe0c88e1f01b60174705857d03a21d243e187450826384c0d084e5056615fc97b980f30a115fe04a8e0d01e6358c0618e1705123ebc2ea86408afb104c709873d1c2e030c168805d1c1606840168213307a083a209c05d1c16104c16985e91c35104e2098e170322387c2be8e2b0bbe15fc02e8e0b0342139415980db0c82229c97b45e98826385c0c88e1f0afa38ac2ef857f0aca0b4470c839106f65a0c189457f8322387c02e8e0b01b60a1c1458e151c360b4c3a381d08afb104c70b805d1c1606840c88e1f09ca025470682b301b60a342be844725ee15fc16882d31c1e386c1ca80d306ea050c0de457f80ba60ea223c06d00de50d207ac5df1caa03d2209c0c300ba382c0d081911c3e1394159821f07df554c07ad45312ce0fd204ac0950eae38ac02e8e0b0042009c146857d30e21d5c715805d1c16066403581911c3e0acc2338489091e120c3a08e211c4e388c3e180f4812b1d5c715805d1c16066403581911c3e0acc70b80c30bd21d043e180950912123c2418e211c4e388c07ac3af09ca10541f740959c2e030c02e8e0b03320acc03585e90e82200c07a8e1308260b4c70d82d1012a1d5c7158135005e00640108027274a389c2f984470322387c02e8e0b09ca066401786f30afe1484292844f1c4117ce0c88e1f00ba382c3ab8e2b1c2e025420982d101ea384c1698e1b274a389c27280c303320acc03585e90e82200c39c875101b617cc379857f0a4a618a2f9c37d0c3e0c5c38045e980ba382c07a8e1308260b4c70d82d11c2e02543ab8e2b026a064470f802f00320084013847708e2389c71087050c3e111e1be82cb2b35104e70b80950322387c02e8e0b0042009c2f48e170826386c06187571c560174705819900d6064470f82b301b64bdc2728e272f9e19aa209c09501861d5c71580f51c260174705819900d6064470f82b30cba1ce442a84130f92139470a8e270be6187c71083af284e111a32ec1911c3e01747058021004e17a204ac0c30eae38ac07a8e1300ba382c0cc81911c3e0acc06d80b305320a4c70d8e1505a6) (q (ReplayFast.packedGroup 6 0x385403a80950042387c02b8003001e384c13a821f01860ec407a87bd00de388424280b5052638ac08a85d5103a05162049256822b003c70993e311f103d60108e1f01ea498c07a80950042387c001800f1c26030c24684851c56388403784030baa244a089c0111c4602540108e1f0006003c7098275043e030c03681cd21ce543c3de85d50ef6200439280c11c3a0ec407a9551080238ac05989b9046a18f41bf834f277e386a07ac003001e384c10f80111c461c940608e1d0042387c204842f0385030601e841f2975004604a80211c3e015c001800f1c2609d410f80c308fe0044714801f016a0a4c70a806d01821ef487387250baa50f49228e1c818300440108e1f00ae11fc714801f016a0a64abb401181ea008470f81151c56008470f847f00ae03d4008811329c638540078e13012a000c13a821f1ac100460608e2100de008470f847f012a015c001800f1c2609d410f80c3028a439c008897c828b008470f80f5022b17548334011812a000c0078e1304ea087c061800d00221c62089ce1b08fe068c71393df0f2a162207ace2b0042387c23f80950006003c7098275043e030c2048431038618547148789104a17649d4985d0c7e0d4c70d40c18042387c4c1800f0042387c02b92fb00060a7471580c10536003407a95e929e64ce4362986481eb00848ff40c18042387c23f80950006003c709821f1ead025607994f30042387c02b98571c560254713846d08e6388c710843125f6193ca5e4095b0ae38ac0798e0b013a008470f80030186573c70e80951c4610c4c1b81d329fd025604e80211c3e000c0078e1308d2107c7108191130500860068021013a0252057c2d1001a044ca6c40ab801a0454c254021801e384caa98003043e09d406180211c5102569a28003001e384c13a821f0186382c70c80ab0baa38a4010926d08ee38847139837012a388c7a283f50a5e3b8c0c681be8157382c001800f1c2609d410f80c3015638ac2ef847901ea23e408b8718815702547118003001e384c13a821f1c52120c2ed926d1c42187c70a92ff25d61c8ca1e94f3028a387204ac003001e384c13a821f0186105423595532abd01763de873b279a4c3c002811704010046169984a801f025414b80032cf20254001805d035209c414b8e2b051e385414a8e1b0166030c00780110f0a216c1568e0f06fe1e1a008c06d01861dcc3da87c7101a18f40d1819b0de60d5c7138e0d0b0e08d4acc85210022576c710400f84e20a5c715828f1c2a0a5470d80c308f211d423d8e1f1c42389c2168e291c3a50f439187270f16216c1568e0f06fe4aec0a9800f07ea383202ec095051e385400180c31c5208ac02e934d1c2101760018095052e38ac714822b051e015400681d500ba167c70e842315f652f455085d71c3d01760ea8003012a0a3c14b8271016602ac02a800d1c420174a1e8e1d00a200cc1db862a812b015404a8e2325f6388406080af1c3d06a61158e2881830254711805508fe0302057c0951c4601540578e2709020306c0980b4815f025471180551c52000c00f80b5090638ac2eb82792bbe49b204ac05500060a74714801f016a089c714800309220a7404a87771c3d025600181a90cae38aa001ce17000638a2029c4152975008ec198e0e8007003400f80030baa0db40118e13042e54340608e110076014c70f85d7083238ac0328489091e1c8c7108e270f720b6c70c84e52cde60c2029c289041218e2011c003003e17642ed8e2b1c3e0a349d340038006015470982231146000c02b805500a656d401186c50606014c1a58e0a80473864001802300ae01542fc80af27460e4471e837a80470154709822300ae387c060800d1c365f5c140802108d660cc70c8e23012a383a001c003044608a47098e111c324b5c0fc95b11c1d000e0018e2b003e09fc0118e130bf20a0c1029379016a3854060828b00da4bfc70d930f056603cc70594f3033e0b4cc2b83048567108c2148e1d1c4a573cc2b95071c4d008e13f80031c56007c9b784670046387c43382f71c4611f424092c91c42389c15992d71c2203041ca42b380de106415980c10e250bde20c801f001a358c06283951c224b5c0ea86c529be387417b803d0f861ca4a5d402388ce0a2400f800d107e122c1fe83fb1c46389c1d3803524ba082c01143a78512007c41f8e23084e0314a5d87270e52207c3ef861709361b242c8851d1c4909fe00f827f1c26085c144950d1c2203041ca8e1f107e08247114395883200ec233800d288e01947108723090e1ee471383f330a65dacc18427f800638ac141820526f2385406092ff25d61c8c13f8e1f08f2008213fd83f00ca00f40798e1d29e60ec42178400840b0a0c00f80b308ce03040108e1f107e122c2428e231c4e3884213857104fe06740d181cd1c1a386c70a832d29fa072470840218832557a001c01f00420a3471180b5018a119c2468489091e387c7108e2726ca01bc3e0930125c6000c1b6944700763844a868e130cb608121b6c2230452384ca868e108007007c0108e23091238842468e1f26ca1f0c39487c125c64c04037848f1c4e119c21380c5051a197c1028e130bde000cc208e0b1c320d2ead89836800700346b18003007a00ec70e8e1125ae0754a6f82d105ea1112102c00d2a0e081470d82d130660dec1ca8e0e85f3) (ReplayFast.packedGroup 6 0x1ab432fc6992649197637082bf106519262d18671213618922c7c34f2bca5224b0188450b1e192232dc50f291119263d997bc8c83218c94f463f89ee47b231cc4ed015d18ae1a786fa8c2b4a1c00445f383e24d240fa45e9a6a218a22e0c5532d95162e11484230b7e2082163c69305920b1cb9744938a16124c2b996a48aff25ec7db4447888e1154554457d80f238bc7b5824f1f1d15c603c824b117114e6a0e92628a5f2e9c235cb9d079a2e7a22acab3088e0f1c54f4447952e2aca222c9fd01f62f1a048c0cd0121110632295be88270d241aa8c92881711f422743fd88a2115498a41898316011c0c443f9809a01240c643f38e2a19dc2e043f1847e6084012964e87df0cfc9a943b7808e4e0a1d3d41d08050e564a881c120a10db6bdb8c0a86d715ac40c43578c6218b45a34353891255221a5d7b51ab50c8e1968536860b1e0c2e142ff8dc25b3217cc23f067609b217bd7d928e10bb6176911b04364362176c2230452425216ec2dd0452300c176859521190bb6111909085bb0b7481590d50b2a433216ec2dd043640ec2ca911685bb086c88642db97b6298c57095bd17b90b669358afb248e558a169c64312b50ace15a866a855719249f5429b879a5632147c67724690a0e0d593c084ff0d0c0c44231805e0074081422781f627e2107d58f041e14242878d10842f586cc014005800a3a4473482491d0d083eac78d392b1e141468a42099f56048c7914207af2a04a40978ec8840b480c3124201856a0e7a0fcc3410672052a0e9c6bf2bb20c020e8cd671ad2526202bd49f1de6188a02ac05500ad07268178c54838718c43ea41a98c6201ec2ad8a1e83271a2ca4940f389525dd2055d709179e02ac346868f0d8203cc0528bd90aee12a419e94892da65aa2079cbcf16fe03cc08980aa8323090c4a19400822b265c92385f882270d5415f811709fe2fe2088c3512e3d03d627880ae81e71b145b440c1811e0612057c4a5079a155c25c40ab8d822fa2052d4952e1e5e3204ac23f0c51022e068808a80bb0cf402cc6a32845008e36f869d2f250086349868b05fd004623681a31019003e14c80b4801b03941b5400986820e82003c46d017e114c292813d0eb24bbc3e787310882001c03f4005800a448c12690ac800b093c12590a080070324a07400181e6382cc1b80010006034c70b82771c3609cc70a82791c5609d4709809f01e6382c0028e1f00121c8cc1784e50826389a004c00301a6385c0028e1f000209dc70d82751c2654a49784005800209dc70d82731c2a09e471582751c264a44917400181e6382c0019839000202542488003014a5fa406c4001800a384c00080f31c16049470c8e0f05ca4eaa002c0f31c16001470881c930ce002439192eb040238640008003016e04940578e0f101a0e4c0084009800a384401d986701e6382c00180a929e6049470782dd0182014c0048e1c800b619c0798e0b0006029400681251c1e0b74010872301823874002876f261e4b8c3e1800f00da01bc70a98071c41003e00180f31c16049470782dd01823874a7980b70f7a54f40558e272b9e387c20a937100a50016c33800301e6382c0928e0f05ba008439180c11c3a014400287d701a6385ca7980b7040608042ea80af022e003c7148e1f12520be421795511c5500160608e1d00060294051800d038e001401980530762387a010c00101e6382c70c81251c1e0e4cc338003016e00346b192eb00222034057819926fa383470a9505064605b4378401180da01ac0058e151c1a56041004009a896387a000c0f31c16000cc2180010012089410f80211c2207547094009800602dc0798e0b1c36067c00487bd261e203439180010152004470e80231c260b4c38c82d9012a175402c80532786387a011c001004600ec70881d50006029c1074023800203cc7058e1b033e000c05b8009101a1c8c053800d3066383c16e95c702223842004c0011c3603cc7058003014e0294006806d00de002c70a8e21001238440eb859f1c3a0084008872325d6008cae38e1280470b4c10040218006029c10f820f1c250046001800d01820b740114009800203cc7058e1b044a002470982d311210026c27800181e6382c70d80030022384c02e80f51c3a49fc006806d1c2a07740378e21000602942cf8e1100d63834004800105a203cc70580a90042385ca7981110e461d0ca258e1f03a20fd47134111844a000c05b986900c903d60798e0b0006610c02e806f1c4201b470a80f31c16000c93f829d000602dc0548d630922036470c82e105da08c4393878b1c5208ac15682ab06fe091c0e09237266e1884be0869680bb03cc705819f000602dc4068723012a008402e87a11c2d02560798e0b24fe000a02ec0f31c16067c00180b7014a028c0068d630042385c70c82e105da015c708803b044a61a439d405783aa537a010c2070005004616880f31c16386c0cf8003016e02a4a7981251c1e0b740698e17043e004470e944b1c3e105402e8001001650440884011807a030420f873b0e46002c9758200801f000c05b83ee8007008470f80110006122caef8e26800700440108e1f00ae003c709800301e6382c0cf81931c36383ca718e15015e4e1491640118022388c04a80211c3e000c0078e1304ea087c06180f51c3a00f420f873b103a01bc3ff40f58226)))) (q (q (ReplayFast.packedGroup 6 0x113416544d1aa721c0a0f1c01319ae322c2ae953909561a8c99b851d09a2013c1d982cb19b20cf40a395b703c6382a66cc013191654e42ae84ab0a3a1344027933719ae0ecc165850d0d461bfc0e08da71d225af42d486970d861dac6c981ab2f21335e645855d09564cdcbc6854302921474605470380264d420f1c0132e020cd438181e292b719544ad4ccf853658c40574c8b8dbe191466b86ff19161b9433786e301fa198c4b8829d0922336466784f71c2249f43d985652cbe0e0a6c3c1ab1b0d231e2da88c68dff4d2499b90d90d1e1a2c37f926f07ea188a86cd46b266d143686c850ca6934cdc1b38778a66f1b845ba52b3a566168291cc6df24714cae1059782a653035c9b75325a9a24d12389c4a50e254c8631692e6a223434410d9110a627155493e53118aba52aa980d4cb1e314bde10d8f7ea57b0cf495e52f18a42113a974c521027944761a4911d24394b9e36f97cc910b13dc4424a1f8c5a287a92dc62d0b4a496a971c4cd189d4b2634a897b04860cd2957c04f2e614a66a4e94a49313569c4c491e8a5231a4c34786950bf65d0c43352898c4618a41498f62a50716b40ea85ce8e3f0d249e4871f21112cfe1b8946496735db459f84f116713f3e03980b49f8b5c2c8e08bd89cc709247314e4f80d201bc72747358a6a121cbe0411989ca0462040c46908a6125c39a80809f7f01b4034806f1cfd11c62388fbf08e63f12238c47708e23f3a09fc751027d49fe34b897b896612c4019457f92f615fc71d845b1f9549b6278850315754986237849aa103420483485df2075497ead5810b0ba1494e04a848928e9491602481f4a487154cb5b4c878dba1b846435235839a09ec11952318b6e08f4312522f867648a611f826aa3ff01ac9ad449988121262813c0c30456409ca1e51c197d215dc5e751b7ad26355a8d2c339065d4616536912383d22baa789c0011e26092c78c48839106000288dcd2d0a0a356a88bd29b2e39439e0c2818f0abe4b2a3dec06d04e61ef286cd6fb09f23382866c06d00d239f27dacfb50892250a684c23f039d0c1631782a503d20c125a8c557079a598414d450dadf633542868d3896632cc4684863116a12cc6317862d166142b6317862d15b542961a189fea14318cc71350958c8a1c1a846c6af0ad64a7a415c6df0dc22df218ec7990fea0c7433f882a98b729c462d48138c1a18b440950898d5218243665065869e3faa714c60d2afa38a2824c56b1c5d40be244844ea0230a641bc4feb870a4ca498f4fb59f6a1732774cee91795323e6478feaa01f08bc57d4c8f8c1e184c6474febad8a2a427dad48103da174a7c7c4492e5d3dae0cd81991f653d6e4ff80fb17913d5ebf68b869e8b0d245064f1b83665ef2779d2272a053b8e77a81231ec93a3e2848e8e9d9306ccbbd478597c627ec0d98b9485031e14a44427d850209f486d4e91941206dc5094e6985be0dda72ac30d1abd38be1a796029c5704d4a514c4b97020d3c5ca44e7895215dc27346fb86aa1bea35ccc3b0d72312a6a8d7b51aa11ed631687b48fdf03549cc435f83460d7a277c4ef0fdd269e0db89a69c531544b4d4e278d625a3a712c46f2ec5148e0ce85229c470d04b03489991321e52710c21f2a11336e2188cda9c3f11441d543a78d0a0e9a0c3c2b5030d387601b91b69ad31bcca31402b805635a26b2c6c91ac9386e2ae947e937f01a44df4e1981a2404270bc6dd2cd9385624385869c270cf4a904e118d3251ca707c6b125053836316974491332264baf4e0b8ac259226b4c01727e5359635394329ac70cfcbe54ab58a962ad26b0c55f2ce12b363068acc9a230ec41dd84d699b711fc97e4ccb999e336c2b78cd6999303348084cc78d322f7a649c42d27a5315602692ae9817040c083804f2981067e0cf931883ef0134019810329d607dc1ea87b69807012c1d983e286bf0a141af472d817a1cb21d4c40d07511cfe0d186f50e7d0fee24e864d07f659da5fcc90d23210e9e3458693074d2ace08080ff0b612a5e14a8214943f154c1e685032bdd267e28796052585204e34c871528de204c338899e9373142c2e088071012204441e9633133d0ff642896970ff60ff429349a7af7a4ca432d499b8be609ba4bec4a30d225c9425c4967ac2e1b42494c56f2989244e2b787fe92071adc9e448e18d32606a468c2112a1a561a459c3ff0bf1229e15c9800914715bcc114895a30a38da447c6010c5e51ba40cc1171031221699091ec90af15aca624855856a17ccbe548538d7a5884ab59037052e571a41fc29730b1048625286ab0a06154436797fd107620e43f187eb097604842744677a8de1b2c33b900e906710f49e1843a903b0d049a9481986aa0afc44247ef8aa21fba3ffc1b311a11fc6ade969926611f56a34870d092256ca3e7c1b70a0a22523e3c2bf25311efe358834f265e4cac94f47b98a9e04e4b9c47b58aae5a523d3c6992be91e8628397208f131694ba7474d8e9a1fc23b6d7fb0eda48723c2d3292f791e0e28394568eef5abc9db4201867e08022e1c8110fc6170c37395368edf01ec2ad923104ad1d6632a943a8eaf1a6c34e8cca8e9318c4c0d4747998e586466484fd1a2105ee0bd839903811d1603692e88afb15f47178e308e875134ad5473d88de5842398d031024a3e0238cc5a505351c4e34e948c8e03) (ReplayFast.packedGroup 6 0x5304665936499c31b2418a851d2df646aa66ec1251f5532366468a710c261834b218ac699af099c922826a99a31b24af0851b19a1323e0e09051191e271c3078613036e3372668c3df0d920c548c584470c1e184c5d34ccba5f2134a660c6a70a9215ac93e4c8d975a18345f7477789561dda29cc47f0a71322616283632c4e560a090c56f0241316e37088ae989b158434a929b07b2520a60fc0ff18a91dbe318876e983b57641834c1b86e24af260cc20b27ad305e2d78a7c982b0d1c4664c138aa62aa23bbc6a30eed301e36e92cc9647562c55e4b1f8ade13dc75a4a2f8366283e2b78884941b23345174a09a5361a5a44ac33b2d811bee2b595b7163d0c761aa97890ad604e418e885c8bcb2eac209c4130df64e3c50694891072489c2f28b7506aa2e94bc4875717451796a44883b03a2306c60c85e507de2bbc6088553115d179660c94891072489c41d86a703a2305c504856b255a22bc93e86330bca2bba37dd5e1112a28345ba94891072489c5d286fb17412256209836703a2307c60d8c13183a3064a448551107622541a388af15de1c340d286a71832304cbfe856f182922561b38895183d2496226862288270d9c2098a0d16ea283c4924a71999615ac2bb8cd0941f269c5d24a0d86ce2eb2492cc8d119a322244acc19119a30523abc355244e4c2c41685650eae2832447c56b12491d5e09a80b08cb3265cb5c46578cae196405a44138eae301c3ab8413189921ce32b954d090a50ea3abcc5b069229c460f436792e20d9a286c62f2d190d9e5d588730a1a1d5c59183670f2a2e9c02e8a1103a21a6438a883d2cb62ea2286cba70a1a283c670450d90e611042868ba710e6330466b8ba50aaa2d7c56c81d10d5a22549c7888f1751335e3ab83ef174533064398757124627ba507d1cd10e5225632286c10b5e369c935450d90e611045ba8ba719822d7c50789ef0a1a12a45d0450d8d32074470882bf0d3207442868ba90b4a2252660c757124621ca65dc48b0a712c8e5918a1f19c12c8e6608631143e2c8a605c5550cbd28662b094a094271824671487390e64e645094a158c8a198a509cbab174e21cc5c48ec714251fce3f9852c94271a6c0e881ab10464dac41d8347244a596c3ca8cd290e73b2c4394a099832152460b487399ae286450a8a09181607047488a1310e61b0c187851d20a121ce4398cbb28ce4fb266bc7572c724e7c66b53a3868e4fb29cfcce1174d335eb1f81d1104620ec5d592251741231ea32870719ae231a605ca190a1e284a074c0e91815284650893998ab6155465f4a119426154c5084fb1823e3ec29c8c1e9174d0636965818ca54f1584a5884d309b212bc25692cb272140e681c90428f8f0d240db92a70f8d4e4695783e2a71f5c645d2538999be13dc66942cfa9ae5bca08cc2cf0a7103760d080dd02314e1635d94648eaf1d5c5cf52c983661fc23abc9710ead004e00992c89f9f004c7e7527f802649fa4bdc01312f531560098c549f6b004c7da51178026445a7c7c0131f1d2ace0098ab28fdf004c3f741f7802607da2f4c0130bd106460098190858f004c16345b1802616c230ac0130c290aae00982aaa5f7004c97d459f8026167a007c013001d08ee009823a94fb004c53e5383802652027d4c0131f514dee00995d491b7004c46d47b780261eda926c01324994de60099688a6ef004cbd3438f80260e3a9bac01328f54dc600995949c27004c7094ac580262b12741c0131d054dbe00997988bfb004c2fe529b80264a6a165c01305954da60099700a6cb004cacf535f80264e3a705c0131c15250e0098942a6b7004c9bc5357802654029a8c01329c54d3e0099374a697004ca27534980264e22927c013249d4cee00993f0a50f004c94352518026494205ac013016900ce0098032a43f004c90f53378c8a08fc99b4cbb8c02226450b4a1f8c8a51d411f86930d164ffc93483f50e0d1d5eaf0875719762e9c99d8cbd0c5a0f3450f533b894a2e7465d95e103a25a7299bc8c70e0d4a663819474a4df145c9cd51cd8c8a5fe2763c62d1739287e0e887152a321f9433996cd143d33863178ec699ab19143bc87070d1a1a2c361853f29aa03e2661d5190ce65b3250fccc319c218e466a48178aae0f3450f86710ce6205cac650d98f6a57b23acc5090eb1405621f926a9c235c8c3dc4de78b5e5c9a6d3d2572e4d335e14881e519ae3b4a463d3ff118e03e266cc64501fa33643314d938c1e18045504d878026191433180fd2a4661ac31193f10d16519266cc0130d8655149f887068eb31ed4b11464b8c96491c3ac4cd78d1a5f0439a940299170cfc1d24865a3b2473429290148dff0cec94c46e580260cf40a3952f089a5c02049c0931276011c26b452f812624ec02485d283a31b745d6801303a21914a91933a8a2b0cf4abc41d18a2a16a40e8864512fe527a28ac1d12bc2074428a81d107be14bc6f344d1802625ec432803283a325c464581d10a3a52c2166d2a12f360d1c2b2877883c716a407c41d181ee1bfc99b84d10382078c026804705f22b645c486e50dc627bc5ce807b035607420f1c6ff1916078c26881c1266e157435d84ab0d460b3434b81030292038c2a18621066e0dc45c48b5f174227bc08b8d86859b0b3408144d18026078c64586bb2a7212ac35193372a5e03fc08084d10d2e)) (q (ReplayFast.packedGroup 6 0x319c10383d7292616ac348868b183e4a2a103c2070d9203cc06e851928020f4c2d4801f1db233441fbc7ef0875041606e80f3020a0da61eb9400820b081c36480dd020a127428c843b07ee1fba082c2070d92037400f85191586229c63381051a865fe415982b5067e4f9c9d44105840e1b2428c8ac318ce03cc06e88a72772041c00f82c7020a5fe415982b5067e3ed42248acd06d209ac18382931f9e5c42082c2070d9214645618c6701e603746b28ac9143a4b44082868b0b9a0f141ed8d3d268631a45808625087e18cc4398a9d15562c7c55c4c69820e182422282231e152b0e56486c91585319ea3880f29827084490196d6820b007c1638c13020a0da41c8866a95932b2454e84f715552b2628184f11a6e182455d4abf814e4bb2439c6cf10761f8c34c8873221619e44fa8bb103862b7a555cd210c122ac254ecd130c122aba54dc6e118e12a265d8863115bd21cea4784b8840f03cc06e898d0d8a40dc2d397d1003e0b1c35086c910e60c54a6e95f30a32015407380ef040d21ce1fd88a710e5285e9a18afa8c9f319c27b8c68841b1b14327820d0bed272628196688fdf3f9c33145ad835626621cdc1b31a9d0e563188d548417131434b40dd81ba1b2407980832fd60e6c10586a70d9e1fbc42185ad101627243048cdf19a60e5450b49c993922a6c1ca8a9c8417082c544860927112a2654d84f71539082e285820a8fdf1a9c309860704162aac55f89d50ade4c4a3d4d3b904d516b63d48a8887370374bf586c901e6020c9128d9307363c942d682e70e1a2b222d6c0f30d421fbc34886930d1616b4b7d8d4b19b11fbe07985cd0b9e0f74b7d8d4b2f921c34a06439b81e61b2404180dd244a364c1cd87ef159316a46a185ce87371a8410381c9159249942e692fd099e0e6c3354d93a44a03cc36480830d420ed4af08d93020e3c94be482ef05c616a434b4f25873a499497e866a9b273c9493a80f30d92020c91293451b253c9607986c9010648946c985d30fde350a6c9c107040d2aae3098607041612545554c13803e304c2e68051253634f41834c138d26304a6a5c34707224c6c8aa4ac98d262b22538ca712c05076634981d89a8751349a24d3da506480cbfc81ee99b30c1c7d7920305621992609c5ad060e2b36901950d0cc92b26345810495870c540e081071e4a41442228609138d07660ec85ce957b159c6ac47ef9e96007c181d7f905661fbc10041058606041418043958ade5e6a17ac2891f5d082e309860715910416941872a81bb03cc00f86c5131a40dc2d3805104161b240798083131a40dcb7d851d157a01442d386c505a239641f083b524ea0ec4082956b2b4a537431982e105ea0e548c9919d1e4a3eb475a841901b92af64c6903700a2169c362801f157a082e2d596e90416384255ec98d206e014436283e1076a0ec4ab594dd05e20b8410081d88ea318045cb47378c62546217fc01f19b1050628786cf108a1ecc421880b10761d7441e81b70d32155496185a1267e0e1423680cb034609dc98287370e7218c403d945d0ea20bfc973816701be0502541c3d10bf928f6316974894270aac331465b8c0229a2079c65b01e6219e1b886f98d865192079c65b058a219c56886f91b262a0c3048a13067a34f4466863f068e4af46a5854901e5284e4338acd0df232dc54186091b262b445098a3c9507219c37c8d9315a2196c1628a8318260cf455e88cd0c7e03cc1a392bd15852a0e4338ad10df2364c5668cb713a6284e2aa81b31b26350c4428abc8df3219c56886dd275e4e7a32dc65b10ce1be43228ad08df3219c37c8d930cb618cc58f8abc8df31a9c36e8acd0cb618cc43386010c1e2a0c549834f0df2489c34c92cd275e212a32dc66310ce007c509865b1f562b441a393651b26233455e465b90ce1244566954515a24eec9de8d9325f2196c2a98843101616840db8cb6a77b1804307975b1506269c54953bba776143cbad53bb8a1e364a6a1cd431b2615bc55e4d43aeb615bc6a14cb7996e182454841f3806200740f953af8c02183c3168aaaa757120c24f8fcea75306fc1d053a78ab633b29d2c43b09164f0c21e4d5d8c622b92568cad11ab94e669a4870c959b219c56686330c8a4e629cfc6010c1e5d6c6a1913315554e669cc975b15a22c7c6a153999aba2af458f8d939b262b1a9b2c6012da12af655e86091a794d7e8db8d489abb2b3c3048d5c959b2b3433152f99a0e182455452cd8c02183cbad855315552b46300860f15a1350e36486011a85364e3048d52959b219c509849d003e4b3254fc2170c023b02509cacd1b262b345098a9e83cb07943134873803e4a1cbfa80b490cf219c362801f10e6190c966d2870cc949f62a88557154d215619f8854a48b190cbfc52258d9214721b4c36919a1462eb8195e49f570dcc6684ecb89ae15742c24e918d4612ac34b4c5998b22ef2433c64310cd32ee9a7866a90cf198c4338cbb041a38f600f8cd09c231a8c90f8a7c99a312746684da7afc22172671c29d0cc9338655784f71561334624f80b499771b144524c8f86de02d2646cccb26bd2ace99d866290cf190c559886724ae49aa559ccd10d8a1b24646851d0d461b2400f83152df6323c5598cbb0be92ace2b086911566134a646ce3d19a21a8c364801f062a1474b7d8ce1191e32342b0979f0956) (q (ReplayFast.packedGroup 6 0x341a62fcc5f0c622c0a526d0ad1499291e35386dd263e197c41d8a4d115e18b452353ff89f25b82526ca4d0c622aa29f9d5d3215d34ae32f96cd185e183cbd64ab99a5634a49f98ab8822b190c57d811524d54fe632185af0cca3b64b39909ea7e756f459e53f1a97a5544313425184a25d9cb8f53c993064fc299bc23f27924cda9f8cfe70c4d38363028e0c99e33414b328cf0a7d71ab415f9524a7c7274c4e889cd102e272a63dc1fd18f54f8605382af05221ea269fc1e91f49349e69f8d26a4b70f3492d502b99a251a27bed28304252cde81581251ef92b0659690d9166d0786109899703c203e255bc3d315962b042768ab6954f2b1c5538ab12eb643629efc0d709414eee69183cd1a0931f634593bb06f1171e34d85c6940b315c63e81b314090f0e1e18032a7931a2c07c451f8a3e5784be453c387b24c42796c6250c4e16d422743b7b03e011c17c4053a7f20edc0548f2c807700ec02953c18246000277bc8831ded4d8e9b1957ea75f0aac31243c392f60f0a7accf59275d4efe019844d0bd124968e780750e06249401953bd8c5e27829ddc299052218924f1c1b713c531ce3388fa48c9f193c278850318e5231e32288c6a7730afc1a4951e93c706ac4f14eb5853a4c6a621c9150ae63ad2607c62d0dd12a3e6218a8f181d4ece316862f165d4ace0db92b2a75f342c3188b5299ff0d5c67f53ad8c5a18bc58553a98d3660229d3d7bd2ef61eac31987992ade073a9cfc5572d390dee1bd832e8aff115c091857ea72f52f49d986228afb048c2be5335a9fe43ee8338662a1a318c45104ef3a99e509233bc66f0ced39164bd853e87770eeca1244b1828e157c258844d0a8533b6059837a996b3bcc3f04ca9aa9e1622640c5d90bae43ea621cc81196a0d24621436d99520db41aa97b718a132862138e4498131b7436f8d1c96533024316862f16510f0e22683c298132cec3188cec97fb3284604834f06a22ff2503ca0718ca01ec58350a98d22552c90f4fa58d365932796c4070869353699a8d4c9dc7121c3134d51ae5614fa641c6e119050d2ebda834b1aa2159c6a347178e2e3e9268fcd1f078e3402675c3c9079633aa36ccfd704361b62527cee30256293a212c4250852434222bc45721523cb2212d0d1084210948e95389852a3eba9bdd4ed1fa94346868841f0846482232cc64324d6196457d53798c86379a7decfd9083e3ef2181c3031e954d9692b94ff293d4d7e93292fca0f7161483d532ba1e604a47c05301b0921cec05c8e96a3ab47542ec85db2331475687685d721f13a768d3918d08b63a728d5d0ed082a43c283dd07b2355473e312862700ee1c0a8b8d6e7116543468ea8427239d3c2e785821b043e42aa785d0e3044a423a69cd0d1044a45c2633cc67043e4c02633cf0b02463e1a181ce430605262605381be82af055c4c44bf9a656109c20f918c929b319c69c490d97f224344a64d39a34e10548cb4a319a7206b4518533f81660df299dd56925094cae8d384232311464e2af889c9c5738ac2ad9192a627317c2ad8a04a4f71aac27b946ea44718b43d34d4f8a16353c93d9222a60b30b4b8243f38d9a20ec41e881107e54be6370865ea5db4654532426d80ea01c41364cbd8aa6197a27dccbd0a1613ec67a4cbd997a13dc65f4e2b93e215344fb4163af3638ac0b149c993922efc27b8bc2a5bf06b458852cd820203fc9c152c383fa2e5a56bca5903d22b5a948c5cb0cbd04160828be8959318c42ab83c7159149f68998be2a40706ac90144138d92104a40bc503102d498606592608e3f1aa438f46b98d561ae2273c6b109cd26e630689b8851f19bc14752778b664caa727c06b1c9d28ee0be84cb020d074e18481d287e71a6c1f948298dba20a21c3c555070d070e2ad81c286d715241b5473d84f21cf2468c41914751b8e14488d0832301d40c8428f8dc60a3a2b8c29d0ae1000e0cb8002800f0674003526d80e24dea11dd2df04753ea645f8fa8a44b5bfc9bc5203836e27e28c9c54f176541468ec840f23e534d61a393ac809f013c1f24d2591f652cc9cb8ab4985f143c69a4c1fa4fa2ac42a98aa28f7312a42bb87b8946728cc2ad8c1e985b30b46928c2e985b140c27b8c2c986f1aac3568c369f9f4cec3834fad8bf257a42fb83ff2f153eaeb21935e9c2314641fb4c458d5a1aa46224d2589e230d268cc9c91a493366344929098d75a84676854d1a31289e635855718bd15662ac8a26996f1aa466c4a27a74e289a3a8c751196d364e69585031ab1359693b97591785355668585571a51350e188839e9a7b5794a7a4d21814e02a40dd837d0c2933869218aa70aaa272a2acc5590aae288239fc47b0e7d280e501855b1849336635586ad18711ea63d4826699a703341354a1b9436156c662464d8c9a19a2634c84b244e575c1a8859326d529be5378a6c98cf109c20c9190946728cc2a68a20983f153c67f4acd98fa154c62f4ac999862b0e33c84b8916722cc33145b1803e226217fc5b10bed037617f80dc8b972e4c2a98b8a84171a842e5820a95571aac3548bd2953b1aac5df418f809201340c746538b4e55ac1d896e886e70dcc3299544840f0f54103487392f614f23f7d6cd2bca5b0a1e9d26d19c1081e2d383dd1c2108161558664820b2dfc1a78b9281e7544c10240dd81ba03cc350801f020a) (ReplayFast.packedGroup 6 0x19bc40a41ff83fe4c2233bc50b0c5a204c1e4867695730f2c8a949e5a1a227923c4c6050f112a9e0c986d4948f1b746344a458a965dc2451c6b111451fce1a192a68a9f153c3f9473f850a1cfa4cfc0c9249116b61bf85ac89a333a426849298a0638a2470c6b1125103a62ae80e92961232e17a8306874b0d040dd8311074922ce5db927d17a10026004881d9b0e03f432282b105724bec33147b598d6197a2acd81f1a0e0edc00c801d26220114349814d2949011604a9253089d0026022800928e22fbc5368bbd0c1e15645f488171796158435192668bff0f345e54559808a51c45f78bbd14da00245008be90c1e156c31685ff0ab22e1a2ffc6e124f62f5a2acc2b52b250486b00865e808b048400480450c02183c102d7f90c8629a20b3d2ad2cfa3302022c0090242011415a8e231c860812022c0452d660fbc91189f1176a059c5d94045ad664c7c41d875d244627c45d78bb51ac601e402241fb93e22ebc43e8bb082430024a38812114ce1824bfc864317d5048600481210d4607ec2b0926683f751c409089fb17c60fbc5ed81678ad6267a090d471178a2f8c0908bd0808b03ec0d68166801351c4004804503f63d6406e8a6d177a448c5f48553042f0a3c639865e83f707ec0048045042e248c06e931f10761b74470421781ba4c7c41e86dd0d322b6c316941715c507ee004804503f6037498f883b1aca1b7445741fb81ba085a022d471008a2fba089d25726f10116004947115ca044c4918044822751c40048ae501ba1a9c36e87b52d62197a022c0dd28e2232a004d4710012044c022976917dd011636e86a7008a07ec2ac85ff103a04522ffc6c90c1e42b46708d2a8ab301140fd860f215a307c1e995e483f71ed46178be32eee5792022c6a70dba196456d864315f6427c08a89970cca22ccaf48045298228746ae8b392d99044ea388699022629345234113a8e200242ac81fb0d461a640899123051e2bac5f48a4510762ef43a485531402316c2b08e9b170d044ea3880090ab207ec35186990dba4c7c41d90ad0bfe044c5da981b2ffe27c2089c6a703f64c7c41d90ad10721fac36e8cbd0dba2da44709709179e044c7078b7f079e2f62470d6b3115d17fe56d9471001215640fd90ad0d4e1b7465e8ae2879f158425581471aa107ee0fd88e114d907ee5f78bb70d4e1b740fd8631197a2f8a0fdc5ff0d4607ec2b083ce8bff2d2498f883d06721a8c37885af24d6190c57d855d087e491c4cb8b472d5617fa2acd4710ab22fbc45bcbcb177a205c5f44559a8e235942ac8d65116d2916af186cc91972edc31887a7176e155c5e24217a15a085a32dc3cd0b91085e52287a6801351c400488cb15a2248c10b8a4d0cb61b746708b23158d085ea388216919751c44658a4d0d32291e53686dd263e20ec501d41114c923865638aa90aa6291a465d47111963d645f79123262e2fca465c0090d4651c446590ad286a4a0447048cb8d46232c1e7d281079d238685694429197151c45bc7a715ca1ed63188bb68d97142c2e04679940628022acd0ad0f4d0f3e74d81fa801351c434c800915a22a7c36e94891076085c60f8a4d1045085e307860917d5002662494710012513ca7c8ec1042e0f3c1e94217a992085a1e7d81103d25db216dc3411a850026a3885590d9200241e78c490d9620ec4088d652e0a1b7c16d43cf9e020c446eb40458abe232c3da400998921b2c421880b28e215643738f59116e42b40228009034a06ec1558667092216845f14045989242b445b8f590ab21ed433c8cff008a33ac20f8cc0808b2ca43658843101620ec3f18cff11f601145f186e718863304a2c8459079d1ed615c8f01250e0aac342941a80130d040048d4b0749156650e855915a22a7c47095e48ab328746248559289e53e476083d30f4e364c89194c88ab3287462486cb1076156447095f10f6923866ae8bb70c5e2b6a2accc490d9620ec55393e314ba293447086dd0ab22b3a3dac81115722fbc3da9123299234321b2c34706ca4554668967a99d733ac68f4ce980e601dc2a04ac1a7662f8a33ccce918921b2c41d88110fc62b0433c8e4d295e2f1a33cc6791a792b06365883b0fc62ca4ac48cff0c5e2b02a27cb291aba140c9d98d009abb18b46ae51538a0e454a8c9c343232528ce2ab8507078e28caa24c33d2dc5511e7e2870e90e73a0c4395445868e0a74ac24c1d858a30741984081817e020247bc63311ed510eb5987a686a716a43148353039d28ce34c8a3310761b2c337951c94671f8c51954419a0e174aa1cc0b306f14b3634892cd2515509e96295832a26509aa1ac5470f4d50ce3648082831b158400c81010319497e073925ea84f589417e49098d322422a0ed1170e19485e5d68bf317ae2ef490b8be8a837112c31154158f4e29b2a08d74914b92b161218ac4a81f0afc190540d8ac22272a03d7130cbd500e19c9352a6271d2452e5233979a04e44fa4a878dc22a1a33cc6790972302286cc139063d341ec0f804b05f12b0e5618a5c98bf29243188aa2958718c45204a339586208a501c07b17791df6a89972c8ab343643659233157107ee98f88390d4e1b742ac865f18be07ec5798631184907ee1aa81fa8ab328cc98985590eae280a0fdd31f10721e3441d8799109a55b423d86a728c20afc96d82d7045e07ec57d877d0c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1404252856f2571251e2ae8946918f1b0c59f88c693ab2f9c5cc8bbb073627fa4a3c4ab1aa123deb5781208a5315dc29448d98c6650ea089c11324d522de36f8bb29167473c3148489001d213e11e84d0831b02240c6482b855640aa3dbca830f6d2056321898289a3157cbcf84d085b70b6c00f816310262074bfc881505550626018960e8027051c2af94950312004a102c2051c251b962b081470dca0404957931085b716e416d83a5a39a1e2216dc1630d9216e441586a30ac200243c49527056a3a6c16d83a5267e003cbfc482b8b72058c1a088131e9a0ad436482db068e20548f7882b0c66213445b482b86820ad4a349231093a4d4466b48159a4208fcbcb48138b721e260f880088ce318bc69f466f9cea177c75545ffa372177c87f44fb845e5afa160c1e705810d9611f837a840b090c9124201862208020d7d2ad11ee251a0b1c5b902c5069e11f838682c7058c5b088d9034e2e2c0d78601102a0d4440941af82c619c40d3c163034e058cb598b610d5a04840f3828f0d9a20ec4578adb248a058cb59812103ce0a3c5b086ad0d9a20ec4578adb067e204441c92271082206c3cc88d9177216942e282b5035e2ef4a8b9387245e09ac5bb822f04720afc18d834727321de20d7cbb5040a06bc15a8bb911b22d8452e878928c218cc5bb83651129081615a8bb5173a13ec1e58167175e0fbc5d941a78c1e29720b1c1630c5a04840f39317040a183cb5981a6840b18b409081e72d66085a0b1c1630c1e29640b1860f0c02048410281f082c7058c2ad862d0242079c10b416382c627b440e8a00861f5acc32f416382c6183c00f862d0242079c98b884e82c704840f3862d263e20ecb599514824351c40908bb70bfe048400494712d62058c06e8bd117c61e1435584f724f65914af886e10aca2fbcb2a8b8082c719bca38800902420c3cb5885ff1166058c5f187850dba1b7c4428bef140a2f6a337d47102422f422ffc5ff0c6204840049471105627544f282c501ba0484a38866f0ab2564ca368ec1288927965898a1f19712756a3880090242037416289d5263e21143d982c10dce0484a3889e5169228bc5a049d5994e2c4c658946d09ee15bca66482ba8e204840048b9513aa0484a3889fb1056283a4eacb81069e27aa33ac43f045e18a22ffc30f0c620484a3885ff0cea2752502c5650aba33524eac00928e2048461b89fb13aa20ac5024a0f97a218fc5f149d5986e2754502cc2f0d9d27ae5e888cd17c5275660286f3107221145b592270f664a7c49e8fab0eae2812415c8450f66210c4058bd117de2f8c38dc4f7059919d62ac8ae48bff0024a38812102c60c3e004947102422e52151c6dd1905058e5f18bc516d61e1476086ad2ffa57f4b1d8565068e1de45f7412182c60a8c090830f01ba5acc3d385fe82c7058c151862f0dce0c3c004812128e2156433789f1275a4ecc0d98a0f16550a8e151800902420c3c5c589f111b22ef45da8645036655141a383850f5a20f444c965b177117fe4338bbc82c7058c090830f001227c406e8b8b116e2ebc5da86c30a0606cc69a946482c72874090830f01ba002498f87a7108a18bc3d985ff02c519be4338f588cab0d9c66245ff858a2e2c56d82c1a8da4afcac942a7853a1c6a151c30f01ba0484004816393e22e2c5bb81ab20c90486151830f10ce5acc18780dd00120a9c31687a714022e6c1f983c502421b7c3378be10d9a157425594c1262220ec42184eb01ee1d74405816317d10a9e18780dd0bfd0a8eb59830f01ba2b444ea82470caa0a8c316869907e60f141e682a705821b8432f86e92e0a19d4355879f09d6530455596bf045e48cc19042c181ba27ac160866f10550b0606e865f0d562dea153cb790dc22a7432f42a38c5a2c8c2ff8b290a8e156c715886b140212ac98f834f20ca20ec422956d109a1e643d9856508f6065c997853f054e0a8c09a87392fee52a43b282c104652ca637087a702411956b59830f15a2275459480dd1886295c370862d0d320fcc32f86e92e0a0f1433a879f09d6530455586552f6208bc19089c50272298a415c6cd105620ec421855d09565304988875d101613ac07b816316fd2ca6123862d01ba2c8c594855b10d6280498f834f20ca2114ab6884d0f6611ec0cb932f018e5d72594c62d01ba50524eac30f01ba00241a28c1f16521b0c4ea862d143a085c1f981e9079a2b72594c62d0bfe1a8c5948a012246156c10b4c1f80120d1418780dd183e1b0c4ea8c438c5a28741f983cd14bd307e06e85ff0d4629b4594c62d0f4e151c37845ff8c5a28743d385ff07e52c8e4f58711170d2b4618780090c5a03744f68b730ab61b8432f86ab171d27563519353118d0c3e4ea830f0c1e002433849d98a42491a4ead6b30c5a0c3c30783f3079a085c00486c9061a27546ec870093ab51c456a8b630ab22d6c3709406921308bcaf5430f94ba18b418786011211213e4ea8899109d24260048ce1034e2962427c9d90dba274489989ce834f007c52a89c5111629a40d3889914d90c3e00492430c5a29643648a550e02070418792031b3520565dc88991779204e5da88cd176119c65c58b61176a27c435681b30d9a6014421884506a2202c3d98bbd059a06be27b8bb0834f1a6436e8e1706a248fc0d381af1212213c13c847b1c590fce34c83f30ce2) (ReplayFast.packedGroup 6 0xdb60f681eb00650d1613d80550a661a84a18827b00aa0d14a26814a868b08ec13d80550a6614ec19495990d425974ad58ee50b525f9c34b928f268a242c12bc30b0d7e0c5211dc27b03ce0154299853b0652566414e962d076601dc21f86a12d5e0d14165965d04763a6c9c180330b9a524c34b81d727e25f9c312928f0c664d1435283c5292a0efc26984eb06da3284b59877908562534367830d1076210406e877f0f8a485c36e95e5151215bc5718257176910ae3bc84eb08562ba45cc89ff13aa2fd45dd81b3100e1b7424a8da30e9110ae5f386d31299095e31885dd0fde095c516842b146d0efe1e284cd082e0db61df8b8913de2e945d696a703664d9c5af434584f6015429d8329076601dc350836d0cc6122430d85cd292617d4943934104c24a3c1a2810d01065de435f86d329ae242a1b6c0550a66227213dc3b30b9e186c331410b8d161a4c465961c80ab16a42e785a90b9a58b41d9832900ee1a8408580510dde198c4a384890c3e02c429f899912fe1a3434a84b3213e01544c1827b268a4e3213dc6630c660f1413d9287087613ac1b6427b8d2a1a3402a93ef081226fc94393392efe3d3c186827a821758b41d986a10b9a1bc49a98531213e25fc08589eb0cf20eccb168051104109ee5049181224a43a4749917f04f600dc236930090430acc9f784092a1a1a842dc83f70a321b245038a091d2620848c14a2b8e861c5a504d0e90446460a503c6d32dc927ae84f89331c2119e64f5810b26a61a841d9962d2af218cc2e68051065219e2327c355097b193c63f43a39a32446a1caca09140e1b8425e839514a62bdc5ab9691074512f667d8d0d185612f4556467985664da49f7874314063ba433c8000941328ac59e807b19e519e633c8aea9407280c1aa8b7916f623445bf4a0396d22d8c4688b64821727ac2448077269e0ecc4f5962d213e54349a986a10de214c4abc828d0b9a4a3ca26805100ee1a840199259268a042c50186bf2f39280e185890a93d70ecc331499985960cda4a3c48706521622492c6a1005a4964bce86c68dcb53f433243b3876616a403b85e59db233421d9d40128e211f4aa485e50b5201dc72c8d430956157405883b303aa3234ae38a090a390ecea3885e508fa5004aa485a91cb20ecc35084ab016217d435f83290106147407443b3a8020ecc23e86a10b5251c4aa48e590956179405885f524c649c42ae92fd0652535c36393cb0dca13343bcc6d312151b96a58817101d111a623b84688beb1a5c92c80f10b3d179619491fa877f07445d589ef173a2b6434c81c286db0db45fe8a8f0aa227ac7ab8b9a86531de432286631f52199217dc70d067e334a12dc2971f5e0bec1708cd883bb60440db811595ae2e52089c9990b5a06b465940ab8b721b24089801f01ba18342d78afb24d6190c44c80ab114a17d40ee83b905b23a4408a85e5067a0ca4372411589562c4c3db803309a210bc07f8eca8157044c321801f11322bec055860f0d1a1a9412d810101fe04540528925047a42b4367883b0d322a1c50141158226037408a425b8226037408a868d2ef24a2c321926b15f6112ca2589970bf1044e02e825b0d8a190c93586a302260efc226963915a1044e36285af2a96044c6268e911bb1044eb1c86c50225096e2d7954b113202ac16d8afb0c8615843648659132e22942fc8fad022a1a343348a9b014a251c12d831306ee46b4ba3842f1d3a2d82055c4eb15f649ac7078e0b03ba229428780aa9c1f15840808ccb29621a3416c4de78b4a18147d24dd985b21b1408a421f843e3eac6a04dd7893a284a6cdd7db03e1361e1fc95a2848b07c4122805d28020bdc967424583ae0914a7e8ed69a9b108c6cd4a158c8a548c6c380fd142a035c23e935b01f21a2c7e79464921313dcb25467da94a1a4c04a46498cfa2424324486390c618aa468c4ed0ade15442528e272efa217443087e310165cf4a9b41198232498a3dec5af0c4a09640f841af907620e43fa9227035d02f605e87bc88d3030c13a88d088a311a4228922a984b0caca7044dd9a1630941a88c9a843f3eac6a6415d89ba0574112821f1ed1369e71997c8956313cc27c8ab089bb057426e92f71ed9094615282509b37106482c4d93aa9e4bf2462c8c5025e319a6aec9972b7609a255dd535089d29de53b811715753546ae084d49a97052c8fd85449a87029c9fd4d3f9dde048c7af4d3d9652100a69ac0dd10991d161f6807b1d4d07360e6827b0e8934ce1eb92cd0b9934aea89872b065d348e34895fb243d334e66987a891f715ac95288fa9a4310cca004d1f99a2284a683c3d71ac914d629a858291a71b144c690370ca601444694cd589ea18c424a8a0499433284bd94cc5a536082a65ec24d223d322636e86df1a65320e0ea80f298e706dc5ca4c6b835628b2504c6bf0d3e0f7426283d5141131a634e8bc4947b1a6c51e4c43a84e1b146444c378d8a2bec91b88a4983f1b743708b06980b0d0c00a4b41a98e4a8c9ff4a878dba2a1a441c0011106093c7884b3f8dba5942594c2311a212c8e69181ad1451074e162836303a6560a589c10107b24a2a568c5af2512491c6f34a9daf565c6a54dc1012785251eaec894695070f2c5d743c3a622040407f8703078528be252939e941f1b7454d4a058dba44b24f5cda71c4d2796162946c8a03)) (q (ReplayFast.packedGroup 6 0x2dcacb4043817640c401d845b017e02f40a98f1d008502f605d9373206102de874807300ea4e047fe90db063224ba040d0dd1cda020422d872f0f961f6c41b8e25049643e486d861f075643ba040c0cf21b900ee237846d21f24dc487a4011a1e64cac09788ca8007000c4a380a30152029c05d903126ae545c2c44003928e43c405480a721ea11b4001859520624d2c0698e6d21ba0044208894721e202dc9ae87308023000c00890ed014e02a44a390f121ea1654818934b1cda1644879845b13d5004605380a9128e43c487a859520624d2c73680d3002243bc01d80bd0cd100ee00890ef014e02a44a390f10b2a40c49a58e6d00d2034c86e846d082200ec12590db0c3e43e413c873d255615d49e287dc8077029c054894721e21654818934b1cda11b420880b71e3a20da008c94721e2165481880a701524d2c736846d075e251c8788453082202dc8104003928e43c487a846d0822000c73680bb2062034c86e8037007643bc229801101020a7caaa403b81a6437401d894721e211b420880b7017a125c3ec9307133e20da05ec0d321ba01a44a390f108da104405b845b0c3e43ac86d8273017a1d943bd87392a7a067444440bd849609cc11994db038e421c2cf80cf017a06740d08ffd01d63e02067c7250e6102ee0d28924807743e42bd8069128e43c42368411016e09e493087d7101a47fc0d088888007000c87690f5017643bc4a390f121ea033c01d90ea819f11443ec87c91c3d00ee877806f019a40c406790dd128e43c4208803b0fde436a01dc04b019e251c878841b0076097c58095a2807755c401d908688371ca43ef841a8177251c878846d082202dc05d849a883710444a390f108da02dc24d40bb819a251c878846d016e1f5c22180cf0835000e87a80bb0005106e20d90dc817702ec877841b0af743740698936883709e4139899921f102ee4a390f108da106c3ed87d90e4a4c1c2bd90dd019e034c736903108a602ec481457b882215ec73687319c4238722bdc0cd126d106e208894721e202dc24b84531cda033c9f490dc8007251c87890f508da000c73680cf019a437420d894721e211b405b87d7088747fc4ea8730883710444a393e921e1000e4a390f121ea11b420880b7015201a40018f81034220343a087d71006125c22d845321d643bc92385210af6136ca2590f28007251c87890f508da02dc05480a70146000c818844321ba106c8ff89d5abb23ff220dc037082202dc3918e2100c9004601b90dd00d2251c878846d082202dc05384530102125caaa824704961f5cab890db23fe0044a7d8ffd065a43a2001c069128e43c487a846d000610444a390f1016e02a43eb849708b643aca25813121e510464a390f1015210244ea90f30836104487593d121d927564a390f10152275487b841d13d7512c87549d5928e46aa4cfc24b1333187c86d494781aa24de81889258e6204ac46549038e62232e08e8f0691133ff4aec8f8091075a64ade46ff828e1bfa427c0dd2ad909be1a1826f04ce02244274857ab5a38543134833856a0cfc15997f909064dbc0689228905b05249df482799a20aca410c54910ad1fbe139899e8f8b4d2c6b147a39b362bea3bed2192dba139a32bc9370cad1de64f780fb173d05760ae8f0a8e8753f49ee467988da11cc8fe463d8ade591c713457d85a2045c2be461588124b4c2019067005e4ce49bd457d881215f4969840320ce00bc99c8fbc8afb047c7e344878d3631a21c7c57d11063bda1afc01b28150d762908584832b5004ad14021832a4b14120958306720d8c010861f06ba0b14436928686bb199c1c783a0832b0d7496280210c3e1884c06867903e21104121836306720b140e9837f05a2119c4448485090e112c0048c430bba0e741a590d7032a43021aed2c50042187c310980d0cf207c41208243058a21b4ac183630672074c1bf82d1077e119c4448485090e11f400485dd0c2a0d7c0ca90d7219e0d74816435fa046430485e835d8b2a2f9a0cac317050a18f441387a306ba0d7c0ca90288c7b0a1431e863b0dea17548638d2b0bbe424230ad50b02da36b474d43bf8c2a06ec05a402186724b1412182c524d634ac1b187430d160efc01047438c460ce41b18743058a21b4155474385720e8406a866a8cf3603433c8b008d8f366c2e7467986c601522eec5dd14d517d6080921e8bbb414c574459b804a510216bc6b305ae5ebc41642978b4e1af4b7495c701660a5c93196208857166c31543bf86720db21d9c35512050e5635083412af25f7a1b6c2c50efa30721a2c34713c90bf619c823f056a061c9178cd72b72062402481db24e617a49299564854f0624022427b8b5e49ac92b961e84770d1c1538cd683231a6c5d3405580ee0eccb168055089e02a4509405587660154335410dac7a2e2202ad62d065201dc35080552b3214ec299827b021a26342d3805114fa4b5c32197e515f65ae4b2e8190821b09ec9f780550a6614ec19483b30d42543411d810d05663c0474d94091dca1d0c33194370c66186c17e85cd0d2e0f1436386db09d60d145018a2a868b0bf450e8ee9072a0002086c23b04f6543402a85330a760ca4acc962d076601dc35083452f3e051c1b68ee52f8a16a4a0097e72e821a5c0288e83251e1bc40869345077e1b1c3bc8832877f1a8434b86bf1249) (q (ReplayFast.packedGroup 6 0x33e040824517d21b742ea8b930022033c553872f17c62da45da869b0c5a58e41a8828313f1033e5e7801117d22e4c5e184a509e6089c1a180150b0a3f148d892112ee61b4c5b48bb506ca2dfc3df80cf053a34843354365a3622f645e78d6500220b141b6834729e204d4a52431b86760d92113cb9324060704113424592e20912128c373007d089e5e18107044e3bd2122cbe70d5209145e186cd107620443cc8bb50e322f8c12886c30d4216a432281e310ce5194a4f8707045e2dfc1a3873506360ca615e869684a317540f084e0848b2f9c35480112c7209145f185a5176a04840f39558848b0044b1c89f917ce2994844883b0f3251c42d4864503c651d4117825d16fe0ca49a9834721b22f62008c01101032e940318a648023070c5f3897117d21b741228be515c62994008872f1aca02045f198110c5e379a040c1c317ce2f3c008872f1786129435f928d09d635944b88be90dba2b8ca0083c50e6e2ed2008c251172629941228be503862f9c4b88be90d5e2b8c5b4808100222c0402a86332f0e539c332425183862f9c4788933010216a4a3882f7160201544538411268622ca040ca65048a2f945b481fd17c660440f88605010109169fc81c317ce0944184824484a3070c4d18be6848b070c3948be68387070c12287bb17c6058c571862f04a22f9430086a910ce2dfc370830e89c32da4532830d038d0916571867504a22f943b284e11aca070c47894711a6609140f144e189c21eee0e1873d83c6366ca3844e184a22f945f186013022085a0e1cbe90dba09445f286a915c613840e18be30c0218bc18741c383865002270c4e10e7a0e545f1473d8e7a0b6a270cae30d9219d45f4825117ca23c427080dd0f4e35943ca87658eca2f8a3cacd33010513865c984e10ceb18c45da44e197d22da41a886dd0d922f94270874117c61804b2d956d107621142b287990f6619d4b40474186d2020a33ac56116d24c5c88e97032b922dfa270c6dd1aca2f0c28497a084a32b8c2708be30c5e09440b1867517d202ac6b28bc30a12579233ac8f1113109462708be315c62994c0886750c5e56843ca8b93068e403c128467589c2604453280dd15c62f8c31786c917d24c7c41d877f15f61d041179751172513864788899131a070e1e28ae317d21b7434c85a9038627e45da947103ce06a20e1c6c901060f145f48d0707ae13820d4c1a90cea070a270cbc309c22f3a39ec6c90e232ed431685b917ce0374220874117d22f94388873d13f20f344918bc28ef735943d34765b0224c5a3a0cbe7248a1e2239ec73d0e7f18b45da473da08a2f9a39cc2330b351cc60f381208e5f1afc36a47298c863c2477c866485eb424c85c88fd05ea56a47d746ff861a000a337c66f1d791b96834840f20bd1ad6b9f92848d0318cc31e45bb947a20ea2c8d24b0726579a13dc64304f515ee2b280551c35138e01082da876b12ac1da449b893611cc23d91e28937477c23a91f485c70b8c99c4497a0d60e048dd4479ace6198a22dc6af2809114e35786b51a8d11462ad84438c621c5220dd7d528e11046a2685ce87c71b940e743afafca420a1d5cad514a90ea68c28bee856317746d6429f8d0216ec25c427d8d3a2d8a13cc0fb16c509ce05480ad24a106e60dc8f0d2fe508ce2d4809503d607b4c10844d006507a61e29400835f129c0d74047808e03940b78102838f07f400141a199c64cba0cecafb0c865fe46cd40cf819e1afc37084870dae4a346b2830909d606740d08bc3145e2f3a0d0cd650dc206840db8b8d171e52dc31c41a192e235940d08b8d171e2e6c31c856f25610686370936b10a20d3c3f38bd70c722f2a0cec6e117a22f8c5ca8c730856138c5f740cf8d7e18b436b8be3061231cc5ca8be312e22fbc2158bd0817f01441f185131fed02f65698a952ef62a1205dd7c526b502de044826a81035d2c849407f8d7a5dfa03ec68b2efd010e1a78d34807f334465d403b8abe1bfa008c2a506a25012007ca6103d22b7a003c5212481000e00880bb2062000c0df800721e243dc0078423083243ac1ff90ec801f003c05d9031000e43c401f8cdb21f243dc00f803b1cda02e4034800721e202ec81885f923aa2a846af942d21d21cfc87a878705624d2201fc00721e202ec818848325f9003e01d8e6d006e001c8788003081210c421990f7003e127401f8661001e43746af90e904ee23b4123824b049e436c6cd9086807f43ac87690f70812054c01d8e6d006e02e405d903121f2475423c83a90f761f043e1930710021ca403e87311c3a091c86e8f032826366c874827d0c7500ee05d9031007600fa003c007007f02ec8188003037d001e00380bb206200ee0bf81811b661bc2003c0bb2062001c7c0804321d64cac0918f07099a36cc9ec8106800f020405e8007092246ac05d9031023a3c1c73695d91ffa056c9a28027007600fc08f800321ee037403f90ef016e47542fc94c319c902f62048007017640c408e8f071cda57647fe815b01024d14013803b007e047c00190f701ba01fc87780b723aa17e45f8942d153901fe229807e800f04747838e6d2bb23ff40ad934501b6010c8758007085e04bc8794007a7b6495c87a800721dd02de146848927f9020687b8003092219a400f82aa80ff02fc78e807e8087107c736845b017640c40408043285a) (ReplayFast.packedGroup 6 0x4b447b387c9251a1a2c3dc8aa707ee106c9a18d85020e231201fc7c900960cfc15a866b1c865fe4135849d052600fa025c7b9256a012c10987cb0429012e3dc804b25e6599a025c7b900a63864025981d0cd5014e36d87c90f724ad4029839d1dc1014e02989bd005e4ce46d340538462014a3ecd5d117051f2e00d8abe84f309e44f447c980c62e823dcc7b927362f4a3e1c129025e3b0a20bc41725a61092027d637137a173c027419383e251340c994ea8f835bfc13247bf9fee26f23dcc5d5256a5d2c36d8f99251a4ad45b281fd06821ee41c98391261a1efc8898f8b024e40ea3dfd3cb02b2157cb85925521c91ee67cc8bd7251a4ad45b281fd0f722dec1aa90ff21fa182c3028ba117a2064c0ac87bb8a0a2efa3dcd28d0d161a3c95a8b6503fa23948d2910329ae050c30a860b0c0a2e845e885cd2c52250a30ad11302523e2a1cfc39f038d13f608b83ed09fa18547e1876b1e690e7e54b95bb073d073695a939b056a0734785479b89f223823c8cd4118ea0d3c65347659652498a39fc69b14cd1ce64f192df13bd1cde4e5849513a11cc627a8a048e2313e481a46e581ba1b32329c56b148915f6441971e8a0f24cc11344ef94be03ec4e244a187922a0a1f4c50712cd0e2652c8a6714d20c2430183ed0afa295203ec07d0e61055e6a686e480fb1a7c2b7807d131a40dc35e85a700a2055cbe885ab098a296c141865307d2128484b866282af01f40ab968b0505055e4c68433213d01f62b7838909d601f40ab8d652d16598c3f19401078a10cc885866b15160a7476241578ade1bcc1c4851314b64d9427785cd02ae1e1c8fd9051003e353496689c689df01f4289936514b616ac35f856f0d3e0f7426284a10b520fa42e744a19cc232821f4c69724b20b2494d925d0146128203ec38900fa144c1858a5b26ca1b5c4a6868b0b9a133408f8787121501f61c484eb1aca598c3f183e909de442c1e2807d0b9913be53a835115150fa627596630fc61ac42b7929f298a217c43084910fda198c3358633053a1c4488584ef2aea0f1452d83e9086d1c46a028a8a87130e245538d6509d61c44398c97114d91c4655389330ca315bc52a8a5f11a21294319929d20690e26499828314d2145c328838912660a0c9b2974b14b613ac34f83ed12463384388866b02ae1324a04894c8e2315bc248863d23f618cc90a465194da0e26499828326ca296c08f8517124629a41f6888d138a295452e8389035a045c24a86511eba4bf47e045d1ac7253ac62785d08d6f06dc2154675917e1ce205bc343016d18de35589088b673d9c6ae418d868606322c2d54b275d0f8e2ad83e285c703b417144538b6630620ccc6a908a503860cc80e08a4701d456244e18d36496a25fc507159112ee35993a688cb0d04873444d8dbe1ee2208cce910e50f8e318846487633a3c67843af86a2584a1b2d5d901610b06282829b079a5d8214bc2c504660fc20a6d5b902990a0e4c6903710a60ec414b425187c651c2122c5a9012a60842cf4227aff20acc2418e431a864bf4386864510660df2096c011018e05640408311060502060ac80c7044e05645f380dd0022031c4788081056612741288be9263e20ec3f1940106d20f1409642278e222f8a0e6cf672436061a0acc011018e24cc5b4811f179e045c0ac924517c905665b48a650022031c15a85d503fa5d2c7c5822b1efd04b65e18d65179e27248854105991e2792063c011018e2f94321923111e204140968be3131a5f441038658825b23c400880c717ca041444c8be9176a0b4c5bf86e115f608bc34d862d025a2da496d879f0dd25accb818343002a02ac5f3412d818e2f9436282d9018e2f943628bb50c5a1a6c4788011020a1a8c44c8be905a62dfc3708afb045e49ac2d78b930aba12ac748844d182e0af466595eb09d61e6c3cf883d0dd25224b598c0517cd04165da8011018e2f944788d651786033c5f18899079a18b434e8011018e2f941698b7f0dc22bec1178b9317d2041437488510f3e1f9caf5867f273e12fc096936a819f0b4c1d740c7802223c406380cf01ba2f9c35f8a650c1618145d28be302730b1c7da801908924a3434f94710b52500493f843306a6096433540cf818e033c09c8be6819f26b406380cf002223c4532860b0c0a2e945f198211f6904e63048a64819f2fa45b48b9316fe033cb1a885f0f224bb2067cb7f17262da45f486b7018e18cc2ec97fb0f221eb40d040c78baa2e4c0088247048a2fa435780cf17ce5d9441d8839108a1e64913878d0f6604e45b496352bae18cc31a856502b22dfcbde932f243a5fec0cb80c703990566008823f1a122254a3a8be319da1a440b194951e5904e60ac86e70baa033c1228be72eca21143d98839244e20ec3f1879917d21abc5c98011044e34d49609479070618cc31a8637018e0a0c11f81388507073c39f8be282732dfc0cb856517ce2fa45c988ef045e57ac18f82c3026a0a0c0aa813917b25d4c05884bb17850a0e477819701424bbc8e0813c82b31754067824517ce5d9442287b31072489c41d87990d322fa436e8b9311de089c69a92c10c6618d431b828316fe5ef49978823032e0a7406380a125de0b0411795eb063e0b0c0ac85228583004491881cf17c6335c98b83430e610a0e00882c51a122f8c1609316844f00441a389e50209)))) (q (q (ReplayFast.packedGroup 6 0x216414284e70c6e2a641f587cc839b08c450a81cd140208c40ef8a1505760bd41878d0d0aa60e2441d8c5b00ba32121f2ca9b0962051c29182cb85960cd21c4c63f1a890c3e05581de85eb0aec0ef8231142a02ac6ac42bb8462077c50a862f0d320aec5de965b107620f462d8b87079e4b9c5f042bb8462285462c42318462002412385b903e108c611880dd05761a9c36e862f252108c615d85cb057608c45b98b5d0c5e1a6436e884b05761a9c0ef875706aa04b44478b90857708c431786990576037417a95e5061e2dfc27b8a4717fd0c3e34c86dd0c5e208c42e87ab2bca5ef438782fb8b2604b217ac2310576037417a89a702590bd65bf85530b2e2fea15dc6a70d9a20e4913862f0dba197c118812d0aa62ddc154c58f0b1a1c3a118c6a70dba18bc118816301ba0c3a118c62f03be04b42878a15079e462a0efca1503be34640968bd7179618fc41d87e3015e2ef20efcd650c5e1b2410795e4839b07340f38153024107360a9816301ba18bc10b85550259064ea2f886a82fb056c0fa416992ca34fa0aec2b519a63d2a0adc0310b6e08f406f4137856a0bea074d6ad03e9037e312902f0c51028e0409203035a27b2048ca9513ae06cc565408f952a275c5698acb0dba1dd2027d5730252013a02fc0510869014e2d286050ce1010605380a305723344a8b403f98761ae46a340358622003e9cd8041007e4a34a5c868b083617340078d170a0e07ba007d2b5001e00d4020803f29724a34047811f2e96037c75f8107032622740be82b52ae608ac81c403f80824ad401f89412672313c0298031026d014e020803f1282313c95a933907ca006c09b403f808200d495a805f023e02443a38d43042a00fcadc81f129d60ad4633403fa56a1b6c007805f023e02448338d43042a01043a38035039a05741ce8053007d024695a86db023e01044de84392c6e024406f405f887a00d495a869f251a1094159868d174e2d7c5d481f100be18140fe82f480a7604427c86d8808301042b083412c1a4a32020c04100a64ad494686bd1ece03a40ad95b902d1056e0298041251a03a495a86bd1ece2a9c0ad944d02d34ce406f415ba56a089a074c35f099e5904417405380824a346a8868b0b9a211a020c15b1f32010407492b502d21354a67805282d34ad43b5804101d23e64029c00f256a04b47e284f91fba045c4f481ad00a641e20adcf99008203a401a800f256a056c0b4812d1f8a13e48884169a73656ea0adc15b0db64ad434f928d2dd61af49c48215042626241af88690741024634f939b0121056e01a8f0b011e003a081d811035a276a020c0410aba056a01fc03f1ef10106ae086db001e4ad408f80351996134c118810306be5904a26816927360104109815c82d31a7ca04415ba4aa4a3209bc21301bf1b6c01a8da7073a2312048c2150166077a02fc06327222b62029c00f0db604b427c8035073a16447e28d388097533c17186968083122c4244035801e023c01a80410552003c95a80f702d2295408b8a63025a06b4942874d026500d602980df296201041238169006a1b6c007837f0096045c6d38ecf07260e747d98fa11116298c13b809114b6017c15d815b026e38fc96e8cc908ce4bf49bd42bbadbe0562048c0df0082369c01a8aa71aa20f64664885480834ad452a92b5001e00d40b48041023e045c5208da70576024471f42bb80f62972020c37f256a1b6c00780df02d21dac01a835f04620aec025804114b64e6c1c44041a73a29a43b5811706be4e741098f87046203dc02085db0bb23f0c7f38fe0857703dc9cd8aa714b6100c93682bb14e6290c3a28a788577045c27e89c11c7d0aa606f869f0aba499a0b4c0351389037e01a84ef020e003c95a80df14aa045c08f8ece81bf2ac40074035801e00d4047c4f902b1013e0988f64806b00d4be1804e80a74ad408f404f94ba297c2ab800f256a05647cc865114d901067ef876b1e8d00d652e83410d3e508c02992b5023e010401a804f08aa0f7c7dd404fa56a047c9cd928d0d16369c026804e80a7014c95a811f006a023c06f8c4f1b4d037e1a0869f2845023e02992b5023e00d404795c12aad023e0848da680a74ad408f939b00820d0401a8ff5005a006401785fd12823eec4de844680974ad452a4041a56a003c08b8a54807f045c08783ab1fad00d636d8341001e4ad434f837f07260e7408f81bb0f8200fc0208117006a358c0c083e6806b091c0a9869f26b2012c01a8123000205f41f3404ba9963c648ac816926c23d5480590e303ae1da48904035806a09c413a82772b8e43f201ac2a9006a17ca020c24702a63ecc7d0827726b20aec71f403f823e06940a981f100963de47d98fa1302209dc0208e3f030205e40b5942f011e00fc7a984d91f7600d4061806b01be3dac22384090e760194233856d0e463f743a792e90b05012e526873f022e29dc5398553167e29ec9ba9296807f07c47678eff022e0eaa007ca6127361ee436d92b5007e003c4238f672b724ce45e98b6503fa369c1c9839d1e56258c633400f97a64ad43dc805306be084c025803f023e2d940fe8d6317a2003c48e908e80a74ad43dc804b007e047c5e98b6517622f440fe860500a60fdc00787c302463de21fbd2b50b661852029c9f5000201ec56f85b31e1d00fe946868b0b9e4ad401f944d2672) (ReplayFast.packedGroup 6 0xb14a5243cb87e618b44d78959294a0b141e543f387e63594035806f00d20fdc4d08bc328aa0f34a5a43f78d3601bc03483f712f20f3423187d32b990fde035806f00d252442b587f90ff61f4c4308463079a253caeb94a5058a24421f9c06b135e26944c0856b00450fa6ae58d6500d601bc4d58973130e1a74a2a9293109618b401289ba87cb24141a180152b9658e46b283e907ca20141f9896d12f21a74425862d134a5efc12fc25f28e10fce467806b00de52443fe879f0ad601b4a5487cf12610fa6035806f00da255c4d08b7f17864a54a5443e580d601b498583e512aa26aca54893887cb4c2c949806b00de01b4a48852d291625121e5c06b12422604b1589a4875f05dc1f341d39ce63aec2ef8ea882c307fc0b088ff11d201bc49988e30d6a230a0b0c1d302c223fa10cc55f0aba21da0b0c69f043212dc6b28f0102b221ac0358069035a03ec0b0875f0fca531c471421984320ce49a988dc846323e4034806d04620ebc7358e6f0c3e175c73b423191f208c4034806d1d0e187c33743af80d217642ed8ead0c3e4332118c06f00d23ac47384219843205644648905126608c214fc5550aa621d2118c06b00d221ac46196b3106a06b43ce876102c908661a0801483a707fc47f869f1e0221ac2aa806b00d201b40d681650eb64c2c0e988c906420afc49988c283a71a7c780886b0d760ce40e996ef26a6230c2b288dd2a62238a0ffc159136506360db94b281c3058c0dc86a30ac248ec0c6862d039a058c0dc80e103fe2c841e4904501562d2a0ffc18d039a06e40708553043207fc577421982c60b6c2dc821913720d9c5848b2701560d4459286012ad908662b281630b72086411884130df62c9a118c55303fd08662a985b906ce07fe3068676831b073456d81632c7206e2019c691095e12ac256815b008a063401941b981c235940dc8bc303fe32fc1188cf483ff06e45e180e12eaa35940e685b90c5a595c10c81ff1641086630683e883ff337c16984128373038414f81b92f1e205a0dcc29f0a060f940708163039a16e40dc83670caa104c58d8c1106a200ec53841b9853e0f2c494867b0c1a140c368883b102217140f383e5108a1ecc421880b1aca06e441c878d0f32129c33f823102c607345958343184659ac0ff821907e6287c62e42198c1a058c1a8884d09260ebcb1d85752f0249e43198565034a0a7410c9231031e25b21f9cd0d05a631920ffc1631252183428186d1107621143d98843101620e43c684a70ce607fc17acb7715b600ec5d9429f975e0bd4306829e85eb0f9407081cd0b720d9c2098b1d05ea0b4c666429f9aca19da070c0e1053e0f961f282db17160b6c07a8b8c853f0f9427f82db01c2058c0e6829f2c722c2a14fc2db01c25bdc09688390fd6058c1f280e105b607341f9829f07ee2bb49428b0e87ef058c16d829f10761fd441c83e501c20c3c1fb8c0c861f516c187921887ef058c16d829f0fd60f94070928517210fce31683e501c20b6c36491330dc22fdc189811f2b390f9616d80e12dea058c0e68b0d194a3254316855307e6328c01d8c510dc20f921f9c6df01c20b6c6528c950aa618b4b7a83e58a1e5b3214fc33d2dfa0f92070c0e1053e0e2602e816281c30a7c0b181cd07120384b1c8afe81c30e2407086e107e630d451e883b0a1e269c71b86d1187a16c461c43f38dc2038431681cd0d321ab40968553147a1ba4b40865f0f1e1e7c307876c8713038431683890dc244cc09643eb89fe045c9dc438996b62dfc07085530c5a0b6c5bf86c90626047c08b8d8d2b15038614f83890c020fac5bb965b10721e3441d86010b4a1aa40b18153039a0384b1c8af081c31e6434c8349243a3d14bfd865d27d648d4254875501c10fae67a8c2318ba0d249f64389853e058c1c480ab18c2309c3e38d02871302ac67b429f8712183c1f58e8f154a058c0e68adb0c0235941f9823f00760fdc45b91ed10761f8c25288390d56073456d8699053e0af49348bb32ede04b21fbc2d319dd0fce8f6883b0fc6183c3008d650d320fcc41185bd22162a8a1f9c6dd0dc231942d88c6087d7183c300801f1aca1a6431683eb07e603d45e1863f1076208c3708a0f0b6231b21f9caaf07d618b46b28699079a0fcc53f86e919861e7c6168503243a403c69b43f38dba1b8463c889918ed0fae0b181cd07d603d41f98a4b0dbe00ec644895b1a610fce07a83cd0c5a35941f98cc30a060b4c69b40f58d5603d4278948e87e735940e68b390e3a292a1f5c62d1aca058c0e68bc307d6562c68982d316690fae36e86df07d600ec604895b1a350fae50a8b3c871335940b181cd071218b41f983cd07ee1b7c1f58add00762f021f5c62d07e60f341f543f79aca1c0498243ebae264be45bc4389839a3a3c368883b1072210c422878d10161ecc1c483eb025a5c4c5d78b6116ee07fc4b084fb17710fae1c481cd143e2b6a1c4cbbd1d1e1b4441c9227025a2d84b6c8bb0861f04d421f867c85eb18b40b181cd0d32596cb2b93171076211441e83cd03ce1e643d982f5167a30cc1a1966b18e200ec9738d1c85eb18043bd42bb868600ec64b856b035e1a4c52241ff8f320d24bfd9195243a06e40ff838284df18cc2b281a5053a48c40c7c3430abe09bc0c784d08463183455c41df89ee2654421880b0ade1b2c41c87eb25aa)) (q (ReplayFast.packedGroup 6 0x1a431694ac804720ec04a86a310761fd4035806f01820084220802312722514a488b7e8183000416d88f2812b1fd40064015802a025433a883b0fea1a8474d854700d601bcae288e8812b16a41ca86a11d3601ac034806d0a5e2c041e0809501be14cc7234095960251c4121944d0b3e500200ac8c91076005435084410047000441d879901021b843fa875d107a1a64035806f00d201b4482949111d23c04435855502ca0c7c0d283470e1a22b422888d6801b01ac037800c802b1e64035806d1186503c464400d91ba5154474400182c2233c00088ad11160304035806900da0a9400a800d04a61b9c0b287610f624cc200ac0c111fe06cc0ac400d8f021ebc9984001800221ac006816100d601bc03488e9119e04b447181b30952153a006c015120a003447f800102c221ac46488cf02b20ceca2f81b326a61d8446e87b128ee0252006c00110d604b4006806b00da517c3ad930b063e0d1c0114095a8be1d8c40795e70aca238c276979a8047005447f890528be1d8c40795e70aca238c27c979a802b00340ff816b0dba23fc035806d002a1554a2f875b0ec6489c98594a9004605b40a88095127d05460ff80150cea05420b6c69b181d025636e869f28fa0b4c9a988f90d5e025434982c528ea121c31986e92c6a18b44904095847e0252011c69f125a08fca3e82d311f21abc0118693012b5294a368533068e426c3134023a8ea025431985312c6a5a9c48740158046000443a867510fe18b40ff829f11fe1a7c037806928fa08641e684630fa2005443c40238002008c0ff416b80020cec0068151004721bc01188790f3e218a0a8c06b00da517c3ad87632616203ca5493ff12690306000886a804700040b0806b00da21bca548870802b13b4b31400d82c2233a000c8ff02c225c40ac8151119e005400088e902ea0174006890506a201ac0379491263a5e22006c06b1256247c4588911121e15ac3188022800300540ba869f0d7e0b14006816f01820004a9a8172800305d40f1816b067a01bc0348177000204ac72e816d279505de0ba81e3067a05da108d17d209a0e048a641e382d605d4162806b00de440c0f18edb201a0b9c7a841e381821a7c0ba82c50d7e54d40b78015001a05ce31084b52d4d03060b58175001a090416286bf002a054434f814300ce01ac03780c1157602d476d8e4f019a04ac7f740c182860064054954f018105be0ba856102d6003416286bf02a20cf4b8395d9065a0c049fc836c82d705440ba800d048605ac4178241067a05bc7278173279505be035806f02de4cf48048ff9044a222a0b5c175001a090c16286bf002a1a7c03395350c425a9c07385f5096900360ba82c50d7e005419e869f066a0cbc0b582e503c600347df8abb248e553411841e382ea0cf4162832f002a05ac173833500d201b40bb8001024638c20bbc177279505ae162833d066a512435f869f00de01a403691291cf254d470a816b225e102c0f18158802b05d419e801482eb233c0ba815100d601b4464890529520d3c3cc87ab07065ef410882a5036e22ea108d2a9113d078e81e912a83a70a1cb39417582ea1914b4141758d7651940ba815103a6078c382806d00d64014312806b00da16bc2db88f913063ffc2ef872b1ff5078eb8a86bb0d3e187c94b85351da5074e0ba86bb02a21a7c0e9861f2d064a5c1918ed283a705d40f183f50d761a7c034806d2bce5a0cbe38375211639e416f861b0d2d05d60a8869f03a605d49c2815100d601bc0369001052219140f241e38d3e05d60ba97b883a71aec34f806f00d201b473f8e4f03a6579c94b85370c3a4a220e9c6bb00d201bc0368e7f1c9e1a7c769829106461914a10415183c601a403781d3054e393c60281511c76393c0348343279605cc9e041d384220a9c60281e30d3e01a412f80b32e2a1224242837906560fcc0a894e12116188434b86bf0d7a0f2c47c921b07ca074a12fc211054e30140f1869f075e26fc195825f0d76579c6128aba84bf01a403690111cf601b403489bf02a238c47429247219a139412f432b83c6084415383432d060cac999826a865701a40f1806d1d120844b418e85054e30141958e7a875f08441538c0503c601a430f9683075e1afc35e837711f2260c90d83f303a605441f443f384225a0c1538c0503c601ac0348e511ca60cac72543af8c3e0eba1f4c3e507950ebe1538c050d3e113c55d802f25960eba1f2c25f00d20cac75684e51c810f2e0348ea31d3e38d42728991133a15ac4c543af84225a0c1538c0503c601ac0348e511ca60cac7258e691c910cae37a825f136e159c4d54211980a0a9c0f1974d24aa1a7c72792cb29c214dc01686970b0601a403780b3091e122c2d7821111f10a9e60281e30d3e0f2c1d786bb2e2a2aec11f82a7065626fa1d7c3cb180a078c34f806900da0ebc1f2823f137e3a1461283e9157648bc35f978487d3078c034806d08fa553c7408e570b2a05621f2c1e3180a0f2c153c2f9004a225430d82a6875f01ac034806d2b320eba1e5c1e300d201bc036823f1cfd084675982111ce10ebe11f8e4684bf254c4ce834f1269078e60281e32c72359446e88e900d601bc36f94550d361fecb6d88d683c723cc1d7825f03c50ebe1d7834300d601bcb1c801507ca0fa401283cb12de252c4b694910ad61fec43095d7121e) (q (ReplayFast.packedGroup 6 0x3449b693e7003a02740b6904a813b10c4b734099848e467430f8e9926462d5200dc151024e026c2398467027e006c8b48099227e01d414993fd01aa41bc1c0812b237a4d1c79f4099848e01e612582491d5e4c8c865401b88ee11cc0b58097013e091c03b807922e60444068973326da4c8c9f3915b0036187c85590bf08464484a1481cb0e46027404c90e2822301e423b847302d6159430f8e6702223c64095904301aa195c4c1411181c653ac1b29246813b1dcc975823506924df203cc47708e605ac2b2807907720dfc2339247013a044475083811cbe03540de979f268904461738110813b091c9b68019268901e623b847302d60ee430f809d08ce092c8a19247309a01e4733824b226a5304a1e87230e9e05cc78980e329d505ce29095472bb2400a0b5d1dd22c205ac753824b0c3e44ea0b5c24726da012430f90c5049244ea09fc151024e026c1bf847308ee1e1c09f816b261a186c8ae91b3070241820b5c4310bce0e9a09fc37f0f0e11cc0b5813f0862419c92b82e30bda368429c413f86fe1e1c23b90410f0e4c3423b905508e6418412395d902ea3fb416882eb0c3e40cc81f824b027e396c0a995ae82d70dfc239817302d605d417593d682db0e040b691b282d70dfc986843101be17b4b73838102d6495c6ee941e82e705cc21894fe82e74c34239847702e645741c091b282e70dfc986847702da57640b9817582d61b4c189417388ee401c8ab82d105d6437c30f911f035604fe04e8319272a4df42bc813f0ecd05b61c0824702da3a7c9b680490c3e42ec124913082db092c30f913082a3049c04d847308ee11b423381510c8605cc8c8816d23b505ce4c18161233505be17382f31de505b66f7861b023e32449a2416ba762012a0a8cf9f1faa3f2c7e08fd9130617542f88f8502ca4bac391943d28963ee2093c09b06fe11cc23b846d012e119c330812702a23f2c7e083b92896611c92b89831f723e1420485d5007a019439192eb02cb4bfc30f8f9482a31984239847708da05448c8881523350546123815082c3260c2038df7005e507c99c4151851a1984239847708da4a3c0b0812b1b4a418c0a8906c82c311cc236811d023e4d1479e8d810c363242093c661013611b47ea920906fe198423691a308ee47942b2847323f2119c1dc812705ce0374b29884915a615cc56541278cc211b423991f908ce11dc8f283b923460446424831281370dfc239847708da091c152809b01820444330812723223f0486191e904466094880412788e611b409386790446425c8834127824e088c8d38fd91bfa05461719345130603bca124127824e3ddc7c285f12a19049e84b89831b6e17b42f39324822304448af909722da088c870411182223e847ce8f9b086252f47d185f104463dfa088c11122a242ac8b98223107e438a088c37f0f0e037c8a5915d2082187c88f95d9261a0b8c803833722ae0c640db8b7e81bf10c492b96e7229a372c017942a8183026c239847708da11ec060916f22ea45acc2a9166818311dc236847b08ce5fbc060822301be3f6c8d490cf304a443a06fd3291f1a44549f291048183483c7f2921327ca47da04dc47708da11ec0f38229013645dcbf782ed08da11ec2339329241d026e10d822903ce026c8b68ee1045245ccc30916481371984886909723d1026617594e8812b354c56381fd188101be0fe8b6e80db18b4226406b847e20b4a5240678b523b644134045867a051c25885a908361b1c1654015a8da08fc1a383870c8100365dd89ff00f62ba2005c5d125a10006000800d10760114033889100ce003442e883b000200541bf86c90d5a1b3403583512c6a18cc00585d50bb201b40e7921b0dfd002e006883b002a000491087ab0f1e002c04d80990c762094987820305aa049c1c2406d8002003441d965b114101ae0338a151151019e006883b0002019c03686ad24421b34307861300d626ec4b483691a3101ae0008015001a20ec03686ad0d9a184c3079221211223e42d7806b10ba1eacb1a81110c6651d445a88bd06d22ce2036c001001a20ec48b863f123d019e000800d1076422447c8067113101ae03588c9001a20ec3c78001002a01b446186ad2ff61e5c3668221053a03f4454406b80de01ac036801500021a9c9968633001a1eac0d0406f801a0054483885d2c6a18cc3d5806f11e616a4a4f81cf083658b4b14809510de5ad45bf4095801a20ec000922109d6019c2fe8509126101be006883b00024c7c3078892808b1b9435588e2804716ac022400d812a008c006875d115a005400081c3039a064c03788f2812b008c3fa875d002a0dfc00080c7032600ec471830f11d101be19e940c80d319d41f8400d801a235a011c799002a01ac03688c929523d1418f890511860d1c37c400d8fa21dfc000869900de01a4036802311ba155c006809528e222f4318825308c2208c14e84910dba545c4dd40958efe079c04a88ac801b0034a3888f2801b03043fa8799002a019c03688f31186003490e8233119103063fa8799002a019c035806d11e6003435085a903da07ac14b897b119252a448283210d860ca204ac06900da3b7a011c7d1012a237200ac88b0002233c00a80092112067447c4015919e20ec00a802301820fbc479877f00d201b4456862f2b860952060c8f311ba1f4446b809580de) (ReplayFast.packedGroup 6 0x499497e82b28327141c1884177ac721cf20bac445020e54ca0b9c5a9304208fc9ee8f8f12fd05be64085fe82db0cf4102416b80aa2c020b2c5af24d6190c9cd961f30aa427a0b0d2c316b901f603e8a6082a311e4332414da9ce47ba0a2d339121505060b48427149d04fe1c78a4081eb04fc07a916301dd03d607a8021027e03bc1b8802b067a0dbc935864319a2112c3348589251e004a07ac13f0f1203d40f88121257a0d1c60d8111108a1ecc41d80dd02822e9c0a28c9b2e3e2aa20a2c11110761f8c25f8bc48283204404f90ad0b92221c52d83a914be1e0c52e40f595ca2b7456f80f515b504fea3885a70d421b1420d926b15f60b64452954b00aa075c178927e824f044441d80dd0d32208c3d386df17c103561b087a501a9044608880dd0dca1aac98f8bd682231b94a918899155503be0f8812081db0acc9bb97f881d71a8492f400180020502073c001033d038e00093cc81bf000439d40a18002028206dc001101903560009318818325d48c640bb891e162204fc4a108d5027636e896b2cb21dba04dc6f312e22f8204cca1517c1025e322825081170534ac140798496093c84e404b917215c412690a28037012c04c801b0cc211dc23980790116615404b861f0c36026c9a28247003203b4077936d0d2e35c46e0824b1b91025e30f914b048e449c48c8249264642ca045c08b231e0ffc2189861230e357c06f919e8117025c8ae9345004e006406d80ed01de03ac80b808b01370bbc08f408b9bda091c34b861d226e092c75280d12e66022c9f391c302a646cc9fb91e10ea61c94a1e4097886202740179817285501e6239809722d2119c123807900ea026c757824f2196075c926906f02563cfc07181f681370a4c03a80d127f901e61238079227d025e23b8473102a05aa00dc66508f611dc02580990aca11cc06a809f0036025c2338247053a035c073919923e247dc04d80c10f0e41ac0a8812b1e764b1c9c98ead220a49c401b80bb15264ce489e82d1276a073c3018a90813747dc8cc839d07225024835805527be10cc8e4813f258e132c04d8ead219200242c540e788f611dc02580990aca11cc06a801b048e61548d79855077211ec23b809f08ce2124073921321a608a4a3880d7022250249fc87511529044692390d30abe324cad7812123ae162c75b40e7b0aa035c92380e70abe06fc97a907d02563d22073c0d7281202ec0e781f081ab48048d0849b1bf210c4093409f9c0a61546fa4099809611cc23b847b01323f4c7f098551f910266025847301323f3412384670aca11c423986611f3a3f4411580d48133012c23b809f013219847cd409f9306012c04b85d50be2039c01c81611fbe3e1c088814500ca1c8c97592ff013d0586c2a804a8223088c11586611efd039e12398551d9e4b1c71f86611f42092c04fc61f1f2d026e9d094ea8097006c239847708da11ec04b804b1faa3f2c7ed8fc10772026c7668983013e00f47dc842f099a5eea04fcfd91b2217542f685e70be2039c7c2822302ca4bac391806508464b8c7dc409b88da11ec7ed84771f8211cc7e58fd9012e00e44c185d50be23e1492b822302ca1024972404b813611dc23691e508e647e41dc8dfb08f6482c8d1898302de611c2f685e7237e442490482231bf65764025901d05a21da430f9140813711cc23684670136027c92b840524c60eb48cd8df70bda179ca0f804a813f11dc236847b232247ac8ed809f0c3637bc02586d30621027e17582e7236a4404168861f227257640889018813711dc236809b013e46448ed930d2bb246d480c811f05a20bac30f9101227204463b4822323d1027e04d840908e611b404b842f013e466c8d391890772260c01e98470baa000c11180650e464bac97f861f2255027e233846d08e6190c0b0409b88e611dc236847b08ce37fc8d491eb02c20b8c04f85eb1182047a00dc47308ee11b423d846706fe006c04d8dff1fb646a490591eb02c20b8c04f85eb0b5e23040ba409f8d1a1a44a6782eb0bed026e00d809b08e611dc23d809f022248148f8925708ee11ec08891f108e648141bf8467048e10b40b680e3258e3adc0b990d3049e09348ba81d3228905ce1dc807729d607dca6081d703b653ba0b6c11108f60dfc7a4812b0f0e41f2088c37f08ee11ec04b82470f0e044420484310866466483591c9007a019439192eb02a24b8424b916701ae04fc9c991050ed60b449be80bb2279054623b847b01c604fe0958f3a822311cc23b847b0aca04448d0849b1bf2049e776942a822311dc23d824724ae049c756973326460442093c47b08ee495c8cc8df506fe1e1c8358077048e04ac79d80e3024e53ac263825725a23152093c2472192093c126916703a644f2088d1c9219247dc2e99510813f006c23d8fe108ee11ec7e4847330aa3f4a00dc09b08e611dc1238565024e054400d809f1f423f3430f8f970496092471f93231ef1027e04f8f9b30aa3e7204fc467048e027c23880d581aa38ecb998fb708623f4406fc42314b503562188247049e092c7ba8f9307fe06543219084813f035404cc0990c3e3e4204cc2470496092471c93231ee5006e0a8812708e611dc00d80990222027c06f914a813f187c04f411186fe1e1c108918f1ba610c404e906705e60eea04fc09f123203561dc809c813f01dc1bf8787048e))))) (q (q (q (ReplayFast.packedGroup 6 0x2404e41599d82349a04fc1590572034c34f83151b3204ac04f811d1afd056634297e71a3d04360548dd6813f3fa46c5409d8d421a7c0f882b080ff3d64411403381f62d0200ac03300fe2e245d081b7037210ac5ba801500ba27bc03f8a1100665c345d08b890ade4ffc7628805053a489c98d8e2680ff027403f403382b200ca00ac01524de00ca03fc033002a01fc1418ba680ff01fc01981d9175a04b45af809f174220645ba968700ba15744f78ba326764ffa04fc07f16be04b400a81d90066268c5d686b3173e00cc52d800f09d61a7c0868f011746027c2b595890fee1f8421f922711b21bda086c5b913de1de408381ad07be027c7758f3104560e7478a407f806601fc00acba90372074452d801503ae17545c482b5030e544c770401594b62e841bf81db0066008c0c88ba706fe1abc0eb815f03962d7c00a810d1d8e1c8200ac8d5058a0be402b89ef002a04b20e5c033004606445d3837f03ae076416881fd06a2072c16b8b75057a564c157831a83b715bc06341d18066008c52d8ba70c0a16940af803300462e9c0f381d11d8e3e920ebc0330046057c0e88ba714b6014c56c415f82be075c0ec854700664f2c1a18a1a83b300cc011836683af057c5d6873d06cd057e0af8ad90a8e00cc34f923b1421072e2d28355057e1abc0fe860507660b5c3c787930cba206c26f85e282bf151c0198023174e169452d860503965a1c9e58b89067a1fc4182815f13dd072e52d803300462e9c0e5837f021a15f20e5c0330a8e1a7c5c486f1068228420dcced500650276499803280af021c04489e5058a323ca52925302861c0a019c09d175606e404e8bab00661a64088883d03a2284438a8ec7174d00ce5d5809d0396044441d8ba706ce074401984e300ae2c6c51e8b2080af2eac01d851d271e0c5483d4033975602745d381d70396044441c92271076074456c83430a3a3d345d087f300660404aab812d2d7628f402b90a10ca9075e5d5809d022220f45d3869903a235947638714839707345d3409d975602740e581a10106044441d869903a204b44f787491739074e2b284d083972eac04e8111108a1ecc06e81a101062b640968bad13de00d45c481b31e363fac1a28b74813b02740e581a116be020c56c812d175a27bc0e181b309762dd20e5c09d171200d456c409d9756068404181a10b521a64a3881e70b9a0f145d689ef013a2e720e1c4490b360914a0041b981c22e9a0bac1750c8a548c05e41758d86070c0dc81750d7657dc0e586c302d61a94345812d01f206841178bdb16d62e543678961108621145c0880b0f66249c16689fa8397068436186a50d161b3c41d883d0fea072c3458bd10c8a246a0e5c52102d634046208cb125ce03e4560822f266e25845bf41c382ea1aec5e481c303962fb450f809683971aec53586c117e22f542d28605199e2eea0e1c6bb17aa29ac3608bf117761cf45f681bd8b4a181466741a18c8a1cf46848096832b07cc3df41758d76083a025c8b90096398c745416b874a00d439e83a482c358142ce40f1ab720022075c9f101f62eba011ce61004501f636e973a8047008c03e80eb01e251c4a96928681e301f407880eb057202b46eb40f180fa03ac078800f071a0e4436b97350d16583426485cc8283050452d407d82d603ac011807d0dc64a0c469898d206e0f6c0f7407d82d6008c03e88d3131a169c0b0407d82d61afc94684eb0046076407595970e7a0a743509471289a4b449a28307068e0a2ca7390b702a218cc2d4940105ee065434b9363078a313c6b284a31ac201f40ba81a108b62e3465a84b883432544774953282eb2e5c2d6817482d703ac011873d2f0a05aa075c0eb033f003c673413986ee015458240eb8cd6348401180eb0272500426482f707c104e609c86d3033e008c07581d90d4251c4a0082f7032a50620cfc13906165a1c011873d0cd6350c1be80f08273008c0ec873d0cd61994a6186d70d16583409c85cf1a8603c48f7944d2f0e07e4acd41398c3e2c02078c02302d503ae00e92d10b565b1a011c5a9089200d435085cf0b9a106c01180eb0dde0984730813900e6067c208897b01e214f493f86bb18fa01520cfc66b033e173a09cce610b9e03ac13085cd0cd61bbc011841b089204e40cfd241132504e66748e4481d7106c22480350272067c0d081bd0d7e4a3407581c10a2e070c013801f268a293a0e1c6a1058e49fa0dec023006a173c4d6837700aa06f401a85cd004604e40cf81a103865dfc21989b48387106c2e786a1076a25fc93a83e113521aec6a581bd8e8619aa0d0c19f0272158c9e5419fa7961734264928d006a26d2011c6a128fa06742ae802282730094b1c85cf006a5bf42e6813906161b6cb9a84330cd653f4bdf41398d7e04e4b45419d917e05ca0cac8bf1989064e240827282c30fec35e939b289617ea05ec6650e122acc383407d80fa04b205dc1111072489c7138043171d02460b08a5880df024405e406780de29aa01ace4300ce00d472183032ff20acc2418449126602ec40e833f0d42020ca3881ed0b521bc42b192fd0b56348ca0e4035844e0acc1819401086600d205dc33f1c86464c05d93e1104e0c0c8c980bb07de0e4c0c9830905ce041c28f40bba32604dc40e8e43032a3ed402a82b32ff212cc14993ab017615120cad1930e1a) (ReplayFast.packedGroup 6 0x27600a82db16d6005c0b58bef14ce184c98f8839244e20ec3f1879911ea04b4285809d13f61e2419f82b502ce00e41f786f1178a2edc6a783c72c12055441a82fd170102e600b8341056a059cabc8038813b005c1a089232af22f1401c87a1176d006e2f7801a80df29bc037915514d9014e48680148073014c04e803881370f541ee929a80cb018c00a4053802e00e4531809b17c21b74032816517ba18140298ae1247658e42a38bb309c22f02029c03914c6026c5f086dd2e06014a04cc05705f100e604c80b9017a2f7c01c80c3048e5f7c06f40c3817a2f7c05c80390186037e6568c3f1a920d4407e40c381be030c05c803900ca00942d497bf2c520c340678c01150203cc63d800281bf2f7c06180bd01be0d3c0718d4901fb233469740e381be2f7c01c8a63019e2d9c38f8bdc81bf02f45ef80b9007232b46068a8d019e518465740c3817a5f7c5a340bd97be038401cc0c3017a2f7c088883b0dba1a646b297df0072208a061c0c301722e4405e8ae117be019407180ab022221143d98839244e20ec3cc80dd02a618bc5be8bdd2132419499780430e1e18d498b81b5269a065c15080de81c71bcc5ed874100c9030e00b8a1900c902f600b80bd2c16019205ec0bd17be037408880b900ca030c0718cad18a62e3465588170575038e06180bd16fa056c032834317be0374353823f0476279206fc34f2bd60c7c161813d25de0282061c0bd17be044441c922710761e6440880dd01722f6c5c88bc1069e192414d8bb2817b2f7c0888839244e1bcc0328025017a511c5be40bd972202e65ef80b9017a0b6c40981111076204406e80652c722f0438c8bb2817b2f7c05c82db01ba01945ee80ab17821d645d940b997b651c401a97dc816b005c17e8e9a80eb0cf41628c8f065e090405a40658172026c03a8b6717c2019409689f712262f3203ac0b90d7e026c5f0812d13ee01d400a86d5179a00cc5e0406580ca2e4205cc065172204b45ef89f7036602f45be80c301722d9c0d08be11f8a1ffa061c11101ba219c4228be10f663fac1c5834713ca2b841528a62817b27dc5ef81b3017a02e406e9065013102f618b809717c2419425d80dd16cd02e6032800102c630fa032c0bd017201945ef811102d62f8436e883d198e27dc5708451176502f601a8bdb00ca2f7c0b580b91c562ecc3168126817301945ef816317b6331c5b3812d006a2b840b58be10dba27dc5d98451107a48f204fc09f06d2005204fc6dd092a07a44b5409d80462f6a032c065002a01d60318a6280cb026403289f680e3005c3784065801e144c5e0812d00662f3201ed3bd144100e667f83570c5e2cb2014c121143e07c2000c2d102c62e540008027824203bc3229523143e02f407e868b2fc5000600082d102c62fba000c039053a1994168816306a2000401380292d6a190c6a94039af0200a63d6883d24420b440b18c2e804f058c5068a3480030b443568163004e182400089d2804f058c35686cd108a1ecc01396b513f5009e35686cd108a1ecc51a81ab12790006304860700022b1a00dc9972f61005e3518175013a47ec04f80170d421a8c1ef801500e2009a00bc69f0d4614647b080290036102405c80170d421a8c7008dcd1bbe37c40618277034611dc06d87230872380c4a0822b08d201940718db900721394627811b1aed00a6351869f0052083c7014029807a027200dc09d085a006c01480751b1e04a46f24075868e005c33286330d421a7c351803d1c0638246ca81590762136c1e68d1502ea213468c403d802e199414c8e3c8053005c34f86a3007a37146ef80291bc500f600b809d085a1a7c351803d3016371c0148de4807b006c01e8e030252365201ec01b00ea005c350869f0d4600f46c48dcd09b605641d883cd1a2a023606e80e0807b00f403a81a30d061c2c34380170cca102437586a10d46030c1158277204e037c12384730c8606544c18daf0a7a16fc10f40758d46005c34f8dcf1c023824014c22b156d006e00b809d0cca10b424f80b90052006c6e78de91c123784061822b04ee50f4393878b055a216c1bf81c51b5100a6173952b27cd006e04e849f002e1994084842d093a1a0c385801b1bb637146ce8de3018608aca1e81bf003e1c9c0e283bf0f160dfc13882ac8037027405c849f002e1994084810f0812068c097803d0052373470180c3045609dc476801b01bd00a600b809d0cca127c05c86eb0d121bb434f86a3005236ac6e881bf249a0e8c0e288812a76370c327837f303248b46dd4029807a005c04e8665093e102405c86890d3e1a8c00f81311b2e4934c0c83a300520714a9d8dbd1b62193c046822300ea4ed2098c03d0346030c1158277287a037c393881f0c861a8434f86a307462a7c2b993bb0c3104be21680170d121a7c351980b1b8e37946cf801f249a60640e283a32a7636fc6da837f0c9e48b2084c42d021204c46f24109802e0bec6e68e030456007ca1e93e70e4e282c6ef40b99ec21a7c35185191ba9027e34f86a30a31027600b866a80eb005c06180b91add00a600b812f1af9005e35180170d420f7c0144071885210846f54029802e005434f86a32bc2146c013cde50846380a00bc09f00e2009c00b807500521a8ca1f97ef013a0e74b7c9345021235e40928d76813b005c03a802900e250fcbf786a12a4e)) (q (ReplayFast.packedGroup 6 0x51c4a968097013e011403780f906d22732052c55f028e03aa04fc0f928e254b403786dd025a1a6400a850b291220f404f8039014a359455184431491029600a806f0de6025c09686990956029467089c3139633544e7409f825a142ca448843101603e4364856b1982170439b8177154501be36e812d0d32027c03780b90221027e04f80f9025a1b7434c836918be140ca4480b990764c4c520409f81f251c40f3812d0aaa1a9c36e86992bca25dca0085a90a0600541e283d7149206a455140978d9202e407c888d02ee295c4e2812d01f202e434c8a5d012e29b409c809f148104e64e2812d006a29641b481b3002a142c1404097812e03e205cc02914ce05d453683d3291220f409c89c514be295c5438d650d321c5452e9471291220e4913812d0c62290405c81eb03da16a40d78a590072074c387413994ae00a4533817514da04b46b28175150e297c2818139291221143d98f1b14b200d4561413983d2330a07cc02914cd03ae19e83f9278d03861e281d88087068409c402981c200a40218120811b0a7467e4029822220ec06e808d0051022e2ae808a811b079c1478a3d025900f69888038805300a401e808d01d6010c0b180f9193e325464c8c1513c903e627180ea808703e402140eb808600a4b1c80430052023401e8b8b07de2ddc01c8163022220ec3fa8bbd176227c47158528811b00f40b58b8a807b00f4021802901c20444421884510161ecc5de812d17621c6cb1c89f0807b023498f8839244e00f4035c18d025900f65bb808d008600a41c489e5068e213c4268633246200f401c96152e5100f61628949007a23dc035404381c20374088883b1022059c0f380eb02c2076c5c5816703ce0374088883b102205840ed8175177a059c0b0804302ce079c06e8111107620440b081db005221140c782c50102069c4f8418f822221143d9812d16ee3c6c4f8404381ba044441d881103ce076c014818f025a140c08888450f662ddc8248e2f265e010cbde826f0071063e014834301ba044441d881103b6091c18b82c50102194c17a416181ba044441d816703ce05820c6c62b1761059e0b381750052048446f8111107a1a6401c9321031a2ef434c8111107a4c845bb80eb175e02045c585032091063601480990241059e01481210686063a075c009022220ec0f380dd01d605865d7828f147a2f0a075c1e700520374088883b02c20f349228bb902ea2ef40b385a501d6170c5d84167856a0cfc0888839244e063c01c80811392059a0b0c8110b8a17242d2862d248a2ee2065cbd7061e032a07cd6390051032e5008b870bc22f5a014c813005102c629e8038815702c401c40298156058c088812d107600a43708a3d019500a6055802902c6044442287b3025a07344ee8af925420d1c37c80ab02c6044409681cd00522be44ee81b30aaa210c4058b07294e2bfa055c0f92a4602aa07cc1cd031a00a460f80f916fe28f457e40f9839a00a460f816101c2044441c9227031a073434c8aeb215a004415488228157073407080dd031a204401481750c8a1b0c1b98197015612ac0f2813d130603e42d185b707860f14ac68ada831b20ec08880e082c300a407081cd1622044460f85bb1615035634c88230f4e2d12065c16301ba04840f3828f022220ec40885b9215a532456d8bb9115e1b147158777143900a607081cd005204b46b285530a92155401c89e1007b306c1e740298b7203840e681e30196035431681111086202c014803d16664ffc59540d583c618b40e68b2e8197078c31681cd165e078c0f7803901c2044442287b31086202c06e82d1062e4eb4287948527da33f40db818d019609dc0b081a30ad203520f7c0e101ba4af49d993a32759078e0708111107603740e686990f4e208c10b86df03ce00e40908c1b257a2d3c9d18b1883b718b432d4139a8e222fc09c8045808a5f7a0ecc6dd0351075e01c86df0f69042e348810a83a30f548b8409b8136082a0e5c0fb10fa13ccb4241b582a606d20dfc4a70aa20ff20dcc34100e106d6852818e82ef05dc3ca4017802e48ea0d8c01704b5042e00b810a8357005c29c4119802e04620cbc017118d065600b8c168323005c780418f802e55e20c3c017276d05ce00b851482bf005c93f4159802e445a0aac0170361053600b85ea827b005c7b14131802e0d32097c0171d3504a600b95428237005c92c410f802e1a5a084c69b0a19041608e9345095e135a07ec94913ca08fc082924f1dc503ce45f9526818300545fc80c101c711fc3b2406f813a16a436480e302ea0054288947101e601441f08e59293e4f74935863311ce312496888bf010600d40b98259061a01ba079d4010139038e04e80e328e2005c39e85a928022c0420d805526860d4c2ae80f31da23a6c96c91ee81e72c0402a97870299038e04e86c9006a58e418685a903425004a388659038631247be939706ee094402a863327ba0964071806f9abe01ba071c98f002902f6436887a813b038404e8b9516d62f441f58b81002e027405e8a190001037e06388cd17a1030e5a9971f159d02f60ba8bef16d600542888175017a20ec3f180c3178a2b9425f8bb6818702745ca809d000200542888175017a21143d98839244e20ec3f197812c6a58ecaeb829d0c6606940db85652462063c01c8bc519d6562205ed489188d) (q (ReplayFast.packedGroup 6 0xa45b5404380020e5401380430001009e50a80110002009c2d483950d8e18a4312901100a9009e50a801100520a8c0138111107a1a645db80591606289c2214059942a044441d8027002200a4151878900b6016404f405b80521a646aa807e80b3044442287b300de00a40504027800215840dc80010d9228543a08011022221143d9806f014a025c04f401180020cf4008805902e900460088001004a1172009c99704262a5c9c540118026004405c806f0d92009c3c481f1061a016ca89957080b7004c01387890d920044000830d03e202e4037805b0d2a1a3c098957080b70cf4197837b066a33b414c81471e59009e0098789000200440099785004e366c77c829d0d9200a405c8c4500de0c3478193f32eca137402e8173108a075c3d98f590c622e54bc08af2804f004400997852f8a3be4000833d017201bc01486c9065e0ccc0f8830d0d26051c00186250b0a161c04a866101a60b72009c01100020cf411f8013055e0ad415b837b0d261612009c23f2b2602dc01d817c8023044441d87f500020cf474a82c50042004405c806f00521b2402d80612a2601d42af814722c6361c1a380270aca004ca0997f080eb00a405c80010022044441d87f500b601d4030951300421b2410f957b004f044442287b30052009a03ac111108a1ecc014802100020cf474a8019005e05b410f8347004f213c0134061822221143d9883b0fea00a401082c50022000419e806f066a0cbc09a8143028e0d1c01c80bb0c66189431391cf0d2210fc589945516765c7c5c6405b867a3a54162803b047e015ca528039245e04d40a1934f0c8e494c94c86270d222c4c21f96cf28aa14ac694856b17850046000833d02a601bc01480150c26004404e81111d2a21043b88075048e00ec11f809900ae27940f3922f053a08b4030805b10ae087c8a387331d7101d6008809d058a02e4000833d01861a2c2db8d2b183a01d4008809d00420dbc0a840c38022027401080750c4a09040a8407580020cf4008809d004207c474a82c500de005430980290c66191c03a80bb068e458c981821f13620ea486a40bb822221143d980291a6a009e0618cb8802350cc000c02901762f4401480bb0022000401396b117de0444421880b005204b42b78b1f119a13dca538633068e1f543c240bb802200d400888bf000251c414b812d0002032c06a8b1f01762dea06ac63304a1032e00080dd004e02e45f986a9173604b450081b328f20d1c2aa801128020f14088883b0fea1f8c0658bd7007213dc88588850af62f2a013c1a1004d000601480d501c22dac5f7816b0001038606a80b902423d9c008806f01ce03840d08b7117e61c7c01a8b9a81cf070c00840e1817201bc3648b870fb205ac37f40d5817204847b3801100de1b2407080e703860352073c0e70072038405c801100de03ac4fe8b6d063a04b2073c0e1017232dc008806f0cea039c07589fd006a09440968b970c663b22075d08928c221144f487b3006a04b478d8b5c81cf00440708675017204847b3806f0d9203563ec80d481c304840798011017201bc0148beb16d60004a3080b51701035600180350619032605c806f16c62de4a308bc6802303bca3880e1034202e4bb288431016004407380150a1603245758adb2cea1702064c0c90172039c00a80e103425d94421880b10721fac41d80112d66035407587a70c622ee45d78501151103ae00880e7002a142c07081a101725d94421880b01d600e40ef856b0b822ec2075c6a70dba004407096af2686073c3198b1f1512302c4fa40d58a162ef4500863114660e6c09380d51796500c5cd40e7819203840d080b92eca20ec3f185a906d2173420d8b01143a0f149a18055039e0d1c3198d3513922f5c8858bca819316a405c8c8301c20684bb2883b002201bc34c841b16024d0c02a81cf068e18cc4268b7114022fcc5de8aeb03fa0322070c0b900de00a434c860917d62b9c4fe94710b520684a0081e717e603845dc40c98a5e1d2403d8d6c817302e403786c9019200241868afb132e3c12064c0c90f4502e605c82c5186e03260758afb0192190c03890830f7a04842af8dd8817302e407586c50b5e043c9358735212a10fc251811110761fd401480e71d2200e4b6780f881cf1b142d7810f24d61cd484a84a3022235940b080f5186d032612e8343024102e60758139019204b40758029017215bc5e840b982ea03ac05c40c981d604442d786c5021e128c09c81751aca00a476081611086202c41d87e301ba1754935853b294a0a8c321812d0b321244a349705019234a4685845909710326421880b0b3a166406488390fd6489c01486a711364b0414289150c761e4440080e709d1058641d87f5005200e410f90150a4d04e62d786c5021e128c088883b0fea00a474880392d9e49ac325843f01f3087c29340eb8b5e40dc57d841b019e4d0a05cc02917dd02960148b8081434264572409f80522e5204bc029012e355c84c8b48812f00a44d381b726622d4a037c06f14da068407c406f81f2025c037867501f201bcafc809680df025c18b812d013e140ca44883b1072210c3f187f5244e202c03780390ad6349455a945919824ab4a59960325de066c23a828501920282037c12d013e140ca44883d0aa203e4a38806f0dba025c34c80a51386110c4e5409f81f2) (ReplayFast.packedGroup 6 0x1e6013812680970c3403c81f51e0a4c9c4cb82690096013203cc30d038201e20cdc0eb033210cc1ec842d093e007c3db802d08a6248c1869339038a07220ccc197000205ac0144197805203acbe88d43206e065c0cd81d10bf219840cc419b81d6007c0ea82072b8d06662d393d71ca9065e075903707ba010450b4191808600340d98d6682db055c31e40eb81d604e40b680eb02720f5c02b800082db05b401440eb832201a60758069002229a2075c16d01d5064621986d5001e26d2075c16b00462faa044c17d234d020607580810ace02220c7c56f02ae5e6a066c0cd0dba063650a8060819b021c0268043025a06cc047981b0f560332050c40901410056207801482fb105400a4177883e00520bac427002905ce20c801482db182c00a416b8c2200520b0c41d0029057e206801482bb108c00a415987da00520abc4f5002905262908586828f148496540398a7e00e20a2c5410071050e2a18038826f112c01c410d8b0200e207ec149007103e60a3803881db157c01c40d98aba00e2068c0d127a5034e056810c816b008c3a040a7804605da045c54b11f5021e50a8027810e18cc04580271129022e096808b0aa60372045c061014e58fc02080bb017204b405a834f011e022c39040cf8a9a0372043c12d01ba154c05a80410176029cb1f800100c21b740478a3d010d02d6aff8060810f021c60340a78386029cafb808f00820582053c041025a02e403080e7017605dc02181b3014d023e04c80b5011d03369988028816b02ec50a806101ba18b4000812d038600940d980b9014f10ac070402581320094028c0510001009650a80610176010c07381770b521734052812d01ba0f14318804d004a033c05c8139069e029c8c98038814f423442e87e30a0a562204cc041011f013431880dc811715bc0704083942a020a043c85d068e0d3cb1a80b913ca02da03cc02d06be051201dc03b00f239f41248e8c80f301e465e408581ba156c02140698046299a033c3c90029018e0ab801480bf2e3456e810914bd015e30280288093105c00a403f823603a201dd09d1cca092c8534027847e287c57d813900762524013922f05f20adc9a7950d01fa161415585b50c4e4f2422580f92231009e013833b26a6009c50f823f0076252402b8559058a01a419d836f00824fd201dc23f15f604e4020830d152e0122013c0630b36000450f805100ce010411f8afb0272018c2cd833b04ce0a74afb8d65068e017c013803b007d009e00095f71aca023c30284e1004d00fe11f8afb0272018c2cd80010b4a0cec13382af04da0d1c020809906f657dc15e82c5007e0182031ca1f00c501b624a801480c708fc0ce80670002014403140678dba0182031cafb027200040f385a51aca04442e3405fa47e034a01fc03901f203b401f8828804f2f0c5c68775004d012603380028083010400a8063005100d61f796390092022c2208039006a017c0004049840258e419f8e43006a02d49f0881d06f9010602080490472390c415405f8d36018406e8043017201b407040518c5a0372024c041067e0ad401a826b04ce01243d4814302f901060208051056a0cfc13580852f2e057409b826700e2390c01a82fd19ae06240be95b925b216dc0ac85310bd101460538041047e01441be820080a300d415a833f00e2390c24f86670c3a08f40438d6301b206ec4238035056a0cfc0388e43093e4914020823d0cce187404380d90376358cadc885500a206940c4861f0c6602a402f83ef01de115c06e405f80a204e401c8199268a101c2bf805f01960254275836a810f0cfc04380cd010a322c1d082e905be043c0af90a90ac5059e3988014811704bc01a92c506c608dc386808b24ca1f120b1c5531145056e0ad80e082c3038405d815b80c204b405c80dd0d62154c2b796ec800300045f64143800206d2033c00100cd0036000800c807f000401f408f8002023a09cc00117e1049e00085dc82430004591411180025d5a07cc001069503d60008a3081e7000464340f180022cc2077c0011eb503b600096a281d70004b6a40e780022402070c00117a9037e0008c2881bb00045dd40d5800233e2069c0011939032e0008d048193000451140c7800228e2061c00113cd02ee0008b98817300045c240b780022dba052c001179102860008616813f00045a6409d80022c5a04bc00116b102560008d0e811300046a340818002356a03fc0011a5901d60008c6280df0004637406180022fd202dc00115e901660008a3e80ab00045a1404d80022ba2021c00113fd00a60008a6a804f000451440118c060052004c4ab007100060088a15004e0024014800117962de406481111072489c01a80c7171a18ac5df40018012000450a86c90e8100a6014811110761f8c25b8027001216a405c800128e2320c45f8a1500de1b246b280810a06020c01a82c712fa5efc087825904ae357a014c009004e00d403780b9004e00242d4800128e2320c364830d2f7e09646af40098002009c1a180110052390c15a8191001203c40ad817d19ae0224026823901da1192014c029142a2fbc008802900862dfc56680550ade31d202ac0110052315c0088b7f005231d40db8884808700a45ca8029069e037a013c043142a00a45f78043017200a45f5802700860044037802928c22e02013c043004e)))) (q (q (ReplayFast.packedGroup 6 0x3e000807700ce003c27580af0fc21fac0348001126601ec5b8406980ee04b494281a300d1019e50a800100ee04b400d8d65001e13ac011848700ce01cc316806900fa2f2a034c001004601cc4998077025a006c6b2800f09d602bc03487e32cc62802033c00112661ca4ba5802300ee04b400784eb0036047c0d1835d0ace12a4033811716c62dac1d58a551c1a2db2033c00103e201dc03a800f09d63dec7f18f890752019cbbe407b800201dc096801b1aca003c27582b32ff212443404077800224cc03b872917a501de000801b177e2ec40118bd114c204b400784eb0b4a18145a882c101f6068c4fa40758002006c28b800e80e70004096801b17a22f144fd81ad039624cc5b54069835a00cc0e58b7080cf176410e955b304e0282014ca151dd1006e0338001001e144c0398d43000201d4014800f00360c24034807307fe336405e804b0da6133426281290bf24ddc5274075800200a4184811e80e7427c034c06700d20004007801b09925a1a034c00100520c24007811f0a26006c36984c9099a13144918265012601a4098807300ea3b840a0813f131204f203ad44d0236236a039c029072e000400d800f099201c2034c0010036003c28984cd1246012c9af8a4e80cf0004007801b09925902014c04d003600a40258001001e144c00d84cd1266057c0918fb08053000400d800f0a26268c969802880b34bec015401b8002003c28989331246006c34586bb0d7a1b4c181805501b2132c2e6811f06ba07c40d08f27075215acc08405580aa030200dc001001e144c36b801b0732248c3778933067201a402c80e300c60cfc01181f1020601860338b3680b3018402c9257091600ac0a780568037000436b800f0a26248c792800100e2003c26580011266003c289811f0036015452740698ed6533c26b406782ba0662030c11900b3014402c805b23a501660ae805880a305d4028405b802a47a202cd05b1f71015e02b805902ea05748e58525202501660ba815d23a1015e432817700fd0156034800080a305dc0be91c6805302240149196809b268c0004043a5a6419c8bc817722fd00d68578225229100a60ba9190804f13e42798bc2804b067c00040218ace15ac5eb400d804600060438021017628540308029006a000401280d90012024c0428021011e038406e812d001a01b40138191257635ca000c02506d2000201ac029004a0364004802d014e0002016c07300ed00a601a8001004a285405a83690102010c026863100aa030c014809f0d62234c0c78157027220243f6802c809b2854000808101aa032c06486b1031e244c0ab880901be1fb4469802d0271010e50a80970c62025201ac001004a00d400f80a7019a2854000808106ba033c02680e101ba018400680431aea24ec4c64043942a02041ae8001027200941b493650a5e05646f98ea9004e01ea01aca15004a0384030857701ce0004053835d1c0e0332000c0510086044401a8a1500021a6c0ad4043831a000434d86dd010a208c403818d008604b49ff80e0808318b40204035804202ea014c021012e030c04e809f0ffe016a013c06d02cd008650a80250052008401a8339003749ac00d802700e100d6010805700b20214b1f809900ce01d2010c0210052009401a8c3680eb025406a80cb01be228c03a406781c2018409680b902c602da02cc9230049015e0148025006a2c52020c067275100a60208028805b056476e4029805254b40164029a8e200a2016c029004a2854a0083d701060f742d5944d11b64d0c0168b01039e191c0cb8589029602aa016c339025e00b406c402b80120162014c0010272015c0148025006a03c2014c025006a049c50a8139000216944918133010a3e92013c9d901b1009650a8027005603ccafb808f00c20294096820f004a15ac0df80dc804b00940d18027820e009c0778d65011e14641078ef11b06048438980f4804f06946b295f7142a023c0cd4025942a02ec0d48025034e2854013804d00c257dc0478d650dba208c3d58029017106a60968d652bee023c02181b3033500a684c8028834f0cf444e811083470d04076807083433dbc0918efa818f2f4c2bb8abc811305cc044407b80f6031a0ced179002a45ea099c6df01e60364097407fa03e483429291fc80df3d0c0b98f32805b00b479b9272808b1d2c0994025808a054c0124045817603b436f85612bee067406e8a1500de00ac022807f16fe12f40df407f869e0182022c04500c101be2b095f7033a00ac076806f171a01fc1a780458a8e1c846b486df0a8e212c91387210ce601120ceca15010203b2022c54724721bf4319969e8057021c50a802b008a04420cdc061025a03841078b3e82230174088407780ee050a088c0011aca083c070812d0222029488587e3142a598c0304199a04a04947b8419789124bc20cac6b11042526cb8b402b91d600aa0afcf2902be3c7c96981731e41057e0b0815f1e46419c79040eb82ea293a058c0b120c605cc83b40b182fa05d483440799d2e453c12790b4807705cc01d404b80960594075405981b202c200dd26b15f649c400d956280970f14075819703320f641e8842d0052000450a84910336386403c804b01e207c40ca86dd1ad6025402c807b012d0656042869b10621f4c06e804d07c6010a025c01f006a012c229921f0329) (q (ReplayFast.packedGroup 6 0x1d408f8002803705f40ba91e123e6149480d401780ae0512009c0ed002d000e0268055025a006c0418037008a01bc00181c71032004c011401b8036010c096806d011235940148a5500da13ac0db859d100a489caeb80768053006c021812d00da02246b2807d005200d45e3402980da0224275827d00fe1b74014973680fb021c5e98b65006b04b401a807c810f006c021812d00da02246b287cf100e1f8ca9b80f712163c9c50a8086808704b4021807700fb01f4001c09100d60784001407d80aa01f450a8bf317ae071c3e38013170d01fe50a8c3280fb28545b840438ade020c5e98a6116ca00d60fe8351006a000a00dc055142a003400d873f14da1b7403f809f149a02a40218d65088e208c858885d30220eac05096d914c1010e50a805d00fa02e4021819c8153003450a805500da0f7c02e84cd00fa02e438b409f801a01b4b1c801707be111c04f8a3b1309027e7d381231e3d01fe00d8055001a01b40f881892b7258e405e84471f4e048ca758f1e80370154006801b03e258e4054401b801a3c1410a82130166350c01893cf00350156026806d00fe022404f84cd0996015204fc079121501fe006807e806b2a5cadd8f67006901fe0268079020e033c03f8ee7017602bc3028f2880ff033c03c844504f204b40fe800303c22a5c10a8ee900fe411c04f80cc819f041c03c84ef014a3b9a03fcee904f20d4403f80fb0109033695b82952301017e2b3812c8017002c074405b80b6017a065c2e10299016e0ae805a80bf474c0b991c4801f003c02f40c9801e0772063c00f02a102460078090818b003c6c940c3801e50e2060c00f04c5028e00780a280031cbc00040bf801e1ce205ec0bf000102ee00781128173003c53740b7801e59ca05ac00f29cd02be007878481535cd400040a79cc20002052c00f138d02860078114813f003c4af409d801e254204cc00f12b9025e007928e812b003cbe24093add60002047d28d00010236369800081171afc00040898a260002042c00f171902060078b8a80ff003c4f6407d801e0dda03cc00f038101be0078b96808b003c52c4039801e2e5201bc00f16b9008e0078b72803300047a18019006e28540118a6d045207c477e40378002019c50a8019008a00e401b40458002006450a8a6d004601147a1835d1e82159c8db8605018d019e0b28000806f003c0e089511ddd006600c8036808b006401b8f43008a003c5c7822b1e2e01f477781b7142a34ea022c019142a00dc53640198002019c7a1804500de00349bf8019001e4f449a2954f02d101160ae8f2e807303b41f340298002008c0148c30806f04b401b8045001e04b401c8079006e01fc5c681b7004e1bcc8df9073069e553c5bc82c5067a0cc407c856b0292481a03fc00f171a06dc52f8d6509d6521440787b32f7a4cc45bc89e515b900de03c8039006e04b46b28505010a1e6c04081a50b42201c40787f50f66003c5c797bd00fd0216007812d00f2141401c80371aca02145c7967f0c790216282834f290a201c40787f50f6601fc31e8633011a19a203fc00f16f602144fa81c100fd021e0078ca8810b0b148818135156a03e203fc1ad01f63bba01cc347025a35943cd800f1aca2e3c5df8505256500de007812d006e0d1c6b2879b0f76041c07b86f3171e2efca42808b100e03b403f87e3144a00e201bc12d006e1414022c4f9177d00de007810701ee04b46b28079006e15ac0458599171a203c0db87b32f7a2de4162833d032a2efa01bc07905a2041c0a980f7025a359403f8037010201140078d650ade1664403880f0fc61ecca9b8b8d14be1adc0db933116f2557456e404581060d3c0db94851fe2202409d80448107003c5c74081801e238482b81b7171d00de01b810701da05ec038407f820e03b403dc17100e101e6007830b006d009e01389f2808301044e2403980725c3c0a14077942a29b201bc001298600da03ad4c3000100de007800100ee413c0e0826302a601ec74b80370046268c10a800300fa453c03a807880fb003cacb40799d2e453c13a872d048e07c403c407b801e07040c0817902fe0b3c1044077825633743b58f2280eb5b2411295c72169016605480b309020162036c6db000101ae0078b9a8083000403486dd00e65acc011806b176229845e98bd10c0a0102035c00f025a5acc035863302da389c03688611716202c0c7406b8002008c03a80330002003c09681570ade008cb5986dd00ee53142cc8347100e201444a922700d628f4625406b801e2e2c0358b7680ef003c248806d0cce2e2c14e81b32ace063a03ac00f025a01d40368b8b14ba2edc5dc92c915b501d609681570ade5acc36e8599100e203c3d9807502ce42b45db874915c901d6007869b0e7e2e543c2933115c901ce000827b00d30004033c72f0002144c36d8053801e0c2a014c62d1841009e5e1800f171a2efc50e81b3038200a40008a150046009c5e58bc5175e28f4b314029820e1b740148d7a80671abc3588bd280371004029400f8002006c0968077001e2ebc50a8bbd006627c41a080691346019c5dc86bf16c20e7c52e40698002003c03a812d00362ebc03b8a15177a23442b784a51aca0c245b081170e22225c237835906b6031406d87d70931019e36b8000801f2854033801b001a003c03d8bca801f019c007807b17dd) (ReplayFast.packedGroup 5 0xd402a8025007a0d74005800300320084051907520fe058482e40198a9213ac04584910146018c00c985f08fe4f5407181ab003e00bc00e83bd0dde01b417f85cd01a24f7c4558633133629b45268050800700d402a803d0016000c02580a300330d7483f856b00ca29b2001c025099200d426284cd00aa00f4005801906ba006c69e8765015a123493b8003040e03a416e804114d9006e1ae80b10046159c021801a803313ac21f92570032001c0588023013a12a43be817d292d006692b802924ae10fc275849100c62944011400b803200f402a800b2bb200c4037845f251500c607f8146801701542b0801900e20d0c0058031030a5ccc031810525161a442e681f100c100c62b0802500e213342638101023a060c01a80550016018c2b0808b03160d0c006818700c1002e00c8491006a00942b0803d0a921b7c275985f07fe4f54018802f095a0ef468885cd2c72002c001820d016e3b84536873f149a15ac0264019804a158401e835d007e0064266807b002d006600c80350ac200f402a8d110806498c061807704fe00ea03bd5d9028e055416497d28033009401484cd00aa02c40958018807f00d4012805524ae00a4266803f00875764022403f899a06140218c02807b009402a803d007e02ac01595d924ae01d601484cd008900fe0c98588807b47ec02c93df0056495c0558009004a015401e84cd01ca00fc0319355014a3b8403b8664807b02acaec803d00df012c527403f8056495c01a80ab2bb2002406c802500aa022c2668063001a00fcb1c80618192018202ac0c500f203043359639012d011605880eb12c900de0b580a4800300d42ea86330cca0004037951300ea042c31240018002029c31985d521f6199433180d7006a0154045808f22321bd40b7942d016a145cb1c80a52102012c03140018c66199433180d7092200d4045808f09d600dc2ea8001008a359403e9231182601fc959812c80ab00d401b85d50c66198c33280d700ca011403e9231182601fc0b78055285a021c2ec85d71f06049481940878c6642040db812c808b260c06986230b6a101a01bc04500ca00dc045800d00d2023c042808309d600e40de808080ff18cc33186f30dea47ec88c407d8c66199437980c7016a0a2495b816f0dea446201bc03705a200d2001c0cb000501de0d8800280eb0bac001406f85ca000a036c2e10005016e046800280ab0b9c0014053811600d2028d4e50cda0daa014c437005100ee04a864c803300640ba817d1e71006e00d920d02e6479a002c03b0009013698a812c8087022ca009471117e026a01ac053000500a6028805a8047020c04c8c6a8007))) (q (ReplayFast.packedGroup 4 0x2600181fa800f000c029808f09d6019c50a8bcb17ae2fcc2d28605199e2ef2002ca15001a00e40358025000602142758d65025a020cb3187e30c720202001c07300d24cd4002800b2bb2002400180b1009600640274005800a28541ae8069000e419c92b92d300ad001e0028a1506ba01a40058009000602c4003804b20fe41c42928ff28007001450a835d000601740068069004602ec057805f02b200448f940098006017450a800d00d20014005801500c602ec00880ae800b002400180d9005a005c055802b01fa260c002808908720f6421d87030bc9001600b802b1306000c05580fd0036036400e801f00524d54014802f008e002c031800327be0edc03880bf064e0012017c00d2d7500a6004800309a6016c9ef80710cca0c9430d810e803f012400b802b1306002c05595d900e9007600b81370055005e00d800b002e122c02c810d091e00740588023013a02ec0ac800123ee05d48f5401d81124e9200bca150b11002e00d80788013000c004805d00f10026346808f098602240048093142a006c00b80e3001a002c00a4017803600243468a1506ba023c2618089095e024c01492571e6e005a00dc05d000728540014019899a01bc022400380d2000a00ac35d00c6008c02f91f3002a4762005c04b00c600dc0574003825a) (q (ReplayFast.packedGroup 2 0x298452f88d1025900160038005001a019c5f54007825a000c002800d178a28545f7800b17a1001600180070dba002403380051aca04b4007810915ce2b7c005c00111a100260338053011e001c01984eb0006001409681b71aca28543f48009002600841b58eb51d890026001802700120f3431c84c113e9) (ReplayFast.packedGroup 0 0x5142a29b40338a690002000c0028a1514da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34550 : (runProg 6 (evenMask 217) (s34550,get4 s34550 0) p34550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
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
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h64 h76 h79 h84 h90 h102 h107 h112 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34550 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7337,(R u1 Z4 1)⟩,⟨(R Z938 u3 3),(R (R Z4951 u26 26) u90 90),Z7837,(R Z938 u3 3)⟩,⟨Z1814,Z5423,Z1814,Z1814⟩,⟨Z2668,Z6690,Z2668,Z2668⟩⟩,⟨⟨Z270,Z4100,(R Z7488 u116 116),Z270⟩,⟨(R u7 Z1146 7),(R Z5107 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z5571 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2948 57),Z6977,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z484,(R (R Z4308 u26 26) u90 90),Z7613,Z484⟩,⟨Z1390,(R Z5228 u112 112),Z1390,Z1390⟩,⟨Z2253,(R (R Z5732 u102 102) u112 112),Z2253,Z2253⟩,⟨Z3255,(R Z7093 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z693,Z4567,(R Z7738 u28 28),Z693⟩,⟨Z1614,(R (R Z5334 u26 26) u90 90),Z1614,Z1614⟩,⟨Z2441,Z6150,Z2441,Z2441⟩,⟨Z3531,(R Z7217 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3800,Z7398,(R u65 Z25 65)⟩,⟨Z977,(R Z5006 u102 102),Z977,Z977⟩,⟨(R u4 Z1833 4),(R Z5454 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2764 117),Z6895,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4167 u84 84),(R Z7510 u116 116),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1184,(R Z5133 u84 84),Z1184,Z1184⟩,⟨(R (R Z2078 u102 102) u112 112),Z5616,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7005,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4347,Z7639,(R u12 Z547 12)⟩,⟨(R Z1472 u30 30),(R Z5251 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z5769 u112 112),Z2295,Z2295⟩,⟨Z3341,(R Z7130 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R Z4623 u112 112),(R Z7758 u28 28),(R u7 Z723 7)⟩,⟨(R Z1656 u128 128),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2480 u64 64),Z6326,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3609,Z7244,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,Z7437,(R u1 Z41 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1893,(R Z5488 u112 112),Z1893,Z1893⟩,⟨(R Z2851 u53 53),Z6916,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4254 u26 26) u90 90),Z7536,(R u7 (R u4 Z339 4) 7)⟩,⟨(R u57 Z1253 57),(R (R Z5163 u84 84) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2162,(R Z5657 u102 102),Z2162,Z2162⟩,⟨(R u121 Z3055 121),Z7038,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z625,Z4400,Z7678,Z625⟩,⟨(R u126 Z1542 126),(R Z5279 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2345 u125 125),(R Z5806 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,Z7164,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),Z4730,(R Z7792 u116 116),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨(R u65 Z1704 65),(R (R Z5374 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2581,Z6466,Z2581,Z2581⟩,⟨Z3649,Z7273,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3885,Z7468,(R u4 Z160 4)⟩,⟨Z1113,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z1113,Z1113⟩,⟨Z1948,(R Z5537 u102 102),Z1948,Z1948⟩,⟨(R u120 Z2914 120),Z6948,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4278 u26 26) u90 90) u107 107),Z7583,(R u1 Z398 1)⟩,⟨Z1369,(R (R Z5200 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2204,(R Z5691 u112 112),Z2204,Z2204⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7069,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z674,Z4484,Z7714,Z674⟩,⟨Z1579,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1579,Z1579⟩,⟨(R u126 Z2393 126),Z6029,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z7198,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z853 65),(R Z4926 u102 102),(R Z7821 u116 116),(R u65 Z853 65)⟩,⟨(R Z1760 u102 102),(R (R Z5396 u26 26) u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2635,Z6590,Z2635,Z2635⟩,⟨Z3707,Z7289,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,Z7347,(R u1 Z12 1)⟩,⟨(R Z943 u3 3),Z4979,(R Z7844 u116 116),(R Z943 u3 3)⟩,⟨Z1818,Z5433,Z1818,Z1818⟩,⟨Z2675,(R Z6702 u116 116),Z2675,Z2675⟩⟩,⟨⟨Z290,(R (R (R Z4126 u26 26) u84 84) u90 90),Z7492,Z290⟩,⟨(R u71 Z1161 71),(R Z5115 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z5589 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6981,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4316,Z7623,(R (R Z490 u76 76) u90 90)⟩,⟨Z1427,Z5235,Z1427,Z1427⟩,⟨(R u12 Z2258 12),(R Z5741 u102 102),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7098,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z701,(R Z4590 u107 107),(R Z7743 u28 28),Z701⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5340 u26 26) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z6190,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3547,Z7224,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7408,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5019,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R Z5462 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6899 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4187 u84 84),Z7516,(R u71 Z322 71)⟩,⟨Z1203,(R (R Z5142 u84 84) u102 102),Z1203,Z1203⟩,⟨(R u57 Z2095 57),(R Z5624 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z7019,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4366,(R Z7646 u28 28),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1484,(R Z5258 u102 102),Z1484,Z1484⟩,⟨Z2318,Z5778,Z2318,Z2318⟩,⟨Z3359,(R (R Z7135 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z768,Z4646,(R Z7762 u28 28),Z768⟩,⟨(R u1 Z1663 1),(R (R Z5358 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6338,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3614,(R Z7250 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z7445 u28 28),(R u65 Z67 65)⟩,⟨Z1077,(R Z5063 u84 84),Z1077,Z1077⟩,⟨(R u117 Z1909 117),Z5502,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6922 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4259 u26 26) u90 90),Z7551,(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R (R Z5173 u84 84) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,(R Z5665 u112 112),Z2173,Z2173⟩,⟨Z3071,(R Z7043 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z644,Z4422,(R Z7688 u28 28),Z644⟩,⟨Z1554,(R Z5292 u112 112),Z1554,Z1554⟩,⟨(R u62 Z2351 62),(R Z5817 u112 112),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,Z7169,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),(R Z4909 u84 84),Z7802,(R u1 Z814 1)⟩,⟨Z1724,(R (R Z5380 u26 26) u90 90),Z1724,Z1724⟩,⟨Z2586,Z6506,Z2586,Z2586⟩,⟨Z3663,Z7277,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4058 u26 26) u90 90),(R Z7472 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),(R Z5544 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6957 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4283 u26 26) u90 90),(R Z7588 u28 28),(R u65 Z422 65)⟩,⟨Z1374,(R (R Z5206 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2212,(R Z5709 u102 102),Z2212,Z2212⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7073,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z679,Z4511,Z7719,Z679⟩,⟨Z1584,(R (R (R Z5320 u26 26) u90 90) u112 112),Z1584,Z1584⟩,⟨Z2403,Z6043,Z2403,Z2403⟩,⟨Z3501,Z7202,Z3501,Z3501⟩⟩,⟨⟨Z877,(R (R Z4937 u26 26) u90 90),(R Z7825 u116 116),Z877⟩,⟨Z1765,(R (R (R Z5402 u26 26) u90 90) u112 112),Z1765,Z1765⟩,⟨Z2652,Z6618,Z2652,Z2652⟩,⟨Z3715,Z7294,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,Z7367,(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R Z4991 u102 102),(R Z7849 u116 116),(R Z966 u84 84)⟩,⟨Z1823,(R Z5443 u102 102),Z1823,Z1823⟩,⟨Z2682,Z6887,Z2682,Z2682⟩⟩,⟨⟨(R Z297 u102 102),(R Z4131 u84 84),Z7498,(R Z297 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5121 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z5593,Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R Z6990 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z497 12),Z4331,Z7627,(R u12 Z497 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5240 u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2262 12),(R (R Z5754 u107 107) u112 112),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3319,Z7107,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4595 u107 107) u112 112),(R Z7749 u28 28),(R u7 Z707 7)⟩,⟨Z1637,(R (R Z5344 u26 26) u90 90),Z1637,Z1637⟩,⟨Z2459,Z6214,Z2459,Z2459⟩,⟨Z3575,Z7231,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨Z1044,(R Z5027 u107 107),Z1044,Z1044⟩,⟨Z1849,Z5467,Z1849,Z1849⟩,⟨(R u62 Z2792 62),Z6905,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4195,(R Z7523 u28 28),(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),(R (R Z5150 u84 84) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2126 121),(R Z5632 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z7025 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4383,Z7653,(R u12 (R u4 Z564 4) 12)⟩,⟨(R Z1496 u125 125),(R Z5266 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2326,(R Z5791 u107 107),Z2326,Z2326⟩,⟨Z3376,(R Z7150 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z773,(R Z4654 u112 112),(R (R Z7766 u28 28) u116 116),Z773⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6406,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,(R (R Z7255 u28 28) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R Z7449 u28 28),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R Z5071 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1925,(R Z5512 u107 107),Z1925,Z1925⟩,⟨(R u120 Z2859 120),Z6929,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4264 u26 26) u90 90),Z7561,(R u71 Z364 71)⟩,⟨Z1341,(R Z5186 u84 84),Z1341,Z1341⟩,⟨Z2183,(R (R Z5673 u107 107) u112 112),Z2183,Z2183⟩,⟨(R (R Z3097 u28 28) u64 64),Z7050,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4434 u107 107),(R Z7693 u28 28),(R Z651 u79 79)⟩,⟨Z1560,Z5301,Z1560,Z1560⟩,⟨(R u62 Z2360 62),Z5837,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z7182,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4914 u84 84) u112 112),Z7809,(R u1 Z827 1)⟩,⟨Z1740,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1740,Z1740⟩,⟨(R Z2611 u118 118),(R Z6526 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3672,(R Z7281 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4071,(R Z7477 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5089 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5550,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6965,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4288 u26 26) u90 90) u112 112),(R Z7592 u28 28),(R u65 Z430 65)⟩,⟨Z1378,(R Z5211 u102 102),Z1378,Z1378⟩,⟨Z2245,(R Z5715 u102 102),Z2245,Z2245⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7078,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z684,(R Z4532 u102 102),Z7727,Z684⟩,⟨Z1592,(R (R Z5326 u26 26) u90 90),Z1592,Z1592⟩,⟨Z2408,Z6074,Z2408,Z2408⟩,⟨Z3512,Z7207,Z3512,Z3512⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4941 u26 26) u90 90) u102 102),Z7829,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1788 u3 3),(R (R Z5410 u26 26) u90 90),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2658,Z6638,Z2658,Z2658⟩,⟨Z3724,Z7302,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,Z7378,(R u65 Z21 65)⟩,⟨Z971,Z5000,Z971,Z971⟩,⟨(R u4 Z1828 4),(R Z5447 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2692 u56 56),(R Z6891 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4150 u84 84),(R Z7502 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5128 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),(R (R Z5601 u102 102) u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6997 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4336 u107 107),Z7631,(R Z519 u3 3)⟩,⟨Z1461,Z5246,Z1461,Z1461⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z5762,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3328,Z7124,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R Z4614 u107 107),(R Z7753 u28 28),(R u7 Z716 7)⟩,⟨Z1644,(R (R Z5350 u26 26) u90 90),Z1644,Z1644⟩,⟨(R Z2475 u64 64),(R Z6310 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3591,Z7235,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,Z7420,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5040 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5476 u107 107),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6910,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4220 u107 107),(R (R Z7529 u28 28) u116 116),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u120 Z1228 120),(R Z5156 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2157,Z5642,Z2157,Z2157⟩,⟨(R u57 Z3034 57),(R Z7034 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z609,Z4391,Z7668,Z609⟩,⟨(R u126 Z1530 126),(R Z5270 u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R (R Z5800 u107 107) u112 112),Z2336,Z2336⟩,⟨Z3384,(R Z7156 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z778,(R Z4672 u112 112),(R Z7780 u116 116),Z778⟩,⟨(R u65 Z1698 65),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6434,Z2560,Z2560⟩,⟨Z3642,Z7267,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3880,Z7461,(R u12 (R u4 Z156 4) 12)⟩,⟨Z1103,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1103,Z1103⟩,⟨Z1936,(R Z5523 u107 107),Z1936,Z1936⟩,⟨(R u117 Z2864 117),Z6935,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4272 u26 26) u90 90) u102 102),(R Z7566 u116 116),(R Z386 u68 68)⟩,⟨(R Z1364 u28 28),(R (R Z5196 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2188,Z5685,Z2188,Z2188⟩,⟨(R Z3120 u128 128),Z7061,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z656,Z4447,Z7701,Z656⟩,⟨Z1571,Z5312,Z1571,Z1571⟩,⟨(R u62 Z2367 62),(R Z5846 u112 112),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3449,(R Z7192 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z845 65),(R Z4920 u84 84),(R Z7815 u116 116),(R u65 Z845 65)⟩,⟨Z1753,(R (R (R Z5390 u26 26) u90 90) u112 112),Z1753,Z1753⟩,⟨Z2620,(R (R Z6563 u28 28) u116 116),Z2620,Z2620⟩,⟨Z3690,(R Z7285 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,(R Z4087 u107 107),Z7483,Z247⟩,⟨(R u7 Z1139 7),(R Z5097 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R Z5558 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),(R Z6972 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4295 u26 26) u90 90),(R Z7596 u28 28),(R u12 Z444 12)⟩,⟨Z1385,Z5222,Z1385,Z1385⟩,⟨(R u12 Z2249 12),(R (R Z5723 u102 102) u107 107),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3233 u64 64),Z7084,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z689,Z4559,(R Z7733 u28 28),Z689⟩,⟨(R Z1603 u79 79),(R (R Z5330 u26 26) u90 90),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2415,Z6110,Z2415,Z2415⟩,⟨Z3522,Z7211,Z3522,Z3522⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4945 u26 26) u90 90) u112 112),Z7833,(R (R Z916 u84 84) u90 90)⟩,⟨Z1794,Z5419,Z1794,Z1794⟩,⟨(R Z2662 u116 116),Z6670,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3738,Z7314,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,Z7339,(R u1 Z5 1)⟩,⟨(R Z940 u3 3),Z4960,(R Z7838 u116 116),(R Z940 u3 3)⟩,⟨(R Z1815 u107 107),(R Z5424 u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2669,(R Z6694 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z271,Z4104,Z7489,Z271⟩,⟨(R u7 Z1148 7),(R Z5110 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z5576,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z6978,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4310 u26 26) u90 90),Z7615,(R (R Z487 u76 76) u90 90)⟩,⟨Z1391,Z5229,Z1391,Z1391⟩,⟨Z2254,(R (R Z5733 u102 102) u112 112),Z2254,Z2254⟩,⟨Z3256,Z7095,Z3256,Z3256⟩⟩,⟨⟨Z695,Z4568,(R (R Z7739 u28 28) u116 116),Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5335 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6155,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3534,Z7220,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,Z7402,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5010 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R (R Z5455 u102 102) u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6896,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4170 u84 84),(R Z7512 u28 28),(R u71 Z318 71)⟩,⟨Z1187,(R (R Z5138 u84 84) u102 102),Z1187,Z1187⟩,⟨Z2083,(R Z5617 u107 107),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7006,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4348,(R Z7641 u116 116),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1475,Z5252,Z1475,Z1475⟩,⟨Z2299,(R Z5772 u112 112),Z2299,Z2299⟩,⟨Z3351,(R Z7132 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z4624 u112 112),(R Z7759 u28 28),(R u7 Z725 7)⟩,⟨(R Z1657 u128 128),(R (R Z5355 u26 26) u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2507,Z6329,Z2507,Z2507⟩,⟨Z3610,(R Z7246 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,Z7440,(R u1 Z42 1)⟩,⟨(R u117 Z1067 117),(R Z5058 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1894 u53 53),(R Z5493 u112 112),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6918,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4255 u26 26) u90 90),Z7547,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u57 Z1254 57),(R Z5166 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2163,(R Z5661 u102 102),Z2163,Z2163⟩,⟨(R u121 Z3057 121),Z7039,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z631,Z4416,(R Z7683 u116 116),Z631⟩,⟨(R u126 Z1546 126),(R Z5283 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2346 u125 125),(R Z5809 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,(R Z7165 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R Z4904 u84 84),Z7797,(R (R Z808 u79 79) u112 112)⟩,⟨Z1706,(R (R (R Z5375 u26 26) u90 90) u112 112),Z1706,Z1706⟩,⟨Z2582,(R Z6486 u116 116),Z2582,Z2582⟩,⟨Z3651,Z7274,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3886,Z7469,(R u12 (R u4 Z161 4) 12)⟩,⟨Z1114,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1114,Z1114⟩,⟨Z1949,(R Z5540 u102 102),Z1949,Z1949⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z6949 u28 28),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4279 u26 26) u90 90) u107 107),Z7584,(R u65 Z415 65)⟩,⟨Z1370,(R (R (R Z5201 u26 26) u90 90) u112 112),Z1370,Z1370⟩,⟨Z2206,Z5693,Z2206,Z2206⟩,⟨(R u62 Z3181 62),Z7070,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4486 u112 112),Z7715,(R Z675 u30 30)⟩,⟨Z1580,(R (R Z5317 u26 26) u90 90),Z1580,Z1580⟩,⟨(R (R Z2396 u102 102) u112 112),Z6030,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3458,Z7199,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),(R Z4930 u112 112),Z7822,(R u65 Z854 65)⟩,⟨(R Z1761 u102 102),(R (R (R Z5397 u26 26) u90 90) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2637,(R Z6594 u116 116),Z2637,Z2637⟩,⟨Z3708,(R Z7290 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z7349,(R u1 Z13 1)⟩,⟨Z958,(R Z4982 u107 107),Z7845,Z958⟩,⟨Z1819,(R Z5434 u107 107),Z1819,Z1819⟩,⟨Z2676,Z6884,Z2676,Z2676⟩⟩,⟨⟨Z294,(R (R (R Z4127 u26 26) u84 84) u90 90),Z7494,Z294⟩,⟨(R u71 Z1163 71),(R Z5117 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z5590,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R Z6982 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4318,Z7624,(R Z491 u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5236 u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2259,(R Z5742 u102 102),Z2259,Z2259⟩,⟨(R (R Z3260 u125 125) u128 128),Z7103,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z702,(R Z4591 u107 107),(R Z7744 u28 28),Z702⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5341 u26 26) u90 90) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6194 u28 28),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3550,(R Z7225 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R Z7409 u116 116),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5020,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1839,(R Z5463 u102 102),Z1839,Z1839⟩,⟨(R (R u117 Z2771 117) u125 125),Z6900,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4190 u26 26) u90 90),Z7518,(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R (R Z5143 u84 84) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2115 121),(R Z5625 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z7020 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4367,(R Z7647 u28 28),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1485,(R (R Z5259 u102 102) u107 107),Z1485,Z1485⟩,⟨Z2319,Z5782,Z2319,Z2319⟩,⟨Z3372,Z7141,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z770 12),Z4647,(R Z7763 u28 28),(R u12 Z770 12)⟩,⟨(R u1 Z1666 1),(R (R Z5361 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6342 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7252 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R Z7446 u28 28),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5064 u84 84) u107 107),Z1079,Z1079⟩,⟨(R u117 Z1911 117),Z5508,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2856 120),Z6923,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4260 u26 26) u90 90),Z7553,(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R (R Z5176 u84 84) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z5666,Z2175,Z2175⟩,⟨(R Z3092 u64 64),Z7044,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4427 u102 102),(R Z7690 u28 28),(R Z646 u79 79)⟩,⟨Z1555,(R Z5293 u112 112),Z1555,Z1555⟩,⟨(R u62 Z2354 62),Z5823,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3434,(R Z7170 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4910 u84 84) u102 102),Z7803,(R u1 Z817 1)⟩,⟨Z1726,(R (R Z5381 u26 26) u90 90),Z1726,Z1726⟩,⟨Z2596,Z6510,Z2596,Z2596⟩,⟨Z3665,Z7278,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4059 u26 26) u90 90),Z7473,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),Z5545,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6959,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4284 u26 26) u90 90),(R Z7589 u28 28),(R u65 Z424 65)⟩,⟨Z1375,(R (R Z5207 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2242,(R (R Z5710 u102 102) u112 112),Z2242,Z2242⟩,⟨(R u126 Z3205 126),Z7074,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z680,(R (R Z4520 u102 102) u107 107),Z7722,Z680⟩,⟨Z1586,(R (R Z5321 u26 26) u90 90),Z1586,Z1586⟩,⟨Z2404,Z6047,Z2404,Z2404⟩,⟨Z3503,Z7203,Z3503,Z3503⟩⟩,⟨⟨Z897,(R (R Z4938 u26 26) u90 90),Z7826,Z897⟩,⟨Z1767,(R (R Z5403 u26 26) u90 90),Z1767,Z1767⟩,⟨Z2655,(R Z6622 u116 116),Z2655,Z2655⟩,⟨Z3716,Z7296,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3778,Z7372,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z967 u84 84),(R Z4995 u112 112),(R Z7851 u116 116),(R Z967 u84 84)⟩,⟨Z1824,Z5444,Z1824,Z1824⟩,⟨Z2686,Z6888,Z2686,Z2686⟩⟩,⟨⟨(R Z298 u102 102),(R Z4135 u84 84),(R Z7499 u116 116),(R Z298 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5122 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,Z5597,Z2035,Z2035⟩,⟨(R u121 Z2962 121),(R Z6992 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4332,(R Z7628 u116 116),(R u12 Z499 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5241,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2282,(R Z5756 u107 107),Z2282,Z2282⟩,⟨Z3322,Z7114,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4596 u107 107) u112 112),(R Z7750 u28 28),(R u7 Z710 7)⟩,⟨Z1638,(R (R (R Z5345 u26 26) u90 90) u112 112),Z1638,Z1638⟩,⟨Z2461,Z6219,Z2461,Z2461⟩,⟨Z3577,Z7232,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7416,(R u65 Z34 65)⟩,⟨(R Z1046 u53 53),Z5030,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1855,Z5472,Z1855,Z1855⟩,⟨Z2825,Z6906,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4200,(R Z7524 u28 28),(R u71 Z332 71)⟩,⟨Z1222,(R Z5151 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z5633 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z7026,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4384,Z7656,(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1497 u125 125),(R Z5267 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2330,(R Z5795 u107 107),Z2330,Z2330⟩,⟨Z3378,Z7153,Z3378,Z3378⟩⟩,⟨⟨Z774,(R Z4667 u112 112),Z7776,Z774⟩,⟨(R u65 Z1692 65),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6410 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,Z7261,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R Z7450 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5072 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1928,Z5513,Z1928,Z1928⟩,⟨(R u120 Z2860 120),Z6931,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4266 u26 26) u90 90),Z7563,(R u71 Z368 71)⟩,⟨Z1358,(R Z5192 u84 84),Z1358,Z1358⟩,⟨Z2185,(R Z5675 u107 107),Z2185,Z2185⟩,⟨Z3107,(R Z7051 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z652,(R Z4435 u107 107),(R Z7694 u28 28),Z652⟩,⟨Z1563,Z5302,Z1563,Z1563⟩,⟨(R u62 Z2362 62),(R Z5838 u112 112),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,Z7184,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z830 1),(R Z4915 u84 84),(R Z7810 u116 116),(R u1 Z830 1)⟩,⟨Z1741,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1741,Z1741⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6546 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3675,Z7282,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4076,Z7479,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5091 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R (R Z5552 u107 107) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6968,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4291 u26 26) u90 90),(R Z7593 u28 28),(R u65 Z431 65)⟩,⟨Z1379,Z5216,Z1379,Z1379⟩,⟨(R u12 Z2246 12),(R Z5716 u102 102),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3211,Z7079,Z3211,Z3211⟩⟩,⟨⟨Z685,(R Z4551 u102 102),(R Z7728 u116 116),Z685⟩,⟨Z1597,(R (R Z5327 u26 26) u90 90),Z1597,Z1597⟩,⟨Z2409,Z6081,Z2409,Z2409⟩,⟨Z3517,Z7208,Z3517,Z3517⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4942 u26 26) u90 90),(R Z7830 u116 116),(R Z913 u84 84)⟩,⟨(R Z1790 u3 3),(R (R Z5411 u26 26) u90 90),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2659,Z6641,Z2659,Z2659⟩,⟨Z3733,(R Z7305 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7381 u116 116),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z5001,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1829,Z5448,Z1829,Z1829⟩,⟨(R u117 Z2757 117),Z6892,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4154 u84 84) u107 107),Z7503,(R u7 Z310 7)⟩,⟨Z1177,(R (R Z5129 u84 84) u107 107),Z1177,Z1177⟩,⟨(R Z2055 u56 56),(R Z5602 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6998 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4340,(R Z7632 u116 116),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1469 u30 30),(R Z5247 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5763,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3333,(R Z7126 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),(R Z4618 u107 107),(R Z7754 u28 28),(R u7 Z719 7)⟩,⟨Z1646,(R (R Z5351 u26 26) u90 90),Z1646,Z1646⟩,⟨Z2476,(R Z6311 u28 28),Z2476,Z2476⟩,⟨Z3593,Z7241,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R Z7421 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1054,(R Z5041 u112 112),Z1054,Z1054⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z5479 u107 107),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6911,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4227 u112 112),Z7532,(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5158 u84 84) u107 107) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2159,(R Z5653 u102 102),Z2159,Z2159⟩,⟨(R u121 Z3045 121),Z7035,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z620,Z4392,Z7669,Z620⟩,⟨(R u126 Z1535 126),Z5271,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,(R (R Z5801 u107 107) u112 112),Z2339,Z2339⟩,⟨Z3385,Z7157,Z3385,Z3385⟩⟩,⟨⟨Z798,Z4691,Z7781,Z798⟩,⟨(R u65 Z1700 65),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2563,(R Z6442 u116 116),Z2563,Z2563⟩,⟨Z3644,Z7268,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,Z7463,(R u4 Z157 4)⟩,⟨Z1105,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1105,Z1105⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨(R u117 Z2865 117),Z6939,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z387,(R (R Z4274 u26 26) u90 90),(R Z7568 u28 28),Z387⟩,⟨(R Z1365 u28 28),(R (R (R Z5197 u26 26) u90 90) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,Z5686,Z2196,Z2196⟩,⟨(R (R Z3123 u116 116) u128 128),Z7062,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z657,Z4462,Z7708,Z657⟩,⟨Z1572,(R (R Z5313 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u62 Z2368 62),(R Z5852 u112 112),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3451,Z7193,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4921 u26 26) u90 90),Z7818,(R u65 Z847 65)⟩,⟨Z1754,(R (R Z5391 u26 26) u90 90),Z1754,Z1754⟩,⟨Z2623,Z6570,Z2623,Z2623⟩,⟨Z3691,Z7286,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z267,(R Z4088 u107 107),(R Z7484 u116 116),Z267⟩,⟨(R u7 Z1141 7),(R Z5101 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z5561,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6973,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4296 u26 26) u90 90),Z7598,(R u12 Z453 12)⟩,⟨Z1386,Z5223,Z1386,Z1386⟩,⟨Z2250,(R (R Z5724 u102 102) u107 107),Z2250,Z2250⟩,⟨(R Z3234 u64 64),(R Z7085 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z690,Z4560,(R Z7734 u28 28),Z690⟩,⟨(R Z1604 u79 79),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2423,Z6111,Z2423,Z2423⟩,⟨Z3524,Z7212,Z3524,Z3524⟩⟩,⟨⟨Z919,(R (R Z4946 u26 26) u90 90),Z7834,Z919⟩,⟨Z1797,(R Z5420 u102 102),Z1797,Z1797⟩,⟨(R Z2663 u116 116),Z6674,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,Z7320,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,Z7342,(R u1 Z6 1)⟩,⟨(R Z941 u3 3),Z4973,Z7839,(R Z941 u3 3)⟩,⟨(R Z1816 u107 107),Z5425,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2670,Z6698,Z2670,Z2670⟩⟩,⟨⟨Z285,Z4114,Z7490,Z285⟩,⟨(R u7 Z1149 7),(R Z5113 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z5580,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z6979,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4311 u26 26) u90 90),Z7617,(R Z488 u76 76)⟩,⟨Z1392,Z5230,Z1392,Z1392⟩,⟨(R u12 Z2255 12),(R (R Z5736 u102 102) u112 112),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3257,Z7096,Z3257,Z3257⟩⟩,⟨⟨Z699,Z4570,(R Z7741 u28 28),Z699⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5338 u26 26) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z6173,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3545,Z7222,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,Z7403,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z5014 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z5458 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6897,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4182 u84 84),Z7513,(R u71 Z319 71)⟩,⟨Z1193,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1193,Z1193⟩,⟨(R u57 Z2086 57),(R (R Z5618 u107 107) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z7016,Z3018,Z3018⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z4350,(R Z7643 u28 28),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1479,Z5253,Z1479,Z1479⟩,⟨Z2310,(R Z5773 u112 112),Z2310,Z2310⟩,⟨Z3353,(R Z7133 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z758,Z4627,(R Z7760 u28 28),Z758⟩,⟨(R Z1658 u128 128),(R (R (R Z5356 u26 26) u90 90) u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2509 57),Z6330,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7248 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7442 u116 116),(R u1 Z44 1)⟩,⟨Z1070,(R Z5061 u84 84),Z1070,Z1070⟩,⟨(R Z1895 u53 53),Z5494,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6919,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4256 u26 26) u90 90),Z7548,(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 Z1274 121),(R Z5171 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,(R Z5662 u102 102),Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z7040,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,Z4419,Z7684,Z632⟩,⟨(R Z1547 u90 90),(R Z5284 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2347 u125 125),(R Z5810 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,Z7167,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z4905 u26 26) u84 84) u90 90),Z7798,(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨Z1712,(R (R Z5376 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2584,Z6498,Z2584,Z2584⟩,⟨Z3656,Z7275,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z3911 u26 26) u90 90),Z7470,(R u4 (R Z164 u3 3) 4)⟩,⟨Z1119,(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112),Z1119,Z1119⟩,⟨Z1950,(R Z5541 u102 102),Z1950,Z1950⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6952,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4280 u26 26) u90 90) u107 107),Z7585,(R u65 Z418 65)⟩,⟨Z1372,(R (R Z5202 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2207,Z5700,Z2207,Z2207⟩,⟨(R u62 Z3182 62),Z7071,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z676 u30 30),Z4494,(R Z7716 u116 116),(R Z676 u30 30)⟩,⟨Z1581,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1581,Z1581⟩,⟨Z2401,Z6031,Z2401,Z2401⟩,⟨Z3498,(R Z7200 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z856 65),Z4931,Z7823,(R u65 Z856 65)⟩,⟨(R Z1763 u102 102),(R (R (R Z5398 u26 26) u90 90) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2638,Z6614,Z2638,Z2638⟩,⟨Z3710,(R Z7292 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R Z7356 u28 28),(R u1 Z14 1)⟩,⟨Z961,Z4986,(R Z7846 u116 116),Z961⟩,⟨Z1821,Z5435,Z1821,Z1821⟩,⟨Z2680,Z6885,Z2680,Z2680⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7496,(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5119 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z5591 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6985,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4322,(R Z7625 u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5238 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2260 12),(R Z5746 u102 102),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7104,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z703,(R Z4592 u107 107),(R (R Z7746 u28 28) u116 116),Z703⟩,⟨Z1634,(R (R Z5342 u26 26) u90 90),Z1634,Z1634⟩,⟨Z2455,(R Z6195 u28 28),Z2455,Z2455⟩,⟨Z3572,Z7226,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,Z7410,(R u65 Z31 65)⟩,⟨(R Z992 u28 28),(R (R Z5022 u107 107) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1845,(R Z5464 u107 107),Z1845,Z1845⟩,⟨(R u62 Z2789 62),Z6901,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4191 u26 26) u90 90),(R Z7520 u116 116),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R (R Z5147 u84 84) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2117 121),Z5626,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z7021,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4379 u102 102),(R Z7648 u28 28),(R u12 Z559 12)⟩,⟨Z1487,(R Z5260 u102 102),Z1487,Z1487⟩,⟨Z2320,Z5788,Z2320,Z2320⟩,⟨Z3373,Z7146,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z771 12),Z4648,(R (R Z7764 u28 28) u116 116),(R u12 Z771 12)⟩,⟨(R u1 Z1669 1),(R (R Z5362 u26 26) u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2542 121),(R Z6362 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R Z7253 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R Z7447 u28 28),(R u65 Z69 65)⟩,⟨Z1082,(R Z5067 u84 84),Z1082,Z1082⟩,⟨(R u117 Z1914 117),Z5509,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2857 120),Z6925,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4262 u26 26) u90 90),(R Z7559 u116 116),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R Z5178 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z5667,Z2177,Z2177⟩,⟨(R (R Z3093 u28 28) u64 64),Z7048,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z647 u79 79),Z4430,(R Z7691 u28 28),(R Z647 u79 79)⟩,⟨Z1556,(R Z5296 u112 112),Z1556,Z1556⟩,⟨(R u62 Z2356 62),Z5827,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3439,Z7175,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z823 1),(R Z4911 u84 84),(R Z7806 u116 116),(R u1 Z823 1)⟩,⟨Z1729,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1729,Z1729⟩,⟨(R (R Z2607 u116 116) u118 118),Z6518,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3668,Z7279,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4060 u26 26) u90 90),Z7474,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),Z5546,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2933 57),(R Z6961 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4286 u26 26) u90 90) u112 112),(R Z7590 u28 28),(R u65 Z427 65)⟩,⟨Z1376,Z5209,Z1376,Z1376⟩,⟨Z2243,(R Z5711 u102 102),Z2243,Z2243⟩,⟨(R u126 Z3206 126),Z7075,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z682,(R Z4523 u102 102),(R Z7725 u116 116),Z682⟩,⟨Z1588,(R (R Z5322 u26 26) u90 90),Z1588,Z1588⟩,⟨Z2406,Z6051,Z2406,Z2406⟩,⟨Z3505,Z7204,Z3505,Z3505⟩⟩,⟨⟨Z909,(R (R Z4939 u26 26) u90 90),Z7827,Z909⟩,⟨Z1773,(R (R Z5406 u26 26) u90 90),Z1773,Z1773⟩,⟨Z2656,Z6630,Z2656,Z2656⟩,⟨Z3719,Z7300,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R Z7375 u116 116),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),Z4996,(R Z7852 u116 116),(R Z968 u84 84)⟩,⟨(R u4 Z1825 4),(R Z5445 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2689 u56 56),Z6889,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4138 u84 84),Z7500,(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5125 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,(R (R Z5599 u102 102) u107 107),Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z6994 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4334 u107 107),Z7629,(R u12 Z500 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5242,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z5759 u107 107),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3323,Z7120,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),(R Z4600 u107 107),(R Z7751 u28 28),(R u7 Z713 7)⟩,⟨Z1640,(R (R Z5346 u26 26) u90 90),Z1640,Z1640⟩,⟨Z2463,(R Z6226 u116 116),Z2463,Z2463⟩,⟨Z3579,Z7233,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3837,Z7418,Z35⟩,⟨(R Z1049 u53 53),(R Z5036 u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1866 u68 68),(R (R Z5474 u107 107) u112 112),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2842,Z6908,Z2842,Z2842⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4207,(R Z7526 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u120 Z1223 120),(R Z5152 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2131 u107 107),(R Z5637 u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),(R Z7032 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,(R Z4387 u107 107),Z7663,Z599⟩,⟨(R Z1498 u125 125),(R Z5268 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2332,(R (R Z5796 u107 107) u112 112),Z2332,Z2332⟩,⟨Z3380,Z7154,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z775 12),(R Z4670 u112 112),Z7777,(R u12 Z775 12)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5366 u26 26) u90 90) u102 102) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6418,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,Z7262,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,Z7454,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1930,(R Z5514 u112 112),Z1930,Z1930⟩,⟨(R u117 Z2862 117),Z6932,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4268 u26 26) u90 90),(R Z7564 u116 116),(R u71 Z369 71)⟩,⟨(R Z1362 u28 28),(R (R Z5193 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2186,(R Z5678 u107 107),Z2186,Z2186⟩,⟨(R (R Z3118 u116 116) u128 128),Z7055,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z653,Z4439,(R (R Z7695 u28 28) u116 116),Z653⟩,⟨Z1566,Z5305,Z1566,Z1566⟩,⟨(R u62 Z2364 62),(R Z5841 u112 112),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,Z7185,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R Z4916 u84 84),(R Z7813 u116 116),(R u65 Z840 65)⟩,⟨Z1746,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1746,Z1746⟩,⟨Z2613,(R Z6554 u28 28),Z2613,Z2613⟩,⟨Z3677,Z7283,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4079 u102 102),Z7480,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5092 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z5553 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6969 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R (R Z4292 u26 26) u90 90),(R Z7594 u28 28),Z436⟩,⟨Z1381,Z5220,Z1381,Z1381⟩,⟨Z2247,(R (R (R Z5718 u102 102) u107 107) u112 112),Z2247,Z2247⟩,⟨Z3231,(R Z7080 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z686,(R Z4554 u107 107),Z7729,Z686⟩,⟨(R Z1600 u79 79),(R (R Z5328 u26 26) u90 90),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2411,Z6089,Z2411,Z2411⟩,⟨Z3519,Z7209,Z3519,Z3519⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4943 u26 26) u90 90) u107 107),Z7831,(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1791 u3 3),(R (R Z5417 u26 26) u90 90),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2660 u116 116),Z6650,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3735,Z7308,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,Z7388,(R u65 Z23 65)⟩,⟨Z974,(R Z5002 u102 102),Z974,Z974⟩,⟨Z1830,Z5452,Z1830,Z1830⟩,⟨(R u117 Z2758 117),Z6893,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4162 u84 84) u112 112),Z7505,(R u7 Z315 7)⟩,⟨Z1182,(R (R Z5131 u84 84) u112 112),Z1182,Z1182⟩,⟨(R u120 Z2062 120),(R Z5606 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6999 u28 28) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4342 u112 112),(R Z7633 u28 28),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1470 u30 30),Z5248,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z5767,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3337,(R Z7128 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R Z4619 u107 107),(R Z7755 u28 28),(R u7 Z720 7)⟩,⟨Z1649,(R (R (R Z5352 u26 26) u90 90) u102 102),Z1649,Z1649⟩,⟨(R Z2477 u64 64),Z6314,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3595,Z7242,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R Z7424 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z5042,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z5480 u107 107),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6912,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4231,Z7534,(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5159 u84 84) u107 107),Z1235,Z1235⟩,⟨Z2160,(R (R Z5654 u102 102) u107 107),Z2160,Z2160⟩,⟨(R u121 Z3046 121),(R Z7036 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,(R Z4396 u112 112),Z7672,Z621⟩,⟨(R u126 Z1536 126),Z5276,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2342 u125 125),(R Z5802 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4692,Z7783,(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1701 65),(R (R (R Z5372 u26 26) u90 90) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2572,Z6450,Z2572,Z2572⟩,⟨Z3645,(R Z7270 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3882,Z7465,(R u12 (R u4 Z158 4) 12)⟩,⟨Z1107,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z1107,Z1107⟩,⟨Z1939,(R (R Z5533 u102 102) u107 107),Z1939,Z1939⟩,⟨(R u117 Z2866 117),Z6940,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4275 u26 26) u90 90),(R Z7578 u28 28),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),(R (R Z5198 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2198,(R Z5687 u112 112),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7063,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z663,Z4466,Z7712,Z663⟩,⟨Z1574,(R (R Z5314 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z5856,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,Z7195,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z849 65),Z4923,Z7819,(R u65 Z849 65)⟩,⟨Z1758,(R (R Z5392 u26 26) u90 90),Z1758,Z1758⟩,⟨Z2629,Z6578,Z2629,Z2629⟩,⟨Z3694,Z7287,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z268,Z4092,Z7485,Z268⟩,⟨(R u7 Z1143 7),(R Z5102 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R Z5566 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z6975,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4306 u26 26) u90 90),Z7601,(R u12 Z455 12)⟩,⟨Z1388,(R Z5224 u102 102),Z1388,Z1388⟩,⟨(R u12 Z2251 12),(R (R Z5725 u102 102) u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3235 u64 64),Z7090,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z691,(R Z4562 u112 112),(R Z7735 u28 28),Z691⟩,⟨(R Z1605 u79 79),(R (R Z5332 u26 26) u90 90),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2425,Z6126,Z2425,Z2425⟩,⟨Z3525,(R Z7213 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z926,(R (R Z4947 u26 26) u90 90),(R Z7835 u116 116),Z926⟩,⟨Z1803,Z5421,Z1803,Z1803⟩,⟨(R Z2664 u116 116),(R Z6682 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3741,(R Z7322 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z7346,(R u1 Z7 1)⟩,⟨(R Z942 u3 3),Z4978,Z7843,(R Z942 u3 3)⟩,⟨(R Z1817 u107 107),Z5431,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2674,(R Z6701 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z287,Z4120,(R Z7491 u28 28),Z287⟩,⟨(R u71 Z1158 71),(R Z5114 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z5586,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),(R Z6980 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4315,Z7618,(R (R Z489 u76 76) u90 90)⟩,⟨Z1393,Z5234,Z1393,Z1393⟩,⟨Z2256,(R Z5738 u102 102),Z2256,Z2256⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7097 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z700,Z4587,(R Z7742 u28 28),Z700⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5339 u26 26) u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6175,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3546,Z7223,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3822,Z7407,(R u65 Z28 65)⟩,⟨Z983,Z5015,Z983,Z983⟩,⟨(R u4 Z1837 4),(R Z5459 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6898,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4186 u84 84),Z7515,(R u71 Z321 71)⟩,⟨Z1199,(R (R (R Z5141 u84 84) u102 102) u112 112),Z1199,Z1199⟩,⟨(R u57 Z2089 57),(R Z5619 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z7018,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4362,(R Z7645 u28 28),(R u12 Z553 12)⟩,⟨Z1481,Z5257,Z1481,Z1481⟩,⟨Z2316,Z5777,Z2316,Z2316⟩,⟨Z3357,(R Z7134 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z761,Z4642,(R (R Z7761 u28 28) u116 116),Z761⟩,⟨Z1659,(R (R Z5357 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6335,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z7249 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7444 u28 28),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5062 u84 84) u102 102),Z1076,Z1076⟩,⟨(R Z1897 u53 53),Z5498,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6920,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4258 u26 26) u90 90),Z7549,(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5172 u84 84) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R Z5663 u107 107),Z2166,Z2166⟩,⟨(R Z3069 u107 107),Z7041,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z635,Z4420,(R Z7685 u116 116),Z635⟩,⟨Z1553,Z5286,Z1553,Z1553⟩,⟨Z2348,(R Z5816 u107 107),Z2348,Z2348⟩,⟨Z3427,(R Z7168 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z811,(R Z4908 u84 84),(R Z7801 u116 116),Z811⟩,⟨Z1723,(R (R Z5377 u26 26) u90 90),Z1723,Z1723⟩,⟨Z2585,Z6502,Z2585,Z2585⟩,⟨Z3661,(R Z7276 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,(R Z4052 u84 84),Z7471,Z194⟩,⟨(R Z1124 u118 118),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,(R Z5542 u107 107),Z1977,Z1977⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6955,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4282 u26 26) u90 90),(R Z7586 u116 116),(R u65 Z421 65)⟩,⟨Z1373,(R (R Z5203 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2210,Z5707,Z2210,Z2210⟩,⟨(R u62 Z3191 62),(R Z7072 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z678 u30 30),Z4510,Z7717,(R Z678 u30 30)⟩,⟨Z1583,(R (R Z5319 u26 26) u90 90),Z1583,Z1583⟩,⟨Z2402,Z6041,Z2402,Z2402⟩,⟨Z3500,Z7201,Z3500,Z3500⟩⟩,⟨⟨Z864,Z4935,Z7824,Z864⟩,⟨(R Z1764 u102 102),(R (R (R Z5401 u26 26) u90 90) u112 112),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2651,Z6615,Z2651,Z2651⟩,⟨Z3713,Z7293,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R Z7359 u28 28),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),Z4990,(R Z7848 u116 116),(R Z964 u84 84)⟩,⟨(R u4 Z1822 4),(R Z5436 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,Z6886,Z2681,Z2681⟩⟩,⟨⟨(R Z296 u102 102),(R Z4130 u84 84),Z7497,(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),(R (R Z5120 u84 84) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z5592,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6988,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R Z4327 u102 102),Z7626,Z493⟩,⟨(R (R Z1443 u76 76) u90 90),Z5239,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2261 12),(R Z5752 u102 102),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3318,(R Z7105 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z704,(R (R Z4594 u107 107) u112 112),(R Z7748 u28 28),Z704⟩,⟨Z1635,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1635,Z1635⟩,⟨Z2458,Z6202,Z2458,Z2458⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7412,(R u65 Z32 65)⟩,⟨Z1023,(R Z5023 u107 107),Z1023,Z1023⟩,⟨Z1846,(R Z5466 u112 112),Z1846,Z1846⟩,⟨(R u62 Z2790 62),Z6903,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4192 u26 26) u90 90),(R Z7522 u28 28),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R (R Z5148 u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2119 121),Z5627,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z7023,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4380 u102 102),(R Z7649 u28 28),(R u12 (R u4 Z561 4) 12)⟩,⟨(R Z1495 u125 125),(R (R Z5261 u102 102) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2323,(R Z5790 u107 107),Z2323,Z2323⟩,⟨Z3375,Z7147,Z3375,Z3375⟩⟩,⟨⟨Z772,(R Z4651 u112 112),(R Z7765 u28 28),Z772⟩,⟨(R u1 Z1672 1),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6378,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3617,(R Z7254 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R Z7448 u28 28),(R u65 Z70 65)⟩,⟨Z1088,(R Z5068 u84 84),Z1088,Z1088⟩,⟨(R Z1919 u102 102),Z5511,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2858 120),Z6926,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4263 u26 26) u90 90),Z7560,(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),(R Z5182 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,(R Z5672 u107 107),Z2180,Z2180⟩,⟨(R (R Z3094 u28 28) u64 64),Z7049,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z649 u79 79),Z4431,(R Z7692 u28 28),(R Z649 u79 79)⟩,⟨Z1557,(R Z5297 u112 112),Z1557,Z1557⟩,⟨(R u62 Z2358 62),Z5831,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,Z7179,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4912 u84 84) u107 107),Z7808,(R u1 Z825 1)⟩,⟨Z1735,(R (R (R (R Z5383 u26 26) u90 90) u107 107) u112 112),Z1735,Z1735⟩,⟨(R (R Z2608 u116 116) u118 118),Z6522,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3670,Z7280,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4067,Z7475,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5088 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),Z5549,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z6964,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4287 u26 26) u90 90) u112 112),(R Z7591 u28 28),(R u65 Z428 65)⟩,⟨Z1377,Z5210,Z1377,Z1377⟩,⟨Z2244,(R Z5712 u102 102),Z2244,Z2244⟩,⟨(R u126 Z3209 126),Z7077,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z683,(R (R Z4527 u102 102) u112 112),Z7726,Z683⟩,⟨Z1590,(R (R Z5325 u26 26) u90 90),Z1590,Z1590⟩,⟨Z2407,Z6058,Z2407,Z2407⟩,⟨Z3506,(R Z7205 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4940 u26 26) u90 90),(R Z7828 u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1787 u3 3),(R (R Z5407 u26 26) u90 90),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2657,Z6634,Z2657,Z2657⟩,⟨Z3722,Z7301,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,Z7377,(R u65 Z20 65)⟩,⟨Z969,Z4997,Z969,Z969⟩,⟨(R u4 Z1827 4),Z5446,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2691 u56 56),Z6890,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4142 u84 84),Z7501,(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z5127 u84 84) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,(R Z5600 u102 102),Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6996 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4335 u107 107),(R Z7630 u116 116),(R u12 Z503 12)⟩,⟨Z1447,Z5245,Z1447,Z1447⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z5761 u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3326,Z7123,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4602 u107 107),(R (R Z7752 u28 28) u116 116),(R u7 Z714 7)⟩,⟨Z1643,(R (R Z5347 u26 26) u90 90),Z1643,Z1643⟩,⟨Z2467,Z6306,Z2467,Z2467⟩,⟨Z3589,Z7234,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,Z7419,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1051,(R Z5037 u112 112),Z1051,Z1051⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z5475 u107 107),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2843,Z6909,Z2843,Z2843⟩⟩,⟨⟨Z334,(R Z4212 u102 102),(R Z7527 u28 28),Z334⟩,⟨(R u120 Z1224 120),(R Z5155 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z7033,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z603,(R Z4388 u107 107),Z7667,Z603⟩,⟨(R Z1499 u125 125),Z5269,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,(R (R Z5797 u107 107) u112 112),Z2334,Z2334⟩,⟨Z3382,Z7155,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z777 12),(R Z4671 u112 112),Z7778,(R u12 Z777 12)⟩,⟨(R u65 Z1695 65),(R (R (R Z5367 u26 26) u90 90) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6430,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3635,Z7266,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,Z7456,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1931,Z5515,Z1931,Z1931⟩,⟨(R u117 Z2863 117),Z6934,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4271 u26 26) u90 90) u102 102),Z7565,(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R (R Z5195 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2187,(R Z5680 u112 112),Z2187,Z2187⟩,⟨(R (R Z3119 u116 116) u128 128),Z7059,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z654,(R Z4443 u112 112),Z7698,Z654⟩,⟨Z1569,Z5306,Z1569,Z1569⟩,⟨(R u62 Z2365 62),(R Z5842 u112 112),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3447,Z7189,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z843 65),(R Z4919 u84 84),Z7814,(R u65 Z843 65)⟩,⟨Z1752,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1752,Z1752⟩,⟨Z2619,(R (R Z6562 u28 28) u116 116),Z2619,Z2619⟩,⟨Z3689,Z7284,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4083,(R Z7481 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5095 u84 84) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z5554 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),Z6970,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,(R (R Z4294 u26 26) u90 90),(R (R Z7595 u28 28) u116 116),Z440⟩,⟨Z1384,Z5221,Z1384,Z1384⟩,⟨Z2248,(R (R Z5720 u102 102) u107 107),Z2248,Z2248⟩,⟨(R Z3232 u64 64),Z7083,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z687,(R Z4556 u107 107),(R Z7732 u116 116),Z687⟩,⟨(R Z1602 u79 79),(R (R (R Z5329 u26 26) u90 90) u102 102),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2413,Z6102,Z2413,Z2413⟩,⟨Z3521,Z7210,Z3521,Z3521⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4944 u26 26) u90 90),(R Z7832 u116 116),(R Z915 u90 90)⟩,⟨Z1792,Z5418,Z1792,Z1792⟩,⟨(R Z2661 u116 116),Z6654,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3737,Z7309,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7390 u116 116),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R (R Z5005 u102 102) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z5453,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2761 117),Z6894,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4163 u84 84) u112 112),Z7508,(R u7 Z316 7)⟩,⟨Z1183,(R Z5132 u84 84),Z1183,Z1183⟩,⟨(R u120 Z2075 120),(R Z5607 u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7002,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4343 u112 112),Z7636,(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R Z1471 u30 30),Z5250,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5768 u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3339,(R Z7129 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),(R Z4620 u107 107),(R (R Z7757 u28 28) u116 116),(R u7 Z722 7)⟩,⟨(R Z1654 u128 128),(R (R Z5353 u26 26) u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2479 u64 64),Z6318,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3596,Z7243,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7427,(R u1 Z40 1)⟩,⟨(R u117 Z1058 117),Z5056,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z5482,Z1871,Z1871⟩,⟨(R Z2850 u56 56),Z6913,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4232,Z7535,(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5160 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,(R (R Z5656 u102 102) u112 112),Z2161,Z2161⟩,⟨(R u121 Z3048 121),Z7037,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z623,Z4399,Z7674,Z623⟩,⟨(R u126 Z1541 126),(R (R Z5278 u107 107) u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u125 125),(R Z5805 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z7159,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z4702,Z7787,(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R u65 Z1703 65),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6462,Z2576,Z2576⟩,⟨Z3647,Z7272,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z3883,(R Z7466 u116 116),(R u12 (R u4 Z159 4) 12)⟩,⟨Z1108,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1108,Z1108⟩,⟨Z1945,(R Z5536 u102 102),Z1945,Z1945⟩,⟨Z2868,Z6942,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4276 u26 26) u90 90),Z7581,(R u1 Z392 1)⟩,⟨Z1368,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1368,Z1368⟩,⟨Z2200,(R Z5688 u112 112),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7068,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z667,(R Z4478 u107 107),Z7713,Z667⟩,⟨Z1578,(R (R Z5315 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u126 Z2384 126),Z5868,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,Z7197,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),Z4924,Z7820,(R u65 Z851 65)⟩,⟨(R Z1759 u102 102),(R (R Z5395 u26 26) u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2632,Z6586,Z2632,Z2632⟩,⟨Z3696,(R Z7288 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z269,Z4099,(R Z7486 u116 116),Z269⟩,⟨(R u7 Z1145 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R Z5570 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,(R (R Z4307 u26 26) u90 90),(R Z7603 u116 116),Z473⟩,⟨Z1389,(R Z5226 u107 107),Z1389,Z1389⟩,⟨(R u12 Z2252 12),(R Z5726 u102 102),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3254,Z7091,Z3254,Z3254⟩⟩,⟨⟨Z692,(R Z4564 u112 112),(R Z7736 u28 28),Z692⟩,⟨Z1606,(R (R (R Z5333 u26 26) u90 90) u112 112),Z1606,Z1606⟩,⟨Z2427,(R Z6130 u28 28),Z2427,Z2427⟩,⟨Z3528,Z7216,Z3528,Z3528⟩⟩,⟨⟨Z932,(R (R Z4950 u26 26) u90 90),Z7836,Z932⟩,⟨(R Z1813 u107 107),(R Z5422 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,Z6686,Z2665,Z2665⟩,⟨Z3754,Z7336,Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34550 ok34550)
