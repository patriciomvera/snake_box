import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s29183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035947770123173978) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 123159530094676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13557596300) (lf 7969660049559096819724) (lf 13557596300) (lf 13557596300)) (lf 1693419988264583272)) (node (node (lf 1155211) (lf 9150620974244193681436) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1130500273425743892) (lf 12819243183) (lf 12819243183)) (node (lf 123709622493385) (lf 999900282681540634) (lf 123709622493385) (lf 123709622493385)) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 1116998268757737524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565801250972) (lf 1130525563669954602) (lf 105565801250972) (lf 105565801250972)) (node (lf 15772475619) (lf 1071957878195994672) (lf 15772475619) (lf 15772475619)) (lf 3424599)) (node (node (lf 12684861581) (lf 1116998268757737530) (lf 12684861581) (lf 12684861581)) (node (lf 56630687883331) (lf 7305604282303086018568) (lf 56630687883331) (lf 56630687883331)) (lf 131407411765419) (lf 1035922481624170540))) (node (node (node (lf 1138823) (lf 7379472334386467536924) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 1117021358502264918) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 8560262104693537964044) (lf 14966972619) (lf 14966972619)) (lf 1810621)) (node (node (lf 139271) (lf 954857684640153644) (lf 139271) (lf 139271)) (node (lf 11879686289) (lf 137998776270870) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287955625001034) (lf 972867685371740196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3391797)) (node (node (lf 84023517546408279781031942) (lf 128657893703732) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 138004682702958) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808136231) (lf 972886383511928902) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)) (node (node (lf 12819095707) (lf 1053962166686400570) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 828755799051681800) (lf 48933703852103) (lf 48933703852103)) (lf 16040911055) (lf 981884783653765174))) (node (node (node (lf 2483134469) (lf 8043600157037493141532) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1130484879457419272) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 7969885233938512265236) (lf 6107586579) (lf 6107586579)) (lf 3449251)) (node (node (lf 1695879) (lf 8486403088396713525292) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 1130525562596212762) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 101166210482214) (lf 14832853205) (lf 14832853205)) (lf 3277119)) (node (node (lf 14564139157) (lf 8043645207327418089526) (lf 14564139157) (lf 14564139157)) (node (lf 5033730115) (lf 1130534361642156102) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 8560181067388035842110) (lf 135805726941351) (lf 135805726941351)) (lf 3375481)) (node (node (lf 1581201) (lf 1008922877649125440) (lf 1581201) (lf 1581201)) (node (lf 99135754527523827993837576) (lf 7305766411889671651336) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 2056439) (lf 126453166161978))) (node (node (node (lf 188423) (lf 9150449837458353291292) (lf 188423) (lf 188423)) (node (lf 846773498580123788) (lf 1130485979237498892) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 972894631594852500) (lf 1044936278686892054) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244303)) (node (node (lf 11879456905) (lf 100061329932340) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 1130500274633703462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269373598) (lf 8191327237512327004198) (lf 123160269373598) (lf 123160269373598)) (lf 3293511)) (node (node (lf 8043492070650799079562) (lf 1053942375477067830) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111478853827) (lf 7305541231908302716936) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638257865) (lf 8191327255104513048646) (lf 15638257865) (lf 15638257865)) (lf 3359103)) (node (node (lf 15235113123) (lf 1008922878185996360) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 8191327221019652587528) (lf 58829979607107) (lf 58829979607107)) (lf 8121147495) (lf 123158725189704)))) (node (node (node (node (lf 155659) (lf 126458870415371) (lf 155659) (lf 155659)) (node (lf 7046750245) (lf 1035951073825439828) (lf 7046750245) (lf 7046750245)) (node (lf 1695823) (lf 6125012663782550487052) (lf 1695823) (lf 1695823)) (lf 136904835801273)) (node (node (lf 1155085) (lf 900814488306352172) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 137998642053140) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 7969741127546529169444) (lf 16711885013) (lf 16711885013)) (lf 3424553)) (node (node (lf 10537312403) (lf 1035937872303685684) (lf 10537312403) (lf 10537312403)) (node (lf 4362592311) (lf 1130507971886301232) (lf 4362592311) (lf 4362592311)) (node (lf 15638225093) (lf 8560262124484747264048) (lf 15638225093) (lf 15638225093)) (lf 3342681)) (node (node (lf 1302559) (lf 123158724673594) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 7305649318299359805448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1126030764498567338) (lf 9060401204))) (node (node (node (lf 1204363) (lf 1008900885000323100) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 9150621008329054142554) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 7969732111551181389844) (lf 16040845519) (lf 16040845519)) (lf 7449862207)) (node (node (lf 647215) (lf 1053936877918699564) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 1130493676758532122) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 828755801064947750) (lf 122610245066955) (lf 122610245066955)) (lf 3522869)) (node (node (lf 1237141) (lf 1117021358502264884) (lf 1237141) (lf 1237141)) (node (lf 21475369008) (lf 138001460625470) (lf 21475369008) (lf 21475369008)) (node (lf 108203214782563847118569510) (lf 1071967774337515594) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457387)) (node (node (lf 14966841503) (lf 136354475212858) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 7305703361494888349704) (lf 48933166964745) (lf 48933166964745)) (lf 16040927409) (lf 1035927979182309430))) (node (node (node (lf 9463472261) (lf 9150404801462079504412) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 1130494775062216712) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569923) (lf 7010456384819777716246) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 7600842271574581133446) (lf 8486457131592242069548) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 1130496975964553252) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843421) (lf 1071957877524906022) (lf 1843421) (lf 1843421)) (lf 3408193)) (node (node (lf 14564139145) (lf 9150449851752004452406) (lf 14564139145) (lf 14564139145)) (node (lf 14161584323) (lf 1130534361910591562) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 8560262132181328658494) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473785)) (node (node (lf 1335331) (lf 981890277923536960) (lf 1335331) (lf 1335331)) (node (lf 128107668906183) (lf 8560145008904202862600) (lf 128107668906183) (lf 128107668906183)) (lf 2056419) (lf 900825487919087680))) (node (node (node (lf 1237127) (lf 8633977032190565351452) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 1130496974353940492) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 972859988790345750) (lf 52232775720983) (lf 52232775720983)) (lf 3178773)) (node (node (lf 1812111379) (lf 1116992771199516724) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1130514568285077542) (lf 16711622839) (lf 16711622839)) (node (lf 123710025212121) (lf 891813892698193962) (lf 123710025212121) (lf 123710025212121)) (lf 3195211)) (node (node (lf 1286173) (lf 9150566945342316298294) (lf 1286173) (lf 1286173)) (node (lf 14295802051) (lf 7305577260705321746440) (lf 14295802051) (lf 14295802051)) (node (lf 1908937) (lf 999917870841004112) (lf 1908937) (lf 1908937)) (lf 3506559)) (node (node (lf 3557072901) (lf 981894675970048072) (lf 3557072901) (lf 3557072901)) (node (lf 99740291233317385788735498) (lf 5534689831825006821388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974935) (lf 1117002667811340360)))) (node (node (node (node (lf 548883) (lf 1053968763756265483) (lf 548883) (lf 548883)) (node (lf 3288637449) (lf 9150639019429028773972) (lf 3288637449) (lf 3288637449)) (node (lf 7449747535) (lf 7969786150348663422988) (lf 7449747535) (lf 7449747535)) (lf 1121531562716496056)) (node (node (lf 9887652997285959254020) (lf 1116987273641361452) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 1130493676490096662) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 7305703376888051138596) (lf 16711885001) (lf 16711885001)) (lf 3195179)) (node (node (lf 14295408773) (lf 119852807929908) (lf 14295408773) (lf 14295408773)) (node (lf 96111964126363120197550110) (lf 1130525564072607792) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15571108036) (lf 999903583229689918) (lf 15571108036) (lf 15571108036)) (lf 3490139)) (node (node (lf 4228112407) (lf 123159530078266) (lf 4228112407) (lf 4228112407)) (node (lf 1035937878814244998) (lf 828753600028393480) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1957999) (lf 126453166161972))) (node (node (node (lf 1597587) (lf 864776894657495068) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 9150639029324633423974) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 184723389923344) (lf 7969741118750436147220) (lf 184723389923344) (lf 184723389923344)) (lf 3162371)) (node (node (lf 1302673) (lf 8043645201829859950636) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1130500273828397082) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 828759099599880230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522871)) (node (node (lf 1777815) (lf 981884780365168694) (lf 1777815) (lf 1777815)) (node (lf 12953575601) (lf 1130512371275055172) (lf 12953575601) (lf 12953575601)) (node (lf 131407277777063) (lf 999917876880851032) (lf 131407277777063) (lf 131407277777063)) (lf 3309935)) (node (node (lf 1581215) (lf 7822320312737077985344) (lf 1581215) (lf 1581215)) (node (lf 44535120437257) (lf 882806691161735176) (lf 44535120437257) (lf 44535120437257)) (lf 15973810352) (lf 109960491499578))) (node (node (node (lf 10000375941) (lf 1116978477548388380) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1130507969201946632) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 828752501456273430) (lf 48933972254741) (lf 48933972254741)) (lf 3326217)) (node (node (lf 5435957261) (lf 1008926174841880620) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 1130511269615927332) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810589) (lf 8191210143922015158310) (lf 1810589) (lf 1810589)) (lf 3178821)) (node (node (lf 50031738724379) (lf 8486403093894271664182) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 138004682096720) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 8191246189211708604484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 11208532131) (lf 8486484164185122619456) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 7453376393276635529224) (lf 119310502109321) (lf 119310502109321)) (lf 1859763) (lf 1035933474257109003))) (node (node (node (lf 4899086345) (lf 123155771998236) (lf 4899086345) (lf 4899086345)) (node (lf 3154468903) (lf 1130512367516958732) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 7010510430214329516058) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211543)) (node (node (lf 10134659219) (lf 128649974464564) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115739) (lf 1130531060959739942) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709958095064) (lf 8191327239711350259754) (lf 123709958095064) (lf 123709958095064)) (lf 3178833)) (node (node (lf 10478164980977407000588) (lf 8634112154473037873206) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490495621) (lf 6124994647185017716744) (lf 13490495621) (lf 13490495621)) (node (lf 61030211084363) (lf 8781695132953935151192) (lf 61030211084363) (lf 61030211084363)) (lf 900805696709787676)) (node (node (lf 1368103) (lf 1117002666804428872) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 6272559594774731063308) (lf 15772246211) (lf 15772246211)) (lf 7986667575) (lf 1035944469373550603)))) (node (node (node (node (lf 1138821) (lf 1117021359777448042) (lf 1138821) (lf 1138821)) (node (lf 1333122667527847972) (lf 126458870415446) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6375989319) (lf 972878683977744396) (lf 6375989319) (lf 6375989319)) (lf 893021)) (node (node (lf 11610988677) (lf 819749695953223724) (lf 11610988677) (lf 11610988677)) (node (lf 11879702701) (lf 138001058545686) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 101166076264484) (lf 51133398212635) (lf 51133398212635)) (lf 3440941)) (node (node (lf 10256632915856606773254) (lf 123159932780596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935550638) (lf 138001998348358) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 107764488208452) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 1302679) (lf 128649974693946) (lf 1302679) (lf 1302679)) (node (lf 44535120453701) (lf 747672310303211528) (lf 44535120453701) (lf 44535120453701)) (lf 13503516619794991923246) (lf 100064886734902))) (node (node (node (lf 1409359877) (lf 819740897981153308) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 138000521404464) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839167571) (lf 7969849205141493235732) (lf 5839167571) (lf 5839167571)) (lf 3285391)) (node (node (lf 1433739) (lf 9150449846254446313516) (lf 1433739) (lf 1433739)) (node (lf 11363716796102272647188) (lf 1130512368456482842) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869909) (lf 855785095410728998) (lf 6241869909) (lf 6241869909)) (lf 3473723)) (node (node (lf 1515669) (lf 1116992771199549494) (lf 1515669) (lf 1515669)) (node (lf 12953526449) (lf 1130514570432561222) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526599) (lf 1071984267011932264) (lf 131407143526599) (lf 131407143526599)) (lf 3391859)) (node (node (lf 1843357) (lf 8633977051981774651456) (lf 1843357) (lf 1843357)) (node (lf 57730333810761) (lf 972878683709308936) (lf 57730333810761) (lf 57730333810761)) (lf 811091) (lf 15032860679))) (node (node (node (lf 13221666949) (lf 8043645193033766928412) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 1130522262853320712) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400518164) (lf 8191102048734865047574) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260685)) (node (node (lf 9731940489) (lf 1117015864433901612) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1130525563267301412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 891803991053746214) (lf 123710025195727) (lf 123710025195727)) (lf 3162439)) (node (node (lf 85232590957989897477251082) (lf 8486457137089800208438) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734143692867) (lf 1130534363252768862) (lf 46734143692867) (lf 46734143692867)) (node (lf 7047274569) (lf 8560262135479863541828) (lf 7047274569) (lf 7047274569)) (lf 3441021)) (node (node (lf 11476983971) (lf 1117015865776078912) (lf 11476983971) (lf 11476983971)) (node (lf 1044945627757707400) (lf 8560181037701221892104) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 958549) (lf 109960223178824))) (node (node (node (lf 106507) (lf 9150566931048665137180) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1130485979774369812) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 828759098794573850) (lf 66526426882121) (lf 66526426882121)) (lf 3162395)) (node (node (lf 10403111059) (lf 981890277923356724) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 1130507971483648042) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892579) (lf 891813893100847152) (lf 1892579) (lf 1892579)) (lf 3391829)) (node (node (lf 12684861595) (lf 981890277923356730) (lf 12684861595) (lf 12684861595)) (node (lf 14295801989) (lf 675614716265152520) (lf 14295801989) (lf 14295801989)) (lf 61030076604459) (lf 1116978478555529244)) (node (node (lf 127005875298467) (lf 1053965471529648200) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713357) (lf 7231790286609372577804) (lf 13624713357) (lf 13624713357)) (lf 136356019617974) (lf 126452897726550))))) (node (node (node (node (node (lf 90117) (lf 1035947767908483083) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 1117009263874195540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765605004) (lf 8191020978444014092300) (lf 14765605004) (lf 14765605004)) (lf 1693419988264583256)) (node (node (lf 1269899) (lf 9150638988642703196188) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 1130507970007253012) (lf 16040468655) (lf 16040468655)) (node (lf 15101272277) (lf 8191210137324945391642) (lf 15101272277) (lf 15101272277)) (lf 3490077)) (node (node (lf 1220629) (lf 954873077803057204) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1130531061228175402) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 891809488611885104) (lf 15504007331) (lf 15504007331)) (lf 3490135)) (node (node (lf 14832345229) (lf 954873077803057210) (lf 14832345229) (lf 14832345229)) (node (lf 98530627489893313900199942) (lf 693629114774667272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 129207851638955) (lf 1116987274916986924))) (node (node (node (lf 1204359) (lf 7822194192156302082076) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 1035951074228093018) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 8781623033578455236620) (lf 16040714443) (lf 16040714443)) (lf 16779018428)) (node (node (lf 385041) (lf 981879282807029804) (lf 385041) (lf 385041)) (node (lf 12953460881) (lf 1130525562327777302) (lf 12953460881) (lf 12953460881)) (node (lf 12765570287955625000986) (lf 8191327236412815376420) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3424565)) (node (node (lf 12282159251) (lf 136354475212852) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 1130511271360757822) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 999907981276201030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539303)) (node (node (lf 14966579355) (lf 1117012562409111610) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 7305676339897124077576) (lf 57729796874311) (lf 57729796874311)) (lf 16040911023) (lf 123157517230134))) (node (node (node (lf 4630618117) (lf 1008906382558543900) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 1130485978969063432) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698586323) (lf 972858889278717972) (lf 14698586323) (lf 14698586323)) (lf 3514795)) (node (node (lf 1433759) (lf 954857684774584364) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 1130531060154433562) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810651) (lf 972878685722574886) (lf 1810651) (lf 1810651)) (lf 3309887)) (node (node (lf 1515657) (lf 1008911881861595190) (lf 1515657) (lf 1515657)) (node (lf 5033746499) (lf 138002265931850) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 972881979022901310) (lf 131407143297191) (lf 131407143297191)) (lf 3408249)) (node (node (lf 1843345) (lf 8486457142587358347328) (lf 1843345) (lf 1843345)) (node (lf 119310502125765) (lf 855758701360300040) (lf 119310502125765) (lf 119310502125765)) (lf 2023651) (lf 128652189450298))) (node (node (node (lf 319495) (lf 900805693153017884) (lf 319495) (lf 319495)) (node (lf 846771849111306380) (lf 1130488178260787212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990909030104334484) (lf 1071957876451164182) (lf 990909030104334484) (lf 990909030104334484)) (lf 3260687)) (node (node (lf 1450129) (lf 123157516566580) (lf 1450129) (lf 1450129)) (node (lf 9076653868811560468630) (lf 138001058676774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708908190) (lf 828759099868315690) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342663)) (node (node (lf 981871590655615114) (lf 1008926175512969270) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13490495683) (lf 7969624018563054534664) (lf 13490495683) (lf 13490495683)) (node (lf 16712016103) (lf 8560262136579375169606) (lf 16712016103) (lf 16712016103)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 8486457146985404858440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 8560262102494514708488) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147479) (lf 1035937874518523976)))) (node (node (node (node (lf 286731) (lf 128657893974122) (lf 286731) (lf 286731)) (node (lf 3288653833) (lf 1053965472334954580) (lf 3288653833) (lf 3288653833)) (node (lf 5436465227) (lf 7969732107153134878732) (lf 5436465227) (lf 5436465227)) (lf 136905708339416)) (node (node (lf 80999653353768227677749252) (lf 123156845461548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 1130525562193559572) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930377) (lf 828755800930730020) (lf 136904298930377) (lf 136904298930377)) (lf 3457321)) (node (node (lf 14295408787) (lf 1117002666804314164) (lf 14295408787) (lf 14295408787)) (node (lf 34638576148527) (lf 1130512369932877872) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638225061) (lf 8781623053369664536624) (lf 15638225061) (lf 15638225061)) (lf 3359067)) (node (node (lf 2080595991) (lf 1035937872303685690) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 738665111048454152) (lf 127007486189767) (lf 127007486189767)) (lf 1126029114627145898) (lf 15033491508))) (node (node (node (lf 1335435) (lf 8486276978811053899804) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 9150639022727563657306) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998051014) (lf 6494001592850987663380) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 210014640652382)) (node (node (lf 81605370723245044590002182) (lf 1116987273641410604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 1130494776270176282) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066907) (lf 7010528451209908797478) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 10134659209) (lf 900819985864540214) (lf 10134659209) (lf 10134659209)) (node (lf 12953575613) (lf 1130525565012131902) (lf 12953575613) (lf 12953575613)) (node (lf 128108608643271) (lf 118759604551760) (lf 128108608643271) (lf 128108608643271)) (lf 3342701)) (node (node (lf 1302685) (lf 1053968763756265530) (lf 1302685) (lf 1302685)) (node (lf 57729259986953) (lf 792708306576998408) (lf 57729259986953) (lf 57729259986953)) (lf 1949928) (lf 1116992772475125814))) (node (node (node (lf 10000343173) (lf 864776894657544220) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 1130496974085505032) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 8191048005539336503318) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 1187857) (lf 8634031084182186917932) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 1130500274499485732) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 7305766428382346068006) (lf 15101304989) (lf 15101304989)) (lf 3440961)) (node (node (lf 972878684649324680) (lf 7822320307239519846454) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235326147) (lf 138003205521488) (lf 15235326147) (lf 15235326147)) (node (lf 8781695141208057757862) (lf 8560289153779092930622) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506553)) (node (node (lf 2617548835) (lf 123158187917376) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 7305793433487435923464) (lf 119310502125705) (lf 119310502125705)) (lf 2056403) (lf 105562176667712))) (node (node (node (lf 1368199) (lf 9150485866255372320796) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 1130500272888872972) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 8560289131788860375062) (lf 48934106488855) (lf 48934106488855)) (lf 3195157)) (node (node (lf 1812127763) (lf 105557411708980) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 137999850012710) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 972878685991010346) (lf 15101321437) (lf 15101321437)) (lf 3244363)) (node (node (lf 15944730714125) (lf 1035951071812173878) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295834821) (lf 666607517010395144) (lf 14295834821) (lf 14295834821)) (node (lf 16712016073) (lf 1044953867785797712) (lf 16712016073) (lf 16712016073)) (lf 3539327)) (node (node (lf 11611185315) (lf 123158724788296) (lf 11611185315) (lf 11611185315)) (node (lf 14698537163) (lf 5682263784414951669772) (lf 14698537163) (lf 14698537163)) (lf 974903) (lf 1117002668079775816)))) (node (node (node (node (lf 548899) (lf 1053968765970890854) (lf 548899) (lf 548899)) (node (lf 7046832165) (lf 123159932780630) (lf 7046832165) (lf 7046832165)) (node (lf 5302214727) (lf 855785093665898508) (lf 5302214727) (lf 5302214727)) (lf 136904768684216)) (node (node (lf 10537279629) (lf 819749694074175532) (lf 10537279629) (lf 10537279629)) (node (lf 4362477613) (lf 1130494776001740822) (lf 4362477613) (lf 4362477613)) (node (lf 1117015867454554312) (lf 7969786163542802956324) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309867)) (node (node (lf 117108525670533) (lf 15033090100) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372719) (lf 1130531061630828592) (lf 106115691372719) (lf 106115691372719)) (node (lf 15571108004) (lf 1044939579503476798) (lf 15571108004) (lf 15571108004)) (lf 3539291)) (node (node (lf 6375596055) (lf 1053958868151468090) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177416278150) (lf 7010510420318724866056) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7449960551) (lf 128651921014836))) (node (node (node (lf 1597603) (lf 123155771719708) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 137999045009434) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513254010252492816) (lf 828759098391920660) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3187075)) (node (node (lf 1433745) (lf 1008911881190506540) (lf 1433745) (lf 1433745)) (node (lf 100067571941522) (lf 138001058578458) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029609626) (lf 7305703377987562766374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359035)) (node (node (lf 12416376969) (lf 123157516599350) (lf 12416376969) (lf 12416376969)) (node (lf 106115557171377) (lf 1130522266879852612) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288199) (lf 1044953873154637912) (lf 135805324288199) (lf 135805324288199)) (lf 3342703)) (node (node (lf 1843359) (lf 900825484362317888) (lf 1843359) (lf 1843359)) (node (lf 57730333745221) (lf 891813890416492552) (lf 57730333745221) (lf 57730333745221)) (lf 1900720) (lf 9060401210))) (node (node (node (lf 11074117765) (lf 7379562406379015110684) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 1130512367248523272) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400632900) (lf 6494001593950499291158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178765)) (node (node (lf 3288473609) (lf 8486484153190006341676) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 1130512369127571492) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 8560145025396877279270) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 50031738740763) (lf 954863182332723254) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 1130525566756962392) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 8560181070686570725444) (lf 1908841) (lf 1908841)) (lf 3375485)) (node (node (lf 11476967587) (lf 8634058116775067467840) (lf 11476967587) (lf 11476967587)) (node (lf 128106595131529) (lf 891787498379329544) (lf 128106595131529) (lf 128106595131529)) (lf 1728691) (lf 1035933476740448320))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548617756) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 137998105182220) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 7305658335394219212826) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 10403094675) (lf 900825483422728244) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 1130534359494672422) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 8560262121186212380714) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 1279072873654419468) (lf 9150639002936354357302) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1745093) (lf 6493929528659879837704) (lf 1745093) (lf 1745093)) (lf 61030211084331) (lf 85770967367708)) (node (node (lf 6912598055) (lf 1008926176720928840) (lf 6912598055) (lf 6912598055)) (node (lf 15772377291) (lf 6493920523659648335884) (lf 15772377291) (lf 15772377291)) (lf 16712130791) (lf 119855827861590)))) (node (node (node (node (lf 1204357) (lf 6715389547731715719196) (lf 1204357) (lf 1204357)) (node (lf 1333122666856742920) (lf 136354475212886) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 7449731143) (lf 7969885229540465754124) (lf 7449731143) (lf 7449731143)) (lf 208914994790492)) (node (node (lf 11611119757) (lf 1008906383632285740) (lf 11611119757) (lf 11611119757)) (node (lf 12953460911) (lf 1130507970141470742) (lf 12953460911) (lf 12953460911)) (node (lf 52232909905995) (lf 1044936279626416164) (lf 52232909905995) (lf 52232909905995)) (lf 3457325)) (node (node (lf 10256777031044682629126) (lf 1053962166686400564) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565935550622) (lf 138002266783818) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029942616135) (lf 1044942878038360132) (lf 61029942616135) (lf 61029942616135)) (lf 3342687)) (node (node (lf 1564831) (lf 136347495612474) (lf 1564831) (lf 1564831)) (node (lf 48933166964805) (lf 7969741112153366380552) (lf 48933166964805) (lf 48933166964805)) (lf 16040943847) (lf 864791188308672523))) (node (node (node (lf 2483101701) (lf 7084369465202851627036) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 138001460928574) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 7305793440084505690132) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 1695883) (lf 7822320301741961707564) (lf 1695883) (lf 1695883)) (node (lf 1387172460461588500) (lf 1130514567479771162) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869853) (lf 882806693175001126) (lf 6241869853) (lf 6241869853)) (lf 3506491)) (node (node (lf 1777813) (lf 7379562420672666271798) (lf 1777813) (lf 1777813)) (node (lf 869299194305118384) (lf 138001997496390) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143526567) (lf 891817185193279550) (lf 131407143526567) (lf 131407143526567)) (lf 3473779)) (node (node (lf 12953297041) (lf 9150485886046581620800) (lf 12953297041) (lf 12953297041)) (node (lf 48933703852041) (lf 999900281473581064) (lf 48933703852041) (lf 48933703852041)) (lf 811059) (lf 15032860683))) (node (node (node (lf 13221798021) (lf 1008911880116764700) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 1130525561388253192) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 828759098526138390) (lf 119311307415701) (lf 119311307415701)) (lf 3326221)) (node (node (lf 1187981) (lf 9150620983040286703660) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 1130531060825522212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195679) (lf 7969885243834116915238) (lf 123710025195679) (lf 123710025195679)) (lf 3211591)) (node (node (lf 85232590957989897410068490) (lf 9150539923744552026166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692805) (lf 1130534363923857512) (lf 46734143692805) (lf 46734143692805)) (node (lf 8121032777) (lf 972886377069412422) (lf 8121032777) (lf 8121032777)) (lf 3473789)) (node (node (lf 12013854883) (lf 9150620994035402981440) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874296258696) (lf 7969903241739952013320) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 958517) (lf 109960491614280))) (node (node (node (lf 221195) (lf 1035951070067343388) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1130488178797658132) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 855785094605422618) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 14161207443) (lf 123158187737140) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 1130512369530224682) (lf 12953559213) (lf 12953559213)) (node (lf 1925347) (lf 909828291610361904) (lf 1925347) (lf 1925347)) (lf 3490133)) (node (node (lf 14832345243) (lf 123158187737146) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 7969669054559328321544) (lf 1630279) (lf 1630279)) (lf 58830516477995) (lf 1116978478823964700)) (node (node (lf 819750800901554310) (lf 1117015866312949832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832722061) (lf 7305577262904345001996) (lf 14832722061) (lf 14832722061)) (lf 2039929) (lf 126450683002891))))) (node (node (node (node (node (lf 155653) (lf 1117012563684425818) (lf 155653) (lf 155653)) (node (lf 3288653861) (lf 1008926177526235220) (lf 3288653861) (lf 3288653861)) (node (lf 120959836651660) (lf 8559955859918876213260) (lf 120959836651660) (lf 120959836651660)) (lf 1693419988130267224)) (node (node (lf 1400971) (lf 819749693805723692) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 1130512368053829652) (lf 11745452199) (lf 11745452199)) (node (lf 136903762026697) (lf 828753601907441700) (lf 136903762026697) (lf 136903762026697)) (lf 3227943)) (node (node (lf 46732801187861) (lf 109956934729780) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 1130534359763107882) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 7969885249331675054128) (lf 15772442819) (lf 15772442819)) (lf 3178841)) (node (node (lf 103914386137229) (lf 109956934729786) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 7969687068957837836296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1126030764498763978) (lf 109960223064116))) (node (node (node (lf 1335431) (lf 774704903586414620) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1117015867520909402) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 6125057704176870785044) (lf 14966972615) (lf 14966972615)) (lf 7986864191)) (node (node (lf 647185) (lf 123156845510700) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 1130531059885998102) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765561280206010400794) (lf 8560262117887677497380) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3473717)) (node (node (lf 12282224791) (lf 1053968763756265524) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 1130512370872401982) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 1044943977549987910) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391851)) (node (node (lf 12819095703) (lf 126458870415418) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 7969759126551875895304) (lf 44535120453641) (lf 44535120453641)) (lf 131407411994831) (lf 123157517262902))) (node (node (node (lf 2483200005) (lf 8486322014807327686684) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1130488177992351752) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 6125012669280108625942) (lf 14295916739) (lf 14295916739)) (lf 3547567)) (node (node (lf 1695903) (lf 8043735273822407524396) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 1130534358689366042) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 999900283486847014) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 1777801) (lf 8486367065097252634678) (lf 1777801) (lf 1777801)) (node (lf 13356277955) (lf 1130525565817438282) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1044939574134571070) (lf 135805189808295) (lf 135805189808295)) (lf 3424633)) (node (node (lf 1843393) (lf 8634031095177303195712) (lf 1843393) (lf 1843393)) (node (lf 128106595147973) (lf 7969849198544423469064) (lf 128106595147973) (lf 128106595147973)) (lf 2023635) (lf 136348770959418))) (node (node (node (lf 581639) (lf 1008916278163341340) (lf 581639) (lf 581639)) (node (lf 846773498580074636) (lf 1130493675819008012) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990910679573102740) (lf 8191210135125922136086) (lf 990910679573102740) (lf 990910679573102740)) (lf 3293455)) (node (node (lf 1204243) (lf 1035927976698888244) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1130507971215212582) (lf 12953526455) (lf 12953526455)) (node (lf 123160269275294) (lf 7969786166841337839658) (lf 123160269275294) (lf 123160269275294)) (lf 3490121)) (node (node (lf 981870491076804746) (lf 8486484158687564480566) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14295802051) (lf 6124985639985762959368) (lf 14295802051) (lf 14295802051)) (node (lf 15638257865) (lf 8781623065464292442182) (lf 15638257865) (lf 15638257865)) (lf 3408255)) (node (node (lf 1351717) (lf 8634031099575349706824) (lf 1351717) (lf 1351717)) (node (lf 12175328513094792527882) (lf 8781623031379431981064) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147447) (lf 1035937872303685643)))) (node (node (node (node (lf 548875) (lf 136354475335800) (lf 548875) (lf 548875)) (node (lf 7046832167) (lf 1117015867118256212) (lf 7046832167) (lf 7046832167)) (node (lf 5436465223) (lf 828753600296828940) (lf 5436465223) (lf 5436465223)) (lf 136905708339384)) (node (node (lf 9887580933094851559428) (lf 1035922479140732972) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 1130534358286712852) (lf 16040452263) (lf 16040452263)) (node (lf 15101272265) (lf 7969759141945038684196) (lf 15101272265) (lf 15101272265)) (lf 3522857)) (node (node (lf 117108525670547) (lf 123159530078260) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341815) (lf 1130514568956166192) (lf 4228341815) (lf 4228341815)) (node (lf 15235326117) (lf 891817192172601406) (lf 15235326117) (lf 15235326117)) (lf 3391835)) (node (node (lf 4228112411) (lf 1053952271081603130) (lf 4228112411) (lf 4228112411)) (node (lf 927851487757353094) (lf 7969732104954111623176) (lf 927851487757353094) (lf 927851487757353094)) (lf 7315742765) (lf 15033524276))) (node (node (node (lf 1597579) (lf 8633850931400998748188) (lf 1597579) (lf 1597579)) (node (lf 96218878664867) (lf 1117019166458445926) (lf 96218878664867) (lf 96218878664867)) (node (lf 1513254010252492816) (lf 828753600833699860) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 210014640652350)) (node (node (lf 1187979) (lf 7379562415175108132908) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 765696606900404250) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 7453250308979743342630) (lf 122610245001371) (lf 122610245001371)) (lf 3408183)) (node (node (lf 1237129) (lf 954863182198292534) (lf 1237129) (lf 1237129)) (node (lf 106115691389105) (lf 1130531062570352702) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 122058139484240) (lf 128108608643239) (lf 128108608643239)) (lf 3162479)) (node (node (lf 12953313437) (lf 1117019159478976570) (lf 12953313437) (lf 12953313437)) (node (lf 48933703852101) (lf 7969786148149640167432) (lf 48933703852101) (lf 48933703852101)) (lf 15973810352) (lf 105562444922938))) (node (node (node (lf 11074084997) (lf 123155771768860) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511147) (lf 1130500272620437512) (lf 103915728511147) (lf 103915728511147)) (node (lf 981901281160872082) (lf 6125057705276382412822) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227913)) (node (node (lf 1140957193) (lf 123156845740076) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 138001058660388) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810645) (lf 7453340380972290916390) (lf 1810645) (lf 1810645)) (lf 3522881)) (node (node (lf 1269787) (lf 900819986804178998) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 138003608223824) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 891820483728162884) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539321)) (node (node (lf 2885984291) (lf 1116998268757917760) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 882780299124572168) (lf 128106595147913) (lf 128106595147913)) (lf 2056371) (lf 981890281211904064))) (node (node (node (lf 1630343) (lf 1008922875233206300) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 1130507969470382092) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 6272640667264605274138) (lf 52232641372183) (lf 52232641372183)) (lf 3227925)) (node (node (lf 3422773267) (lf 109955995090996) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261814) (lf 1130522264866586662) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321433) (lf 7969849217236121141290) (lf 15101321433) (lf 15101321433)) (lf 3293515)) (node (node (lf 1279038238836817932) (lf 1053965470321688630) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646789) (lf 7969660047360073564168) (lf 1646789) (lf 1646789)) (node (lf 16712016073) (lf 1071975465952673872) (lf 16712016073) (lf 16712016073)) (lf 100064618266635)) (node (node (lf 11611185285) (lf 1035937872303800392) (lf 11611185285) (lf 11611185285)) (node (lf 15772278987) (lf 6051198665889813790732) (lf 15772278987) (lf 15772278987)) (lf 7986798679) (lf 116557292945492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159478976523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 1035947767908483158) (lf 7046733833) (lf 7046733833)) (node (lf 6375989323) (lf 891813890684928012) (lf 6375989323) (lf 6375989323)) (lf 2056427)) (node (node (lf 11611021453) (lf 7379517379178834346028) (lf 11611021453) (lf 11611021453)) (node (lf 11215908654132681342992) (lf 1130496975025029142) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 855785095276511268) (lf 1794139) (lf 1794139)) (lf 3326251)) (node (node (lf 954848892909928580) (lf 128649974693940) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 1130534360165761072) (lf 106115691372703) (lf 106115691372703)) (node (lf 15168209060) (lf 1071961177267748926) (lf 15168209060) (lf 15168209060)) (lf 3162463)) (node (node (lf 6375858207) (lf 119852807929914) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 7231871349203642138632) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7449927759) (lf 128652189450292))) (node (node (node (lf 7158066364012550996100) (lf 1053928081825628188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981860438154) (lf 137999716098084) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 184723389874192) (lf 891813891221798932) (lf 184723389874192) (lf 184723389874192)) (lf 3195139)) (node (node (lf 1695889) (lf 8486367059599694495788) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703204) (lf 1130507970409906202) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224362949183415074970) (lf 7969786164642314584102) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391803)) (node (node (lf 14563860617) (lf 1035927976698921014) (lf 14563860617) (lf 14563860617)) (node (lf 12953559225) (lf 1130525565414785092) (lf 12953559225) (lf 12953559225)) (node (lf 135805324288167) (lf 1044957171689521246) (lf 135805324288167) (lf 135805324288167)) (lf 3482023)) (node (node (lf 1286289) (lf 1008916280579260480) (lf 1286289) (lf 1286289)) (node (lf 48933166948361) (lf 909828288926007304) (lf 48933166948361) (lf 48933166948361)) (lf 974931) (lf 119855827861562))) (node (node (node (lf 13221601413) (lf 7822284264148849655836) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 1130514566271811592) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632852) (lf 828753600967917590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195149)) (node (node (lf 5435957257) (lf 8634058105779951190060) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 1130514568150859812) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087639) (lf 882796791798988838) (lf 6376087639) (lf 6376087639)) (lf 3260741)) (node (node (lf 85231410240267290920763402) (lf 8043735279319965663286) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 1130534362850115672) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 972885277557784644) (lf 66527500755017) (lf 66527500755017)) (lf 3391869)) (node (node (lf 12013838499) (lf 1035951072483262528) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874296258756) (lf 7969885227341442498568) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1126035161941164210) (lf 1116998270033264704))) (node (node (node (lf 900799099506311300) (lf 1008926173768138780) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 1130525561656688652) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603593) (lf 7453232287984164061210) (lf 48934106603593) (lf 48934106603593)) (lf 3277079)) (node (node (lf 12013707411) (lf 954868679756480564) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 1130500274902138922) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 8781623050071129653290) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 10537361557) (lf 900825483422728250) (lf 10537361557) (lf 10537361557)) (node (lf 14295801989) (lf 828744803935240200) (lf 14295801989) (lf 14295801989)) (lf 59930564976683) (lf 123155772432412)) (node (node (lf 6912663591) (lf 9150566955237920948296) (lf 6912663591) (lf 6912663591)) (node (lf 8634058124478159274122) (lf 828743704692031500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130743) (lf 119856096297046)))) (node (node (node (node (lf 1335429) (lf 774704901707366428) (lf 1335429) (lf 1335429)) (node (lf 1333122667527831560) (lf 1053968763756265558) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 7449862223) (lf 972854491232206860) (lf 7449862223) (lf 7449862223)) (lf 2056413)) (node (node (lf 6346382602072256233604) (lf 8633895976193365557292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1130512368188047382) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 891802891542118436) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 10256777044238822162438) (lf 1117012562409111604) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565935485086) (lf 16845832272) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029942616103) (lf 909835988728627270) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 1826975) (lf 123159932780602) (lf 1826975) (lf 1826975)) (node (lf 57729259987013) (lf 8560036922513145774088) (lf 57729259987013) (lf 57729259987013)) (lf 16040943823) (lf 900819990092513334))) (node (node (node (lf 4630585349) (lf 7822239228152575868956) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 138001863581764) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 882786896194338836) (lf 6107619411) (lf 6107619411)) (lf 3350935)) (node (node (lf 1302663) (lf 900814489246040108) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 137999044706330) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 891813892429758502) (lf 6241820701) (lf 6241820701)) (lf 3522875)) (node (node (lf 12416360585) (lf 7822284278442500816950) (lf 12416360585) (lf 12416360585)) (node (lf 1597507) (lf 1130525565549002822) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 7969885257028256448574) (lf 127008828350631) (lf 127008828350631)) (lf 3539315)) (node (node (lf 15100780689) (lf 954868679890862144) (lf 15100780689) (lf 15100780689)) (node (lf 57729796874249) (lf 1044936277747367944) (lf 57729796874249) (lf 57729796874249)) (lf 679987) (lf 15033524282))) (node (node (node (lf 1105927) (lf 8486367050803601473564) (lf 1105927) (lf 1105927)) (node (lf 846773498580123812) (lf 1130534357481406472) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990910679573217476) (lf 855785094336987158) (lf 990910679573217476) (lf 990910679573217476)) (lf 3162383)) (node (node (lf 11879456909) (lf 9150638997438796218412) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 1130534359360454692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373646) (lf 8560181054193896308774) (lf 123160269373646) (lf 123160269373646)) (lf 3227975)) (node (node (lf 120407060603027) (lf 981884780365398070) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953868501719538221060) (lf 5460866824533992112136) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908967) (lf 999907975236288582) (lf 1908967) (lf 1908967)) (lf 3506557)) (node (node (lf 15235080355) (lf 9150639008433912496192) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874296242312) (lf 972852292208951304) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2023543) (lf 981894678989979720))) (node (node (node (lf 352267) (lf 1053965468576858140) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1130494775867523092) (lf 11879702699) (lf 11879702699)) (node (lf 1549287205854937160) (lf 891813891624452122) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3293467)) (node (node (lf 12013756563) (lf 1035933474257109044) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 1130514568553513002) (lf 12953559197) (lf 12953559197)) (node (lf 1859779) (lf 972878686393663536) (lf 1859779) (lf 1859779)) (lf 3539285)) (node (node (lf 86322065875085) (lf 1035933474257109050) (lf 86322065875085) (lf 86322065875085)) (node (lf 47833655337027) (lf 8191029983444245594120) (lf 47833655337027) (lf 47833655337027)) (lf 13355938164705535475786) (lf 123156846174252)) (node (node (lf 1035923583015338118) (lf 9150620998433449492552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832672909) (lf 7453151215494289850380) (lf 14832672909) (lf 14832672909)) (lf 66528440295513) (lf 136348502523990))))) (node (node (node (node (node (lf 548869) (lf 126458870685798) (lf 548869) (lf 548869)) (node (lf 2617548809) (lf 9150566961834990714964) (lf 2617548809) (lf 2617548809)) (node (lf 14765555852) (lf 8781316788803793485836) (lf 14765555852) (lf 14765555852)) (lf 136905775325369)) (node (node (lf 1663115) (lf 864785690750517292) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1130514567077117972) (lf 12819226795) (lf 12819226795)) (node (lf 14564368585) (lf 7305658340891777351716) (lf 14564368585) (lf 14564368585)) (lf 3260711)) (node (node (lf 10182981046450943836164) (lf 123158724673588) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362592315) (lf 138001058758704) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 8191327243009885143088) (lf 15772442787) (lf 15772442787)) (lf 3277145)) (node (node (lf 8117414155484147122316) (lf 981894675969933370) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848774) (lf 828752500516749320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1126030764498763946) (lf 109960491499572))) (node (node (node (lf 1597575) (lf 8043555121041219354652) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8634112174264247173210) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 828752501322055700) (lf 16040714439) (lf 16040714439)) (lf 7986733119)) (node (node (lf 647199) (lf 1035922479140782124) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 1130534358420930582) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287405265141786) (lf 8781623046772594769956) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3506485)) (node (node (lf 819742003734659206) (lf 1117019159478976564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 21475369022) (lf 1130514569895690302) (lf 21475369022) (lf 21475369022)) (node (lf 108203214755541699262988326) (lf 1071965575314260038) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3441003)) (node (node (lf 14966579351) (lf 128657893703738) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 828759097586614280) (lf 57730333745223) (lf 57730333745223)) (lf 1076488969238724782) (lf 1035927976698888203))) (node (node (node (lf 4630683653) (lf 8633895967397272535068) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 1130493675550572552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 828747003898052630) (lf 14295916691) (lf 14295916691)) (lf 3383707)) (node (node (lf 1695919) (lf 1008922876306948140) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 1130494776941264932) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 1044936279760633894) (lf 15101305045) (lf 15101305045)) (lf 3375425)) (node (node (lf 1777849) (lf 8633941017687197483062) (lf 1777849) (lf 1777849)) (node (lf 13624713411) (lf 1130531063375659082) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 8191327250706466537534) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3449251)) (node (node (lf 1008911880251736208) (lf 9150539929242110165056) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 110514274869385) (lf 8191210127429340741640) (lf 110514274869385) (lf 110514274869385)) (lf 2023603) (lf 900825487650652224))) (node (node (node (lf 1122439) (lf 8486403079600620503068) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1130494775330652172) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 8191246163922941165590) (lf 52232775721031) (lf 52232775721031)) (lf 3326223)) (node (node (lf 1543675923) (lf 1053942375476805684) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 1130512369261789222) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610177917086) (lf 855785095679164458) (lf 122610177917086) (lf 122610177917086)) (lf 3162443)) (node (node (lf 981871590588432522) (lf 8634058111277509328950) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1614019) (lf 828743704423596040) (lf 1614019) (lf 1614019)) (node (lf 2040041) (lf 8560289158177139441734) (lf 2040041) (lf 2040041)) (lf 3441023)) (node (node (lf 3557138469) (lf 9150539933640156676168) (lf 3557138469) (lf 3557138469)) (node (lf 12175328519692063694858) (lf 8560289124092278980616) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 974951) (lf 1035937874786959432)))) (node (node (node (node (lf 286739) (lf 136354475368568) (lf 286739) (lf 286739)) (node (lf 7046750217) (lf 9150621005030519259220) (lf 7046750217) (lf 7046750217)) (node (lf 6376005711) (lf 7969759128750899150860) (lf 6376005711) (lf 6376005711)) (lf 136905708208312)) (node (node (lf 9887652990688889487364) (lf 1053936877918650412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040583343) (lf 1130488178931875862) (lf 16040583343) (lf 16040583343)) (node (lf 16711950553) (lf 828759099465662500) (lf 16711950553) (lf 16711950553)) (lf 3162411)) (node (node (lf 14295474325) (lf 1117009263874179124) (lf 14295474325) (lf 14295474325)) (node (lf 4228341807) (lf 138000521101360) (lf 4228341807) (lf 4228341807)) (node (lf 15637979301) (lf 104465953325118) (lf 15637979301) (lf 15637979301)) (lf 3440987)) (node (node (lf 6375596059) (lf 1117002666804314170) (lf 6375596059) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 6272640657369000624136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 200118431989804) (lf 126450682724363))) (node (node (node (lf 1335443) (lf 819740897712701468) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 1117021365481701482) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513254010252492816) (lf 7231871355800711905300) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 210014640521278)) (node (node (lf 1187975) (lf 7822284272944942678060) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1130496975293464602) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675210) (lf 8191120071929467584550) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424567)) (node (node (lf 1515671) (lf 100061329965110) (lf 1515671) (lf 1515671)) (node (lf 12953575609) (lf 1130534361105285182) (lf 12953575609) (lf 12953575609)) (node (lf 131407277777095) (lf 127555697705040) (lf 131407277777095) (lf 131407277777095)) (lf 3285391)) (node (node (lf 15100797085) (lf 1117021358502264890) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874309) (lf 855785093397463048) (lf 57729796874309) (lf 57729796874309)) (lf 1949872) (lf 109960223064122))) (node (node (node (lf 13221568645) (lf 1053928081825677340) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 138001058430984) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 6493992586751244533782) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 3288473613) (lf 1116987273641639980) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 1130507971080994852) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 7969849215037097885734) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 50029725442067) (lf 1008916279908171830) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 138004279394384) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266164902) (lf 7969885260326791331908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075)) (node (node (lf 2886000675) (lf 1008926176184057920) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906181) (lf 7969876220142187741192) (lf 128107668906181) (lf 128107668906181)) (lf 1859795) (lf 123158188318784))) (node (node (node (lf 1122313) (lf 9150539909450900865052) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1130511268005314572) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 828753601236353050) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391)) (node (node (lf 5570256915) (lf 15032860724) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115755) (lf 1130525563401519142) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305049) (lf 8560181056392919564330) (lf 15101305049) (lf 15101305049)) (lf 3342667)) (node (node (lf 1279072873654468620) (lf 1117015865104990262) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 14295834821) (lf 6051207670890045292552) (lf 14295834821) (lf 14295834821)) (node (lf 1925227) (lf 8560289168072744091736) (lf 1925227) (lf 1925227)) (lf 900805696441352220)) (node (node (lf 94569074278532) (lf 1053952271081717832) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 6124985642184786214924) (lf 14698504387) (lf 14698504387)) (lf 7986798647) (lf 123159530528852)))) (node (node (node (node (lf 1106053) (lf 1117019160754192486) (lf 1106053) (lf 1106053)) (node (lf 7046832137) (lf 1053962166686400598) (lf 7046832137) (lf 7046832137)) (node (lf 7449731147) (lf 101164465651724) (lf 7449731147) (lf 7449731147)) (lf 2056411)) (node (node (lf 10537246853) (lf 7822239236948668891180) (lf 10537246853) (lf 10537246853)) (node (lf 106114751783085) (lf 1130500273559961622) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189259) (lf 891813892295540772) (lf 52233044189259) (lf 52233044189259)) (lf 3391789)) (node (node (lf 1237015) (lf 136347495612468) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 138001461477438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15570862244) (lf 891820490707484740) (lf 15570862244) (lf 15570862244)) (lf 3244383)) (node (node (lf 1302683) (lf 15033090106) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 7305658325498614562824) (lf 1646665) (lf 1646665)) (lf 7449927727) (lf 136348770959412))) (node (node (node (lf 872488965) (lf 1116978477548339228) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 138000118751274) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 101165002522644) (lf 1728595) (lf 1728595)) (lf 3252619)) (node (node (lf 1302667) (lf 8633941012189639344172) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703188) (lf 1130511268944838682) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810525) (lf 8560081975002093977638) (lf 1810525) (lf 1810525)) (lf 3440955)) (node (node (lf 1220745) (lf 1053942375476838454) (lf 1220745) (lf 1220745)) (node (lf 12953559217) (lf 1130534361507938372) (lf 12953559217) (lf 12953559217)) (node (lf 128108608413863) (lf 1071978769453793374) (lf 128108608413863) (lf 128108608413863)) (lf 3359091)) (node (node (lf 1581213) (lf 8486403099391829803072) (lf 1581213) (lf 1581213)) (node (lf 57729259970569) (lf 101164197216264) (lf 57729259970569) (lf 57729259970569)) (lf 974899) (lf 119856096297018))) (node (node (node (lf 11074183301) (lf 864776896133988380) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 137997836746760) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726246480931749908) (lf 7010510428015306260502) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244301)) (node (node (lf 5436219409) (lf 9150566939844758159404) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 137999715794980) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913148743045081579550) (lf 7969876236634862157862) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342661)) (node (node (lf 85232590831888008332066826) (lf 1008922876978036790) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1130531064717836382) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 1044942872669454404) (lf 8121032807) (lf 8121032807)) (lf 3416479)) (node (node (lf 15235063971) (lf 1053965470992777280) (lf 15235063971) (lf 15235063971)) (node (lf 972888033719779464) (lf 8191246156226359771144) (lf 972888033719779464) (lf 972888033719779464)) (lf 991349) (lf 954873081225707592))) (node (node (node (lf 1138699) (lf 8486484144393913319452) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1130534357749841932) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 8191102050933888303130) (lf 66526426882133) (lf 66526426882133)) (lf 3326231)) (node (node (lf 14161191059) (lf 105558888153140) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 138001058709546) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024035) (lf 855785096081817648) (lf 6913024035) (lf 6913024035)) (lf 3342673)) (node (node (lf 10537361549) (lf 105558888153146) (lf 10537361549) (lf 10537361549)) (node (lf 1613957) (lf 7305586267904576503816) (lf 1613957) (lf 1613957)) (lf 61030076801099) (lf 1035913683047514123)) (node (node (lf 88859811120685952352403462) (lf 1035951073020133448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832722117) (lf 7010429357724455305228) (lf 14832722117) (lf 14832722117)) (lf 16577781943) (lf 15033491542)))) (node (node (node (node (lf 1597573) (lf 7084324429206577840156) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1117019159478976598) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 8191327223218675843084) (lf 13893198023) (lf 13893198023)) (lf 2056381)) (node (node (lf 139275) (lf 864785690750566444) (lf 139275) (lf 139275)) (node (lf 12953460909) (lf 1130514567211335702) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 7969885242734605287460) (lf 50033349713947) (lf 50033349713947)) (lf 3375413)) (node (node (lf 10256777044239291965446) (lf 126458870415412) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 864796144030826654) (lf 138003608961118) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273252903) (lf 108863999836230) (lf 57731273252903) (lf 57731273252903)) (lf 3408231)) (node (node (lf 10671579287) (lf 1035947767908483130) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 6494019600652427411464) (lf 40136939708425) (lf 40136939708425)) (lf 16040943791) (lf 100064618528822))) (node (node (node (lf 1409392645) (lf 819740899860201500) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1130480481410842632) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 891794095449096212) (lf 6107586627) (lf 6107586627)) (lf 3416479)) (node (node (lf 1433735) (lf 1008916279237083180) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 1130522264061280282) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 909828290939273254) (lf 15101305051) (lf 15101305051)) (lf 3244351)) (node (node (lf 14563844233) (lf 864791189785149494) (lf 14563844233) (lf 14563844233)) (node (lf 4765294659) (lf 1130531063107223622) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 8191246185913173721150) (lf 135805726941383) (lf 135805726941383)) (lf 3252619)) (node (node (lf 15101075613) (lf 8043735284817523802176) (lf 15101075613) (lf 15101075613)) (node (lf 57730333745161) (lf 1071957875511640072) (lf 57730333745161) (lf 57730333745161)) (lf 13651122103079349665842) (lf 126450682773515))) (node (node (node (lf 73735) (lf 8633941003393546321948) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 1130484879725854732) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573217428) (lf 999900282413105174) (lf 990910679573217428) (lf 990910679573217428)) (lf 3211535)) (node (node (lf 1187977) (lf 100059450884148) (lf 1187977) (lf 1187977)) (node (lf 9076626847213796245654) (lf 1130496976098770982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 972868784883367974) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260743)) (node (node (lf 711654513434574986) (lf 123157516828726) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1459212463588810756) (lf 828739306377019400) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16712016103) (lf 1044943972181082182) (lf 16712016103) (lf 16712016103)) (lf 3539325)) (node (node (lf 12013887651) (lf 954873077937373256) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1044909887320621064) (lf 1663051) (lf 1663051)) (lf 991351) (lf 981894679258415176))) (node (node (node (lf 614411) (lf 1117015863360159772) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1130496974890811412) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248486494280) (lf 101165405175834) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3375389)) (node (node (lf 14161240211) (lf 1053947873035026484) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 138000118448170) (lf 12684992669) (lf 12684992669)) (node (lf 1859747) (lf 1044936280431722544) (lf 1859747) (lf 1859747)) (lf 3359063)) (node (node (lf 10537312397) (lf 1053947873035026490) (lf 10537312397) (lf 10537312397)) (node (lf 56630687899719) (lf 828747002958528520) (lf 56630687899719) (lf 56630687899719)) (lf 13355938164705535475754) (lf 1035922479140667403)) (node (node (lf 1035927981061849222) (lf 9150639012831959007304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14765605060) (lf 666609716033650700) (lf 14765605060) (lf 14765605060)) (lf 13872496543863466164312) (lf 123159933182042))))))
set_option maxRecDepth 524288 in
private def p29183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18547678eca9da318547684ed38c2a22a418388b69da325fc767c30d0c2a0c1c4a34ecd9d7637ce1928df30d653b2e18489369d930aa415a4ec5810618547624ec783420c82762c237046a00bc0618e069c3f087c19c8e511d2e29ac1208aca9507067c70f417d8106185c01b803914da2a0c079817d02c93aee156830d05ed397e06d8e5e8ec31d8c3b08dfe9ccf2abc2bc8aba9c2b3adc75d85cd0b820a3c0cd83211c2a0b7c571820b025a293a270c4e114893856147819b06423aec70a8e210c2a0b4c76285a703fa1024214802f1c52398c733832105a60c741918a9900c22bdc58e826901ae0a52762c5311d870a442d94ec184d209ac56f4e6d8852138a72cc06116022bec73681931cb13a9e20c84151d4d0b2e0d282cb06413afe06c8e869c3702c405b8e1a9d7b027400f805507ea0ffa75dceb7051e38aa75cc1510c73176c31c4e6b8c2a39ac2d34eb7852216ba31cc2a91d41165631c85948d0f046407580e714f5165603186630d0e02ac2ca81f69d6b089c755c0ab1c6e1a4274bceab1d2e29a2759c6170c2a2bf46e58afa9d631cfc3424eaf82322a52756c2050416291a755c245047e2b22326c73f0c993aa630b861514aa372c5294e6f8af22ba231bc6371cdd3a9e5748dcb15cd3a9603080ab0d3a0482751c61708da139c5774ea1856a379c17b4e9f8ec61aca74ec347080d3a6e06283209d33185c30a8dcb16753a5e11e8a649d2b17342e0819b1c560b7c1904e9395d2148459c46558ea219526cac5bf0c36365439b468f8cba1a3c05581530455191e323862e9d232cec7458b4c9d1f014c04e4e8d8ea21a42745c4251cf13a2632e874f0ca53a1e040804901393a1620b841b167118f637180ab0c7a199a741c66101553a0605583850cc239fe39f86dc9cfb018c0328ae69cf70d0c23683889cf3185c2734e77805e08e273acb0d1b962c2a739c579068612741f44e1f8106387a738cdcb167939be33981189cdb03940758e29155d39ae20482948c7718ec0554e698e7e19ca34ec6730e7e198231dc6390cc50a560558665052a18ec34e4e679cca2b040c98a8e9ccb062c0c78aa29cc701ec03e8aae9cc3035c0698a56911b164c4464e5f810205fc70d4e5d8e9e19ba72dc5650a8d387670e86489cb311b40904e57851601ac16481fa960f2c1c1088a4e95a32b44523839f15a5395619682c9063118e631c86750231394e0c581189ca305dc7184e4f9c6a392a726c7510cf5392e30f861504c2099404282871c8d39261328e4783a608e2722c6170c2a372c1fc8b41166e2d441cc8e4116b2390e21084e68db31d3c36c4e41881a019471fc18f1c7b02ac71dc6330cb938e633d8e378ea2197a71ac19b050238ce198831c9c4b38945904e318c2e38be04181629c2b17342e0806900d60b7c70a4e259c4a38aa716c0b1054938ae0cd832f063938a60d08e069c4b0a0458a828b1c4a2bca713c6750e5e1a1a712c14304162972711c66f0e9e1922335c7510cd5388630a80851c4136d60438db48e4b1d5c3924e1f8c2e387a710c2870469387e07c81669c3b1d3c32e4e1b80a2027270cc6170c2a106420a8e179682372c5a44e15817a02fc1904e1380d60a2c708c1d103f5383e2ef862d1c1b36342ff4e0b80da0d141c84e09803e00cc0f746478ec2191c3a9c7530c35381e30b8e058106059a6c8c42509cd0c6e2ef8d9086330c6c06183189c07185414785a7018a0c72700c36b0d63133422e46458c8a1ac231fc2f70d661ad4323863f0d3e1d0435682b50c0208241614de79bce1aca0eec1db03ba1752321c6430e9537fe2ef862e9bbf377c3594dfd8e861a863ab86a08c831d1432086cb064918ce3198dfb8de210ba6fcc5ed06fe11ba6fbc5f505d2183a6fac1d7006937ce32386c69be317ac3174def8d8e1aae3b186aa9bdb12446ec4deb898a188a351c6a3064e19043654de98ec2379e3b1869e9bcb0adc3acc61b0eb21a8a301c5d70c05378e26186228e171c2c3b1867e9bc31d8c3854ddf8ec61d026eec5630c15376e07182a49bb315b430546ff8ec61bfa340c6811baf1d1c3514dd585460a6c0644d998b9236626e9c2fd0c4518c6266837307fd110621d844106ba0054368874f0c61374626183f307fd373e2f58309058537362ec84750872114a6e5c087083e0d341fa4dc99b922f741d18bd49b93370c5ef83a717a5371e05880b509bd371621281a709bd370e1dc83a117b13706036838c8003001c0028001081a0e842358383023636fe36f8dbd8e5e19d2295c52b0a6617526ddc0bb018200d23acc7470eb1075e0ea81d70ba936e6036841f071936de043861514b636d621083f49b6716ac2d982831b6310a40644daf8992100a6d6c19d09bd36ae20584308e2b1d3c38a4da98992101a245c48b0c25369e06181c69b4b019c07080749b47019c1e9c3d300e936862168d9f8db21d3c37844e194aa127452d44dd89c2031426e4d9d8c360c943aa87570d91366e17f86229b330bf46cbc4d10c4536563b187529b2713243114d918c02363e3168d8d8e82362e3b187609b1317146c3c2e9091e183a6c2c0ff02c1360e2e785c50a9a151c14681fa9b03175c2f286029aff111422380349afb0ab418282f49af7076414282029af310f42504d77939611e44da4d7592be11e44a74d7383ea08622ffc5d70bfd) (q (ReplayFast.packedGroup 6 0x2aac03d8189018a02dc02f86170c2a2b1c56f8239046a00cc11d83f515d212744a0829f15c2034c13682949283185c4a0830d12f12b1e0ce8aef0186045c74a8ae5032e2aac30b82f3158e25e426a8976958f030c08b8e9515ca09cc0ce8aef1d4e06b45638ae106722b8a563c197155601ec0c480b1016e017c0698295047608fc11e8a671d1e2b1a790c211158d3b3e06180b70c2a07240e78ece9e3f14642d34f1d960a3b1456e4f1b84e609a45844f19818a030c30a8413082e2cf45ac8f178a86169a78ac57916893c4e02f803d076e01ca753c6170c2a3a9a788c27b16092b4606280b700be01bc30b861515aa372c1fa8ad3067a0d1c2368ad107053c3e1cf83849e1b14640fe4f0b818a030c30a85310b4d386620e8e189e13185c18389309e0f18a45824e9d9d8a2be406280c3016e187430b86150d0e16a45978579164e3a741fa4f05864608ec1524e479d9625fa71bc015015638dc31a4acb8e321a4a35fc61515962bd40428e468ccb073c332831105e618a456185a91589199630a86bf0d861cfc38c86850cca07dc0558519083a3864781c2830b4d3c067808ac49d8b074c7624f0185e62c1277fc6c50dc53bf60408615049e08d277dce8901553be60e981ee9def197c0554e3985e602ac71c81549deb0a0c2d54ef395ea0bcc5844ee9810a3872769cea106513b1630a8085049608da72bc29f04c1393e0e88e569c53193432b4e1f81d6046235ac2f304491a36035889c8d130a0418e463f8136098a0dac07d0449058e31f866f0d6a058c0da8e291506020c30f85cd0b8218540cb8e071ca2008c72782dd05c607c470e82610522038c19c827f019207f458385530ac6086434686890d9e1d1c3a686cb143a27743a289ae943b175c50e4b078b4216aa0dac1630cde020c0cb8e071ca200bc77441638cde2a0c35a8e1f1d8a020c31f86170b9a17040cb81631ca22b340db81b51de60b8c5678ed31d2e2c1c5654ef39c6a0b24565820b158d387e337863f1c3e07bc714ca830b9a170401781d11c520b8a70fc0830c2e006c0cb8166960f09fc1524745860e0c9235ac2150d6a175c50e87450e8e1b2c10881e50cde2a0c041863f00de18540cb8b071c0e39440178ee91d8a3bcc0f3832911fe387c19c8af49de719bc04181e5032e3944703802f1dd201bc31f8a83160e185444788a91de60b9445b46b5842207943378a83010618fc0378615032e381c728802f160e1ad40f38ee91152237477982e7116d3ba630f861504ca098c13e82388d6b18fc30a892911e23ba417388ff06520c1c36486cd0eae1b3c35a876b05ee16dc3174b078b9a170416e8e35160d3bce1838ef29c3b185470e4ef3855218e417b82111be529ee3b289618eae1ad2337c66f12c229ea778c6f71ddb1b1432d4ee7868a0e3255fc41108651a1e06e8257054919be31f82bd02062acc0978143028e2a3c5228abf00c200e47738ab503221a1c337874f0c923bb40398eef81aa2af2776c3bb15793b9e1648e351c213b8604080dd04ae3a3a768ce3515613a8676e86ca9c3b076414282389c232aac1058ab094772a8c3148aa6933309fc0fd49738c02186c3a187570ea91ace352868b8e6a1a2a31fc63f0d660c3431f8ecb1da218540e2896c92cf02ac3e1ce1d00e51ace3e1863f1d963b4430b86b31582071426e46b38c2e185435989a08f8718543e1861712ce065c0b149678c7e3b2c0db8ed092c304e455946438c861bea44ec27f1c2118fe31f889d156a185c30a87c312c2058c0dc89a692c3185c30a89a103461acc595489d863222740d08321124b0a04770489d865e2aca359c4d5133118fe30a863f0d66079431c88e68d6728ec492863f0d6625840d08321050e18544a3832d0c3e0974473889d0bb60aa40f38ea092c318544a3832d1dc2185c30a8967064206a44b08ac08d67185431f88e70c2a18fc15482f70d661d8c34f87411dda3b9c4b94eed8bb617242ef8601056a154c0f285129dcf18542e0860f091e25b251dcb170c2a18fc4738a3b0c2a249431f89470b920aa417b86b30ec61a7c3a082b503ca144c2a98a1d05d625ca50ec5df0c0118fe4928615055a28740f2863f063228ec75088fe8c7f287431f8b1715663b7e0cd8e351c523944017801b1c9607ba31fcedf065a18fc1908ee1851e16ba31fcedf034206a456085eb0c2e185431f4edf9dbe2ad231fc2eb1dce18fc7704edf8106185c76f4ecd8eca1c363ab870c943b17ac1568ecd05ee1adc35e87470d9e1abc3b582c303ea2874773862e943b37c42e48eeb0c2e185451384d514393bae2af85129dd3185c30a8ee19236135448a4ecd8bd6175c76686010e861d5c35a8eba9d9b17242a985128c7f175c156863e924b0c8c18c8a3b1dc20ab417b86b30d6e1af43b187470d9e1b1c3a086af0ed63b9477482ad05ee1adc3a386af0d661d8c34f8a3b0c2a3b346e78205041a07d415a8b2d0ac62492774cdf11dcf185430b8a2b09aa2882772c5e50c020b0c10683249dc3185430b89671dc225cc19386cd0d9e1dac6ff896189aa2582771c5910b593b8630a8323063228ec47382a905ee1acc3b1869f0d8e0ad419282130ace2cb276fc197036e058a76ec7470e893b6e33280aa9db32ad45418a9a95332a6476bca8315651be63ab86f89dab176c15482b69d9f08e457c4ecb8646) (ReplayFast.packedGroup 6 0x199c0554ad1822e065c14a8ee91cc6062406280c300be185c30a819b033a2adc70d8a6f167e02ac32f87510cf61a443748ad11ce6372c7808e171e3318a45a24f059546127454f4f0196b2127456c4e73968218a459e4ad1832e0a547748e630186031408b819b1c36062402f819d167e02ac32e874f0de22b4270dce1b04e609d45928f17165d386e7748af915f63c5c7884a799e2229e270bcf431e892cfe06280c30c2e185459f8e19167a3c6479e4b3f9e2e2cf42078b3a95b3185c30a8e1695a33c2c78b8b3f1e622cea55bc6170c2a2c945958dcb093a2c9a537ceb3093a2c0208bc197052a3ba4731818900be3d1c7ab8117158a2abc55b8275015529862bc8b26822f045c5308f47052a3ba430b861503363d3457c8b2f14de2a6c2368b270af2127450b4a7995f209d4597411794c23d5c7a38197052a3ba4731818900be045c0d28f3915f22cbc13a80ab0cbe1d443748a6f1ce62c9a537c197052a3ba47318f570312017c5308f47165e2be413a80ab018a030c05e80b70c2e18541fa8f5b068e2c8a530cf571e8e3cd40cb82951dd2398c0c480bd00be0c0c78880ab0cbe1d4433d8691156e06640ce8a3b14de2b440aa8f6f001e03a4075822514f208ec7b68e5f152209045304ad1852a3ba40cb8f0105e63d0251dce6315a2056c0758a3a95a33c041798f3e94df05a40cb82951dd2398c7ab818900be3d1c78880ab156e06740cc86610e7e1b7432f87510d2219ec79a81511ede29bc56c8f051c363af411d822515a207345484ebd818a02c405b861d0c2e185475e4f059dc2386e7b1862914ed2b66044816b1ec618a45464a6f817a030c0588189052a065c7748e631e6a3d5c7a38f1100be02ac0cc819d1ede3c14330873f0dba197c3a886910606031405b861d0c2e18547b68f711e4a2b4411d8e1b14de3da42014ad1832e0a547748e63044a08a40e68add15b215e45684f71806e3dc41d483a502762d2a7b8c197052a3ba47318f570312017c7a38f1112cd3dbe79f8b049edb17342e0889d02720b7255bcf571e8e0a540cb80c5018602f405b86170c2a3d841fa8f5b068e2ada7b5ce9d15fd3c9654a8a611522386c0e68f249ed30d1c1fa4f678a323d9610082a5057a0c8c1884f0580be02ac331872f0d82198439f86dd0cbe1d44348839f067e0e1428c81fd0402072415e82251e0a0c427b1caa3151629d4075816b02a93d8614a8ee9032e3d7e0b18f5d9cce2b121f4c57907d13c461398f109eb7198439f86dd067a00cc02f839f1e1a0e127acc2bd03f53d5e7a3841b081a2d427a3cf47083210347a9c19d16993d1e06286150186169c28c82951e16065c7748e63031202dc02f8f471eae2d3c1d28f53085d3d5e7a380c50c2a030c2d38519032e0a547748e63031202dc02f861707563d4c7ab8f59070e0e14236833d06860fd40cc8a9e9eb3398c0c486dd0e7e19840558273085e2bfa7abc05f016e03140c482951dd2065c73180c30c2a169c28c8f4707563d4c0ce8f5588662d327a9c6170c2a1bd437b873f0d8a1b74333838501560cf41a182731ea30fd457e4f4f84e638f27a3cf35052a065c7a38ab51caa2aca7a3c0c50c2a030c2d38519052a3c2c0c48f4f165a2d3c0d281a9074a2a947a38b569e9f031430a80c30b4e146402f83ab1e9a066c5948199153611b46d083869e9b06740cd8b2a9e97395458f4f4781d63d1a7a4c64d0de93d1e02f846d023636fc1c34f458af20f9278bc6151e2d3d0e13982f30022004c0ad83e104553d060ce8f3f8c522c0279ecdcb16893cee2368ea49e6b3cd42d74e859d0a2d042098b489e732cac0d38a9a9e6b3cd414a4f378cba02aa79acf0b0b653cce78d826d15f10a560cc82949e630ef42194f2f882a2d0a796c5a9169d2c4e589852f16153c9e5588f0f8b522b0a784c5a916593bbe777827904f62b92777caf304ee2cba738ce7116893ad60e9820715b11afe10386be9d573b141038aa89d4f14847874e9d874a10b23cdc57907cd19962bc89a0852b0a5454986650f362a9a566c0d515411e6e105820f152e16a45524665852a067455180c30c523a5454d42958b9a170408b82951d6a3a7418182e3058209dc0cb8189018a017c1058207041e2b347918ab315622aa419c8ec51dde1e6c3328aae959b081c10582c1033a2b347558b1f06722c42566c0c31d4e0bcc35f8acd067225040a8883b035e250a566caf71d8a2b32753c6171d4e24c274ec295022e065c061819d1e4e3c2455a807b0416081c1078b1716120ce474e4f098186045c74a4eb5822e065c0618f09033a3ad474a8ab49d6b01ec7848323052a045c0618f270416081c1078e951d3b062405880c300be3b3c5848acf165a0a9476286870b523a7411d8af914da2cbc13880cd083a3ad2795c7571e531ce42df4f279d2a2caa784c323052a045c0cb85cd0b820c0c1718f091e460674755c07b04ee062405880c300be082c103820f16222b645ab82a51d8a1a1c2d4823b160229d45ac8b4d039e0bcc06684111d560892792c23b04493c8e0ce8ac09e130b0478483071d4f13544974295822e065c06280c3016e185c2e685c10c2a2aac74a819d05c62b945778295158e12745748dcb07ea2b9c019846d04722b7c1798e8f861224ba563c3091e110a560ce8aef1d4e030c08b8e9515ca17342e082e3032e))) (q (q (ReplayFast.packedGroup 6 0x3dc61058b149e0f0b2c7834add8596391456e8ee914de3d8e7748aff074a386403d818f00be3c4471e4e4581a6033406a8aff161e3bf45394add85960c0c7778a611c32063c03d805f015619743a786530c522b72598c5af1dfa2cc459ac037011d2cc6533820714c92b76043807b022e18545828235047208ec0e98add1c8a00ec0478a7694c312745988a61164e0a2c1408e2a94c312741658a6096630b2c24e8b49166a2bf413a8e19031e01ec02f8b310156034c5868e350c522c9a598c2cb093a063c08b805f0cc21cfc3398a61164e0c8418e82bd16623d8c5744e41825e2c6a59ac49d1669367e13f85ae966b18547204b3184162c6c1968b0c94c318a45a442cb8c2e185453082cb010e372c21183f5167a0cf41a38b35073e2d34598840d01aa18542d38519085e367c7b942cb94c20b2c598c283051a3de2165ca61169a045c1658b3116023dc40c68e6516560c8471a82d31ef32c441058aee9ee318542d3851914c22d1408b8f7f16560c847b88f791ec3102c02f83431ec13dfe30a85a70a32102c06a807b00be09cc055865f0cc21d4439f867b0d221b747a18f731ef32cf478b852f15de083c5ab4f7380be3d861d2838496631854530808516610b2e5308b45169a02ec2138b3d1ec22cac75a8b011ee60b2c7324f73822e0c741d28a61168a035403d805f1ee609a45888f77865a2c7a7b9c40b1c793dc615e8b450816035403d805f0dba1b7c39f872f0cc219d4055827115de3d8e1698e1f1e093d865308427167a0e9405d840b01aa01ec02f818d1d6a3d3c5804eb58c2a2cc670e8eb494d7034c0668a6a94c32984146828304ce031c05c849d0c2e18547158dcb07ea0d1c5988f5195d63d061058b0e9663063c03d805f01aa103c78080ab166219741d886329c573a645864a61822e187430b861514c238ac04383f5004e3d82715c61514c2169c715849d164e38d42d98b0d0a623a661058ae894c338ac530849d031e01ec08b8409084e108c59c8b271e822d0c1908f0501aa0af4075846d1d4a09a471a8b0c94c3127408b86170c2a29842d38e99010e3d4c1fa8aff15f23acc013831d1baa3c042d98af50a623b0274cc1170c2a2c9c57e831d010a387411a8ae9053e082c5864a618c2a02ec2118a6115f938ae08b861d0c2e1854715808708460fd42d38027068e3dc40644e2b9d3209cc7b1849d031e38ac03d805f0c2a3c145a180eb01aa103c055865d0cbe19843a787510e7e1bc433d86910dba1a140aa8f510b4e14647bc8b391e2e2ba416081cf03ed3d465a1840f0176030405a842716720e947868f7304493a6624e86170c2a3d4474c80870846009c1fa4f6380d238ac08b861d0c2e185474c82731ec63dda7b8cf71080d3df65738f7b84162c2a7bbc49d031e01ec02f86151686035420780ab0cba1d3c3788f770b4e3de459c8f170a5e2ba41078b469ef3103c06a8e9c9eef01ec24e8b4301aa063c02f840f0156198439f86dd0cbe1d44348867b0cba1d3c3248069017602d42138b39074a3c341128f7302aa3dd600280729e1b017c0e48013039e0e147868ae89ee705a430e823b1ed2027402a83fe9ed318742014e99893a3d447a98e991d653d4630a8afd1c830214530ce1d14c138ae7208e2b051e3da45954e2b9ed22cac7158b1e9e63009c0644e419e6201ec7a88267051e2ca47208ab69ea318547a880870c2e108c30e83f5068e101c01381170b4e03247b8c0dd1edb15742d94f519e621274593828f1c562c6a798c49d0c2e18541798f31004a008401380bf018208e47a842cb85962c7a7b4c61505e62c040428e1d05123ad611c8eb515dd3d8e043842307ea3d86064834701b6101a7a0cb27051e3d027adc0db01913d061658b1a9e63127430a82f31e6229bc0428e1d051208e40e98f411ea7021430a8289047200cc30b842307e93d0614a8ae89e630bcc74cc49d022e187430b8615159a021c21183f500660d1c2038e991e022bfc14482389e0301ec720c0d5074a390274cc61504ce09b4064823901ba2bd2566c61515fa021470e828914c308e457481d3052b081c56a4117832e045c06a8abd022e035414a80c50186185c30a819b033a2b3474c8f011e163cc45308b2b168a2d64179866494c33cc4780811701aa2b3474c819b0c2e18547a089a11ea618a45304f538186031414a811701aa2b347858b509e83066c08b80d51e620bcc5944f318186031414a811701aa2b34785819d03363ba47924f01822e03540628acd1d3206740cd829501862adc7858f011e32127408b80d51ea53c2e78b8b3a9c372d642368aa6959b2b340ce819b022e03545948b3f96a22b463148b4c959b06740cc819b022e035414a8ee9159a2bfc568861716522d34179846d13292b4614a8ee9022e035457f819b16520bcc0cc8117159a0a54785819d06f60354066806f169a29cc5a7849d08da0eac5a1898507f20f6208bc295032e031406186170c2a045c5688ab91b963c5c7b04ad1822e065c14a8ee91cc6062406280c300be2b440cc819b033a386c59f80ab0cbe1d4433d86910dd23d5c78b86150c2e3d5c6e58f251e8e3d04075815b05e63cc27a3caa71e8e2cba7abca9d15f62c947a3c0eb05e6056a7a2c00700e53d0654d8a9f1e860fa279cc3e31d653cd66e58f318f362c9a78ac6291e293c967b78af88ccf) (ReplayFast.packedGroup 6 0x2c9a045c22b085216bc037822b0842022c7988ab71c6a2be2798c06f1c6a29b2045c61d0112100a037c22b022e022c06a806f13152cce1608579126d262e2698e90814b109459d406f8456022c06680d514e602040698b0f1c2e0bcc065811700de185c2e485c106f602942718f7b16963cc45a8855115d60fe4276852116660f5c4c54f7b80d609fc06440a5845610840524f3186f62d2c5a18b510af23cc270bca73156e2bfa5a5c5c90b8218547bd40a58116035406680d3014a08ac02f861d0c2e18542e58f4116862c3c5398343156e2bfc17985791c2e1d4436d8071070a0e0c4c6851b169e13742b684ed135e2d2c23584771542264c094845e9c2f19ec34886e91c2d3cc61bd85c90b8218547988aea9ee30a347c94e438842045c56a8f5096670ea41cf8b328117185c11581171c86022a78bc3b10859009e04386170c2a0fd41a3802704fe032406e8da8811708ac08b8617011610242734f0d851a3c5a56ac5c90b82185414185a71d163dc2045c08b04e60634115807b022e017c30b80ab0cbe1d4433d86910dd23c347cc8e1715a93e66786822b022e185c7cbcf6709cd3e56105820f16250b2e0c6807b05953dae2d4820f169d3d9e212842916813c3611581170c2e139c045827300f6063402f80ab0cbe1d4433d86910dd23dac70b8f9500d61644330873f0dba0bcc0638b43074a3c34112823b0b5e0e9405a80c700d601ec0c6805f0156198c39786c10cc21cfc36e865d0e9e19247a28f671ee53d1602f8f449f2b3dac2c8837b011609cc03d818d00be02ac330873f0d0a197c3a886e90d2219ec17985c90b82154470b8ae91d26073c0fb820b06122c3458d833912f9385e0c6807b1c2d3e4e2d38f8f8a6216ca7bdc2830b4e3dc62d4854c9ed7022c139807b031a017c055865d0e9e1bc41158e9d022e185c2738f4188522d42045c22b0116185c08b8e42811708ac08b8a751f1e3dc413d818d045601ec08b805f0c2e02ac32e874f0de2022c7748f9314cb3ba47b5414f822e39e2045cf7104f606341158f910116053c5324ad59b222ce2532c22b14ca045c30b8d9115cd299608b86171b223dea0a7c27b031a38ac03d81170c2e053c5708a65018e139a532c0850c2a08e40e98f20829f017c05586610e7e1b742908f611e81022e042807b00be02ac11581170c2a09f47628ab7046a08e411d81c901163a2c32e874f0ca601ec59a8a70811701ec02f80ab0cbe1d4431a865d0e9e194c0a7803b040e2ba453383430115053e32f87510c6a19743a7865300f6017c56a8a65068600dc045c14f01153e4613d807b031a017c05586610e7e1b7408b861715fa2b7c7c88f939b222bea7c8c5211ec22bfa7b8c22b14ea3dc27c7ce8b1d093dc658280851c3a2bcc7b88f1d960a021470e8af3040e3c727c5c40b16753dde136827715c12cc630a82890b4e14bc2d94a758c2e045c5304a6f8c2e298621484e6859703ac1608ea484570b2c530822b14ea3d545958a6f16613d567bb807b031a185430b8dcb1f162d6459e841b04ea017c055865d0e9e1bc47aa4a7594c208ac58080871c3a2bbc7c78a749f17185430b8dcb1f162cf27c7c08704fa3ad27c5c3a5169908ae530822b1eef03545a64f4b95de2d642e485c10c2a2cf4798c5511dfb14844d54ab784fa3bf2115c2cb14c22d141158b2b156e2cc65778f4b0b5d2ade5308a6f94ea045c1408f77063908ae1658a6116b2105c03d805f031a09ec055865f0ea219ec34886e904563ba470b8b0084570b2c5308b59082e01ec0c6805f04f602ac32f87510d222bbc5378b010af20bcc0e7822a94df298457782cb16b2105c03d818d00be09ec0558a6f14eb082c5884a6f810a19743a7865314c201ec30a827d1dfa08d453a823b1669053e0a7801494c30b2c5308a6f1e622adc06a8b3116512ade16585af0596386403d818f14de298455b8f31165e09d402f80ab0cba1d3c378827f1f162ca47c0ce5516393a9e02f8b3781562c8e32e874f0de23a7255bca6105963e0459b8ab701a603545948281161d2ade1658a611f022cdc04386170c2a031c1fa8347067a099c70c818f00f6017c05586610e7e1b7455b82810b5d2ade1658b2f00be2adc5728ea716452cde04386170c2a031c1fa8347067a099c6e58e19031e01ec02f8b37015603547c1c62916a12cde31486610e7e1b7470c805f16822cdc1cf84d507053e067c08f831f1b034c06a8b291c6a2c3a7c1c2cb0b5e0b2c70c807b031e29bc7c08b2f04ea017c05586610e7e1a1432e874f0de2185430b8a611b963e0c7c5c6150c2e372c08b8e9d1f132c9418e832d16313e0e7c18b3a9f0f045c780cae51e020c727c2c2bd06413e0e13a811700be2bac59481cf0a420c8415e81f69f030b2c5308a6f1e63063c03d86291e613dfe1a380dd080d3cc679880d516a13cc61398e1900be02ac32e874f0de2185430b8dcb1682386474e8b5095bb3cc41fa4a6f85962b745378ee915f22cc671a85ae94df2b745378b31050e09f4783cae51c8b082c5844b3194de0b2c56e8b2f14c2045c7228b311dde09bc13c831d15c23c061968ae296631854043823903a608d411d8e19031e01ec02f80ab0cba1d3c3298b30965f38945974a6f85962c1456f827914dd2b7656e82671e0e3ba4537ca6f1e022bfa783cadd1e0e09f4165862915e6)) (q (ReplayFast.packedGroup 6 0x7444008273165a0854567480196060854564408b8cc21cfc36e865f0ea219ec7b08f7301162c9a18dc5d70635004e71a80131652004c08b86171002102427386170c2a274470c8b590836105c79e8e7293a3102430b86151696372c7978b4c90032004009814f00de185c2e485c10c2a02ec0638425085210847a080a515d62d0c2a88521144e267c2bc83071f222744538c29f046920060098a8d1c76004c5388a8d1dde20041bd8ad1031a01ec02f80ab0cbe1d4437486910cf601bc78e8a7d15b12006009806f022e185c2e485c10aa239cc5a885211002267c179862915b62c02546cf6b15d529c60098a71167d29f67a183e294e30634009807b00be108c2138b4315d62cec1a182770156198439f86dd052a0e141d58f2c852b147c796401380260a54204814e852b0a545728013022e185c273806f00f610942148421164a2cbc5938521068629f47b046e38ea21ba214ac013022e0a54204840d0822102c56a8ad8852b004c08b8617052a139a1f3c08504fa03221c6c2f30f6d0a560c6801300f6017c21284291dde02ac32e874f0de20a5474e8ae6852b01ec0c6805f0156197c3a886e90cba1d3c3298421084a031c05d806f0c2a0a541d28f6716720f9c1f18579000e29c214ac07b031a017c055865f0ea21ba4348867b08521094210806f052a2ce454683e2852b01ec0c6805f0156197c3a8867b0cba1d3c324806f1e1201ec0c6805f0156198439f86dd1e3a3e442908ec51ec20a52009c06f00f6017c30b86150dc6004c3cd838d16562b94592818f00da372c5938b371dde02ac32f87510cf61ba456983e2966f045c14185a915222cb457c83bd04e21f0a3cdc6170c2a103c2058e70871b004c371879b1dde39cc30a86171b9601ec0c6805f0156197c3a886e900de39541dd838d166e38fc0c6807b00de197c3a8867b1e8e04c45aa4b378cbe1d44374806f00f62cda1c6c39700da0cf41c64e558cbe1d4433d865d0e9e19240c6806f00f6017c72a8eb51e130bcc776cf7502b53ad6036865f0ea21ba4037807b022e2b6c79c4e558cba1d3c3248f4495b709f4548479b831a01ec08b805f0c2e18545a5828300da372c2d48a910f362b6c5788adf077a3d3a56dc18d00de01ec02f82770156197c3a886e90f860ef41f18b468f87017c71e479b831a01ec02f80070f362bc41de8adf0f8609cc0554a918c2a021411a8a6d854203223e1c05f0f851e6e0c6807b00be09dc055865f041e081c3a88b4715b619ec3488f431d8a2c0a009c6e300de01ec02f86170c2a02ec063840900262cac592818f1b96109c5938eef165e02ac32e865f0e9e1d4432986e907c6001c536879b15f129b630a8ab7046a2a445364ad38c2a185c6e5806f00f618740088157040e05a45678ee10805004e20486e300de01ec02f86170c2a06345698eef0156197c3a886e91ce6372c5768013166e38fe1f48f18966f18741f18b571d65004e371805f00de2b4c204807b031a3bbc0558e730cbe1d4433d8e3b166e0e5c330873f0d0a030419e80110026056c1c88519061a07da576c65f0ea21a4433d818d00f62b6478e8f4315d938ee577862915e52cde32e874f0de210242174aed8cbe1d44374840900de01ec1f18ad895a7063420480c7017601ec30a8423084e2ce457382770156197432f874f0ea2194c33d86910dd20f8c0038f4314e32bec55b823514e22a4611d808e951b063403d8f4315f6081c7628ad28dc701ec02f837b081a0e943718b4b1dde2a3471f8b2a951b0dec3718b4b1dde103403d805f031a2cda371c3a5081a01ec02f86e316562b940c78a8d1dde38f2546c40d00de01ec2118b27068629f47b0851f1e1129f636d8a678ea21ba41f14a3b94da2adc57c46e3874a103403d805f031a1b8c77780ab0cba19843a7873f0c921b745338a3b025201cc00380391ee62a342908a7c947701ec0c6805f0156197c3a8867b018e02ec037814d14763ad4762846d1522081c5494a678cc21cfc36e865d0e9e19241d2840d00be3952371c18d081a01ec02f86e314ce02ac13b8aef08da119c549813115d9299e1d2840d1c751b8e211818d018e02ec1d2840d00f6017c30a8f31015609cc13b8acd15be0d0c55b82350706299c11d86e31dda2cd2798c05f0cbe19843a8873f0cf61b74045838296af2adc2014aa5954a147c577846d15252a965ab846d1549022e0c6806f00f600441a1815b05e62b32037c06f1f1a022a780c0ab0d3a046a72dc615051e169c2d98b138aa614bc589822b84162b9a045c22b0c2e045c04584e69cab01cc0038382963b0cf41a18633168526ae16983208d1f38d459446338c2e18540a9c08707e9022e11584290b5e045c063806f045610947c4822b085216bc08b80c700de022c594831d065a2c72045c22b085216bc037822b084226ac0458b271caa2c6a045c153135601bc1158429165e022c13a83a5084a102406380c100f6017c2bc8e5b03fa0724319868e9cb718541d2898d0b92170472d4153881201ec037822b08522cbc045827500be054c59b49ab80de08ac0458421018e045c79889ab164e0c741968b1a935708ac21485c1084a17242a8806f165e031c08b86150af226ac2908f009e6301bc1158429165e022c13a84210812031c03d811700be054c05586610e7e1b743428f87039e14847b081f71f0a) (ReplayFast.packedGroup 6 0x34c065806f022e185c5878b2914e6385c14182f301021ed40648429002601bc30e861700e2261c546848d09e1004e39c80ef0116045c30b861500262cec6e58b43082a3a42009c01301de102435f808b082610645a18e431699088e563894082b3185c30a8e7081df004c2d7815901de022c0098117051e0c8411182690dd20af403d8aeb05a61afc5508a651c7603ac0c58f3a8dd3082c077422381de022c57f80851c3a088a0acc73901161c7c03d805f01de004c3748ee91e6602ac32f87510d2219ec5aa8b290116004c037807b0c2e0bcc3db815b02b2003c0748169044a08ec11f823d151229cc56b86bf00ae02d404e498b9cde2bca39cc0130b5d1c7e0c68b288dd303bc045822384162baa077c08b00262c3a045c08b081a1044205879b14ea2b62076c2f3058224c2052c6170c2a39d2045c0130b5e022c0098117014a0a3c19080ed0d7e0b2456440ed802603b450b8e5a81db2c2c2138f0d1cb50296045801300de01ec02f8223014a3ba435f8f330852108c21389d116722c9453e8afa814b022c11181170c2e285c596808b0446262c04582230b22004c037807b00be185c30a826d0156197432f874f0ea2192433d86910b66154c05282f313421ba40ad83b1001e03bc0768225047a2c4c4cf84f50bce148c38f87570e7216fc51a850f14790296009808b0446285c0528b311ef9285e213822a84471644009806f00f6017c30b861516122c2c51c818d1b96109c5988b0d1e1a2bd47798ae11eee26847ca80ab0af6267c32f85b30bce1d442a985230cf61c7c0ad875701de03b4794408b802616bc11180130c2a022c1478f6d0b4d022e00982230d7e045c30b8b2d01151afe30a8f7081170e94009807b00be022c78d80ab0cba197c3a787510c9219ec35f86e905e6262e1058ae48dd301bc03d805f1dd91afe03d805f00263c6c055865f0ea219ec32e874f0c92087c0378ef31dd9022e00986bf01163ddc1358ae481171afc111807b00be185405580a51ea60a2478f808a8d7f004c5848af51ea62b32111c0130b5e1afc06381170852088c4e889ab1cc9088e21184290d7e3ba406383a5002601bc08b805f0c2e18543748321057a0b4c576898b04d22c6450b822313292c66588846d152d2bb61bd8b0115fa2a541a18e5908da19dc77f83828dd30e94009807b00be1ba421186bf1dd2004c037807b00be2be457a8afd04da299a35fc0130b5e004c21486bf031e3de235fc0130d7e087c4c58ec104e22b824c5c07b1d4d1afe063898b0176004c03d86150d8208e40e98aed0d7e09ac79046bf818e004c35f4aed8c2a031c05d8117063a0c8c36082350476108c02f80ab0cc21cfc36e8aed1cd614641058f6115d12bb606386bf8d7e2b824c5c4230026262c7838acd802601bc03d805f1eee2b34533c0ab0686299a4c5c3a5002601ec02f86e99e3638f2360caf5014b082c56f4013822e004c774827f014a102434786c11e1638643748b2f082e009a374ce1900de045c4c586648d831a3c20484130832009e30b8b4d1686009c271468f8812185c206841108161e6c56c84e31e1a009c59c40a58d8202940c6868e814b1b04009827f1dd201ec08b805f0dd2029419082bd05a62bb47858e2516322bfa576c07b00be2bfc5768b1984ea02ac330873f0ce6017c70f8aa0814b1ba4360801304fe3ba403780a51e162ca47c18b22814b02945328aed165218a43324aed96a229962138b3a8dd31b040098f810d82004c13f8ee900f6017c3748a6514f202ac5948b1900f6004c774827f0d821ba47c18a6580be18542d385a915fe14645948b1d169e09cc1d58e808dd31b040098ee900f6017c59b8e3b14f202ac594865f0ea21ba43608e3b00263ba4037807b14ca2bb42108f4107d22d0a71dc42916992cde36080131dd201bc02f8b3716521b047c14b559dd22bfa59bc07b08462d0c5948aff068609cc0558a6794ce197a596c4e713a12c8e774806f022e185c27386658c2e185459e8b0116b2372c179866516892c6632f87510dd2004c77481170c2e139c576c06f00f62d645808f5507d22d12360c6c1002609fc03581170c3a038c0648ad38102021c20146c19c6a1b02564c42716310fa61a183e8951b185c4ce480188da046a360c6c1100206344e884251649200636080131dd2200453c806f00f6017c30b86150156197c3a886e9151a2be45928f35165d2a360098ee9100229e403d805f01561b0403786170c2a2bb43148a8d05e626842bc8593133e16ac29b8b3d08422ce2546cb01084a2bea360c013022e1b040c6818b151a2a6a360c0131dd2200453c806f00f6017c0558ac90cbe1d4437486c1165610845938ad186860f8a360c0131dd2200453c807b00be02ac331872f0d82198439f86dd0cbe1d44348867b016a09fc035806f14ca0bcc0ad8011001e3dcc112851904763d92532c65d0e9e1bc45324ac9874a2004009806f00f6045c02f80ab0cc21cfc36e8ac9165e2b44546ca8d162d2b4630b8615153611b450b8593070d2b2603d805f0156197c3a8867b0cba1d3c32483a500de3c247b18012951b01ac1668999005e049a400c0131dd201bc03d805f0852108c21389d110022c9457d8b3904e629f6055865f0ea219ec34886e914f927460c6818f16552006009827f1dd201ac03d805f164602ac2d085a903fa)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0b181171d0a1b743e1827d1ede01f478a86170106045c0b380e51506004c3748aa71c362bcc1608ea5128303344ca47c38c2e1f0a34ec0131ebd18de03e8ea4852b0a5431b80c70176004c0b181170c2e18547a08421157a2d0c0b38579005e08e457f463780de2cfc14ac409018e030405d806f0026045c02f86170c2a035414a89410dd21a747748f11133e2a0c0b3802f01ca07f451a83df1b963acc54e807d0156266433082bd0c6d28d621589d18a6e16aa34ec013052a2504374806f1dde1a724a0c0c70176004c0b181171ece3a2c21089410af22ce234ec0d50812031c05d811700be185c30a899f1506059c01780e504721a741ef8dcb1d662b9c54e807d058218ea34ec4090026058c02f869d00fa02ac330873f0ce6285c2bc8ae913a22a7a50bc05f154e2744579469d8812031c05d805f0e722b7c54a807f058202ac34e8eae933f035420480c70176004c0b1805f0c2e185455c8ac51b96399c55d8ec5156e08d403f8aa914c608ec055803b1d12023a14ac0c7018202ec037801302c6045c30b8615052a2a0c0b3802f01e608e4788859503fa14644cf8421142e289e1d280d50812031c05d805f004e1ce4543807d0072259a4cfc06f133e0a522cac0c70c2a02ec30b811702ce00bc11c80e51506004c0b1899f0842165450bc191154e2a7c4c5c5791529165678880d50812004c0b1805f0b2a1ed403e80ab0cc21cfc339898b00be148455389d1858204622cac0d50812031c05d805f004e2d2457487390b2a2a7a4cfc0c70c2a02ec30b811702ce00bc11c8f11074a0354204801300be1ba4792807d1c7926567288a768b2b01f40e782c10b291ed6582852115bd0a561d280d50812004c0b1805f158a09ec14a8ee91cc6399c21087b4852b004c5628163155626547338421052926560098eaa8dbb004c187cac5052b18a4560406f8026045c30b828307c201bc55a8b290106059c011814f00263b6455a817d00be10242118429084e2c9c5958b250686267a037c2950d1e0c3c14a85a900de004c08b85cd0b822d2c0368dd504460b8c5418aab041e2b0a347c61d15a50c3e08b8a26852b01bc1f08013022e185c05d8409084610a437486dd052a2af471d8b431506059c03f8aa101ca11b44ca830f0d1d1b7600984290dd2109c20480c101760f84141811700be185c4a08ab900fa09cc541816701562a7407286610e7e19cc08c8a1705822b9a14ac01308521ba42118409017601bc1f08283022e185c14a873915762d1403e82731506059c54f80e508da2654347c30d1d490a5614a8ee9002610a43748409018202ec1f08283022e017c30b868f1506059c01780e503fa14647b080270dbe09cc3978b01152a19d4400468f852a3ba400984290dd210241f08aaf04e603ba14ac01308521ba4211840901760f8414181170c2e0a54574873915762d1413b807d0d1d0a5600984290dd2102405d8283022e185c30a82951506059c01782390dba09cc13b8ade8dbb0d0c03f83a507c2017c01380ab0cc21cfc2d486dd154a0e0a14ac01308521ba420483e1155609dc013851f1e1d01be1f082830026045c30b806f156a2ca404181670046053c0098ed9156a05f40b1805f0812108c2148427164e2cac4e88b2480df0f841418013022e185c14a806f157a1f0e04181670046053e07180c880df0f8414a8013022e053c0378f0d1572020c513479b8102100a037c6150c2e0f8414a8b4b1b96053c2d4806f04e601f4009811700be2b54374879b015619743a786f1146a2d1c1de87c2946b0f846d5414f87c20a54037827300fa004c02f840d074a053c3dac6e91c790f860098117019a03545398e5115790a5600984290dd2109c2118409018202ec037827300fa045c02f86170156198439f8673052a285c3da8abd1c762a0c0b383e11541285e009811700be185c55c8a8302ce2a7401780e502320af44cc47b58026045c02f861701de2aec5a28a8302ce2a7c1f0c0e510010a56037807d04e6004c21486e90812017c055865f0ea218d4213842301760f843da8aeb052a2d0a1f0c07d0026058c08b805f0c2e2ae45738b3902ce073c1f080e501e6005401c8a848f6b004c21486e90846102405d81170c2e03bc55d8b4515d21a3e5418167153e03941608f3a80df0a0c009811700de1ed47748aff155e1a3c0418a17144f038c7bd4a1780262abc5418a950c2e020c08b816701e629fc01c816300be108c21484270e722c044a089d187c2267e1d2846d00e60e0c4c3c6d90c911c7e00981170c2e185455a8af901061c7a3dac06f0506004c08b86150f6a2d2c2d3806d06f614bc5488eb315fe2b7c581807f081609dc1de8e8b0dd21f0a3dac06f0506004c05d84230852109c3da89410e721ba413b829580fe1024009805f0156198439f86dd01de2af471d8295150639ec55049418026045c30b861515721c7c57d47b58026045c30b861515561c7c56f47398026045c30b861515762bf438fce7702cd1ba60c8819515462a0c56040ef80fe3a9a013c05f00fe18f47b040138026034c06a8b0f1c6a009a045cae5165e185c2e485c10c2a15445928521144d01be06680d51c2d009e08b806f0026034c06680d50116185c2e485c10c2a2c3c5948b511c2e0bcc31489a1169a15e42c98b43133e372c21080270aa1022e00980d5019a) (ReplayFast.packedGroup 6 0x15e47658ae3067225fa14ac61505822a7455384971df906ee05a80c10b8217242a8861d0c2a24dc49a857915e62d0428f840307fe2d6c02483d282fb004c30a8a4914862ccc52e416385e617342e082e3061e12740b18b58822f03bc0b385cd0b820294171861715f22bf456f8a95160a0b0408b8d911e7d05661ff83c700e9045e5828a370c2e17242e0861515f615443da893512ca25c4178849f093218942bb85711b2903be2e685c1014a0b8c0098283022e2ad455d8a45155e019c0708159084e03ba0accaab151e0b04337857b0aea28cc30b829515722b04236892f12ba189c177817c822f029408b81bb00da109c74582830c3a03b40708158837717342e082e30c2e2d2c14a80ed03762c9c5728b2516562a6c236849d12ba07d42d08a1483770a54179830f1e0a06ec5748b39168a0b04236892e861f088c0e28a8c83773c1424e8aef167a0b04497846b028a2d4a076c5cd0b820b8c00986171492290c52884e101d9045e14185cd0b820b8c009861d14962be457e8adf152a019c07082c1022e109c0acc79b0191045e54a8617052a2bec580846d093a2572052c0a5022e059c096815882cf3d7433741638af23d2a0acc0130c2e17242e086151492294452a8a5d05e615e44d084e11d16154477e8a52822f029403480130506038c08b8b4b01923a2c0968a450026185c270838d14a1045e0098117025a291208bc4290026390408b812d14b5045e052812d093a10a4009861d0c2e2944179899d026213c2077c68f01910296009812d149501be24e8b1e802701bc71a80130b2a0292009c06f014a045c774815902c6394472580131c2a3b7c74b4013814a01bc0b185af022e0564041828b00d638c418e83210376032421482d300262a5c0c98b10814b01bc08b86170c2a029404380ef1506059c01883f5018e3a5214ac4291695004e009829502c6165214ac013010e045c30b861501de059c01883f5018e0a52009c3e100de029408b828b063a3ba41878013036e38c2009c06f00262abc1348ed0861f01bc052811705160c74035805f0c2e05640418e3102ce03940dd80c908120c3c055807d00fe1ce2187c06f022e0a2c19082bd00be198439f8673023201bc08b828b06420b240098a9882c738d4037415980de029408b828b06420b240098ab2814b004c0b180a500de03bc14a8287051e056471286c10af23a6214aca831d2a01ba077c30f014b01bc00981170b9a1704140831d06420cb476b82de80df004c08b805f0c2e185403780a5156a3b640418a8302ce19d4017803101ca03bc5938dcb07ea2c9406384090846108438f823914f22cac03e8193093602aa077c013014a3b6455a86170106045c0b380e5004600bc037867502c601fc0778ae51dd22be414a8579165e0a3434e865d03262cac35fc4290d7d197602f865d01551a7620484131e1a2c9232ec05f0cc21cfc3398f59023103be0378e45014b01bc07780a50b2b08ac2d7449b80be1974330874f0e7e1bc43398e9d154220045a6422b88461afa052c06f0c2a185c0778dcb07be126c11580a4893701bc077849b0c2a185c0438117061e059c01883f50b2a108459f449b8026045c21186330062381c708449793162a9a0accb0d15ea15e458a40ef81de01bc2d740ef80de03bc35f806f01de05641878083022e185c0b380230062125c5708ae7072a14bc10b8af0892f01bc0778159061e020c08b861702ce008c018820b00de2c2c7ca8394861f004c708417d8936125c6ca415981de01bc35f80ef02b21a74037867502fa0a241878e2a8d3b004c08b861709ce1ba233ac1171ca229aa187c343082601fc7bb86170106045c0b380e51506017c055865f0cc21d4439f86350ce61b041878a931d46046a187c6170106045c0b380f301ca017c0e780150072082c540417d8c2e020c08b8167004618542d380c90a32032c2738f7700261ba47158413004e3d420acc0ef00262aec03780131562045c30b84e70026104c03f826d01a6017c37480ab0cba1d3c3788e9d157903be0378013022e017c30b86150176030406384090852109c1f086e902b22a0c0b3802f01ca08e414a80ef16162ce454e807f0156198439f8673041604647ac8ae681df01bc06386150176185c08b815902ce00bc11c829501e6004c21486e9018203bc0fe85190a6205f214acf1b1e662bd20beca27169e085c58740ef80de3d44715840900de3ddc00984290dd20f840774159802610a437483e1084e10245588abb157a2ae413680ee80df004c0b1811700be185c30a806f02b22ad476c8b2f0106059c0be8031052a01f413a8579164e372c1fa8b25081210841f08b2916560e940c98966852b056438f827d15f1056603781170c3a185c30a829502b23ba413f87c30d3a021c1fa8f7f1ef5056614a8013022e185c30a830f02b2021c6e583f5157200c40b34159861e01bc7778295022e185c36e87c309ce09f400986e9128219d431481588ceb185c041811702ce0394541801302c6017c03f84170af22b7c54a82c1023219d43978663015603347288a689283004c37486170106045c0b380e51506017c5828b59142e01f470c86750e5e198c4a080aa8dbb004c08b8ab90d3a01b456d430f852a045c30b84e700de0a5400981170c2e185436e808707ea00c4703830e8dbb01bc1bd8eef052a)) (q (ReplayFast.packedGroup 6 0x1d6c30d45bf8e7a16fa339c73b0b7d18d639b85be8b1f1cac2c740158c6a0052188c2f3031a09cc188466581d60184729466380d62662330c5db1d9107ee03581fa8b0f18542c3420380d6080a0ffc06b03fd07f603581fc840301ac1004239810a08e2118c085046108ce0428232846b021411a4237810a08da258c6170961162e30a858a8967185c25944b58c2e12d2257c617095d0e3e036838e824f01a4093409d810202722c4c6150b11161630a858480eb019c03a465f810636120b0c08302c1057e041815e82cb020c0b2439180da0e421c9c06d0725189e1ef81328c4b004c75445cd8be637722cac34d1b7115ee0268da48aef01ac6bd4575802629722b8c01314b513860098a58893f004c52b44998026295224bc01314a50fd60098a4c87c3004c52543d3802629221cac013148d0e2e0098a3e861f004c52242f180262942177c7350d350a5617d825c845301b41ca4225833a139a111c19d09c906ee38c86c2835b1b14377417d8e9e19e2099ce3500df01bc0cb8e511ed1045e0098a4e8117102c216406f82fa01bc58b82ef00df0f4c037808b0b9a170408b81ad028604b416e81bb02662c820ddc28d00d617342e082dd1f1e08020d6c11700de06ea08bc3d305e601bc0458ee90026187c30b8a4d0b5e06b411189790526228c12e81d1022d088e00986bf09c106b60458117003a3ba47b480db0102004c526806b0c3e185c146811703a2291c12e823d013a228c0d68db109c1045e146806b1f1e07f2037c08b1dd217342e0806f14f20f4c08b812d02860b745908223026704cc58d422381163ba40378a7907a6045c0a18b1b011601ac0378ee914f20f4c08b85cd0b82187c112822304c6012409680e302860b744cc81c904fe080403a808103623dec204838b093d088e071827f00d617342e082a504460ce400e84971331045e1798ee91cc6004c52a8a5d022e06747458a530686004c52e8579082e038c13f83e1054a08ec11486930e321bb41f2422582861262111c33901c609fc03585cd0b8204b416e81b1133208040158295160e3dea037c013044a022c2d482f101c609fc03585cd0b820c3c1e983f51ed20204096814305ba266410081c9093e088c58380c9033a01ba24fc14304e606340458ee91cc6185c0e281b709ba3a1c11d86b50d261c6433e86ed00de2b447ab449b8332032224cc06b0b9a170444e8497825a0b721facf690b5209fc2e483e10d0e144a1f0c0130672293a1e9c08b00263ba4525814315ed0e3605880b509cd0c3e2098f8a85e3109c786408b811605f6559801302862912045c08b02f90bbe009814314a1058e14485a682b3019c0268074826718541798162822f004c08b40a5810a187c30a8e490469022e04585af002602940998224814b187c0458615014a021414482350472074c13280db004a03142d382ef05e20c3a099c61f011618540528085051208d411c81d304ca036c01280c9085204cc1c6814300de05621c6c2890c2a021411c81d3061d0bbe012801d00260bbc526430f80263ab452440ed939e0c1c4ce40a58c2a029406280c30b4e02c405e808b033206747b4830f05e203b2187c0b1017a004c5258af515be0c3c1068b02861f012414a42f180920bbe2d982958aca01d2052c013014a089652a8143163506ee30f8143067504ce0098a4d03762c42055c663015503a609982e2814b022c05280e902862b8a074c08b014a29bc0318f77031a3da414a82f3039e06ec5a6840b01be01ec58880d70156197c3a8867b0d22089411d8e871cbe05a454580e902a90a5658081bb893a050c0acc61f0b9a170416d833b044502967bb818d00f6004c5248a571496293403180d708160bcc0e780ab0cbe1d4433d8691044a08ec11f823d147e291c04080531cbe036c520809d01d205a40aa408b814a022c55a8159158a18a4791415995560a4479381591d8a0824554415995762af420580c3018a18542d38519169601fc5558013148a06240dd80d102b2298a0ddcaaf039e09dc0318013148a02ac3308ab30e7e1a1409981f705822a3a045c08b02f9056602480b1017a18740ac417d802606ea0b1c5791c8d022e052819d0b9a17040be82e30116029406280bd002618747b48163044613841ff83c71dcd058e0d6829f1d79022e03d80a5018a39f45a58e8502c62c9c5728b2f164a3b3c1a1852103322a6c075808b0af22be451d8ec5159e010400a86350ea21b6c73d8f4c811703145a5808b093a067459541638b8202940628b4b0b92154406180b70b9a18540b18ae916923a4c14a82e3153e0b0449a82f3060e2bf45388944852b069c78c4163814a06740be80a5018a2d2c30e816316ae3c920bec1990149059e1e68074822f18a452d40a5814a2adc7b440ef9df6023a052c013014a03bc0b3811702fa06ec30b8295169218a46c88b44852b0bcc1bd85cd0b820b8c30b8615052a0bc417789a1092e15e41608af285df0dec14a861709ce0bba178c5cd0b820b8c1bd842505de1994111862906722c82177c49d1e0a0b04577429585e6185c30a8931126e12742bc8f9716b105f6009817d037729440a18b1682fb170407785c90aa2045c0b385cd014a0b8c179817d15d22a7c5a48e93058224d20bec11701de059c2e685c1014a0b8c0b18e7905e605f40dd85c10b92154430a829515e6) (ReplayFast.packedGroup 6 0x2b263548ac895a319143a64acf85523792380c03700e638a43804acd85de114a564c74d0c012b1e14281d903f92b0e7898ac19c46046255ec27f15652ade0ef81e10ba92ad603e82691db52ace0e881fc946f0d1451b4ab181c60ce41524aa98a420e1a553c0eb0fe12a9610b8cc69547179c3164aa181c62a7e0cd80c8953b038c542c19d0191298e2138392902b09f412581d304610e06075818b00c23bdc7418ea5002a3ac41c081f68ec31d843a044a39d9a128a408c037011905560c580eb02a92026140831690070a0415247fb81ce03ac5f547f180c23c023f2c05b00691f462fb85d4853b0a7417d809504c11e9e06380b503fa007403a460f883e183a3c7cdd70d951dfe0fa8cb88eef131c22e47138bea159c30641718e2605c23b4c5cf0a211c4e3f28815091e2022372c4431c0119ee221845c8c1f0d341c741718f1e05c440444a78c16170c28942498ace29a20b8c4a70fe2183c3f2881500f601fc3728a551006185c12486230cf605c43bf858d1022159c27d83f30a261cc46d7417180f601e453182ff02e119ee25387f10c1e01fc03d86e514aa200c30b82490bb22a12177c6d70cf5092625e87770c3201e403e862305fe298c17e877f0d721f44177829304911b9638986bd14c5183e2648808894f133454d880308be129c3fd86e509aa1da42f485c50fca20544048d890c1e1e9c17587d1061218ba54dc4c10886117a540c5d70cf1129e03d807f086e110c25388028fcb2a043f24a998886118a54bc6150c452a562b485109527026c2034a8b8986177c27d83f3095e2a2c2c24a9188862a3e1b984628fcb1f944044a8b8b22134c31542c5854e0c2416247e58f1e132453a847315161f9423d87f106e61192545ca7508e613243c7836d08ca2a2a546c74314e92a06540874295171fc423b87fa94bb0dcc28a47bf81e6057a253c4a709aa1fea3c7c1030f1e1efc52e8a898d6e375c76a4a85950a1d4a543c47714f21152542ce9f14c52a0e27d8584950325845314a5d80f601f452e4a7f89860fcc2574a7d89fe00d253cc6d714ef1d2c3014a758bbe180a143c287063929ce089846294e313fc27e803494df110c2574a6380f601f45314a6d853229b252ac4b914a929ae2f186031d420c9a35dc10f08bd05c635d878f0eee1a0c08281708ceb1b1433a467f9d3e19fa534c4fb0a25299614f85ae94c71efc52ec78f14b70aa417c4a59890a376252bc1d30465295621d84a494a70a1c7634a5181023d6a527c01b03dd293626184b48ce70d141e18dc08cbf1b0c33944df82a60d1c6d444ab89be062c25544df89be31240c98c8289bf06440c68195189512ae0c7818d18c906f621281970cbe12ac0de84de8e23018423687111b7e0482525c5010b09261e01e839f070a261c0394a49833e03e40af465f8956197a523c0e1009e368a522c19105820462521c0f3032e05d40af4a4182be38bc07f84ae931700c407a80f7045214e629c853f0ba90d4601b898a869f0d441a785d4947f01f41398e38947b13241ff4337866e188a51dc259030a3afa51ac28101c628d232cc659011928e6208840d1a5234742978a37878a0e3a51ac33105490cce1998622932b00dc1d8899494670eec513c073142f194434d8432942b37bc192499f89f614424ccc2830549126e034849a932b1c74039498b8ca602324bcc2591b2525c6179818d02a9259e12c862292bb06a44ae49658b3a03224aec28f1b6125062128392913b13ec2c54801868a1f0e2128dc08f6b0aa417a479b8d3610d23b1c2b50ebf1a8436483248ebb14bc114475b816602c418e475784b6188a3aace9f0ea51d461a28dc08cd3046c72e86688e9f11b409045bf8d7a16fa38dc23b0e351d1e15e83168e7f1464114473d899a188a39dc7310c451ce62138345071d1cde06983bb157d1cd619f83848e67109c064473180a6036c12d872f83020272396c28f063d1cae1b68d990a211ca630d86cd064d0d2e26481c686930d2c1a485d48e43063c374471f8d561a7a38ec64b0caa023238dc1690139197626882e18302188a16cc2d90b8e0b82220c06b0cb903be03c80ee887f10fc22040278826009a35ac07d0d691c6606a8f1687d301fc1f442cb84ee0b2a388c4151cf51c262a98dc88e0f35dc4ec416780da059a381c40d1ee51c0603c8b348df70eec6e146f78c2e36da039c05f00e5055603d8154811f01e4047409180f20242113c07d044d055e03d815682b701ec0ad438580ca0e121f2c07f07c90e0e0328382871301941c4438780ca0e1a0fbc06303ed048603081208237018408d411d80c2047208fc061023d0466030811887c701fc1f1408d80f2023215cc5db05710ade2ed82b68577176c15d44598bb2116222bc5d908ad11562ec8454856b176c15a46018bae1802302c5d70c09114e2ec84528ddf1d1c38046af8e8e1aba33cc7570cf11a5e3ab86968cdb1cfc33646e98e9e3cda373c74f0e591b3e3a786e68d9b1b3c36646bd8d9e1af2354c6cf0d511b9638e87108dbb1c7438146d78e3a1bea369c71d0dc91a0e38e86828d8b1cd439446c38e6a1c8231ac7630c69163e362858e8d831b1439946bf8d8a1c6a34ec6c50e111a6e36286f68d271b1436b46918e321cc2347c72f0e0d00563a880148d0b1d44369461b8ebe186a33dc75d0c3519e63aa861a8ceb))) (q (q (ReplayFast.packedGroup 6 0x11cc54d87ec8cd72c64033806d00d22ddc073806b172e2ecc05e802316a630fc5ea8475193234645e08a450ce219ac68e8c4d00ce01b40348b7701ce01ac5cb8a450ce219ac68e8e8d04ee02bc00b8d2916c21cc404e8253171208ec5d181cb0d6934a601f816b020d3476033806d00d22ddc07381690302041c01f8b609a330cd405f80bd063932ce05e80231965345e033806d00d22ddc05e802303162e04659c17902bd3266033806d092e364a61fc06700da051c5d94c3d8a2230de2e7846297cf0dcc6414b5380ce01b45d9806916ee2d4c369c14717a90f062ff86d307812d4e23484790182203258ccb53163201b40338c3717ce2eca5cfc26b04e22e7a61dc4d108c52d4e61d83b1187a2d4c0368d1f028230fa643c245011d30ee0368b19187a345c5a981411875320e27c8510987b0e9458c806d169e2d4c58c839f074a050461e46bf89ae1afc33b4c678d9a0c92624c0bf015e0ccc4b382a496332c6461bc14716a530d65b38c35074a30da58cc06700d62c646338c49176d319e58c806716a60e9409d8b66963301b468f806700da2c645d94b5398b204e45a94c41840e32825b4c6011bfa0ada3fec4e10c451f3e3fe82e90f9d2d4e0368b5316d231041dd8c3e96d30ea41d28c4296a701b40338b5316d12d6e5ad87ca98b301b462c8c6707520e946954c679a420eec68f43bf80da019c632870918ce0e845ef43b7876e353c1df8d52876f0ed41db8d6298d70e7c1d583a91ab131961d48c6498cf01b4033870917c531961d283ab1ad51d863b08a1c98b301b40338bb317720e845db4c4d82be2e02625cac915c9189e313849895b712e456d4c4999820eac5c1cd2f0a1e2e0a58cc06d00d60e9458c4be797620e645db4b83840e32625bec3a51aa92dae5ea8d4f0762356a58cccbd077a34942878b1896b7081c5ad47cb80da01ac66d87cb19b12d6e64f83bb19392d665ac83bb077a358a5accd5b077e357a5abc32306012d5631a874096a72db41d08b6a8c87190c2ff474b89f2144a369c6d30e952d462908cde8a9f1a8415d454b8a9e170c2a54b4f9a3e2d361cf8d18951f13345474b4b8bbe18aa5a4c3f30b092d1e0c58aa6968b02f40118e0496871d0c5a0c6a105692cfe033807900fe2d7c1fc8bb4966f09e41358bbf0b522e9a060c56701812cce59d8bb28ff301b40338bb307462ef2304c2a50b65030630487f901822cda3fccb330ff12cf621c8df88f9f158c3e74b3b874a0ec468b4b398bea0b9c3064b3780da019c59b8d67077a2f5a59bc3a507462f9a3fcc0c10ff1201e21c84528ff31fe4035806717c2338410785671add1fe66fb806d00ce2cc43fc4763854e1d8a3fcc8070c1201b403387f907420eec0608bd6966b11ac6264987867e261a403c06d00ce201c598c56d07b52c8664382111965201e30487e10f9701b4035806707420eec5cb479f8fc211d43fb4609818218223c4c205040e2eb2357c2fd0f1518263048d690c121abc3c4880700da01ac034879f18b2319c1d482e90f961fe63ce85cd16411f2e034806b18b21e242b6820f18d51e7e03686af08d635723c4c06d00d2019c5f08b7d08d62f5a357c807017e02f4598878905d60ba418f86af0f3d1e26304880716621e24173879f03ea17343fc478980d2201c05f80bd0f961e24174831f0f3e0c2463247898f96201c59882e90f3e1e24105820705820afc3b14b31817e02f403582eb05d21f2c18f879f06123342403c06701822eec30480c100d201b40358d311a46317c66283a908d61f646ec85f30bea1f3e3fc81f50f3d030606080bd09c904860fb8e2702411e2e30b8de28d5f01a40338b7d05822f1a304c6af017a030427286091a591abe05f80bd100e0bac174831f0f46019c3e7878b06121aba403c0bd01821394598860d0be61fdc599837f100d2cce24887e0966301b469146af854e17ac6f887650ece1a8435782b50586081c1048bc8965f0c246f88b2d864a2cae366876a96530bfc04d8264964f092c1524b258dfa3b52591c20b040e323a590c1f50fc52c76036806b163713e42a64b1980da019c5d98207192d2c562e785d303c52c4e19f839b07052c466dd838e961f109c1c74b0d8a6e2aca4d5c28b13552c2e05a80b30b4d1bb61f285990d221bb2584c49d02b52c1e03081931db52c161aa85d4960709c40fb4adf892a05a40a88e2f17052b6606c80748e17089c34a86c10b3116de56f859882df1c2c0b74485890a38022dac5b50b6e2b62580c3f30809202e27c880a95ff0bfc04d826086c70d8c1b8803495fb0c241934afb89062a6a3acc5db0eb12be66548cbf0af2332257bcad505f30be43ba87bc95eb143c2004af1810e0214578480b8ac214423ffc4c309651e960438083098a12ca3bec02b03f50be617c87a50eeb132456942f995a61df40db84c9096e021c042877509861ffc0a882f9113a202a17cc2ad0b1a0be2579c4d108052bc62e1858a95df16443164a8d8cf22a32576c59b0b592bae1b6851095d319e43a186048efb07143be4ae78902117256ac2fb15a92b9615382b695c312fc3114adf8d223b6a3acc7590cc10be611082f895b710ec22a4ad988aa2ab615b86fd8d521bf23aac019005607ba362c0b70052049a17cc08501060be455687548d731b1435c46758cea15fa56bcad10c012b5604080851cad) (ReplayFast.packedGroup 6 0x2d0e1538b429ad3043401a46478bd213543234d6784a2101a696c03102a529ce266837514e534a617d86229a3b01143f44d19808a1f1a0e5c1cb0d91345e1b68a929a0b0a441944d039da6180a659c5eb061218b202ec4f50bc2017264ccde70f692b3e2ed8ace992f0c1c50e8ddf0f69321e76a8c6b9bfa2872626c42305123132634c1e103a6144a632c30318b30bec14f82e50675313611c803302a503060608766989311ec4fc4c4195ca30fe6f4862c97bf0db44054bdb86ae14420cfc19f01f205825e8c60315cf1d0c35086f915cd2eee37e8454975b2d0c30247098abe13e43844ba58abe320a384c5f30a8d153e2a787428df71c2437d4b9f89aa28625c2cae50f1e0ca25c1c0d71c792a1e21c8a869703108c2d745bf89ea16fa5bdc37f0a452de62b38512950f04142f18a8696c30ddc5adc1ed0a290f662b4836d07b1243e2eb85d9121d2d660cb80c896ab0ddc2034b538cf21d0c50e4639860e18e23c2c0450f091a0634082ba969f04145a7476f808a1dba5a7c4590dfa0aea5a2c0450fad2cfe0ec828504712cde07981149613065c0e34b0194f618b2573c4550b7a0ada376c4170dd91c460c987109317109c4c5402781aa009a553c0e3154d20362f1880c958b010464343b798d60eda55dc18f16112ae62618b009553106c5544aaf81a20232550c2811541265606889948d6b09cc35a43e988260fa2555c4c715cd0f8e20583e28f97068c3e5438183460e02549c4d1152526ae0d289aa8e5b0c246f846f783521cb20b3c0e102cd004e00986f682e301ec30a861700fe2aec6e58ab900fa2abc7748aab1ea62b142e485c102e1068630b81650062185471780c502a606840374ad980922b622a8c429051203220b8c5210aa205c2590c4250ce52c6608182ba960707440fd4adf84fe080255ac201051a367a397c0db0e5d2a9e19c81c6953707440ff45d38ba60b7a53bc1cf160528fe02b8114901b11dc21c84708ff317dc27c85468e131fe438446fb8ff22f7c37d8be28ff331945ac47f783461efa077c0d1082203ba281c5d50692140c01a47f38bbe383431543e386820f8a3e7c52f161d0cd6590820b06691f2e21084ad09c51ece28283f10b09132e2658d9a8f470744101477384fe07f2048c055013901765aa8600808b01a4048805d008a1dcc1d483a518d11dce034806716f60e845bc476d897210ec22947478c563634301405d80ba01160a38044877f09341524381895a05821a5c1ef0a2906d60da8acb15690cbe196831e83971be4229405d812201741d283a9073e35540358cdf077e143c620405d8122017423587f7012201741d0806700d62e641df846b008a1f3c048805d07422c64235810308f62a6c05e80670fe606e43b98adf0f6505ee36580c19dba287202ec04501222c6403383bf17ba0e642068bcf0f460304264817b065e072c073806700ba18ec03c807f16c60fe45ed432f80ce138406880d716c631245d641cb80ce0304264818b170a32cc0e5417b80ce02445ee80451632039c206832f00d62e6c05f80bd057a0b0418f8bc4818301140488b1901ce019c5ee840d065e02fc05e876d178a1d1c0228091077e019c5ee8b1901ce1034197834b017a02bc0e3838101821e8c270805d0c76062c5c2817b0c451e8e0358067173609ac13c8bad0b522f921a5c06709c20d2a3b6c067017a02bc19781c7070201ac5cd84e100ba09dc16081910c760d2e06880d716c62eb41a58c48870301e403d8b6302ee2e12197c06b00ce2e6c02e8339065e2eb45e2826b01ae0b040c8863b05ca1db20e5c0670ff903060b4840d00d6019c5cd80e7017e02f402e8025030205e417f8b63170a08c403c803f01a2062c5d28271039e28fc1c08747178901160488b1900ce1f2c5db83990ff22ec406080450a1e2e1a060c7a300ce1f2c58c806916ea039c5db8091081a0e645d880c1032611b453b86710ff201ac5c8805d0a1e2e1c0e5801506862ed41fc8b5f01a22cdc3f847a38f96019c0488bb707322cfc5d840c18f96019c0488bb7074631640358069177613b4060880d154e1e8c16c83030ec12a9e060880d00ce01a45ba806b17220b043b04a778f96019c0488bb70746316458c806916ea039c0358b91148a1b4c5dd84ed01821d8440647cb81220eac1d2806d00d62d3c5c18cc08f3f01a40a546d3832611b408d409180da0244369879f1676347a3cfc09100da1b4c3cf8d25077a347a3cfc06d0da602440358cbd040e143c64b46d3812201b436981470f3e34141dd8d028f3f051c048820b0f951b760c981188da70ce40368067092e02fc1a58623156209540a38b5a869702f405784d1069519ae26184028cd30c1c3b0465d8bc611bc36e8a76866b081c648409180ce01b458c8bb30cd601b403386d300ce01b405e80af0cba114423d8bcb0cd2024426481c705d62032048c06700da125c311806700da02f401183351a2e3134033806d00d22ddc073811b0ce2195400b806b172e02bc03d809116c20fe404e8bd117a6094c12c840b17522e7c06b8aa6812300fc0b5809104760c02334c3970cba06e43cf465d80ce01b408180bd00462a6c3348b610cba2e040bb81608cbb040c54d865d0ee61fcc0a887b28cbb019c036866916c2019c03684970cb919a6033806d00d22ddc0738b451702062c3348d289537)) (q (ReplayFast.packedGroup 6 0x3c42609ccf71826091464a4f118a263c4479cc05b0a212bb62ae8aec9c5b155c4fb4803818638b23adc75b10053cde58589989e6b16a45414f33816a0a92798cb811c430d540a94e159c42385411f83e0955f010c5574ea783a608da0eac5d103aa3a9a527c02f149d3cbe1a380349e5b262423d899099c307d45044be197c2328c1038ce09e53039c08d4f27853e0992792c8d903ce248a02ac1b700a93c7e319806e95472a8c3b586cd1e3e2762791ce5114493c8623d89f29e3f3a1446c46a38d460ad276fc8d50b26234a487c5db121d3b462f48ed099eb079c6454cf1975e081c65c42e1851607f202ac055098a185c1704c67851e169a456ca1d18ce1d3239dc97d0aaa25d21a5ccf50c5233c2049cf171159015639d834b013601540494d9593b23b7c47d409381263652447c8a70cc2223a78ec46d168d365626883ff02a6031c6ca4f1981ba3c6239dc05509f61454268873a9e2b0c1c193473b8c2a1cea6d5ce850f1e19825eac4fb1506162c0e98f148697026c02a834a8afb13d42c6857c8e3f0e745ea42c5960a1c7c16248b58aae2302304c2211931015604d88b50aba362402a81ef0126182401980c70b4637046d54f058b8a399a70fc5f71d9e17524a4cf05129124ae183892a8fe7387c3f94f1b83ce0862743c1e70cc103b630287430df21a8418d8e870eda03b2743c90d1d0e19844c84f19961616ba78bc55b1e2d35c61d183bd176522d656c809b00aa22d41fc86271ae13c5e2ac88da9e2b162c2cf82309e2313ec2c58ef90a2522d61fc88b48cd319a43a34edb851a078a767c2af1e2935be03580bf1db522d66b785ae8cd322d433488a7914e164c45448b5916a22da6b7c09b1e2235ba591cb231d9d35be02a84d11e2e031c062831d1add3c5e02a84d10b4e0a3c6b7c06f1add01762eb805c9e23026c02a86151ae313446b7c72f0c452c8e7888b229a9335c46a486291add3c5615880349e270a340fe4e039c0601ba6c7c5df1b1d1d1e2ef874692932604186894892ff275c2c989d48fe71fcc3b08f13061a25fa789c9470b2625124bfc97f0b2625f270fca1d0ec21d0418383091b1624dc70f89349e2308441028b909e1f2ef467f820b198d3c3621e84d51bf13c2e0c381ab1c093c2626980c095472a8c5164f0781362bca747c3071d1d26d64ec89c108f626d25d3c30705e92c8e6588b23174d3c16184830712713c0e07a80f70ba93c06248860a9dfb157c2f9854c9df7066c18e4ef5969632c41078ba69de713142574c998cc20c1c64c4eef85520a9c4994de99bd232ca776c2ff1b2f18546cb4ee983ea373a773c30715453b7e4bd8c6b98d6198276dc069017a0c7416c4d73889612c23b1c3050ec52d2e106821717211ace3598d72818303045a54ecb9d9636ba76cc9b108f226f276bc13707ad3b462f38a1e9d9f2e1c642820b191d319e1498c669d9b0c2419249c9887610e44e44d0b9de210c2653cd0b184609146534ecb8842137a764cb2b0c593b1e37186f29d8b0dac1ff4ec189aa233234bc6970d913af6778842c836b09a40da4eb58be6158c30644578dfa115a251c5e9087a1354251862e95bb021c56e4eb38ada39ca6e4c5f31b913abe3968de99bd22c1245ac59311693ab63c782b68a4b07d42924eab86d639ba1a9c42306a6054a399c06d0e653aa66eb8e5a839710e40e54ea78a22016c0f74d8f9b1e180a739c4911ce50d8e1b185109ceb39d425a4ea38bce27b274cc02f0066113274bc0b509c918ae33c87650c55190e2f186431b993a5614681fa9d270d5c28b47d189f21f42748c5570ab6278a745c5e50bc225625aac4ff03dd025e268809716a93a2615385e505853a1e0f388c69d0b0a4c1924e819246241c23d890c9cf7255c23d894e9cf312e44e74e7787d60ffa6f3ce791bce39da73cca01141a11e44f0454b9b82152a73bc9fb08ea286a1a5c033003e13f41a54e7588421392574c5d715d139ce17586129ce3157c3084e6f899e043c2438464965b2cb43164e6b83ce0ad2733c54d0a9239962138dc09cc7075c0f74b4196821d9272dc1e716093966028809c9caf153c3024e5586061902729c5531bdf37bc2d54e5189aa286a724ca25097621fa1dcc833097624621d9c4cd021e118a1d3c3b907660e9c6a64e4782062b92546c5d71519391627c855d0a21390e0448da89c8316542a54e3f89ea384271dc479119938e621185b08a0717dc2814e31940a12ec43646418c821802715c5911d6d38a618487629c4b18842034e23897a12e443a4e1f8b26179c3154e1d8972246270dc1531c33108c2d54e17899213c2556caad08b138461bf855508f238425ddc47508722eea708c6030e921b0c2914e0d854e17bc31a48e58bc22392703c6c316f713d42c98b7a9bfb156c4f04a7d8a2e144c1bb8a7c9bef3bd42d94def9e0616ca389c2e90e25379e23b847b13d537962ad88f2959b17645664ddf8bea370a5a1cb431b0137760f382ba9b93158c6e1c2e90c1936ee2c885ae9b730a442d84db78aca16aa582c2a705690d4e1a98b049b63159c2d54dab8aba36242a585b10ff21a326d2c1e51b110d56019801f06a9368e27a85930af9367e21180c89b2b0a945c0435586aa0d1c1a54d91808a1e725e8c5b517a136362498cc29b1313e42ae851285df0bbc22c4d858846169a6bdc0450fc1) (ReplayFast.packedGroup 6 0x11ac23e4e31806e01ca17bc2ad05ed1a4e0d1815e8cb71a4c32d4e23908607d443d4e2189f23baa70ac1d9050a07ea6f2c41f069a08a26d5c3f314993656146820097a3041425e8bd09b0f07e40f74d73899a101a32fc65f0a4529962c88a648127016c0494c4d88ee313453a42c58bd60b124b8c49d18dd1c6e4b8871b0d6935260cd8e329a73064c2348f289a6b10342358b12846b104c1a1838283c308d411881e10b0903e607c838086570cac311474f83261d3a695c33f073611441ae4d2189f6161a683cd070d9114a60fa85289a1301b4033836b07ad1aee26786ba9a0f25846764cfd898612c2679c10515c933b615482f685870ab41614ceb86de2a52672c4bd08b1329e1548634994b0ab418282c299470a7c2d94c8d80da019c1ec47e180da019c02283d90fc131363a186f9100d312627c806d00d63bf261bcc370a29202e1b7880a956f0a2455b8238987f150c7894c21899a3b1260fce231c612b162c08c4c819f033c56244c5898a35ca33dc4c10cf530662fa8d869827175c772463b80c218ea51cc40b147130461d8803d00e52d1e03d8b46981f01346fa42ef8bb20bba605c1051da92f8e1418a9c95473ab478a49cd9892282a14bc26504c60a5c11c49bb8102021c202471f8106021c25a43b7876e2f3c38f8be28d470aa418386a29373168c2d849b78b8a171c080436989fa0da4288489f913e271a4bfc9b70b2626e2488c5df1da115062a085d480ab39ec4b7402580aa009426782408ffb234c13044478886111c702416389fe07ac2894025804a0bfc02a81631b1215740f587fd04c216c4469c59b0b4608e245ac1971c09058e02a84d1080e009402a82ff0ffa098445a850f1e0e16c471c858102c51ff60128055116a06e42bd84d105fe124c6f387fc916b134417f826511620a8454b837700ea228c01786230c2e045c09c8f0a9163098c1328515053213fc27d8238915b24343b689189147098c13282990471227e4dd84751399223e1838c3f0cc100960dc8024911b167c79e85ae8fe7088412347d19db211dc23d89b2804b134402a82411bce06e401247a59e6e16ca3adc3f51c2a0e2a39dc3070c1119a6149875a8c13079c6d5457d86d21114231435586e639121a5c59b0b0d009601284d100aa09061b9840682f3087c3da4025804a05e40db88d91e4a27644d489230c1228ba0f1c3071d0907561a58cec82f300940db84fb03aa144c288805b1df2161c2cd859113b205e455141d589a2015420188a709f600940db80551e7e16bc2c088d9092609020bcc307135103b658585b08127021c797402583c603b404981b709a201541aa8d891d4e100c6c48e4506ee07bc0e8802b004a0754527836709f21fcc72086171e0a16440bc87d10baa1d1c6c782ed0a7e124c0ca8ceb1986348467e8c191a5601f41398063081a0e8c0678e3c86ab0d5444781b714ea1d0c35081e301da024c02a84930afa07943d2866911f6198439d47a594ea1d343668d8f1d0a25fa334c307134a15544c44355836e03b40f1809300aa0d5426988b10cd10d5645181b703c603b4049805506aa3bcc24985cf115a144c45988a503ca0c1c446435581da078c0498055116213444518d73036e35ec3d281e306aa29f40f28a750e861a84049889f0b62164470783071149228e0f180ed0126134402a87f3080a0d5c4518a750e861be4748876d111e1a84249857d03ca22d422985bd08720ad448848b59c3a19844ce457d8afa144a451c09301da078c3f984d100aa10141ab81b7114622c624988ad9a123084122823f194a3a9c67948a394ea1d0c37c88a31a6a22c2447cf1711691fce1aa8e3902a515f627f8237048315f46728c110482324a0f1c09303c6134c6dd874683c7134402a840309a201540f184068afb15f411e8245181d15f6605823f1919078e45683eb0aba0d541ef84d11ae61e9444781b701da35ec2a9809300aa0ddc284850f006a078c2be8ecf09261fcc4698629194e058c76d85a691a7328c60f82451a0d1fce6dd8d8e8afb18143a1872506321fcc1768c1306120c1c31489370afa24d20f1c5530b5e16440b185a71c1e0a344698ecf03c5234e1848307112522b62688055115a100a451c6050e82362c3a186f91a6a228c4698edf1dcd34d63b688c697730c1c17b48ad81da024c798488f836e223a453c50f080d223e2a98d9511f6079c459488d8c0a1d0c3508d8f115a229c4478661111903b604985b309a2015420183f3036e154c04984d100aa16bc2c8840706ae03b244fc89f0cc2221a281c0ad01720a92049c1b709a201540498e451b120ddc0f780250a05024e04981b71e863cdc2d5409381260a442a98ed30c091d6e3668328812706dc26880551a32024c281c4031b1239141bb81ef03a200ac2ae81d50af6293c1b384f91e6618cc782850302f20bb42498cc3041e2ee20bcc50305da124c69940939c42015433581b714ea1d0c3508e211e863cdc68c8f4b1e661d6c40184d100aa021c1aa80931a6a038c7bd8617080e025c311850f02f213946b984b1162a00d2049c73b01263a1c6f24d3589ca35240a38d351a7218a46894d7382ba35ca7a5c27d046938860db8f331e86134402a8e2108053d1e27284b29e67031c7994f43836e3d0627d8f3f9bb63cf613e82830b0d3cee27d8d890b3620542c34f1189f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd243f247f58b52301a3f9c32d17e9049e0938be88427084c5f947cd874a0e843e68b5c8dcf035c37386f108363a72385c2750e15028e13e82a50496028c5f68bef040e1f7a3bec62917ed028e56381d917fe1df4051442f9c2a0e161648bf4814709f456381d911a6301c2088b3f0ade1464152824d14be2fec31183f717f20cfc1cc83850dc239fc34886f50b32028c21747eb878e013a3f3c20b0fbf2d743eec14317e91f36600814917e91f265638bf08f8f10345ff47c1951233b23dfc3c50f9d1e3e742878f1cd51aee22f86bb0f7d0e7e1cf8b7d179d0e7e1cc839f17b91ede4a28309060e24d23d8c943061a25ea3d6c9c710c2041448047ab884e30fc2a1803304511ea613c80ee8f43039c31d417f82fe1e423cccf450e051e4602881148f0f022c2bc87838de61b8c1f2478180b204523becc3f13a11dc606a8a328ebf109c11446c580220e0a104c2091936331c1038bbc84131b141078209170d1b16642821517211a8e77a8f0e89b70c1c184893289570c2449542f99e7a167c2d64021804216ac2ce8df70b660be43058af115390efe2f48ea285f316ac2ce8df70b6600845ad82f90346032406e83bf0f96136a1dfc2f903462d6c2d5859d077e139a17cc4ab098616ac25583f3091e16746fb85b30c2a0be431144db8cd6138a25ac0e1009f013c03a43af875e356a255c48f09b90efe2d9802109b636cc06e83f31b5d0be625a84e50b8a173c058860d0b160bac1df4021808a1f8430a8d930b6600843f08615091e1884148860b0c2617d4199879d165e1f1a010c7e10042123c305402189a6171453f80450fb213543ee401980421df42ad87710042156c00c877d0d8a1d7c17c86a309561e1a351c2a91b120794330869f1d3e13a43518151177113a62fd84ab00490be625587e680332b5417c82e50efa2d6c00c8085005607bc6c484e910261e443e081e70f591df62ab80208ee31ec45ef87c08ebf1f4c5ef87c88d8b1b142618775016d1b1601084ab0ab61f7a351cbdf0ee11a6621c847708a918f61b787691555171e2668373137513a601085571b121e0225fcafd0e5912ae043808106da1002010c0211e8502de05d80b7010e020c7a34021804202ec0168229004202ec04380810b9a19cc20044158b8e17442a3407785522a8a010c6a30d3200842fa8f4e80431d7c05b8217004202ec043802b0106154c03b84d31e9610542558d830b9a12d427484e489571ea459787d2882b3d2c05b80bb010e020c28c84bf017602e42e78f510b4e36c203bc08701061ffc3af8021016e02ec05680b90efa083c3c1831f010e0214041807718da32b4655849d0f6e1f3418287a080ef1d7c01080b7017602b405c877d041e1e0c3628083063e12ac02f8087010201dc3cc8c7518e630246228c71082a0eac066846d04e618f411a47998d8a1d7c05c80b7063e083c01080bb015a1df40438799199a315c665849d08da1fd23c1c0b9016e0c7c0428083195e33443cc8c768ebf154c59c8af68d331f145ad88190d46085410b87ab15aa1e0c2c687f30d32375c3af47ab8faa1e5c31cc6610d421b2464c863905e60c923afc6610f2d1c0606687008d4702e401585530f561a8c3af81fd0e26205c2ac87eb171e050c64780810032021401581ef04c20bfc79b4b8f8f561a8c38988170ab20f643f5475f8f56154c6ef87c519ea2d6c14886a317461f5405c8797171e205c01581fd0106370c65e8c7d04120bcc3af86609b8702ec05c851b0a3e169c6644cf58d46205c2ac87eb02860f625c7c6a3102e00ac05c81fd010a2e3c0a18ca90a3e33a25d1cb5b10321eac56a87c50f06088417287830032021401581ef19ea1e5a351c7ab0bee154c6c481e50eaa2b546e187c50f2e1a8c3ea47ab8aa6394c3d580ad00322f7c03a47ab95ee02ec05c80b7004202b418b877d163617cc3d582ed1e9a1f525c7cba30a3e2e3a729cb5b0176394a7a9c6a1160912fe27284bf09691eb61108c8a8f330bcc3d683090f313d4604380850b153d3e2a98dc29e9b0c245d74f4b817602dc2734f438eea203a79fc0bb017217342d34f378c420db42b484070a2e3cc677085b28a9f153c50e42b3806600c41594a4d899a0dcc61b4693909a12f44c844af949a1a4c2574f2f8c2e26825adc085010e22721bcc37916b53c9627f81eb14b93c5e1838ec99d923c52683cd071e293c2e1f68584823b039c08e4f05881a10ba77ec5e515922c12391c0d5144d191632287229627103423e8b130db21c12779c9e1020a2192775c1911e513b9e06a8c109dcb21fc0828a0c9dbf03146d94edb97c616aa695c0471a553a5e0ce8e968a4b17bc2924c9d9b2a2b7c2d64c61998e31841608d128fef29343fb84ae97172e2c1d48c9c9db313341b9845c97c710a45f14ad1861a17942ab82c315a22872161c1f505852dde02f806100ca2dda5cec213040a2e72769c05f01a609a405543479e3e0d1c0374ed1861a0ab417a434b8a020d2a525c59b149525f6686851f197125164be830d128937ce1448238994b17bc0fa8ca499ff35f41828df2991f323c64d8cff040a331a647cc8f042608246584c8f991e08346424ec5899a119257ecb2b15f93ab62ec84bd0cf1398e0268e628efb1df40644ea7807601ca73dc20103fa0b3c0ee4e3d81d6046a71cc4c70c450c3e0d0830e9c67) (ReplayFast.packedGroup 6 0x385477b80c717e23934179815b092a161c0a98bfd15761eaa00dc14f17f61f1c409814f029a154c0cc828d05a614ec5f4818b00f62fec03080fb01ca00c400d8023005200bc08f8a5f015636f42d2874f180610a4273844b1c3e07ea0ccc9b7082a151c2e78100829f204c5f4814f03322fbc5fa82c117ee1f745ae82bd023e14f43f3832f17e514f614081bd84162fca0ccc7dd16ba06640a782bd005e14dc3318afd18090666018822910262fa407d80e50812109420f8c0317fa2ffc0c9807f11a61fc45ff88d310262fa40308409084a300c0c980fb083e2ff403f86e90c9200c4234839118020f0c1e58bf918222d720a7c14f084a300c4098be90812064c5ff88d301ca03ec20f8bfd00fe18ea0a7c0311b82053c33b869b03322ffa0a7c54517ee1ad4053814f17e61f745ae853d051606f235ac81317d2039408c454590262fa407281910231053e4098be900c203ec018814f04fe0a0413e8bef17ee2fc40c8807d0a8a0b4c74142139c4e29da0a7c0230052047c0a741bd8052008c08f80c910262fa40178a5f0326062c6018beb037a03f410981fc8cfb09fc2d2c02f15e11516758873f14ed15067528311857a07fa0ddc67d03762b2c0e782c10d6a0a4c188453d84162fba24ec18f093a299a21ac11f041a083c5f9881916b910be67e815285af1f1c5fd42d391a62ffa109c53d0a8a175207dc267005e1e6c0fd82d7180e0b4c5fd82130f3602a4072811f14be0af4158842f0a3214c42d28541180a03ec2258be909ce300c3a786771dfe2df41d18bfe885f1e6c133802f03f90b5e3cd8267005e07ec13d82d717ed0b4e3cd82d3085e1e6c018827b1556301a16bc3850f350b4e3cd8267005e07ea109c79b04ce00bc0fd879b0426301c13d842e84271e6c13380e5005e084c213842908462ffc5fd8c0317fa1c4410182bd0f9a0b4c5f4846d0e9e36fc11a42d3805e1e6c13387110406297c07d82d705a62fdc55b84348e23084c28c842317fa10a4601842717f61e6c13380e5005e047c11c8bf104e62fdc19089ab057a1c445f442138f36099c0118029005e047c064823917e209cc5fb81fd042624aa2a0c53b0a811eae2738c028f372fbc1358bf304ee2fdc1338d488f07064c4098be88de3017c20788d30dd21bc438c419588222ff40ca857906821e0a3ccc033045237943af839108122ff4603879917de07645f885790f360f341e28b5d17f20d043c187188f3707445f68c050fba08545ae479988121e64602820f0fbd1e661e683c516ba2fe41a087190de6081c3718bed07ca074c2a4c57917e110d61398bf0870f064403088d3086a0d24324864d0db2397408c800900220e1c60387ab17f6103438188170a321f221a4c8d314be30445fc834900e60e5c1d283bd17f6301429b8390886b064403088d30006001c002803b02322fb433b8e69157a3bfc28c870317f6150c6038387882209ec74142cb97ee06440978be883330e5c4698434832b234c0458bfc80cb0e9420d8065032a064c5fb8be9033214641654199874a106c0cc82cb91a604c46008467070d06662908bef05a62b7a032c3a511a6106c032827500fa02ac3338dbd1dfe0664165852117de2b7c15e8a8917d211b4362874e859701f413a841b00ca234c3338eff0dd219241d287988333019446986671dfe1ba432483a50a321e6208fc19916ba047c1cb8bff01622fd40a48c01009e0eb45fc4199823e2ffc1658bfb018a0eec1d885491801047e08f8bef17fe06642078c0303522fdc0d38be903461fec4698a450f3619da0cccbff11a6047c5f781890332065c0cd87ff17d125165f987f51809234e06a87de85970b2c0cc8be88fff2fdc5f587fb04ee0b0459743879b420e1a165cbff081a047c5f787dd032e06740cd8b5d17d6300c5fb80d508da0b2a2a4c67317f1140628085810a91034e06987de885f0e145fb43538a6e07f20d2c629180d047e3ee818901862d7408f8ab3158e08045f688d317e20af43ff8c0700fa09d45f48bff128a03540cb87fb0c75047e1a98c050a62301c08f8be9034a069c57b8bf6823f0d4c6028531180e14dc5fd841b16ba10bc08f819d180510be1a98c05018607ec0e88bed17ea10bc2b182ec885f2d745fa821106722fca08fcbfb08da301c28c8189057a047c33b8eff16fa0e24038800d002218ec13d8275085e2fda1a9cb5d0312030c52f819d042a085c6018bed17ea2fcc5818ab3059a0b2416382bd059e2fa45fb819715622fac3fd824b0cca0d2c5f8867105e6393455d815b0c522ff424a8353180d234e5f682150422234a5bec46d070d2cbe03d863a95fb085c5f94af78c52300a578c2bd03f510ce06a84329557150c3af442f885e2fc2551c46b028e3002544c27f157a08043ff8bec8937038c24d4a3388160d041f248d391a62fca360c51917fe0a145f8807d04fe2fcc1468c0700c2099c06380c301ae10443338ef70d8239342cc85790c522ff460184e7092a12b45f587fb05e6056a090c19100c20b040058e831d4a3ac400781f680170024005812093a30a2c4e3c7e717dd084e2988c05016a02c405980ad138e2d7440c8212938f14c410a8c04928b102c2068bfd1bca2fea49ac32d0ded24ae5fa8e4f17d9234e2d48c049033019c07080c8902f01f41398e82902704bc5fa47ff840e2fd41668bee8fcb)) (q (ReplayFast.packedGroup 6 0x9c10b8c04804f00b43ee8b5d023e297c0328bfb081a029c28c85310a6a14b4603826f04222fb45fa86e71c9e2c0c166859917ee0b1c5f4856f0c5217540c88c03004e2ff421084a915b9029e01687dd16ba2acc051c21117d9019629b80fa805b1f745ae8bf3029e3014032802d17de14dc069402d97fe2fcc032806d023e066401684110816301c5fe8283010e0322016cbf3029e30143fa8bf3005a028c5f8827117fe234c3ee8b5d00be029c03e8e831d6229dc15e819900ca01b4005811f032a2ff404380c90502049c5fb419597e600b40518bf104e22ffc46987dd16ba017c0ca80a78332028c5f881cf17ea2fcc032806d005a053c602811f014e0b2c140832d019216a41528087180e08ec5fe85790e1506660518bf104e21f745ae8bf517fe234c5f98065005a017c2048425083e109c6018bfd180e0654097819317d106562bc807d0b6d028e3ee8b5d17ea081c5f68bf30672028a032cbfb005a1f745ae8bff11a60e94206806503322ff2093c2c1024d0196032811f010e3dec5f78bfb0fba2d740a78c0517fe081c5f688a70fba2d7420688d3005a0fdc4c38bf8814709f4593406597f600b40a78c050fba2d7420481950b52301c5ff81a517fa1084601806501462fc20d2c7dd16ba0e9446981999b423d820cac29f1e660ce45fa402d97fe00b40cc8bef0fba2d740ca827d054a092c1038bec832b234c0a78c050b52301c0cc8bef0a422fec28c81a50c1e2ff43ee8b5d17e206547058bf8832b105c0ca41a583322fbc0a78c050b52301c13c83c517fe2fe40d2811f00da0f9c5f885191bca2ffc20888d30fba2d745fe8195868215e41f286eb0c9a3042016c19917de14640a78c05023e16a414d8c0717fe09e42908bfb00da00b41cb83c517f206941f380c917e2021c0ca41a5884a107c6018bfd00fe0692016c11f005a109460187f30ef906961e28bf90fba2d743c186f0805b01b4064802d071d066628c81ac829f1f745ae81990a3206940a741ad8fba034c5ae41a58332006408f851d0a3e301c5fd82830e6506663ee8b5d033201ac1078bee833300643ee8b5d0016047c52f820f042a2fbc5f68bf51ef61a340e882cf08120b1c16987e517f206644c38bfa8333107c200414f81a62fba090c1dd03f903fe1e685370f4e0e4a07ec40d07321cd207dc79906a50396212822901ca30041dd88d300660cf41a68bfd08162b1c7898bf10f0e301a072c9410792301457e80d395be2ffc018cbf5057a0b3416482cf058e2fa41c38bf6803713ec28a400d868a1efa005c14f17f61f1c00d8c07001a2fbc0058c03004600a43ee8be3037a2d7200dc0310016300c01180d317e62ffc00d881317d200345f782d301f6053c5fd852102422fdc01487dd153a0cc43e68b5d08423ccc554820717fa1b845f68691049615242cc40d3801a271a018c01b001a2fbc0a78bfb10262fa407d82d30062301c290812117ee0a044e88bf28063006c0068bef10262fa407d80e5051e0a245fb8bf103220b0431b401b829e2fec4098be915462fd2006c00d0036204c5f4828b17ee0644360401b801a0a145f8807d01f609fc5f980d310262fa4030828b17ee064433381ad051a301c063800b1806006c5f5814f17f600c42358c0109da1f2c6d68bfd092a0fa2018c00d04fe2fcc069881317d20a2c5fb8191050a2fc403e80fb01ca00bc2a0400d8fbe204c5f48bff05a603ec072802f001a11040c88bf7005e00c2006c14f17f60e940018a26801700bc0058bef03320a2c578800b17de0664145881317d2064c0a78bfb08da006c5f580ff01fa03ec072802f14be1d3c33b8eff05a63a9403e807f001a2fc45fe83890a322cfc101858305aa17520ccc2d317ee053c5fd80e510262fa40cc874f1cd2002c5f7819308da018407d8ea5102e2fc414281bb034906660058bef057a204c5f48193005e07fc36081fa80171f9c5f9814f17f608e460385210426204c5f4819308da03ec08f8199013e002c09082bd17ee0cbc5fa4213829e2fec4098be901ca09f41408bf117ee0b04109874e83330b4c0cc42398fce2fcc4098be90326053c5fd846d01f6039414182d30fe206ee017807d00fe2fc45fe8581047106664098be901f6064c0a78bfb08da03943f840ab88323c7200dc0ab0332301c00d8bef10262fa40c5807b029e2fec07d80e505a62ffc2068bf51e3a18ec60182bd058224d45fb40ab90262fa400d8bef01560b045fb82bd17e606ec08f832081572fcc06980ab029e0b5a0ddc0d30332301c00d8bef10262fa40c5814f17f6039408f80c7051e0a245fb8bf105820bcc0dd80ab02b6106424a87aa8333006c5f7838d0622006c5f7881317d20a045fb82c105a60662188c2d300362fbc188838d8fce2fca188c81317d2006c5f7819917ea0b045fb8311023e0cba0ccc14f03322fea188c14f17f6106c4098be9031601ec07d80e5057a0b4c31d401b805e006c18880d30ee62fca188c14d00360e34017831101550e360a78bfb1026008c014802f023e102420d8419180e300c146820301920ac4080844b0719006e017801b051600c61c281fa80370b4c5fb801b180a14b42988031029e2fec6038199883602ae4098be900f6062c07280fb0c7500c60a78bfb180e106c4098be9031601ec03080fb01ca00c4017811f057a19f45f980d303f6) (ReplayFast.packedGroup 6 0xbfc43f82ff106e0bec430887307de21bc21c88510552176c37088810bda1b9c0dd8291049a16fc27984f50a26220c2d48d208b7f18d4363874483770bfc3738f3710d61b84440855910e60dfc2f683ef10de10e441b88510552176c2d785910376197c27984f504a6220a0ddc2ff0b5e21cc2f683ef10de10e441b88510552176c17d88611b5e06ec12f83f3060e087c44185bf05e91b9e310861f0eae0954203850f0b651b866c4855d04aa16ca360c1e50cc10fbe310861f06e60fbc3ab840687df0bfc1b987790ef6188452e85cf07dd1afe76c85cf14b91ae60a68d0687df118c28a811107dd1ad624381268d231bf456d468d860a28546524687834638ba129c25304b614541fc858a8cfb06ec2d7466f81be0562336c5570ab62422333c5e10aae180232dc30702290ade18282ad056e1a7c35486a10d561d343648c1282f7249418e411582f60c9a011c1fd158e09fc12f4017802e008c03381148c8b177c5b446378bf60bb21edc06d07b63462308c8df107204144964115822a052a17bc30505ed174e2e882c88b6f270425e885a8b4b270c2c989c48b3f0d2453a45998672213c082899284e709dc1398ca88b071bf415c457f820a0c34620446f887a1354237454b8216044401a454984222e7203ec07d1da5151e1058aa483bb0ba40ee45459c961d6a2a1c0cd1c610a5614f82948a831304537416582ea059229ec6151e5d14ee0338c0e852f0bec14b45378bc6384229ac409147114c617d8f268a5b130c73b45298d7e3ca2283c595080514062eb85db123912fe02b8df4890b062c71e438f8a960e3a144c2890b02295a220c5c50ba50e7e220839f07520e841cd8bcc88832dac22083b5075a2f4a220cd4d07762f2a145cb331a3d08e62e185d10b9208e2100c28b04010ce619c8920886b12142e28a58883715ac20bc36d0a22170c780441586e60da428885cf09fe30ec5398d6886c715641b142c38bde0b0a1f7c10b14e10fa62b38b38872707f455e838d89fe144a1c4c55d0b550e1e2b485b2870b17cc3848b1b0e960a3458143638be20dfc294436186c211721a9c59507fd0d3e2eb8b52867b1a442cc433986720cf449443398672123c70b433d8672385c23981b90bbe23c41a9833d038a0d3c1808d92867b0a4414f833c86a716cc2d785530b22383c18381c511fd0d3e41a8617034219bc478815112350d267508f14867324543ca879305a6154c19c89290bc6071447f86010e9a1b34193830711e10cf668188fe867715640fa8cdc8673134c0e28c1911fe12fc473419585f60652197c55f16710cb60828ce48643130c1f7836708090c466f9825e85af13ec01282d586da2a52169cedb0b650b3e5278a3e85670acc1a742cd85520ae2165c41117050b2616e82df05160482163c5d712e50ac61568f2a855f010c1ae865b01190a6e05385cf1b55074e2e882b1055e0d8a051c4fb014e006c55c81d300a6094405142858a623652140c36d0a2d09f61a78dc084f312f45a74271880e130c0a9840084db159c63442498586191429241618afe1ae417a40f381e605820b2c0f302c908e61a7839084673a3c49f4229806608c411b82890f65085628380a68427372c280834a8407159c124805b133d07de2ed8d9c83bb12442fa861083b7167c4b241d98b3636da0dec057009a052a0ddc25f04ca18845628402835b021c035828d1b3d069604384211509066613d80ee832b0a7c19d414f897a04145928458824f0dbc23085cf1529047e2c88d20820f19b408340fd9cb6243207dc2211da103961848e8481a7079452e40a997be0092053c3f30b15028e04e80b31ba208ca049c87f097a2832032c5d10b860b6a018c28f153d009e6e982a480173b842688dd30d0d00162008dcb0986101a001c003004e02d405980ad000a2fbc1358279086a2512002c00301521f745ae800517ee09b45f98bff0062024a001c0030f8e2fec01380b5016602b40058bef17fe10442058c0717fa0d3421a875d1809002e5ff87c717f61f745ae840f0822300c603854301c9000e001806517de00161c280270fba2d747098bed0422029a001c81317d2009c06580b50fba2d7402f8bf703222ffc0018bef0582083c1038c05000a2fb2001c00b17e6000c5fb80938fba2d743468bed0076009c069881317d22ffc0c880cb00be08543318e15180a076c5f88535102e19341a4400b80061f745ae82110416002c5f681d117dd003e05981fa8017009c05987dd16ba082c0fd8bee80072fdc0078bef0146000c5fc8bff001601f45f881d900fe2ff401380af01262fb43ee8b5d01f608445f9400989da1f2a001c0a30012000c15e881317d2064401380cb0fba2d745ff83b1158201ca051c81317d2064401380cb01661f745ae805f1d0639fc5ff80fb01462fcc5fc8217042230145f68b0d15662fec28c80fc81471f745ae8027015e02b40058a5f01f62fcc5fa82c7059e028c0e887e481f71f740188b5c801f0af44098be917ee064401380cb016a1f745ae805f040e083c5f68c0517fe001607d86e91d0618ec3248eb1000a003c608807303ee2fe41d28519146e2fea07dc02717fe204c5f480cb0fba2d7400481190a1e36f45fc864f18210196032838c814f038c5f9406581c6009a016c3970b29009e01689c7005a009c1468eb6804f2ffc01687dd16ba))) (q (q (ReplayFast.packedGroup 6 0x6439782c9037a1f742a982cf02c61e140fe8efb05b10b2600c85530a261ac42e785c90b86048c164406b8aa601ac16dc57b0b6501ae2fd8025009a0ddc00c83670ee61f7424982cf037a154c0f7873f149e1d1c3978e0b1bce138403585c50df60b4c69887df0f3101ae0eb82db00d611320dec66f0295019616f82e105b901363a385530a2208e427e85c30ba217242e7899f0bf61f746f38493004a006402687790246019403a80d9016a09c2032c2c905ca0edc193404d8e8e154c28882390b8617442e485cf133e145c2fd87dd1bce124c012804d03da0edc03281bd14ea1d0c37c8327024a118c26e852d09c9118e2fd8de708c61f7e2618a4909610c9e53a874d0d9a1e1473d82e306060c9c4bf8d8e837b154c0de81250f0a071c6ed80ec80cb154c28b851109fe0b943ef8065066216ca3efcf13157a16b23eec0190aa61f5e1b483730eba144427f854a88c7118c4f042e18e7e0b823a3c5fb0fae00943a387d9816a03140e347479c8a362402d8367003217dc2a984f91cce07e439785fb06e6379c249800f0baa37043fc85910df61e643a346338c3a18cc0bd85b30806095c40147d79c8a362402d84f90bee154c1b38e6703f2328c0f74647860e191a3e6c4730f6507860f085888f97110c26087f68a8b189c2a247c986d60f523e3c59b0b5503a607482da88cb13341ba845f08ba0d942a54375899a111419f854b06ea11923dfc4b913391ece00c85530f5f0b4c70b47ab897a20ca3d3c4bb09451e7e25e8a868f3b0c54064479b996638ac7664457897210ec22b8ed486570cac4f0479993e613544f547959c2a39023c9c10516d112ae255893b09560c344ba4787854616ba252c3010c4505be0b784a48f0b02cc6d3478398b631441088b748eff2c140f28d05165118fe17f863e88c7241c4f98ef315b5005e00b84628aa3005c2a843af802e0eba2eac0170ba9112600b8448897f005c25f454b802e152a169c01705a5105600b841483a7005c0e941a5802e06920edc01703b500c600b80308ef3005c5384777802e3b7a3b7c01717c51cbe00b8ece8d63005c53e43e7802e0f9a31bc017153912ce00b8aa08917005c5364441802e29421edc01712b90ece00b8dd48193005c0644035802e00d219fc0171afd0cae25e8864863f29042594091864a087c1488afe803f132470b8ecb01b61cbc048801f1b690c7617e8d96823f130454840bf843e047a040c01701021e4401a8d7f017b0d9435840af802e026c5948299054213440c383af1e0e0fb41f588a3005e22d2036c33f06b901ae261832a802f1f840e2801680d3130454c4067840e314a022c2ff04b9005e646801700da0ba468e80af00d2157402283db00ce0c1c3d74067802e01b41748d1d008a0f6c3f185e1015e01a42a980bf017a01ac03386410422081418e8b9280d301140f283db00d601a403385490a261d2c2e885c30fc60b8c2ab85e11ca902be00b806d0f0a0ba468e8045063e02bc2fb8b1c863f005c03682e90aba1e140228d1d015f1f8c33387430d4219843d7406d80da011405787e90ace0c7c253848f0fc10c7e022879d0f0a0a9c1ed81e5160a312434f87e303971aac774406d802e01b403382ed09222cc2057c637002f1f8403480af091a06e400b8d09015f01a403581cb05b20c0c05783db063e347402287d9091629aa0e5c0af063e347402283db0f3a122c3c28d810e9a1b345a1832903ca0a443c340af808a02bc3ce87930f061de2057c1cb06ae01ac0348441015e120c3bb40af817a02bc1d941cb863e1dfc034806b05b20c0c3ca81cb002e06e46bd41cb968a0f6c02284730f321dbc25e832703961f623ccc1b909251e561ed831f0efe01a403582d90606110468e80450fb21e543bc847314d51e5609d8ed88eff1dfc022879d00d2019c0a5879382060c7c68e85e507b601ac0338785054e2da45a58b848eff1dfc3c1c4830fc11dfe18f8d1d008a1e742f284730c061d0c37c8b4509261f640dc8807097a1dba1d9c3b3038d122e245847b08f21fb2245c7d908ee1f5a18fcd6f07b602fc05e848b0f060c7c3c9856306120114035877f0fc51e4e3c18d908f0f01ac0338b228f0715b4245c48b017e02f418f83db00da01ac022879d06121e0c30685f312fa1f8a3c1c06b00d23182245c48b0fc11df65a485cf14fd1dee1088b9a87b734643f0848d1a32019c2b483da8ef3019c3cf47738aa6328a3aec373099a30f23adc5911bd1133e26784648e9f159c24484a68e7f13fc0e885128e6b0aa435086611e56079427985128097012c03a470b95b2100231ac57919f50ebe0418b5881ff18d448c400f809a1c2c03a80b3016a2acc00780ff0ea2320a1cec39d075d1cce6ac8d63073235aa2c1c32d020a160a007c04d03a21c2c03a80b31566003c2bd81ef15b21cd2218c73308611cd637087fc801f0134385807501662acc0e8800f0ff2013438580750166157455944a382a2128a399cef1011d118e6bf8462815701ec05547218e4211b42348d3c8e4334fc2358d468e1715a41b68c8303a21c2a388c43d137d175630b85d50893112c22480348e171dcc78985b08de328fc3c085148aa302142a846eb80f61c82363c4690909197e4a7896b06fe257a31ac4d5122516fe23d88be801f003c03a43ef899216cc20180dd0123100c04883fe8377) (ReplayFast.packedGroup 6 0x1bfc3a486c30e86175c21c8477055a0afc25e883104e2212c2ae8734855b12342b48d32824b1d2436187430d42179447a89bd160a07946c48113024901762f286010e861a84241863d0b82017423c82ad11ed170635088f3055b19b4582405d855a120c699855d09e610dc2e7805d06f21f4c792833e89e7120c76c44599bca0f5a140c9c908b1049614089b081db03b41c9804d1aee04942db82bf8bca17fc3a086ff0e921b0c3a186f9057e23dc47988f509e6373215fc5e50bfe1d0437f87490d861d0c3508b0503ca36241388cf3136226f4140c5d1138509c6429885710aa0afc42e4125809a17946bb85ff0e921b0c09288f711e60dcc72285d111f9049602685e51aee17fc2e0874281db0e4c2f2804d0bae15a409280ed0bfe1d0c2db828103ca3d4c47b88f5055a09c2337ccf310ad04962b4836f0d6a202c1b081251536331c0fa89d484e31be421c880704e23caa279c357057e391447e439383720b7c02685e5072603b42ff87411382272c21c8bdf13aa13d427988fa87270e4c7558d768727043c52681e5072519b60f286be8c7b15a431e464183d61452156c2a70559138602686111cb61382319cd17004918462f28b050c82081474445d189ea17422fec1e5149917460fa837f0a4d17063508b050afe2b92089c56905010436089810d0ef116fe5268a5d022604342e38778855b0ab447542bf8872179427a805d06fe149c15f880c8b4310e402e457f83ca040c526452d86fe3492286c5db194d02be17f80ae88df17a423743618ad20d82272c0b509c90b3e27e82ce849317bc12442cb84de0b2a1c2c55f0709111e22386ba89e7176c70644f189be236220ac5c70829139605d877689c30c1445444df8b7e231a231c463097a12e4420446392aa12ec41e445f912e3ab440d44598e2226f21ecca09097a21ea1b0c36f0a2d0c56243845f090e0d842a5404d809a0c5468b83d8889b179447243ef973e288a1ecc315009a154c14083b7812e2d5416a4315862a01342a985b31bde16ac21183b681d3014c07443b785020db4770840087272d0c47d4327907612f449e42e185c2255a18acbdf0099074e1b58c210dca074a026c7dd05be013419383151d210c9e026866c862b155c2ad8315009a219c3e68bd0862b156c0268e2c85df12f40828aac85bf17ec01242dd9ae22edc1d58d1e809b154c5f3804c83a31cfc0f7404d800a36240f281d1009a156c4d8894b12060b7c15382dd1c5101362a981d11b120794002804d08f611dc2d587d1129a1d6c48242dd841a1a7c3558dce809b154c16e8d8903ca39141ab85fb004a075c2ad832b0bbe29d402687430b7a1a8415a890685c72d0c44442dd83a2154c2d585a31bb616ca0e8cd8903ca00142ad877303a2252c4f288bb05ba0b7e4a58b0512050b7634f8e9f01f6260a0e8c55b0bf6009400285530b5616440e884730bfa1ecc4328907129e15fc4c441d18aa63624722805b03de07442d585910ab607941ab85fb004a0b242e082dd0b66132419b42dd800a0cac16e8b43189a241216ec5d705ba0b7a170c4bd10850b7e49b833905c2211a16ec2df0b1a0b7216fc2e311250b7616e82df05c7221440d82e18552160a16fc221159a16e433a42dd8c220bba16dc3730a2d0b4646384b911a10b3e1b3851080cb2b1c03242c989f22c6c1a28e66854b1eac486427f86e61442138c4f317b5095e09d84f083a7372c1ea406583fa09fc12e40058aa600140eb855303a616ac6fb85b300ca0a945ef8b0b03f313ec16a40658aa601940e9c0050aa6074c0ebc5ab0b6613240eb81f9084637bc5348255152d07e614f8daf1c0625e20ebc5b3053e16ac7228d890b421b841b38d930c663c7a0e9c0050bf600940e985530b561ecc2d9828307262ac40988a3505b1074e6c48e091c8a362402d84f90bee00642a98e670e5e07e42d585b307de17542cd85a11dc2137a09ec8ef060e23ea092c141027a0f72091c2e5062a049416c404d94f2114a002c005009903b64e58477138103a604e8ee101d9019616a85c30b92173c1b6899f05022f7c65185ab1bde398c21383d8800b0b542e185c90b9e154c1b6899f05022f7c00c81d300ca0f741ea800f01d2398c00282570b62109c633406585aa13f42a9828117be0064091806502920f6409ac75f0b55048e16a84ff09fa2f7c1b68123026a00d40dec3d900a6379420040658ba201920cbc3730ed23b62032c5c300c904061388e19080101ae28b83670d6101362a982dd05b617ec01287dd009a0ddc03582dd0a1a379c53a87430df20d9c1ab84930032154c270810102460b4401a81d718d207ac21b844d014e156c1958453037a2792080c5fb004a1d1c3ee804d06ee01ac16e82e500320d9c3978de70aa61e1455981010b8a0b8c181819b1b1e2a9c771410180d60b942fd80250e8e1f74026837705921e146f38a750e82362c00c83670e5e154c16f8163006a04041678197151638ba16fcab10b650b7603582e5003201341b383770e5e17ec3ee8747004a154c28986b114d2173c09182c902020b3e2a9819716122a9c07642c98bf6379c53a87430df2382c1ab84930aa6040c09e86fb065611642ab89e2837b2a342c688ba80d70064026836706ee1cbc3a385fb0fba124c0128553059201ac0de8123006a07ac39f82db0aa61e146ed86a2837b)) (q (ReplayFast.packedGroup 6 0xddc04c801b052d0de627f8640867f173c1bc833e8f6f185c2618d288ef3293c3bc453b87e63c420dec56917be0db408982d5059e293c2e785c90b861de429d81bc8c57164c2c6862a8f6717dc722855d1b120b2402d8d86864f163419341fd89f62d22090c1fd1d320482397c36706ee1cba3d8c883020a2842341ca0f020a220233fcebf08b10b3646384bd105105ce34182cd03ca099412e8089043e05cc33f87b48d071a7c3538e9f0d061ed40b9821f011209820f0c0c903b62e040f047ab922218ba25cc4b914510c7e26c83eb063d15f6260857c8f372c5422e479594fe2d240538dab1d2e068c2a8457d888615f23c9ce791381101656c840687e3079408180ae86cb030c06285a682df13340b7836507e20944202472d9c3a243231acd2d1c0914862908635188d14860c5818f18bd138e2718e6d1e150dd66a0852119a50c56266848706ea0c52282c2f716921af42c885048c1f32cc307872c8f13234425d88288f0b164478446338d9a3c52282c76b1965111610f8c9682df141431940bd888a02f2040c4bb02dd0146028808084a713ec129477f88f616d23bdca650635190e23d86428eef0cd42b08b88821b173c0868c3a8ba7173c2e485d2864f164c27a8326888f110c26084470af91dce0f38c6a8b6b04142da8ae70bfd10c60688430846708cc255837f0f6d1da64898479120d1d6e0d981c303b51d1e0f38efc8e73208444a8cf311110f3e1e784928e6711ec3b647118aa629a4026469799e23252294c1930a51158619a8b97040a2ea2123c2470d2e3a1229bc21f07be227208fc5610a6d005e08f80168df707fc2bc873e8dc30dfc19d46bb8aa6267c02642699406283c1bf89e6815709a405546b59e32027222cc45907fd0bde17b86b11af9136e26d87b08d63087c0a6829a8cdf0dac6b9460f89a616443be43ed87da10aa2c2c60f0e7216122e0c5c116c519b653185aa874f185c6f542298a0a08a4319423384660c347478976873b0e741d3866d1aae0e846a9439d8e660e746aa83a31a9d19b61d6839b1abd05765e48d45074a3502076c0ed02b919a630b8ae08c7b350c5e283a51a7918d60c98c808c670fc42c5457d9cea12c2270c4e115f113ce2be84f28b83170460e46118c1e2c3c54145fd8b36292c3ca834a8bc713fc28a45c187760e9460d45998b2a298c54145799c2a0a14690451f8af22e4228dc51b0a3a147c693451b997a146c664457d8afa2e641da8cd48afb0eec1d68b948af332f41d28cc08a6f16542978a828a6714cc3c48b8d0416324a299ccb50ef63222286cb8d19420e9464f44f39736335c1d88cde89c3138410584f289c3338c31a8d0088ef11dc5cc83a1172d11de1d483bb19b1118e5cd8cdb074a337a160c7991a22317c1608cc4865314cc13e42dd807200dc001428b85ba0ca2138c28b04e22d345db445f88da349a194cbbd1a5e0e946924327844219d215fc5e916f509c659d83991761065e0638e9a802f29342e38373099a15f42038053002e3c9404e80b502a618c20aec855097626fa088c15d0069034e2f18e3e803f007c0698111128e013450e874d0d9a065c2398e1709a60ca471580c0832f167c49b4111803e25b4069c11104e2007c23b80d3064e186402685df0c021d0c3a6866908bd034e23b801f04e20444231861701a601346c98f370dc2177c15f8601097a1d0441f882f1072211421c819688ef177c026801f04e204441a7858d08ee206c44b88850f3e226223bc01f04e2044402686010e861be435080d30bf60bb40eb85690aba0afc23b88e1107e302c49744778ad2132423b880706ae36a456c81170c461d5c12c85af050a2c8a15fc95312b2252c27a85930a6d09c6069848304e104460dc80d381a6007c2fd811109c20b8415f805489c311cc1b984e10cf6210c25d89628223007c02686050e861a8428680d3003e04442bc88e303ce226a2bcc2e10bf618ca088c04d003e18143a186a106e615e408581e511c6210c72b84bb020601a44b1410b8b8e293452e810b02221de22bcc10f149a0794286c8e30cc224ca270ceab1ae9034e069801f0bf6255c471895f0f3e0e4c421419789ea1432069c01f01a611cc6ba8569032d034e00f85c706e613340268ae90b1a238c44d8f2509c2040c08581111cae1de406944e18b8230da02eca0b097a21f200fc01f00ba0ce42f2804d0c021d0c35087410d56138472d88b680bb15e400f85e5009a0ce4153805d0bfa2da42cc85e50c021d0435587430d420c1430845fd803e0ce42bc805d054e179402685fd10bd017615385e5009a01742398b690afe2d0a2fec793138915e600f85e5009a15e430087430e9a1a84366877f0671174652683731e4a17060f680168af306e400f89d681db12f4076452589ea164c2924271899201741b982711d8913ce5da8bbf0af22e82232c0d500e50e4e01282bf85aa044c27f80970c6607ba156cad9148e0992138ce5f080d04962f286010e861a8457281030bfa3bf200fc5e5003e0134300874d0d9a1d046c5879a81db12e442c405d8b8e3c94232401f81da0e4c2f2804d0c021d0c350805d003e09c42c681251d5a396c4184271910e207c67988ae803f0e4c02680ed00ba120c27985cb0886007c71c405d8bca18043a186a10bf60bb402e812504e219bc47b42718bca180402e81250e82) (ReplayFast.packedGroup 6 0x1ac11d805d004a0edc0894187897201720b8c5690049045605588fa80d701ac055c1b700b901ae035809b00b901ae03588d905a2229445983070156134c0b8889b000a04520b8c2bd003e29fc2e78504815701ac46c85df05a2229445983070c5e1d944b080ab11360bdc00f40ab800a1d82052c30d061225ea035c05d096e01ac0528d9b0c2e02ac07dc7bf132102ae02e84b71b36185c396805d096e366c30b8793060e0242052c05d074e0b42035c56700ba0bfc16888b3096e02940f28b790b9e1c7c03582d309890296052805d05fe222c2d982910ec61c4c44d40a580ba0bfc45240938bd60c34316876512c23b443588eba80bb02ac17085eb183e185c25b80931a520b34349830d014a18b43b289611da23aec07d821f029a0a6c02e40a5812612dc3498c1f0c2e188c0528d29059a02ac170859103fa0174088c0fb1d521ada05bc1e50e21024e05582e1183e16dc05b8093003e13ec2828692816f16dc15285670d263b0c05582e10ec61a340f28e2107b1029e05184fb014e08bc5458377089102ae60f8617096e188c15280ab0aa600146ef8092815705c405b80ab07b204442f6869305523cdc195837f0e26024c6f38bad04220f020b8c0ab07b204442f68693183e0d5c79b80a3065601740b886611c0e1a920b8c0ab07b20d5c60f80a300ba13d40888f3706560dfc05b85ed040a1c4c29380930d861d243334111940212f443840b78d2602dc08886cd0e89044605583d90e9a199c3898092816f02ac2db82fb014a1a4c15482cd07b239ac354874d0cce0fa404940ab815616dc17d80a50d260b341978093000a1dca055c111096e307c05582cd016e17dc27c8ba51c421cbc5b081eb0ba9044615286930552024c0028bdf1bce36945d640ab84762d5a052c2fd0549021623a8b3c80c7280c4cd814f122d00c66868baf1a1e31746738c7b1a2233dc06a80aa8027003c4bc8dae801f17245b0809b001e0b3c289851106da3cc430f801300ea12d405980a504c1004e30b86151c361514037400f8c3a003c009850f1acd004e30a800f167e026c0d081710c3e185c2e4823b0a2a0db41b382ad061e0e541e98063006209941c5862700822b14009849f0aea063c3d440318c2a2cfc1e98063010a0fe404a824f00de126424f83f50816035c1358dbb0aea1f3c1ed8497093a15c2007c5c90c3e003c131851504ba0fe4099400f8c3a143c203809501363b8430e850f1376172411d83ff030e003c08886170c2a372c73e83df061e0f841fa849f0c4a39841e98575081a073c211803105e20bcc0c681b4830f026c0c3400f8456003c2ba41879dc236ea088c2d515b1026e776809b09a20bfc0d5809715e62b4c1908187015e07ac08884231b620e4a190ca9306ce1344569810909720a5a088c6350642044225cc56707250c96605869f1bc23a7c52a853714b5090e12189ac808b176c30d86bd0eb207940fb87b50522087c0224091864a040c76a869f0d423a7c36480910f690c96268809b05fe1ae40c34243924e090c1488633070e0092121c63d13b60c1c19286cd0bb618f44ed8307064a18e436481e50d42258476a87b519da040c10f814d0972186c12188db0c7e18ca25cc21f03ca18cc31f88db044228c4526829b0972283a319c63d13b60c1c49386330ed601dc0818683143e1eac51684d515f628a2320c0250ad2190231ec1c51459091e18382468b47176c33c445f9a6e117c63144778c7a1f841dd83a91a75118e23b84628b37125426e44578be639c21dfca5d04fe07942a98c6a871338240fdc4f90abe17cc7338b03018e0a346e0870883db2e94590838482c324140b088bd03f626cc0f689ed03ce2614330869f0d521aac3a68389129a0fa433389f087130c341614161930a0e244f8816103da27b433387430d42155c4318c6b190e302c0f28103149a277a1c4c1fb13660c762b38ca282c307ec4d980250ace328c0fd89b3004a0fa44a682a703da27b445e831d13de13d42c9858d130a0884186816083f726140f683bf060e3b240f689ed0b22164c4f784fb1a42087c64c81e50a262de42a98c9713e107b62ae890503f617dc27c87db071222f428981630a2207940f6835717ce1cbc4ef85d513d2261433084570d4204143648863036e3c544d9438983f608ec3d941fb929a0e242cd85a30aba39146c481e50fee058c48281fb059217cc4f8804d1df91fde4a683890bd6166c4f78591117a261407d830d160114362868b8b07760e845c447f5860e263a36ec0e70db90b7616e8072841f2ebc65c820f1a251fce40a85ac8417085c1058cdc8fdb15a43f68515148e16ba3f6c57b0b5d1fa64fe859313fd1f9e51481f512d11f96026834e8fc72c3c2d545d183b2152e2ae85fc82df07ac266816f0a9617423e9c36d00491b162ca8e0b07fd15862368ec707c511b6205871888330e6478243359cba1b6423684190d8a1b4a033c067066a1f4c102856108d62dc23e9cb8908d62dba19ac3350422082c59a40678fa611ac627806716e51f865e083a11785091e149824687470ef41d18bc08fbf33445e3820f1a951e963d28db08fbb0e845d547d38ac232423e8cb7f18fe0e9463e47cd982a2d7c1d28c168d132b2415d431b800a0c6a143c2870d1209822e9c5c30ba519061b7810d0a210a5e0b1803503da01aa00ec01d03da)))) (q (q (q (ReplayFast.packedGroup 6 0x426480eb0052120422d83528053000426480eb00520ffc2468594805303d401b80eb07861e0470580290e9503d6000808f006e132472c80f195c61d5a075c13f00172e4465e8cc10a3e103406a80e5197610b437a864d00163a9c2878c84819712340004037806e3034000818515c6364a021c7eb172100f61fc808a806f04dc01e8cbb02d200040ba81af037e31bc0c38b91019a017c03c8cc1006e331c0658043081a102c65e8cbf078a1652065cb91019a0d42021c18b1cba05f4374866502aa099c18582bd062e32e201bc037077a009a01ec03d019a037a01ec03d198604fc0b48b91132a330201ec187007a11ac2348cbd198a05d4212804302d231bc0c580eb011a194c0be8157092a089201ec04302d219646de848502ea31ba013c543019a1c7200cc0f10f2100060658cbb1982009c0948c55000210342058cbd197e0f141e38087015a1a8a000c0f5198a04ec661800108d632f421282228003032c65d8059007a006465e8001031631bc0ba8b36803303d4662819d019632ec6608027011e0f141e38425198e2e4400c80d50192099c5a38a4318dd000609d8cc31982009c1cb80010212192409b84651721042636c8e5d0706004408d40f59982103c09d8cc3004e04a462a810901be0e5c07a410988d2064c72e87150d8e135c637849502c903d606a840f1bf5039677386510d361c62065ccc101963314207813b198604a462a846901ca064c6378165092a135c09b87171722193477340e58196331409d8cc3198204a462a86c71b7a193c77380df826e2e42065c13701be3302025cee70ca21a6c20787188017331c1bd8b9115c639fc326854300e6303400386a304121c0c28d82830015009e09d80271976023c0658cc10096037e26e849517223b9c32486cf07c632fc21082228197032c66240db80962e42065ccc3004e32ec09b8129172231541da846902c1009e09d8cc3004e32f466083a102c2031e2358186804f00f457180270f02382c27c8f030be6379c6c6402981ee03d41a28ae30195009e02c8345004e00ac0148019162215746634027821200f402c8345011e00d409d807509a2026c06d80df071a3214661808f15c6009c0638a3708ae13c40f38e8081bf2e4464282111961036e1a2808f15c6143c02786a3004e031c141838e807b040c2278cc1007a330c06d80df197a039462a80fb02222e4406a8115068a043c4838865030211f4382868f1cba193c24285431d4e1a040b6418188d21f0c662411582222e4466080db01be32f465d80e19dce194434d846d01c1044606d808f009503ee04783ad077632ec5c8805900e9039601e8cc3198203941dd812b1721039601e80db01be32f407d810f0b2a039207dc8010cf63712072ccbf198a15044f9819f12e1037e01e8cc319820e8406d816108ce11ac6628c55034e111c26e40db807a330c66080df06d632ec07d8cbd07ae036c07240fb879a2e4477386510d3611b465f8de50a5e3324208871881cb00f41b58cbb01be0e5c6618cc1089e03ec65e83cd17223b9c072864e81f70dac65d8397007a330c660844f16250396347847c81bf00f43e4803d06d619ec06f84cd1c02171410983fe81bf3794610406d881e1dc201ec4871982116c65d80df089e04fc5c8803d1dce192c342806d06ba32f41a080e18b2a32fa06fc3b1027e2e4206ec18103062b8c31140d9896616c2067c40d0157034405540cb8a560e42059c13118a902b6208840f19921dbc66240ab9d7a0232047c0ab016a02c4059844101c63034658808f047608fc65481df0461023e0568657016202cc05a8441181a037c5c880370196023a056c0b1016602d42208c0d01be04545c840ab81ca037465d80ad016a033c05986371962037c5c880d9198602ac66085430e021924328823b048a08fc367869b190a32a439b8a57199215bc2c08a33197d037605680b5019e02cc31b8cb101be2e440558701048a3214287854681b711ac0958c5481b3037c06c8c0d01b632f45c88cc1081a044206cc0db01b203745c88cb101c232ec59182170a1e331a070c0d9172232f405580cb007a01cc328869b1982103405580fa81b7033c05a8ae301b6038460680d901ba1a8a070c0cf164202ac66080cb031a32c40708b9103422afc664818f1bca022e0458cbe831f02240678ae30a72063c20041a1822a1bd20c7c4a91b52371a0c6c0cf15c602d406d8291031a0f2c351418d928209f429f85b081b70f241948940819f331406d80cf1819061e0948c54822b02ac3268542819f033c660840f022302ac0658a170156150a07dc0cb0859039606d8c0c8157330405a83970156330c1d683a119761d4465e40ab815602d407286731975039666083b1019f037c5c840ab81be147a052c38118dd024e38080cf047608fc6428289195101ae39f8e9480bb017405280ab00d6024c110829319fd02fe2c88cb2815702ac08a40938156024c19c40ab814a01ac049805d015604440c340ab80d6029402e83050c11029602e80ab00d623bc153897b014a1e3a049c05d01260174055806b0f2603ec18285eb052633fc05f8b2c812703941f9830d012616443be858909a6087c6f88a7b1da1039602e80ab00d625ec0728b2b0c1d017602e806b12660634183860911c5063602e80ab1285061e05589d680bb01740c38dde80bb) (ReplayFast.packedGroup 6 0x28340138005143a1d0c350890d1d0e2642013ca0d0476255c0138e451b12016c0f2890d1df23bf41a5804c804f28344ab8a090cce1d0c35080fc80232644149890d03ce18e2006cdd90ad6362472284f906e20f0c0e8854c8017309c619821116cd00261218949000f25f4689400180162e440048397000230b401c8cc101aa01cc328869b000e022a004ccc1000e32fc0048cbb001600345c84009800230b40058b91007200241a28dc11982102400887711985004600483451b8239947058027026200242128cc500162e4466080d51992102428c8007197e01fc62a819300520044658826f0c5218ec65c82bd032d00a60058b9101aa33240038cbf00fe32a457c8275067a2c1a008ccc90012109466280110c5232e2008c0c5066228d4126824f050d002e004804b028a330c6608009000e32fc0008c2d1976011c1a083ad08a20d7436886d50d9e1a3c519856f00160f34663804d08fd002e003870a8013002c0988001197a330c0088b91075230b401c8007001232fa008c12d001732f462a800b002211ac0a28cc28023002c62a8007197e32f40088235028a33041d08cc28023000461680e7000e32fc1a18413011e1b6c36f86e31b7a0f9408e86d3090a3bac15e8cc518de32e404183db14a62be2004c4130e463302003c0091976001c043808f198200445c8805f01aa3b9c324817d004e00a465e841f069a16541e48cc70262315401680c9034a0ebc0c4819b198a31bc5618cb9081e1bac13d8273061633242c0815b092a054a016c087000e33040088029197a107c6f28595079204c462a800919762e44773864d018633045c880d500be023c0168cb9032226e405683e7102e32a2016c28f01b100a60048cbb00222e4477386510d36035400484191975009e0008c2d01ce02ca008c145000d00260038001185a0fe4606803d197a330400880d102d631bc0a28b910a3e0b74324813118aa0cd40048cc4800f00046168027181a330c1fc8cc1197600a45c88ee70c961a146958007197900a60138c0d07f232ec6608cc3000230b40148cbd1a561b4436c8d35025a3152014c027181a00b404c83f9005231bc1a680371976330c66083ad00f604b462a80610316145c1e681670f9e32c41658cc8806f009c606802d07f603c2016c027181a0fe465d808f198200b406e809c805b00046168cc308a2011c1d6804917223b9c325868506bd00a60138c0d0052331425681770d0d00a60138c0d02ee00a40138c0d1986134c0008c2d07f232ec76284511c2e21b2014c027181a3304661840f000230b40b483f919760eb4014842d0dea39a469c8a4918a900a66608cc3004e30340b483df006e0fe465d83ad000230b40238ebf081e0534050809f01ae32c4096824f1dc231546548c8508d20734294843f0101009e0008c2d004e31bc0b58010804f00a401b8cc51722330c0138cbd07520334660801102d203e401f4027805200dc6628b910002009c637801102d203e40a54027800230b40b5802d004d00a6021804b083e02246618001185a3304008816b18de04b462a8029198a12b46d48dac8053034420784690051012e04787ea8087330c65e8cc1074232f40008c2d19820044068816902d631bc096803f98aa00fc66284ad0d0d00fe20683351bf500de6618001185a2e4401c806d1981004666080d1000230b401f80371986010c65d83ad08a22abc15786570022041a021ccc101a20004616803f00a2012c016808f0086009e0008c2d007e009a025c037198633040008c2d007e32f41d080ce806f00dc66080d1000230b401f804b197a0f2c2ca8051997e102c685808c809733040008c2d007e10340258cbb073202aa025c037011e0f440274037800230b401f8b91006e009a01ec3c30b2900de6608b91132a32ec068851f077a00b41a28cc70a6a342c408402980f20004616808f01ce064c3f88267075d00662d9857b0a2500367738f4908d9001e65d8cc117223b9c070865107ba1a6c2368cbf0aca3792000c187198204dc5c88001003232f40038cbb15c60394208898b199100060038cbb0052330c0478001072e0ed406d4001800e32ec01480370002023c571803d198a06742758cc1026e2e4400680e5181a104472c8cc90eae15440bf879b00a100f601e8c6f0052330c23486c70cee36f434e864f08fa113c06f80370a861e44606403d800e32ec01e8cc5026e2e440258cc0807b00dc0d1838101e632fc24a8007197604dc6608561172100660038cbb0052330c01b80010736006422784c708ba03dc0948c5508d638cc38286d91cba0cd411a8485198a029465f4019806e00f460680590032315202cc0291986001c65d839b06f611ac76b8160807b000472180079982001c65e802919860e8402c86f50c9a00f465f83f9181a150c06f4059800e32f40148cc30742103409b8433172100f60148cc3074239fc0638234800f00a46618345000e2e441e3812b18aa060466080fb02c1001e6608007181a00360148cc30776150c328869b0c961954066842d0822102c6648cbf010e024c0568cb0800f00a46618037011e39641fc8cc1197e102c02c8b9101aa0eec01e86f50de619343718ea700e632140038ee104a20f94351800d09c1016602c808f078e01d201eccc10052330c06a83bb007900a600080eb0052032c26485068053)) (q (ReplayFast.packedGroup 6 0x49c00a407b8bea2962038c0150b1a07e44d34015811226a403d8f2d1312022c4d285550bc217fc3a086ff0e921b0c34587430df2020c02e80270f721eec4cb869906fe02146e6880d06b20d6c073819300e2039c3dc87bb0dba19c400a88ef05562eb2038c37f03ea0d8c10d82190a4e09bc20e807109ee38da045c07b011226a47968083004e39140128357109a09e447740898ace02244d2871300fd02264c485590a32159c041807b004e26246ef89970cda11d41bf8d631a4a05245ec8c9d04160ba447789330d662c12041c8ef0106026c045408391de01ec0138989010611d44cb4083909a079404489a90106262471085591349022e0f388a48107079442680891352388403d8027109a04140f280891352159c749807b00ba009c0418aad05d23bba044c07b00ba009c79687110b6a23ba03dc07b00fb0794085407b91de01f44d489890ab6022c1aa89a50bc217fc3a186a100f62c64526407b80f623bc03e89a91312156c0458355134a17842ff87430d42022415d81030f7a05bc00b408980fa009203dc8ef00fa26a44c4808b00f60d544d288a5149e0224149897b00fa26a44c4855b01160d544d285e10bfe1d0437f81b1036e057c4cb857d1e1a2672044c55b0bc217fc3a186a1114a39ac2de85bb05761d0437f87490d861a2c15e87bb043208740f98071132e0dfc6fc852308e210740c987a080f701f44d489890ab6022c49985e50bfe1d0c3508089134a13e403d8a5c8113023403ec56706d21c4c03e80888117022c4d48713011626a404080888117022c4c4408d802223ba045c479132d004600889a9126607d428c82ed003e1bec00040119352155c49980110e8e2292008c9a9126607d42f2855715ae3a241818519053e065400881430ad23bf464e8549196d02264d289330ace10d44c4866d132e0dfc043cc9d0675020e4d289891a36265c705852c8103157c03fc5cd1c8a0e141e1834500fb07ec3a5407b83ca2c144774011935228743a186a112660094477884d18962c14679810303ca2934008406f855224e2036c4fb19d50146433873310ed00c679c8512802716343f2400b80f6002c00980310ad2143c2648da90e62188c012800f00a1018e1cf814704e100c601885ab1bee16cc277800b00da376c0df83371dc2018c203406d84aa019e00786228063002c70b84eb05a616cc0438133066e188c12a85028027159c009851100f636c42d9806300623cfc3d740639c6a01bc21183468063159c27785b301c636c40058623066e09544cc40138ace002c2e485c30c16183427785b31bee188c12a8ab08017002c2b3848f094d002e0338e17038a002c03381b3037211cc0a284ef028e04c4241813b022e188c2d585690aa616bc1488d8900f61dd41808299091609640bd8013083e0c7c2038e2f06ae00c416c81210bba018c3028d030e8603b414086f908a627144d889bd1386169406940638376018c04180888063007c040400b80ce07140d981c3037201b470b8257091a05140a381310906002c08b84a4801736245318b7700f6003c0eb817b0c4616a403e801f057a174c16c8b61035a0a345638f13080629042d380310392148420487830016039c08c86711cd23a34726807f0e36205c63c80d718fd01fe5d08ce30422322a03eca631c2e11cc12181bb16461e0c00581ad051a2b1c6ca87ad01ce28f452085a700620af41ab852108121fd4031811906fe36f467c8bb300fa33a2033cd89037206cc0e284ed0116070c2a8807b00fe1dbc16985530ad210a4064828d0f0a090c2c8810b011a097c56c89410bce2c8c299812f113e019c78b899a811b29841808668811707142d781b30372022c33484d9060206cc3ba848a8117139c7998421002502263f4845e81071f343e8816b1869020656f89490d2d01fe05c80bb0b4d01ee5ad807b0eb616ba03dc07b0992185419b8f4080f7132454b84fb03ae09342d4858680f321ac4c7890b1d7227d2039c151064901b627784eb1c2d01863f98d2080bf3cec576405b818a02c4061819d075e10ba02cc8ab060e22e2029c5e70c550146287855d080e014c35a404b897a16d2024c15d074634ec1d58bc2808f1c44321403f83ea000201ccdb90e8900de2fa8dec804f009c389801192ae00fc6708011118e00e417d8027006e0bac000857715be0972021c2cf03f500fe00888c7004e00e42b18ca28073010c0f280390022231c02181e5004e159c0b18ba50be600fc78086630591010e013856712ae38845bc8517141232742e18f0113c2382c3708a00807f255c4e080270ac616b42c88de9121900e64e08a0912ae24341538b0503961a7a01bc95719c22a6c0168027941a009c4ab8011118e17943f7809b007221b430087430e8225846c58037014e264450281511d7500de5068039004e255c2f286010e921b0c505801f006e149450440398aa601344cf836d1bf9009e4c8890d004e270401c8a0b141a001402e834f192e15cc01e4039941a009c4e089910072164401ec307063500e65068027138226440028d21088a2432013c991141a00140138a1c806f004446380298aba328a013c743121a25843508011118e0aa433081e5052a087c63282f48023009c00889c1047600a400889c1004e0fa44ab856719c23274016c2eb000100a61f4800d8be636240068388804f) (ReplayFast.packedGroup 6 0x3560828691057100c675a85670c1a328c35785c50b862de40188a4f03de3be410a84c3095e0fac6f740d3891202ea068ccf3020a2eea067c8c5104e041432240cd8b021002047c08f010d00a600580288197002c00840c98016021a063c37d0dd90316189879c816702cc04340c38a1a118c10282070a661f743bb40bd815600b205dc2eb0ace184a05ccd5b16a235b205bc00b016e17ec6f3847306da2f7c16a856907aa13f409a40b7817602dc23980b8817702dc0818473009a1da435f81e50a9d02e670085cb0dca0dac05e84cd18421cf40e9866f02a6159422c8a3b170102de00b847306e6133a059ced5002102c60e9866f0aca19fa03ec017020601f415d40ad9d822342055c6610021029e2f28dd71dba2c1405b8600814b176c0fb87590c360a440f286bd02f2097204fc5f30c0e19b4145409989f609fa038c333051501ae142806a80a3171c3eb4043869226c201cc00b129d001e20d804300a200a40438071000e0bb43368099013e25ac50c89d5007212243a781e506321c84162403992d601c450c85f10052275400880870bb6009c21c87350d921d9405f8038813f01c40148087000e0bb4028809f0bda17bc4af409f8022027c336816303fe029418c80ab014e15641ba406180c229a2055c5db0b721cd435682c2814f156412440a58022027c32f855906323502050c593111d027e2ed894f02c227dc2f782c30d5a1a8404f8734813300440288029010e01c400382ed0bb6008404c894f02c227dc4fc85ef058613d435686a10562027e330843903ca1d3c0134099805201c404380070132014474b80490292013c1ce40998dee06a440485ac80a300a426d400782c607fc000805100f6184c30685c316f214440f280990632136c0008d13000e25ac4ea820d1c5102661e1866c80a3007c27d8a6903ca0044330869f1d3e01442c584db02f1014600f8a6903ca267c00886610d521d3435386d709f63bbc1ab82d506e60fcc2c280270bbe0c6426d8099013601444be8600813301cc79082ee80e300a404385530ace1574176807106f207fc000807b003e006c0f28efd12d6178430087430d42023e77782b480e315a42ae856706ae14242878ab5000201c403dc96f03ea090a038ca5d004e026c0088e23029e041402a82b7136900a665185690ace1574014896f048607d4038807b13f60a7c56a82fb010e06dc0a38139028621fc1e98623011e0414013809306f20cfc23040938a1e0ff4298408f98622d9461583b5042230bc2878c24805300a465185530126023c2f0808701320c0c25c88431c462b5c74440998ad2024c03d829f032a06dc0a381431c46219404c810b0a66027623d8026813315a4432850f09e5024e6518087011e15a42a985e105f6003c39e8027011a0414625894e811f328c047887b0ad20b7a047c56913ee154c043896b024a023602e877f004d021e006802d0052021a045c00505ca0654181877a810f0034016829f070e00340078907123e020c491800d005a0bec39e80271d02188c26189190876244c1bf80ff0cb9020e016831d001901ee54d8577052901c60ca8201000100b6016891f00f6020c0388923000a00b448f807b00e2248c008865b11f5020e016891f0ba201ee0418923003e013403d802d123e0d542fb8923001a1e3474086050e8613e47228d890df22d841ab872f03d617544564083805a247c03d8dc90087158c0218d8880f700b45ef891e805b00b42ab89230aa6156420b8906805b23ec0168923143a011e3a686cd1e2a0042016c5671bbe00b42b3890712260dfc47185190cda021a016c56d0a3223ec0ee88e3193a07d4184831919a5003602389230ace003403d891f008e248c44585e714d2080c01688fb1df20a4c6908591027a2cb2016c00d14d2011c49184fb05f201ec59c87a311c6247c0fa802c80f70034023892300e3158c3e3400d867201c448f8011001a222c11080471246158c2f9860d0b1a0b9c47d8d8903ca091a006c071123e011c006892280e3146402389230672222c03889070ab2159c008822100f60da43f1891306fe33bc136823680f70ce427a888b0b1a017401385d90b2619d2038c78d0379011e041807b008e01c435d891f0bc213ec54a89070c021d0437f80a31232244c3b48f0c810717ec041808982e21cac0124083911617ec044878d010600141a7864100b902262c682d70671020e2fd807f85ae007a03dc0471c8901c6445807100ba0ee4221804d0672163402380171db21f2c23983df0c0a1d0c3928da31c8a247a023c88b0bf6011c19c804d0b1a0db41b9805d1d022ba2038c0130671011e1ab85df0bf60db41b9890700ba009c740804714f222b2023c3f312262f540234037859e0a5a008c015002200dc4058026806f004401b89a91c8a0d5c227805d010500de0088071006e01fa008c071006e269464e8997006e24cc0fa88ef002200542488e73094e25ec26d831903ca3abc1628469199d01c601b88ef002a15b42b28011134900de00a8071006e26a2038c07100f601740138e4506ae020e626899680e3001403d805d01062294038834e810700144d285e10c021d0c350807b004e23bc04181e50576041404d884c8107044c00a407b810601ea042c005143901ee00a807b13520014477880b06c226940f285e10d11020e00a8103090e))) (q (q (ReplayFast.packedGroup 6 0x4940244041803a00e401e84fb00820dcc1df86bb024a24c2020c0090016027453a87430df201042a98043054e3bf4024c1e7019d010e4208bd112a901060058009013a267c024835710820cb44aa403f933e0fdc788403d8176123c069805d1d660024041887512c6009c0688a12807315a408982d517be0db416784fb01d20402009c56f0025005635080b28013001c0058907004a00f4004804d002a017401c80170b8e3c9408180b7067e395c01f8ed88073002400a805d007a00e404287430d42021c02088bf002e040c6ee404180ba171c1b9810d14ba1b0400840398012005401e804d0072179430087430d42009402e89071c8e005a00ac03d001200542eb8041010a1d0c33c89f90b1a22fa020c03d0012013401280390bca0b1c30087430d4201042c68e5b067101064448739160a2b942bf88ba807f079403a4015807a002400080850e861a8401f8003003a026c0288087007a02143a186a1002a19840f28d890082302c021404190a6008c433403f80060ce44c68ed50cc2040c0f28517149a02bc1ab89e5139a053c4344009801200fc064800b007a02143a186a11d0e005201fc00b117e002c01e8009010a1d0c35084fb0006144c0f2800e801313ec01e8039007e29740f280090646032415380a7160a1b2c34f86a90d561d342558c128013010400488f3003a2222004c03d09f600fc52e81e5008200e42f280a71dfa1d9c2a98009003a12ac57780608013154c2fe8008807f010401c800b009600fc0f28a69000622fa01fc00b007a00fc00e88f3136a2d0a025c041007200f40058907014e1d9c65988bf0b22000c0304041808200f401c85e50016154c30087430d42396c0434041807a010401c800b010e012627d851303ca002c6f38b42808300e427d8a5d03ca09fc2a9855d1dfa242456888ec807f137c171403d801627ea01dc5e50bc23a2c226884512a200ce23d804a8063213c2c6881c80570aa473580b701b6209441185a11055008630b83011bc500262ab855b1181001e389841b0012159c01080070be600aa003c0310ace002401080070c1607b43d2403185d60024005803109b9002601d80bb026200ec2b380071ce60bac306803107d2020464e800901ba02ec0058a35006500ee2b38ddf0012001c7998567010237bc00480070ace020420d866d01ba32744018809001600ec02487df0a761e6201dc00b09b500ce04f82c1007100262b385b2800f002c38980068003000c0b1800100d6198c2d84001803a0bb400f8003063225240048bdf09f2000c00e82ed0002013c107400185da344c00082a1041a33da004c31912922c5c00485f905660004121831912920024689875f0a3a3452017c02f00161e2c26e402f80061b9c6c4802b89ca37ba011c5930079003e0558086800700ac01180030a1e003c1258251019a16ba007c023001e000c2858587113a16a431183fb04c100ae001850f0c42096c20340238056002c00e800303ca008c04287430d4202f2015c00b010e002c0088567003a002c4ec8567000607942ae8243001628bc014c5e70141008e2b3801d000615740058a9b05da0004011800b0052021c00e855d017e000a014c0030052002c0f285530bc218043a186a1011d00a604d80030a1e028c00e855d1536159c176800103ca15a400582430fce00a4017802b054e01ba017c00316b605ba015c03f1092015406a895a805307d44744023803e01ea001c55d00ca008c2f180670052291c2b48023006615741c8856700ca042c00580750bc6019c014801d0b5213fc0e4802f0056026c2a980410de21f6411d8de700760a64148805d0916062424d8e35033a000c12185df1a06275201dcc231aca2f946b683a50e01000e5bb805b185230e46218b6d000600ec0cc405b83aa164c2cb822706721ec434a858f15d101062b48023006615741c8856700ca042c00580750bc6019c01485a9053200ac007823b158e09343118de307ee1374215848b031213746f3849b1c6a2ddc0498be10f320fbc2e0850d08c602e4020820704ee03bc5f2402984ca097c310822d0b5e3614201402380ca008c71288b08047159c032810b0ad2002c03a855d004608ec284836706ee382c03388a3005218843f6807915a6100c04a83eb0892016c24540959bce054c6da840917c21e641f780ff0b82143405c81e9086101e60328067005216ba033c06708060fcc54b867d0b52093469040678c420fdc79a826480cb15a42ae80670a2a08e4085806706f215a456c85670aba002c03c862109860194249839f0f32379c26e8be080f30de42b48ad9001e159c2ae800b12ce01d46f385331e2616ba033c079012a026c2ae801d0016019c12c85af06ca071a049cd4708ee1e62033c3fd00cd01e6007801b07fa094c31140758216124a014c5a90621007614f85af19461edc00e829d012a2b1457a8530803b00a456a801d018a316200ec29f0b5e16440148ca30ad212e41f487b705f602d42ce8427001e0074311807501260de46f9829503ca0b940ca827106060c6c03c40e18016003205fc0bf001625aa05fc0bf0016275205fc1e5160a1a7c6c58e9f019635f410f80e109f602fc2c340e18016007c003824281bf002c013404f82b2013c28a40dd8af612d428b40d781ae0e7a06dc82d0096232a06cc08515021d0a06bc14104e1) (ReplayFast.packedGroup 6 0x1f4c25c80a9009200d428b808103ca00a2001c00b004e002c02f8001000a1634064804d00ce00bc001806d00b601840088037060e1e9c021800d00e2004a02fc001000a163400e80338016013200ac07b00cd000600580270066002c16b80c903f2379c27d800100d20054039814f00ee0d5c5ea85148003032430c84390002115437e80b2806713ec04d800b000607e402f85110cda144c6f3849301020d5c0f2807d1ac601fc03d8032810701ec237400f801e0ad2009c14d002500261d8800880fb1564004407b86fe0022009c4b1002501de1f9801280e3112c00940578982004a028c6170025013e0038640807f002c03d4039801601c402e8373014600142218a8f020618641aa807b0f9602041ef8da30e4e375c76a80868067019403482a900ca00546f38582801f0aa41538032800b00fc007805100720c1c002808300ad00160028013001e014401c83070976128c0274005801e014401c807d0672001457d810300ed01f600281b900720ce4007805100fa01da01fc03f001e014401c8307001e014430483388107024419c400180023b9202cc00100b10206000824280ff0004134407d80021ec203dc001135101e600081ba80eb0004728407180023922037c0010f2d01b6000880e80d700043ea40698002266a033c00114350196000891680c700044c040618002276202dc00110fd015e000888280ab0004480405180022772027c0011441013600088d88093000445c403f8002237201cc001135d00d600088aa8067000449c403180021f12016c00110c100ae00088ce804b0004448401f800220da00ac00110e5003e0e28005945e00062fd800505ae0002002c00109f60b540028003001600242ad8001013228743a186f9013a01744cf835709f6003c0134005800a0382007c73308a6004c21b8794800b00140f3804f010a1d0c350800e800b002c002800109f615bc16a8009143a1d0c3a0870d1b161bfc00a83730146012200ac5fb09e2009c5e8882880030094000801f0016005c081801480470dbc54a80570ef1007e0118001803e0074000804f1b320b52011c01f010a1d0c350800b0bf603240118e8701120074042874300ba00e401680088047032400f801d010a1d0c350800b00ba01342fd80230072002427880db005a19840f28d890062302c0154031801202143a486c311920afc461402d8bae00c433c40238bf6022200fc00b005a002c01f80250046000c028800b0022002c01f8025003e02143a186a10cc207940898009013a008c001851706ae18642cf80df189a00ea011c01f010a1d0c350804d0072002401a809d00623a1c33080db03ca3624019881f004620aa019c7430d42302c06f4031809a00c401988a10b1a264a01ac01f010a1d0c350807c804b12e42fd802509d2026c0898aeb059e293c27f8097006900fe00f85fb00160154012803f01b1015600f80d90016007c04287430d42017400b810301650016002804e801f002c007404f80720002025c069002501263c48013015a37fc060827b1c76233421e846f1bf2031c6bc4043820a1f0201fc02100b900ee00589ca80433aac01f84870cde00ec75f81d9004100fe266836b13760de418a4015810a00543a1403b86d639bc24384cd016100861b584cd08b1006e1b980090c62165406b4019823e1662006c4c300250006004800b0092027400c804d0bbe17fc3a186a10bf60004012800d1dde02347358828803317ec27d8019003a000c288854b05da0c6402185851a2608cc692401980321574010801b0bf6012401281e50012002c04e8553007617fc3a186a1001a2c14046884280430124004800b013a17ec01280190aa6157401d85ff06ae012c00c855d09f6161428785790bf60124005800907e62d2433583cf0b522b6406140198a96267c27d86150bf601240128009001602742c280210b66006401f80708043177c4cf835700160084301804b80261d0c37c876d004d0126027804b0aba012427d8a5d1c1218442878009099a1014031404f809217ec012804f099a005c72c8240809f007c025855d16161e1a025c3690bf6012401282db0eaa293c04c827f0b9e17242e184bf002d01262fd800100060262023c745047a2e9a021c0090ab200242ad8242807b09c40044013800e011c021803d00fe01240258043007a004c00584b9082a0172025c04b013600f2025c00b11a1012601e82d70092010c042874d0d9a011c4e989a103c62352024c03d009214f426580108093012401e8043010a1d0c350866107e23b52024c043000a011c32d88f8808f022401ec00b000e00f44e7803d144a011c025801e808f28940438875009201b400485df008e180c23c8a128097011c0424049804e1e7c50940418006014201ec00b007a001c02080850092234406487430d423a1c0084049807a001c0458041838a010401e891d10f2268c14f8e4905f60b940ca83030092281c26e8f23163e1cf2024c10502e50106020824311ae14044d1800b1c9201241938a2a8093201401e89a30016010412188d7123a13ec74386a50d1600e411480090c221564024829105463c6c0f8812309c60ecc0ed83ec809306c427d81c1111a0782020c8d70016247472489a31b12017c0f28a2b0b1a1d6201ec041007a010e0058a248083032400e800b008201344b182a71dfa)) (q (ReplayFast.packedGroup 4 0x401084cd00aa176c024803b00d6002c1aa804f001e1c1c04086c5007213542cd807b00a6348c6b0800502920022006c00d001f00042e3805700a2000c02784a4801b0004006837300421334019858d000a002c1aa859b00ea02042028015001300041b98021013200646a88bd700123572006c00f007e0c1c00680650bb61ca2006c3070f4e191c2ed800d003d003e00180010072003c015803500b200942f484d50b7e18bc15481e51681003e01c8001001e00c4027400f80721cec006c00100de013a001c00306aa0002001c01d00020dcc00687550006008c266840500360002006c10b0001000e0008a4d001a000400580030a1e012c03a85691c120e440f284b9007202045ea83df099a2a3c7628405086e11cc250870f1bae1bbc008800f05ca00f2008c08300c9003600080030972005a001c75d00030004006808680030034001801d0002079c0264001801a01740008759002100360e280038016021c006800b0196000c02e80010eb2243c3a98e9f0b461b2415480470099000e005801100020034005805d00060c1c022400381be000c006c00b121e000402e861b0d52018c02a80df18163b543308e87005a040c0f280af0091000e000803901922b3c06480390002041418380790149000600080050b1a017c06480030136) (ReplayFast.packedGroup 0 0x3800300820002001c003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29183 : (runProg 6 (evenMask 217) (s29183,get4 s29183 0) p29183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h114 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u38 := (R u102 Z1924 102)
  have u50 := (R u114 Z2560 114)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4630,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z968 u84 84),(R (R Z5754 u48 48) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6897,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5049,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z6128,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2279,(R Z7359 u28 28),Z2279,Z2279⟩,Z3454⟩,⟨⟨Z436,(R Z5350 u90 90),Z436,Z436⟩,⟨(R (R Z1547 u90 90) u93 93),Z6484,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2544 121),(R Z7696 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3719⟩,⟨⟨(R u80 Z692 80),(R Z5519 u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1779,Z6772,Z1779,Z1779⟩,Z2761,Z4236⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4925,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R Z5812 u107 107),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z7032,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z303 7),(R Z5225 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u120 Z1224 120),(R Z6216 u104 104),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2316 u61 61),(R Z7557 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3564⟩,⟨⟨Z519,(R (R Z5399 u48 48) u90 90),Z519,Z519⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6568 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2632,(R Z7750 u28 28),Z2632,Z2632⟩,Z3789⟩,⟨⟨(R u71 Z745 71),(R Z5562 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z6819 u28 28),Z1823,Z1823⟩,(R u120 Z2857 120),Z4340⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4958,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z5960,Z1082,Z1082⟩,⟨(R u57 Z2102 57),Z7154,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3333⟩,⟨⟨(R u71 Z329 71),Z5253,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,Z6284,Z1358,Z1358⟩,⟨(R u126 Z2380 126),(R (R Z7592 u28 28) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3610⟩,⟨⟨(R u76 Z588 76),Z5435,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1666 1),Z6652,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,Z7780,Z2657,Z2657⟩,Z3858⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5610 u48 48),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1842,Z6849,Z1842,Z1842⟩,(R u121 Z2954 121),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u118 118),Z6036,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2186 u122 122),(R Z7255 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3385⟩,⟨⟨(R u71 Z366 71),(R (R Z5318 u90 90) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z6408,Z1392,Z1392⟩,⟨(R (R Z2450 u107 107) u127 127),Z7627,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3649⟩,⟨⟨Z647,(R Z5477 u107 107),Z647,Z647⟩,⟨Z1740,Z6724,Z1740,Z1740⟩,⟨(R u114 Z2695 114),Z7827,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3880⟩,⟨⟨(R u65 Z856 65),(R Z5665 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z6878,Z1888,Z1888⟩,(R u57 Z3020 57),(R Z4486 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4655 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z974 20),(R Z5769 u48 48),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1977,Z6919,Z1977,Z1977⟩,Z3117⟩,⟨⟨Z247,(R Z5196 u90 90),Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z6152 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2284 76),Z7497,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3510⟩,⟨⟨(R u76 Z467 76),(R Z5358 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u63 Z1560 63),Z6500,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u114 Z2589 114),Z7728,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3732⟩,⟨⟨Z705,(R (R Z5525 u48 48) u93 93),Z705,Z705⟩,⟨Z1791,Z6799,Z1791,Z1791⟩,(R Z2769 u118 118),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4930 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,Z5830,Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z7091,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z316 7),(R Z5231 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),Z6240,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,(R Z7568 u28 28),Z2332,Z2332⟩,Z3570⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5413 u90 90),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6584 u104 104),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2638,(R Z7758 u28 28),Z2638,Z2638⟩,Z3806⟩,⟨⟨(R u71 Z751 71),(R (R Z5570 u48 48) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z6832,Z1827,Z1827⟩,(R u120 Z2911 120),Z4352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4964,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1100 u30 30),Z5980,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2126 121),Z7179,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨(R u71 Z333 71),Z5272,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,Z6356,Z1372,Z1372⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7596 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3615⟩,⟨⟨(R u76 Z592 76),Z5441,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1694 65),Z6672,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,Z7792,Z2661,Z2661⟩,Z3862⟩,⟨⟨Z811,(R Z5617 u107 107),Z811,Z811⟩,⟨Z1852,Z6854,Z1852,Z1852⟩,(R u121 Z2958 121),Z4424⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4998,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z6056,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R Z7283 u104 104),Z2196,Z2196⟩,Z3412⟩,⟨⟨(R u1 Z392 1),(R Z5325 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),Z6428,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2481,(R Z7645 u28 28),Z2481,Z2481⟩,Z3663⟩,⟨⟨Z652,Z5486,Z652,Z652⟩,⟨(R u114 Z1746 114),Z6741,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u120 (R u114 Z2704 114) 120),(R Z7843 u104 104),(R u120 (R u114 Z2704 114) 120),(R u120 (R u114 Z2704 114) 120)⟩,Z3885⟩,⟨⟨(R u20 Z878 20),(R Z5672 u107 107),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1897,Z6884,Z1897,Z1897⟩,(R u63 (R u57 Z3030 57) 63),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4695,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z982 20),Z5784,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1987 7),Z6988,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3121 u122 122)⟩,⟨⟨(R Z272 u38 38),(R Z5206 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1182,Z6180,Z1182,Z1182⟩,⟨(R u76 Z2288 76),Z7515,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3519⟩,⟨⟨(R u76 Z481 76),(R (R Z5382 u90 90) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1574,Z6524,Z1574,Z1574⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z7738 u28 28),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3739⟩,⟨⟨(R u7 Z722 7),(R (R Z5544 u48 48) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1815 u107 107),(R Z6808 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2825,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4939 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u93 93),Z5864,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z7103,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,Z3317⟩,⟨⟨(R u71 Z320 71),Z5239,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z6252,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2344,(R Z7578 u28 28),Z2344,Z2344⟩,Z3579⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5423 u93 93),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u80 Z1640 80),Z6604,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2646,(R Z7763 u28 28),Z2646,Z2646⟩,Z3824⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5588,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1831,(R Z6840 u28 28),Z1831,Z1831⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4977 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5996,Z1108,Z1108⟩,⟨Z2151,(R Z7205 u28 28),Z2151,Z2151⟩,Z3359⟩,⟨⟨(R u7 Z338 7),(R Z5285 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1377,Z6372,Z1377,Z1377⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7602,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3632⟩,⟨⟨Z609,Z5449,Z609,Z609⟩,⟨(R u65 Z1701 65),(R Z6688 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z7800,Z2665,Z2665⟩,Z3868⟩,⟨⟨(R u65 Z840 65),Z5627,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,Z6863,Z1859,Z1859⟩,(R u121 Z2962 121),Z4451⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5022 u48 48) u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1141 7),Z6076,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z7323,Z2213,Z2213⟩,Z3424⟩,⟨⟨(R u65 Z415 65),(R (R Z5336 u90 90) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1459,Z6444,Z1459,Z1459⟩,⟨(R (R Z2501 u104 104) u128 128),Z7682,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3689⟩,⟨⟨(R Z677 u30 30),Z5499,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u114 Z1754 114),Z6751,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2722,Z7851,Z2722,Z2722⟩,Z4076⟩,⟨⟨Z917,(R Z5678 u107 107),Z917,Z917⟩,⟨(R u102 Z1903 102),Z6889,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z3034 57),Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5797 u48 48) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1995 7),(R Z6997 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u102 Z292 102),(R Z5213 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u120 Z1212 120),(R Z6196 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2304,(R (R Z7526 u28 28) u104 104),Z2304,Z2304⟩,Z3530⟩,⟨⟨(R Z514 u12 12),(R (R Z5390 u48 48) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6544 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2613,(R (R Z7743 u28 28) u104 104),Z2613,Z2613⟩,Z3756⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5555 u93 93) u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1819,(R Z6813 u104 104),Z1819,Z1819⟩,(R Z2848 u56 56),(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4952 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u93 93),Z5910,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2086 57),Z7141,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3324⟩,⟨⟨(R u71 Z325 71),Z5245,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u28 28),Z6268,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2354 62),(R Z7588 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3594⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5429 u93 93),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u80 Z1649 80),Z6632,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2651,(R Z7768 u28 28),Z2651,Z2651⟩,Z3835⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5594,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1835,(R Z6844 u28 28),Z1835,Z1835⟩,(R u57 Z2945 57),(R (R Z4393 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4983,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,Z6016,Z1116,Z1116⟩,⟨Z2162,Z7224,Z2162,Z2162⟩,Z3376⟩,⟨⟨(R u71 Z361 71),(R Z5296 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z6392,Z1388,Z1388⟩,⟨Z2429,(R Z7613 u104 104),Z2429,Z2429⟩,Z3642⟩,⟨⟨Z623,Z5468,Z623,Z623⟩,⟨Z1714,Z6708,Z1714,Z1714⟩,⟨(R u20 Z2676 20),Z7813,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3876⟩,⟨⟨(R u65 Z849 65),(R Z5636 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u104 104),Z6867,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5034,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z6104,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R Z7343 u28 28),Z2250,Z2250⟩,Z3441⟩,⟨⟨(R u65 Z424 65),(R Z5344 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6460,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7690 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3708⟩,⟨⟨(R u80 Z681 80),(R Z5513 u93 93),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u114 Z1758 114),(R Z6759 u104 104),(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2735,Z4114⟩,⟨⟨Z958,(R Z5689 u48 48),Z958,Z958⟩,⟨(R u102 Z1957 102),Z6893,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z3069 u107 107) u127 127),(R Z4602 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4631,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R Z5759 u107 107),Z969,Z969⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6898,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5052,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z6136,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2281 76),Z7367,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3456⟩,⟨⟨Z440,(R Z5353 u90 90),Z440,Z440⟩,⟨Z1553,Z6488,Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z7713 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩,⟨⟨(R u80 Z693 80),(R Z5522 u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1787,(R Z6774 u104 104),Z1787,Z1787⟩,Z2764,Z4248⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4927,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R Z5818 u48 48),Z1038,Z1038⟩,⟨(R u71 Z2019 71),Z7033,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u126 (R (R Z3210 u118 118) u122 122) 126) u128 128)⟩,⟨⟨(R u7 Z305 7),(R Z5227 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1228 120),Z6224,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2318 u61 61),Z7561,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3566⟩,⟨⟨(R u76 Z522 76),(R (R Z5401 u48 48) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1606,Z6572,Z1606,Z1606⟩,⟨Z2634,(R Z7751 u28 28),Z2634,Z2634⟩,Z3792⟩,⟨⟨(R u71 Z746 71),(R Z5564 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,Z6822,Z1824,Z1824⟩,(R u120 Z2858 120),(R Z4342 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4959 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,Z5964,Z1083,Z1083⟩,⟨(R u121 Z2115 121),(R Z7163 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337⟩,⟨⟨(R u71 Z330 71),(R Z5268 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),Z6288,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7593 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3611⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5436 u48 48),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u1 Z1672 1),(R Z6656 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,(R Z7787 u104 104),Z2658,Z2658⟩,Z3859⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5612,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1846,(R Z6851 u104 104),Z1846,Z1846⟩,(R u121 Z2955 121),(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4993 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u118 118),Z6040,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2187 u122 122),(R Z7256 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3386⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5320 u48 48) u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1393,(R Z6412 u28 28),Z1393,Z1393⟩,⟨(R Z2451 u127 127),(R Z7633 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3651⟩,⟨⟨(R Z649 u93 93),(R Z5481 u48 48),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u114 Z1741 114),Z6727,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u120 Z2697 120),Z7828,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3881⟩,⟨⟨Z859,Z5667,Z859,Z859⟩,⟨(R Z1893 u38 38),Z6879,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z3021 57),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4660 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z976 20),(R Z5770 u48 48),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1981 7),Z6955,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z268,(R (R Z5201 u48 48) u90 90),Z268,Z268⟩,⟨(R u71 Z1172 71),Z6160,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2285,(R Z7502 u28 28),Z2285,Z2285⟩,Z3512⟩,⟨⟨(R u76 Z470 76),(R Z5361 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1564,Z6508,Z1564,Z1564⟩,⟨(R u114 Z2590 114),Z7729,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3733⟩,⟨⟨(R u7 Z716 7),(R Z5527 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,(R Z6801 u104 104),Z1797,Z1797⟩,(R Z2770 u118 118),(R (R Z4286 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4932,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z5833,Z1049,Z1049⟩,⟨(R Z2024 u104 104),Z7096,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z5233 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),Z6244,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2334,Z7569,Z2334,Z2334⟩,Z3572⟩,⟨⟨(R u76 Z574 76),(R Z5419 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u80 Z1635 80),Z6592,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2642,(R (R Z7759 u28 28) u104 104),Z2642,Z2642⟩,Z3817⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5577 u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1828,(R Z6834 u104 104),Z1828,Z1828⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z4364⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4966 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,Z5984,Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z7185,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨Z334,Z5273,Z334,Z334⟩,⟨Z1373,Z6360,Z1373,Z1373⟩,⟨(R u126 Z2390 126),Z7598,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3616⟩,⟨⟨(R u76 Z596 76),Z5444,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1695 65),(R Z6676 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2662,Z7794,Z2662,Z2662⟩,Z3863⟩,⟨⟨(R u1 Z814 1),(R (R Z5618 u48 48) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,Z6856,Z1853,Z1853⟩,(R u121 Z2959 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5000,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),Z6060,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z7290,Z2198,Z2198⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R (R Z5327 u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),(R Z6432 u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u80 Z2484 80),(R Z7648 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3665⟩,⟨⟨Z657,(R Z5489 u48 48),Z657,Z657⟩,⟨(R u102 Z1749 102),(R Z6743 u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u114 Z2706 114),(R Z7844 u104 104),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3886⟩,⟨⟨(R u114 Z897 114),(R (R Z5673 u48 48) u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u102 Z1899 102),Z6885,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 (R u57 Z3031 57) 63),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z983 20),(R (R Z5789 u48 48) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1990 7),(R Z6992 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R u102 Z288 102),(R Z5208 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u20 Z1193 20),Z6184,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2289 u107 107),Z7518,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3524⟩,⟨⟨Z484,(R (R (R Z5383 u48 48) u90 90) u107 107),Z484,Z484⟩,⟨Z1584,Z6528,Z1584,Z1584⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z7739 u28 28),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3741⟩,⟨⟨(R u7 Z723 7),(R Z5547 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1816 u107 107),Z6809,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u63 Z2836 63),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4945 u48 48) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,Z5890,Z1072,Z1072⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z7118 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3318⟩,⟨⟨(R u71 Z321 71),(R Z5240 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6256 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2345,Z7581,Z2345,Z2345⟩,Z3589⟩,⟨⟨(R u76 Z580 76),(R (R Z5424 u48 48) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1643,Z6616,Z1643,Z1643⟩,⟨Z2647,(R Z7764 u28 28),Z2647,Z2647⟩,Z3825⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5589 u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1832,(R Z6841 u28 28),Z1832,Z1832⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z4386 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4979,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,Z6004,Z1110,Z1110⟩,⟨Z2157,Z7216,Z2157,Z2157⟩,Z3372⟩,⟨⟨(R u7 Z340 7),Z5287,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z6376,Z1384,Z1384⟩,⟨Z2401,Z7603,Z2401,Z2401⟩,Z3633⟩,⟨⟨Z615,(R Z5464 u107 107),Z615,Z615⟩,⟨(R u65 Z1703 65),Z6692,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z7801,Z2666,Z2666⟩,Z3873⟩,⟨⟨(R u65 Z843 65),Z5628,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1860,(R Z6864 u104 104),Z1860,Z1860⟩,(R u121 Z2963 121),Z4452⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5027 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),(R Z6084 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z7325,Z2242,Z2242⟩,Z3425⟩,⟨⟨(R u65 Z418 65),(R Z5340 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z6448,Z1461,Z1461⟩,⟨Z2507,Z7683,Z2507,Z2507⟩,Z3690⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5504,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u114 (R u102 Z1755 102) 114),Z6753,(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,Z2723,(R Z4086 u107 107)⟩,⟨⟨(R u20 Z924 20),(R Z5680 u48 48),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1905 102),Z6890,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z3046 121),(R Z4590 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4922,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5800 u48 48) u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1996 7),Z7018,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u102 Z293 102),(R Z5215 u48 48),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u120 Z1217 120),Z6200,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2306,(R Z7529 u28 28),Z2306,Z2306⟩,Z3531⟩,⟨⟨(R Z515 u12 12),(R Z5393 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6548 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2619,(R Z7746 u28 28),Z2619,Z2619⟩,Z3757⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5557 u93 93) u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1820,Z6814,Z1820,Z1820⟩,(R u120 Z2852 120),Z4319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4953,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5918,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z7145,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326⟩,⟨⟨(R u71 Z326 71),Z5248,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6272,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),(R Z7589 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3595⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5431,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1654 u128 128),(R Z6636 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2652,(R Z7777 u104 104),Z2652,Z2652⟩,Z3839⟩,⟨⟨(R u80 Z798 80),Z5596,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1836,(R Z6845 u28 28),Z1836,Z1836⟩,(R u57 Z2946 57),(R (R Z4395 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4984 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z6020,Z1119,Z1119⟩,⟨Z2177,(R Z7238 u28 28),Z2177,Z2177⟩,Z3380⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5305,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1389,Z6396,Z1389,Z1389⟩,⟨Z2431,Z7614,Z2431,Z2431⟩,Z3644⟩,⟨⟨Z625,Z5471,Z625,Z625⟩,⟨Z1727,Z6712,Z1727,Z1727⟩,⟨(R u20 Z2686 20),(R Z7823 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3877⟩,⟨⟨(R u65 Z851 65),Z5645,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u104 104),Z6870,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5037 u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z6108,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,(R Z7353 u28 28),Z2256,Z2256⟩,Z3443⟩,⟨⟨(R u65 Z428 65),(R (R Z5345 u48 48) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),Z6468,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7691 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3713⟩,⟨⟨(R u80 Z682 80),(R (R Z5514 u48 48) u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1765,Z6760,Z1765,Z1765⟩,Z2738,Z4116⟩,⟨⟨(R Z964 u84 84),(R Z5691 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1959 102),Z6894,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3071,(R Z4603 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z971 20),(R Z5761 u48 48),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6899,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5193 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z6144,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2282,(R Z7491 u28 28),Z2282,Z2282⟩,Z3501⟩,⟨⟨Z459,(R (R Z5354 u90 90) u107 107),Z459,Z459⟩,⟨Z1554,Z6492,Z1554,Z1554⟩,⟨(R u121 Z2550 121),Z7714,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3725⟩,⟨⟨Z695,(R (R Z5523 u93 93) u107 107),Z695,Z695⟩,⟨Z1788,Z6775,Z1788,Z1788⟩,(R Z2766 u118 118),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4928 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z5821 u48 48),Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z7082,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u7 Z306 7),(R (R Z5228 u48 48) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),Z6228,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2320 u61 61),Z7562,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3568⟩,⟨⟨(R u76 Z525 76),(R Z5408 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6576,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z7752 u28 28),Z2635,Z2635⟩,Z3803⟩,⟨⟨(R u71 Z748 71),(R (R Z5567 u48 48) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,Z6825,Z1825,Z1825⟩,Z2863,(R Z4344 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4961,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z5968,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z7175,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3339⟩,⟨⟨(R u71 Z331 71),Z5269,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),Z6292,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),(R Z7594 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5438,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1689 65),Z6664,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z7789 u104 104),Z2659,Z2659⟩,Z3860⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5613,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1847,Z6852,Z1847,Z1847⟩,(R u121 Z2956 121),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4995 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u118 118),Z6048,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2188 u122 122),Z7262,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3388⟩,⟨⟨Z387,(R Z5322 u90 90),Z387,Z387⟩,⟨(R u76 Z1426 76),Z6416,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7639,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3658⟩,⟨⟨(R Z650 u93 93),Z5483,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u102 Z1743 102),Z6735,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2698 120),Z7829,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3882⟩,⟨⟨Z864,Z5668,Z864,Z864⟩,⟨(R Z1894 u38 38),Z6880,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z3022 57),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4666 u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z977 20),(R Z5772 u48 48),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1984 7),(R Z6961 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R Z269 u38 38),(R Z5203 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1174 71),Z6168,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2286 76),Z7508,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3515⟩,⟨⟨Z473,(R (R Z5375 u48 48) u90 90),Z473,Z473⟩,⟨(R u63 Z1566 63),Z6512,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u114 Z2596 114),(R Z7734 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3735⟩,⟨⟨(R u7 Z719 7),(R Z5528 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1813 u107 107),Z6802,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u62 Z2781 62),(R (R Z4288 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4933,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1050,(R Z5845 u48 48),Z1050,Z1050⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z7097 u28 28),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z318 71),Z5235,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z6245,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z7572,Z2336,Z2336⟩,Z3574⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5421 u93 93),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1637,Z6596,Z1637,Z1637⟩,⟨Z2643,(R (R Z7760 u28 28) u104 104),Z2643,Z2643⟩,Z3818⟩,⟨⟨(R u80 Z787 80),(R Z5579 u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1829,Z6835,Z1829,Z1829⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4972 u48 48) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,Z5988,Z1104,Z1104⟩,⟨(R Z2131 u107 107),Z7202,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3353⟩,⟨⟨(R u7 Z335 7),(R (R Z5278 u48 48) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,(R Z6364 u28 28),Z1375,Z1375⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7599,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3619⟩,⟨⟨Z599,(R Z5445 u107 107),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z6680 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,(R Z7798 u104 104),Z2663,Z2663⟩,Z3864⟩,⟨⟨(R u1 Z817 1),(R Z5623 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,(R Z6858 u104 104),Z1854,Z1854⟩,(R u121 Z2960 121),Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5014 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z6068,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z7320,Z2207,Z2207⟩,Z3415⟩,⟨⟨(R u1 Z404 1),(R (R Z5328 u90 90) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6436,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u80 Z2487 80),Z7656,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3668⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5490 u48 48),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u114 (R u102 Z1750 102) 114),Z6744,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨(R u120 Z2709 120),(R Z7845 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3915⟩,⟨⟨(R u114 Z909 114),(R Z5675 u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u102 Z1900 102),Z6887,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z3032 57),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4703,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z986 20),(R Z5791 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1992 7),(R Z6994 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u102 Z289 102),Z5210,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1206 u56 56),Z6188,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2295,(R Z7522 u28 28),Z2295,Z2295⟩,Z3525⟩,⟨⟨(R Z491 u90 90),(R (R Z5386 u90 90) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1585,Z6532,Z1585,Z1585⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z7740 u28 28),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3750⟩,⟨⟨(R u7 Z725 7),(R (R Z5551 u93 93) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),Z6810,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u63 Z2842 63),(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4948 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1073 u93 93),Z5898,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R Z7130 u28 28),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,Z3319⟩,⟨⟨(R u71 Z322 71),Z5242,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6260,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2346,Z7584,Z2346,Z2346⟩,Z3591⟩,⟨⟨(R u76 Z581 76),(R Z5426 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u80 Z1644 80),Z6620,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2648,(R Z7766 u28 28),Z2648,Z2648⟩,Z3830⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5591 u48 48),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1833,(R Z6842 u28 28),Z1833,Z1833⟩,(R u57 Z2940 57),(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4981,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z6008,Z1113,Z1113⟩,⟨Z2159,(R Z7217 u28 28),Z2159,Z2159⟩,Z3373⟩,⟨⟨(R u7 Z341 7),Z5288,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1385,Z6380,Z1385,Z1385⟩,⟨(R u63 Z2413 63),(R Z7607 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3637⟩,⟨⟨Z620,Z5465,Z620,Z620⟩,⟨(R u65 Z1704 65),Z6700,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R Z7808 u104 104),Z2674,Z2674⟩,Z3874⟩,⟨⟨(R u65 Z845 65),(R Z5633 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u104 104),Z6865,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R u121 Z2964 121) u122 122),Z4464⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5029 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),Z6092,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2244,Z7326,Z2244,Z2244⟩,Z3427⟩,⟨⟨(R u65 Z421 65),(R Z5342 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6452,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z7684,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨(R u80 Z679 80),(R Z5509 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u102 Z1756 102),(R Z6754 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2729,(R Z4096 u48 48)⟩,⟨⟨(R u20 Z926 20),Z5685,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1923,(R Z6891 u28 28),Z1923,Z1923⟩,(R u121 Z3048 121),(R Z4592 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4923 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5807 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1997 7),(R Z7027 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3198 126)⟩,⟨⟨Z294,Z5218,Z294,Z294⟩,⟨Z1222,Z6208,Z1222,Z1222⟩,⟨Z2310,(R Z7547 u104 104),Z2310,Z2310⟩,Z3550⟩,⟨⟨(R Z517 u12 12),(R Z5395 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z6552 u28 28) u104 104),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2620,(R Z7748 u28 28),Z2620,Z2620⟩,Z3763⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5559 u48 48) u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1821,Z6816,Z1821,Z1821⟩,(R u120 Z2854 120),Z4322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4956,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z5922,Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z7147 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328⟩,⟨⟨(R u71 Z327 71),(R Z5249 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R Z6276 u104 104),Z1341,Z1341⟩,⟨(R u62 Z2367 62),(R Z7590 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3596⟩,⟨⟨(R u76 Z586 76),Z5433,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1659,Z6644,Z1659,Z1659⟩,⟨Z2655,Z7778,Z2655,Z2655⟩,Z3841⟩,⟨⟨(R u80 Z799 80),(R Z5608 u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1837,(R Z6846 u28 28),Z1837,Z1837⟩,(R u57 Z2947 57),(R (R Z4396 u48 48) u93 93)⟩⟩,⟨⟨⟨Z88,Z4986,Z88,Z88⟩,⟨(R Z1124 u118 118),Z6028,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2183 u122 122),(R Z7248 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3382⟩,⟨⟨(R u71 Z363 71),Z5308,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z6400,Z1390,Z1390⟩,⟨(R (R Z2448 u107 107) u127 127),Z7616,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3645⟩,⟨⟨Z632,(R Z5473 u107 107),Z632,Z632⟩,⟨(R Z1734 u38 38),Z6713,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u114 Z2693 114) 120),(R Z7824 u104 104),(R u120 (R u114 Z2693 114) 120),(R u120 (R u114 Z2693 114) 120)⟩,Z3878⟩,⟨⟨(R u65 Z853 65),Z5648,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u104 104),(R Z6874 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3018,Z4482⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5038 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z6120,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7355 u28 28),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3447⟩,⟨⟨(R u65 Z430 65),(R Z5347 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),Z6472,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7693 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3715⟩,⟨⟨Z683,(R Z5516 u93 93),Z683,Z683⟩,⟨Z1767,Z6761,Z1767,Z1767⟩,(R Z2740 u61 61),(R Z4228 u48 48)⟩,⟨⟨(R Z966 u84 84),Z5700,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1968 102),Z6895,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3079,(R Z4614 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4654 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),Z5766,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6900,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,Z3107⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5195 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z6148,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2283 76),Z7494,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3503⟩,⟨⟨(R Z462 u12 12),(R (R Z5356 u48 48) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u63 Z1557 63),(R Z6496 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2551 121),Z7727,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3729⟩,⟨⟨Z703,(R Z5524 u93 93),Z703,Z703⟩,⟨Z1790,(R Z6796 u28 28),Z1790,Z1790⟩,(R Z2767 u118 118),(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4929,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5828,Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z7085 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u7 Z315 7),(R Z5230 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z6232,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2321 u61 61),Z7563,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3569⟩,⟨⟨(R Z545 u107 107),(R Z5410 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6580,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2637,(R Z7753 u28 28),Z2637,Z2637⟩,Z3805⟩,⟨⟨(R u71 Z749 71),(R (R Z5568 u48 48) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,(R Z6829 u28 28),Z1826,Z1826⟩,(R Z2877 u127 127),Z4351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4962,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),Z5976,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),(R Z7178 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341⟩,⟨⟨(R u71 Z332 71),(R Z5270 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,Z6352,Z1369,Z1369⟩,⟨(R u126 Z2386 126),(R Z7595 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5439,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u65 Z1692 65),Z6668,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z7791,Z2660,Z2660⟩,Z3861⟩,⟨⟨(R u80 Z808 80),Z5615,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1848,Z6853,Z1848,Z1848⟩,(R u121 Z2957 121),Z4422⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4997,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z6052,Z1129,Z1129⟩,⟨Z2194,Z7275,Z2194,Z2194⟩,Z3390⟩,⟨⟨(R u1 Z389 1),(R Z5323 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,Z6424,Z1427,Z1427⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7643 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3661⟩,⟨⟨(R Z651 u93 93),Z5484,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u114 (R u102 Z1744 102) 114),(R Z6738 u28 28),(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨(R u120 (R u114 Z2703 114) 120),Z7830,(R u120 (R u114 Z2703 114) 120),(R u120 (R u114 Z2703 114) 120)⟩,Z3883⟩,⟨⟨(R u20 Z875 20),Z5670,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1895 u38 38),Z6881,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u63 (R u57 Z3029 57) 63),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4668 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z980 20),Z5781,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1986 7),Z6978,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R Z270 u38 38),(R Z5204 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1175 71),Z6172,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2287 76),(R Z7512 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3517⟩,⟨⟨(R u76 Z479 76),(R Z5380 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u63 Z1568 63),(R Z6516 u104 104),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u114 Z2602 114),(R (R Z7736 u28 28) u104 104),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3737⟩,⟨⟨(R u7 Z720 7),(R Z5530 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1814,Z6806,Z1814,Z1814⟩,(R (R (R Z2795 u38 38) u50 50) u56 56),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4937 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,(R Z5848 u48 48),Z1056,Z1056⟩,⟨(R (R Z2053 u38 38) u56 56),Z7099,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z319 71),Z5237,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z6248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2342,Z7575,Z2342,Z2342⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5422 u93 93) u107 107),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u80 Z1638 80),Z6600,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2645,(R (R Z7761 u28 28) u104 104),Z2645,Z2645⟩,Z3823⟩,⟨⟨(R u80 Z788 80),(R Z5582 u93 93),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1830,(R Z6839 u28 28),Z1830,Z1830⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4975 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z5992 u28 28),Z1105,Z1105⟩,⟨Z2136,Z7204,Z2136,Z2136⟩,Z3355⟩,⟨⟨(R u7 Z337 7),(R Z5283 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,Z6368,Z1376,Z1376⟩,⟨(R u126 Z2393 126),Z7601,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨Z606,(R Z5447 u48 48),Z606,Z606⟩,⟨(R u65 Z1700 65),(R Z6684 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2664,Z7799,Z2664,Z2664⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R Z5625 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1858,Z6859,Z1858,Z1858⟩,(R u121 Z2961 121),(R Z4442 u48 48)⟩⟩,⟨⟨⟨Z141,Z5019,Z141,Z141⟩,⟨(R u7 Z1139 7),Z6072,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R Z7322 u28 28),Z2210,Z2210⟩,Z3422⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1458,Z6440,Z1458,Z1458⟩,⟨(R u80 Z2493 80),Z7671,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3670⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5492 u48 48),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u114 Z1752 114),Z6750,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2719,Z7849,Z2719,Z2719⟩,Z4074⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5676 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),Z6888,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z3033 57),(R Z4564 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4704,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z989 20),(R Z5792 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1993 7),(R (R Z6996 u28 28) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u102 Z291 102),Z5212,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1210,Z6192,Z1210,Z1210⟩,⟨Z2297,(R Z7524 u28 28),Z2297,Z2297⟩,Z3528⟩,⟨⟨Z493,(R (R Z5388 u90 90) u107 107),Z493,Z493⟩,⟨(R Z1600 u93 93),(R Z6536 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7741 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3753⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1818,Z6811,Z1818,Z1818⟩,(R u63 Z2843 63),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4950 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u93 93),Z5906,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2083,(R (R Z7132 u28 28) u104 104),Z2083,Z2083⟩,Z3322⟩,⟨⟨(R u71 Z324 71),Z5243,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6264,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2348,Z7586,Z2348,Z2348⟩,Z3593⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5427 u93 93),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u80 Z1646 80),Z6628,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2649,(R Z7767 u28 28),Z2649,Z2649⟩,Z3833⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5593,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1834,(R (R Z6843 u28 28) u104 104),Z1834,Z1834⟩,(R u57 Z2941 57),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4982 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z6012 u104 104),Z1114,Z1114⟩,⟨Z2161,Z7218,Z2161,Z2161⟩,Z3375⟩,⟨⟨(R u7 Z344 7),Z5290,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,(R Z6384 u104 104),Z1387,Z1387⟩,⟨(R Z2423 u48 48),Z7608,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3641⟩,⟨⟨Z621,(R Z5466 u48 48),Z621,Z621⟩,⟨Z1712,Z6704,Z1712,Z1712⟩,⟨(R u20 Z2675 20),(R Z7810 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R Z5634 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u104 104),Z6866,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u62 (R u57 Z2966 57) 62),Z4474⟩⟩,⟨⟨⟨Z194,Z5031,Z194,Z194⟩,⟨(R u7 Z1146 7),Z6100,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,Z7329,Z2245,Z2245⟩,Z3430⟩,⟨⟨(R u65 Z422 65),(R (R Z5343 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6456 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),(R Z7688 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3696⟩,⟨⟨(R u80 Z680 80),(R (R Z5512 u93 93) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u114 (R u102 Z1757 102) 114),Z6757,(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,Z2731,Z4103⟩,⟨⟨Z943,(R Z5688 u48 48),Z943,Z943⟩,⟨(R u102 Z1955 102),Z6892,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u121 Z3059 121),(R (R Z4594 u48 48) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4924,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5809 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z7031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z302 7),(R Z5222 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1223 120),Z6212,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2313,Z7548,Z2313,Z2313⟩,Z3563⟩,⟨⟨(R Z518 u12 12),(R (R Z5398 u48 48) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1604 u127 127),(R Z6560 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2623,(R (R Z7749 u28 28) u104 104),Z2623,Z2623⟩,Z3786⟩,⟨⟨(R u71 Z742 71),(R Z5561 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z6818,Z1822,Z1822⟩,(R u120 Z2855 120),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4957 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5956,Z1079,Z1079⟩,⟨(R u57 Z2100 57),(R Z7153 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3331⟩,⟨⟨(R u71 Z328 71),(R Z5251 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,Z6280,Z1355,Z1355⟩,⟨(R u126 Z2377 126),(R Z7591 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3609⟩,⟨⟨(R u76 Z587 76),(R Z5434 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1663 1),Z6648,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z7779,Z2656,Z2656⟩,Z3854⟩,⟨⟨(R u80 Z800 80),Z5609,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1838,(R Z6847 u28 28),Z1838,Z1838⟩,(R (R u57 Z2948 57) u61 61),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4987,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1125 u118 118),Z6032,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2185 u122 122),(R Z7254 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3384⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5313 u90 90) u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1391,Z6404,Z1391,Z1391⟩,⟨(R Z2449 u107 107),(R Z7623 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3647⟩,⟨⟨(R Z646 u93 93),(R (R Z5474 u48 48) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z6721 u28 28),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u114 Z2694 114),(R Z7825 u104 104),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3879⟩,⟨⟨(R u65 Z854 65),(R Z5663 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z6876 u104 104),Z1871,Z1871⟩,(R u63 (R u57 Z3019 57) 63),Z4484⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5040 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z6124,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2268 u12 12) u48 48),(R (R Z7357 u28 28) u104 104),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3451⟩,⟨⟨(R u65 Z431 65),(R Z5348 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),(R Z6476 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7695 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3716⟩,⟨⟨(R u80 Z689 80),(R Z5517 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1773,(R Z6769 u28 28),Z1773,Z1773⟩,(R Z2741 u61 61),Z4235⟩,⟨⟨(R Z967 u84 84),Z5703,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6896 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R Z3092 u64 64),(R Z4624 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29183 ok29183)
