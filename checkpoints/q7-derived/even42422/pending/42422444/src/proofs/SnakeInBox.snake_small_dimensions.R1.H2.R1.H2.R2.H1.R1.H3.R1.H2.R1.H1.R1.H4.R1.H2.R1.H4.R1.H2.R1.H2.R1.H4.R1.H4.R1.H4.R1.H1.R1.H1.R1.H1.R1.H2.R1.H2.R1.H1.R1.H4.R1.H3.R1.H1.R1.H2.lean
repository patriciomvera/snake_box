import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s40344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 828759099197227040) (lf 57349)) (node (lf 10805813393) (lf 126450682822667) (lf 10805813393) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 1117002666804314164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3457381) (lf 909828290805055524) (lf 106507)) (node (lf 57727112224777) (lf 900805692213329948) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 8265060181606887161914) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 909831587460890632) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731940489) (lf 1035913683047514123) (lf 104465954062378) (lf 9731940489)) (node (lf 16040468655) (lf 4295393320) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322191048) (lf 1035947767908565082) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798647) (lf 104465953816588) (lf 7986798647) (lf 7986798647))) (node (node (lf 102814874558611) (lf 119856096297012) (lf 936857586492899398) (lf 102814874558611)) (node (lf 105016045559963) (lf 981879282806980652) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253867162) (lf 909818392046288934) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260687) (lf 909809594007109654) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3227975) (lf 909831589071503392) (lf 1138823)) (node (lf 15235080355) (lf 112156897542155) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1117015860944044084) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 828750301493461000) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552868493) (lf 3408249) (lf 8781587017975575740452) (lf 112711552868493)) (node (lf 12550791339) (lf 9150404801462079504412) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 981894675969933376) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 8191264170624869285896) (lf 7449976937) (lf 7449976937))) (node (node (lf 1269907) (lf 4295294987) (lf 8191291210914331230250) (lf 1269907)) (node (lf 4362477585) (lf 100062269456424) (lf 4362477585) (lf 4362477585)) (node (lf 1794259) (lf 891787500862357512) (lf 1794259) (lf 1794259)) (node (lf 1153058410315284664) (lf 8781559983183671934988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 156132597514252) (lf 100064886784054) (lf 130854232637528) (lf 156132597514252)) (node (lf 105015911309471) (lf 7822320301741961707564) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338127) (lf 134701986283568) (lf 6510338127) (lf 6510338127)) (node (lf 3490077) (lf 738675007189975066) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 8781559994178788212768) (lf 4630618117)) (node (lf 55528894275589) (lf 1117012562409111563) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745161) (lf 100062269538358) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 738665111585325064) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385035) (lf 3383707) (lf 101166210547750) (lf 385035)) (node (lf 11068532857727317475340) (lf 1116978477548437532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 123152013983808) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 828747003226963980) (lf 958547) (lf 958547))) (node (node (lf 10256632915856606773254) (lf 136347495235595) (lf 7674728336952530599984) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 6711410728) (lf 12282388627) (lf 12282388627)) (node (lf 14161600663) (lf 909809595953266710) (lf 14161600663) (lf 14161600663)) (node (lf 25636552814) (lf 8560027923010472411158) (lf 25636552814) (lf 25636552814))) (node (node (lf 2214846491) (lf 1116992772206690358) (lf 7674737355146901635140) (lf 2214846491)) (node (lf 13624713411) (lf 1116987273641754668) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1103492972534120516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 101165405241370) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3490139) (lf 828755800930730020) (lf 581639)) (node (lf 127005338427555) (lf 819740897712603164) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044949476249747592) (lf 9150593966940080570422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16644907208) (lf 7305703361494888349704) (lf 16644907208) (lf 16644907208))) (node (node (lf 1695879) (lf 837755301658050588) (lf 7674755353052736733222) (lf 1695879)) (node (lf 6936768500368374268044) (lf 1035913683048103964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 954875277900152908) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7453232280287582666764) (lf 1859795) (lf 1859795))) (node (node (lf 1319049) (lf 1116987273641295883) (lf 999895880608448560) (lf 1319049)) (node (lf 135802505339063) (lf 1035944469373550632) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248956297300) (lf 1103475378200330276) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3383707) (lf 101165136805910) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 1116994971498381370) (lf 8560226107782356140102) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 1008908577555300404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1103512764549021776) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 999883785980543002) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3408193) (lf 7674638256163890004000) (lf 548869)) (node (lf 1008894837821505680) (lf 918844280247222283) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490512067) (lf 1035940071326974004) (lf 13490512067) (lf 13490512067)) (node (lf 61029808136231) (lf 828747002958528520) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 3457383) (lf 1071957877390688292) (lf 1155211)) (node (lf 1400875) (lf 1008892084880834588) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 954865382295502906) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941677) (lf 7305793433487435923464) (lf 1941677) (lf 1941677))) (node (node (lf 10805715081) (lf 1116978478823964700) (lf 999900283755282474) (lf 10805715081)) (node (lf 12819226791) (lf 119852807651368) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 1117015860944076896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 101164465717260) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 6711312391) (lf 1071965575314260038) (lf 120409073901723)) (node (lf 105015911276699) (lf 1116987273641361452) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 1103512761730449446) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 999881586957287446) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3408201) (lf 1044939577892864032) (lf 1204363)) (node (lf 1351717) (lf 981901273039798283) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 837769590544482358) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805189808295) (lf 7674566185375712411656) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552966797) (lf 3506553) (lf 828759099599880230) (lf 112711552966797)) (node (lf 26941055131685) (lf 7822257242551085383708) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 981896874993221696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944113) (lf 8191291192222633558024) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013723795) (lf 112159246352424) (lf 909828291610361904) (lf 12013723795)) (node (lf 97318457409680) (lf 900822184887795752) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 134699301928968) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 1044912086343942156) (lf 2105589) (lf 2105589))) (node (node (lf 103914654638235) (lf 918834388870463542) (lf 107764890927172) (lf 103914654638235)) (node (lf 105015844126878) (lf 8265060173910305767468) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321435) (lf 134703329247300) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 747682206444732442) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 8781587015776552484896) (lf 11074084997)) (node (lf 11544076450) (lf 1035951066443415563) (lf 11544076450) (lf 11544076450)) (node (lf 110514274869385) (lf 8265042165009354391606) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 7231871349203642138632) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 3506559) (lf 909831589474156582) (lf 647215)) (node (lf 97318390292621) (lf 7822338307344378200092) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 136347495727168) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 6125039685380314759180) (lf 974899) (lf 974899))) (node (node (lf 1237139) (lf 819749693805658123) (lf 7674737344151785357360) (lf 1237139)) (node (lf 1387172460461703204) (lf 954873077803057192) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577519767) (lf 936833392740794394) (lf 16577519767) (lf 16577519767)) (node (lf 17249009888) (lf 7674593214670058078230) (lf 17249009888) (lf 17249009888))) (node (node (lf 6375596059) (lf 102263641604154) (lf 7674755369545411149892) (lf 6375596059)) (node (lf 14161600707) (lf 918834384642424884) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 1103512763743715396) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 104463940124698) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1630343) (lf 3244383) (lf 8560054952304818077732) (lf 1630343)) (node (lf 1035923583015338118) (lf 954848888546983964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175202411205714526218) (lf 918836583665762362) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 8560081958509419560968) (lf 16040878251) (lf 16040878251))) (node (node (lf 7600842271574581133446) (lf 85771235622940) (lf 8781559997477323096102) (lf 7600842271574581133446)) (node (lf 8707709974640019669132) (lf 819749693805658152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 9150593979034708475980) (lf 53331750395977) (lf 53331750395977)) (node (lf 991349) (lf 855777397084340236) (lf 991349) (lf 991349))) (node (node (lf 101165808402568) (lf 100064886702132) (lf 108864403341382) (lf 101165808402568)) (node (lf 9076653869361651925142) (lf 1035947767908483112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 104463671689238) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293663) (lf 112159514787904) (lf 8560226109981379395658) (lf 53330676293663)) (node (lf 117111747322053) (lf 109955995140148) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 7453223284083444187168) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 104465953980448) (lf 548883)) (node (lf 2886000675) (lf 1035937874518523976) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 116554944118836) (lf 13893165251) (lf 13893165251)) (node (lf 128108608643271) (lf 7453178234893030866952) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 3441009) (lf 1044939578161299492) (lf 1155085)) (node (lf 10994520702001000833034) (lf 6863008536317934354460) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724082885) (lf 981886980059775034) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 8191237149027105013768) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027071633) (lf 9060122664) (lf 7305793452179133595690) (lf 14027071633)) (node (lf 26941189365801) (lf 136347495333928) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933443) (lf 1103466580228128776) (lf 5704933443) (lf 5704933443)) (node (lf 13872496543863466164312) (lf 1044939576550686732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8043618172539944263818) (lf 126452897726516) (lf 1044946176573243466) (lf 8043618172539944263818)) (node (lf 855787295844221082) (lf 837764095402262572) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305045) (lf 1103509463463952426) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 855771900465643546) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3391821) (lf 7674728328156437577760) (lf 1597587)) (node (lf 29140078370853) (lf 1117009264881107028) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 8043618185729653817398) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 6272631650169745866760) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 3375485) (lf 792724799788285990) (lf 7527046286980976582794)) (node (lf 59926403964941) (lf 8486340029205837201436) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 981901273039798336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315529777) (lf 8560289124092278980616) (lf 7315529777) (lf 7315529777))) (node (node (lf 1745043) (lf 123154362794024) (lf 1044936280431722544) (lf 1745043)) (node (lf 1466419) (lf 102261292744744) (lf 1466419) (lf 1466419)) (node (lf 1531287650886656082) (lf 765688910319009804) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2007277) (lf 7453205264187376533526) (lf 2007277) (lf 2007277))) (node (node (lf 10805813389) (lf 981884783653765174) (lf 936859785918808138) (lf 10805813389)) (node (lf 21475368992) (lf 8265096202707324796972) (lf 21475368992) (lf 21475368992)) (node (lf 14967070927) (lf 114361558278224) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 8191120065332397817882) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 6494001601647080685604) (lf 13221601413)) (node (lf 11544076420) (lf 126450683117579) (lf 11544076420) (lf 11544076420)) (node (lf 128107132035269) (lf 9150503894947532996662) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032745) (lf 747672310840082440) (lf 8121032745) (lf 8121032745))) (node (node (lf 1302673) (lf 85770966990876) (lf 7453367402570055188518) (lf 1302673)) (node (lf 130303739125901) (lf 954848889621086236) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 954873078876897352) (lf 14966989007) (lf 14966989007)) (node (lf 13651122103079349665842) (lf 720652912099065868) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12282159251) (lf 94562295316491) (lf 8781541988576371720240) (lf 12282159251)) (node (lf 30239992635415) (lf 1117002666804314152) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254024700054) (lf 101165808132128) (lf 135254024700054) (lf 135254024700054)) (node (lf 3252619) (lf 7305703369191469744150) (lf 3252619) (lf 3252619))) (node (node (lf 12819112095) (lf 918836583665713163) (lf 8191291225207982391364) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 100062269456436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490593) (lf 1103503967784779846) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309867) (lf 7453367395972985421850) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 7305703376888051138596) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 1035913683047612444) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980291) (lf 102261292793914) (lf 13758980291) (lf 13758980291)) (node (lf 130857723248810) (lf 891813890416492552) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288473613) (lf 918820095219302428) (lf 8781587019075087368230) (lf 3288473613)) (node (lf 3288719399) (lf 954857684640038952) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 9150566961834990714964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 765688908372852748) (lf 2040053) (lf 2040053))) (node (node (lf 50031738740763) (lf 109960223064116) (lf 127556101013608) (lf 50031738740763)) (node (lf 16711622839) (lf 1117015860944044072) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 1103503965503078436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195149) (lf 7453367393773962166294) (lf 3195149) (lf 3195149))) (node (node (lf 10625612834976808796176) (lf 116557561364544) (lf 1071971067906162768) (lf 10625612834976808796176)) (node (lf 7822338331541218279556) (lf 123151745286196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930430971941) (lf 7453115184498247565320) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359031) (lf 6494001599448057430048) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 936849888300892192) (lf 1138821)) (node (lf 12013838499) (lf 954875276826345483) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1035947767908483124) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 6051252706886319079432) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017453136398098442) (lf 3359091) (lf 909817290588504100) (lf 81000834017453136398098442)) (node (lf 11745468587) (lf 7822239228152575868956) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 9150593969139103825978) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927727) (lf 891787498916200456) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 102263641554984) (lf 8191264189316566958122) (lf 1812127763)) (node (lf 35737416605737) (lf 918834384642424872) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 1103478674856214536) (lf 1745107) (lf 1745107)) (node (lf 141303956299961) (lf 7453376395475658784780) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888236557) (lf 136348770959412) (lf 1044949475108126800) (lf 18143888236557)) (node (lf 12685107357) (lf 1008900880973955116) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 1103490772168654896) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 8191075029336124031002) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3408207) (lf 8560181050895361425440) (lf 872488965)) (node (lf 55528894308389) (lf 1008926172627337306) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259970569) (lf 9150422830154240180278) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 7231862342004387381256) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385041) (lf 3473789) (lf 882806693175001126) (lf 385041)) (node (lf 59926403915789) (lf 954848888547180572) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 1008926169741606976) (lf 5436465223) (lf 5436465223)) (node (lf 1657385143260282928) (lf 6493929530858903093260) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1745029) (lf 9328951336) (lf 104465416519728) (lf 1745029)) (node (lf 3557187603) (lf 112155286831144) (lf 3557187603) (lf 3557187603)) (node (lf 14832804037) (lf 1103496267310956556) (lf 14832804037) (lf 14832804037)) (node (lf 1941693) (lf 6493992586751244533782) (lf 1941693) (lf 1941693))) (node (node (lf 12684861581) (lf 100064618643510) (lf 1044949475510779984) (lf 12684861581)) (node (lf 4765294659) (lf 8265123224305089069100) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 111063426048074) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 104465953931290) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3359067) (lf 7453232293481722200100) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 1117019160485757030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747652) (lf 8265123229802647207990) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 7674611221371986198536) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433739) (lf 85765396856843) (lf 7674737338654227218470) (lf 1433739)) (node (lf 103915728511117) (lf 9150566931048665137180) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 9150593976835685220424) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 738667310608580620) (lf 2007219) (lf 2007219))) (node (node (lf 1515671) (lf 1008900880973791243) (lf 936845485422542896) (lf 1515671)) (node (lf 101717107957927) (lf 112156897542184) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 909815093511405600) (lf 66526963769429) (lf 66526963769429)) (node (lf 3416479) (lf 8781442895090918227990) (lf 3416479) (lf 3416479))) (node (node (lf 14966579355) (lf 102263910334522) (lf 1044942872669519940) (lf 14966579355)) (node (lf 55530505183301) (lf 900822184887795764) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714698912) (lf 134703731114058) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457325) (lf 909811793030365210) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13490004101) (lf 3514795) (lf 8560081973902582349860) (lf 13490004101)) (node (lf 57727649128487) (lf 774704904525938716) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 8265042167208377647162) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 1044936277747367944) (lf 1941613) (lf 1941613))) (node (node (lf 5435957257) (lf 85768618082311) (lf 7305703380186586021930) (lf 5435957257)) (node (lf 7449468967) (lf 1035922479140667432) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 1117009263874310228) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 7305703363693911605260) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 112159514787892) (lf 936856486981271620) (lf 85232590957989897410068490)) (node (lf 172627285393434) (lf 819749693805723692) (lf 172627285393434) (lf 172627285393434)) (node (lf 122610245066907) (lf 101166210785318) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 891795195497594902) (lf 3326221) (lf 3326221))) (node (node (lf 10625756967207516225552) (lf 123154631229504) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954875284611965060) (lf 918844280247222324) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 107598678076773038304280612) (lf 6272568599774962565128) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 747685504979615776) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 855780696961450016) (lf 90117)) (node (lf 15100813469) (lf 136348502523968) (lf 15100813469) (lf 15100813469)) (node (lf 12027736542807803314182) (lf 954875276826345524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616135) (lf 675614716802023432) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 3539301) (lf 936849888569327652) (lf 221195)) (node (lf 57727649128457) (lf 918820090991247388) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 918836585276473402) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 936853185225162760) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 1116978477548142599) (lf 909828291207708714) (lf 10805715085)) (node (lf 11745452199) (lf 109955995041832) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 1117012562409193562) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 882806691430170636) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 123154362794036) (lf 108863999901766) (lf 120407060603027)) (node (lf 103916399648923) (lf 1008900880973856812) (lf 103916399648923) (lf 103916399648923)) (node (lf 999920078253801626) (lf 1103492970520854566) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293455) (lf 8560199059796312801302) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3260743) (lf 936853186835775520) (lf 1204359)) (node (lf 12013887651) (lf 1035940071326973963) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 126450683117620) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 7231844327605877866504) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 3424633) (lf 999889283538681892) (lf 95118293049477)) (node (lf 12550758563) (lf 837755296893321244) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 109957874253888) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976913) (lf 8560199052099731406856) (lf 7449976913) (lf 7449976913))) (node (node (lf 1466515) (lf 109960223064104) (lf 104465954111536) (lf 1466515)) (node (lf 91880723694654925561987088) (lf 1035927976698888232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 1103490769484300296) (lf 1728707) (lf 1728707)) (node (lf 1121531563521933496) (lf 936825694213242892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 156132798865420) (lf 900819990092513334) (lf 1044957171689521246) (lf 156132798865420)) (node (lf 860289795624386718) (lf 900814490185564204) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338079) (lf 1103509463866605616) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 828753601236353050) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 936836689329520672) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 1117012563684425818) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754491495030974873608) (lf 1035927976698970166) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8121032805) (lf 8560027915313891016712) (lf 8121032805) (lf 8121032805))) (node (node (lf 647179) (lf 3408255) (lf 999900283486847014) (lf 647179)) (node (lf 11068532859376786243596) (lf 8265042150715703230492) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 1035951066443415616) (lf 7449731147) (lf 7449731147)) (node (lf 958515) (lf 855768600991186956) (lf 958515) (lf 958515))) (node (node (lf 1252017190627065862) (lf 136348770959400) (lf 882802289893998640) (lf 1252017190627065862)) (node (lf 12550824099) (lf 126450682822696) (lf 12550824099) (lf 12550824099)) (node (lf 16577716423) (lf 1103509462121775126) (lf 16577716423) (lf 16577716423)) (node (lf 25636552798) (lf 6494001593950499291158) (lf 25636552798) (lf 25636552798))) (node (node (lf 2214846487) (lf 1116992771199516683) (lf 891820484265033796) (lf 2214846487)) (node (lf 14161584323) (lf 837769590141796404) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 1103496271069052996) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408169) (lf 1044936278955327514) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1122439) (lf 3539291) (lf 7231889378995314442276) (lf 1122439)) (node (lf 127005875298467) (lf 837755296490520604) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476249731208) (lf 1035927976699265078) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960227) (lf 7453277314084833198088) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433759) (lf 837755296490422283) (lf 909818390100131878) (lf 1433759)) (node (lf 8707709976289488486564) (lf 1116978477548732444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 8265123241897275113548) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 7674593209172499939340) (lf 1859763) (lf 1859763))) (node (node (lf 1515681) (lf 1116987274916986924) (lf 1044931877553242160) (lf 1515681)) (node (lf 105015642841239) (lf 1117009263874179112) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549304248486494280) (lf 1103478676735262756) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3178761) (lf 1044936278686892054) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 109960223064128) (lf 999907975236354118) (lf 1318945)) (node (lf 112713432342723) (lf 102261292744756) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 134705744511064) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 1044919782925336602) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 792721501253402656) (lf 155659)) (node (lf 1335331) (lf 1008916274136809479) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 1117004865827602484) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798918) (lf 855768600722751496) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269899) (lf 3285391) (lf 909831589339938852) (lf 1269899)) (node (lf 32438747504683) (lf 85768618278940) (lf 32438747504683) (lf 32438747504683)) (node (lf 12248998395249496195084) (lf 8486457139288823463994) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906480301) (lf 7453367386077380771848) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 94567060045864) (lf 1044936280029069354) (lf 11879456905)) (node (lf 16040452263) (lf 123151745187880) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 1117019159478976612) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781943) (lf 1044936278015803404) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 9060515892) (lf 936859785516154954) (lf 120409073868947)) (node (lf 105015911211163) (lf 819749694476828716) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 1103478677137915946) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 1044917583902081046) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3162443) (lf 1071961175657136160) (lf 1335435)) (node (lf 29139809902627) (lf 1008922873824018516) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964745) (lf 7379535399074901999670) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394310) (lf 720650713075810312) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 7305703377987562766374) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 8043618171436002656284) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 112156897542208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449747505) (lf 8560226073697495678984) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013756563) (lf 116557292929064) (lf 936849889374634032) (lf 12013756563)) (node (lf 97318457409680) (lf 954865381221548072) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 1103509461182251016) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 855768601662275606) (lf 2105581) (lf 2105581))) (node (node (lf 10537361549) (lf 954863185621057590) (lf 936857586895552582) (lf 10537361549)) (node (lf 105015575691422) (lf 918828888695078956) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195679) (lf 134703463465030) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 828755800259641370) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 999887084515426336) (lf 13221568645)) (node (lf 94569074278532) (lf 1117015861950873696) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 900819987743703094) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500738601) (lf 7305658325498614562824) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 936853187238428710) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 918820092602056732) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 1117019159478976576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811091) (lf 6272613637970259607564) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 837764092583575563) (lf 891809489148756016) (lf 12282224791)) (node (lf 169332575739954) (lf 1008916274136809512) (lf 169332575739954) (lf 169332575739954)) (node (lf 135254830104774) (lf 1103509462390210586) (lf 135254830104774) (lf 135254830104774)) (node (lf 3187075) (lf 747680007421476886) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 102258876825611) (lf 909834882774548548) (lf 6375596055)) (node (lf 15235342531) (lf 954863182198259764) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 1103492972668338246) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195179) (lf 999903581216423962) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3277151) (lf 828759099465662500) (lf 1122313)) (node (lf 1035927981061849222) (lf 981870486713860124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 954865381221597242) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040681643) (lf 8781442887394336833544) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187857) (lf 900805696441352220) (lf 936839987864404006) (lf 1187857)) (node (lf 8707709976289488437388) (lf 94562295316520) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 1035940071327170636) (lf 5436448841) (lf 5436448841)) (node (lf 958565) (lf 7305676342096147333132) (lf 958565) (lf 958565))) (node (node (lf 1269787) (lf 102263641554996) (lf 111063426596938) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1117012562409111592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 1103492970386636836) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293449) (lf 999903580947988502) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777233) (lf 116553870213127) (lf 8781587038866296668234) (lf 53328528777233)) (node (lf 112713432342661) (lf 112155286831156) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 6493884492663606050824) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 7674584212968361459744) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 882806692772347936) (lf 548899)) (node (lf 3422904355) (lf 1035937872303685643) (lf 3422904355) (lf 3422904355)) (node (lf 15503777987) (lf 1117009263874179124) (lf 15503777987) (lf 15503777987)) (node (lf 135805726957799) (lf 7674539163777948139528) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 7674728330355460833316) (lf 80999653353768227677749252)) (node (lf 10994520700901422022666) (lf 819740898383806492) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301387) (lf 9150566947541339553850) (lf 121510062301387) (lf 121510062301387)) (node (lf 909391) (lf 8560172030501967134728) (lf 909391) (lf 909391))) (node (node (lf 14027202705) (lf 3489988619) (lf 7453376411968333201450) (lf 14027202705)) (node (lf 35737416622121) (lf 837769590141796392) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 1103469878763061256) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988264583272) (lf 7305793435686459179020) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043618171440365453450) (lf 126450682724363) (lf 1071967774337515594) (lf 8043618171440365453450)) (node (lf 855787295844155546) (lf 900814488306450476) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305037) (lf 101166881873968) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 7453205266386399789082) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3440973) (lf 882793493800976416) (lf 1597603)) (node (lf 24741763391493) (lf 1117009263874179083) (lf 24741763391493) (lf 24741763391493)) (node (lf 44535120437257) (lf 8264979114614571089974) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 6493992579054663139336) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 8560081975002093977638) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 9150422815860589019164) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 116554944118848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047094321) (lf 6051207673089068548108) (lf 7047094321) (lf 7047094321))) (node (node (lf 14295474323) (lf 123151745089547) (lf 1071957878195994672) (lf 14295474323)) (node (lf 3691421747) (lf 1035930175722176552) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304900) (lf 1103478675124649996) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007261) (lf 7674566193072293806102) (lf 2007261) (lf 2007261))) (node (node (lf 12684894365) (lf 1008906381149601846) (lf 111063425810506) (lf 12684894365)) (node (lf 175926222913568) (lf 954857685714108460) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 134705745166440) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 7305703371390492999706) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3227993) (lf 828753601907441700) (lf 1351813)) (node (lf 1368103) (lf 136348502524004) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 8265096208204882935862) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 8560036922513145774088) (lf 7047028777) (lf 7047028777))) (node (node (lf 1433745) (lf 85764591550475) (lf 7674728331454972461094) (lf 1433745)) (node (lf 103915728511141) (lf 9150539909450900865052) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 981894676641169480) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 6493992581253686394892) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 918828887084204043) (lf 7674755358550294872112) (lf 12282224791)) (node (lf 1396180759362289702) (lf 954875276826345512) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 135254830006422) (lf 134702523744288) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260675) (lf 7453277321781414592534) (lf 3260675) (lf 3260675))) (node (node (lf 14966595743) (lf 918836587893719098) (lf 8560226106682844512324) (lf 14966595743)) (node (lf 1613893) (lf 1035927976698888244) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1103509465343000646) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375405) (lf 7674728324857902694426) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 7453277329477995986980) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 1116978477548240924) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698520779) (lf 1035930175722225722) (lf 14698520779) (lf 14698520779)) (node (lf 130857723052202) (lf 909828288926007304) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5435957261) (lf 954848888546885643) (lf 999890383050309670) (lf 5435957261)) (node (lf 7449485359) (lf 981879282806915112) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 1008922871475208276) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007253) (lf 8191120057635816423436) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 109955995041803) (lf 130854635896942) (lf 85231410240267290920763402)) (node (lf 16644513974) (lf 126450683117608) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350219) (lf 1103509463061299236) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 7674728322658879438870) (lf 3244301) (lf 3244301))) (node (node (lf 10625756950164884652048) (lf 119852807749643) (lf 8560289163674697580624) (lf 10625756950164884652048)) (node (lf 918844288368394372) (lf 6711410740) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 7674476113383164837896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 828753601639006240) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 101165807894560) (lf 1204357)) (node (lf 15235063971) (lf 981896874993221643) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1117012562409111604) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 6125039683181291503624) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95117487743109) (lf 3424627) (lf 936838888352776228) (lf 95117487743109)) (node (lf 102815948431523) (lf 8043600157037493141532) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 1035930175722520634) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 8560181037701221892104) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 102258474024971) (lf 8560199070791429079082) (lf 5570224147)) (node (lf 3288703017) (lf 954863182198259752) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 134702523547656) (lf 14698586323) (lf 14698586323)) (node (lf 136905775456441) (lf 7674755338759085572108) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1279039888305635340) (lf 837769595309211702) (lf 1071971072872398928) (lf 1279039888305635340)) (node (lf 12684992669) (lf 94564711399468) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1103492971191943216) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 6125057707475405668378) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 7674755349754201849888) (lf 2483101701)) (node (lf 55528088969221) (lf 119853479051275) (lf 55528088969221) (lf 55528088969221)) (node (lf 57730333810761) (lf 918834384642506806) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032807) (lf 7305649318299359805448) (lf 8121032807) (lf 8121032807))) (node (node (lf 647185) (lf 3506557) (lf 891813892429758502) (lf 647185)) (node (lf 11068532859376786292772) (lf 981870486714056732) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 119853479051328) (lf 6376005711) (lf 6376005711)) (node (lf 1657385142991847472) (lf 7453160222693544607756) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14295474309) (lf 126452897726504) (lf 1044939578966605872) (lf 14295474309)) (node (lf 3959873587) (lf 116553870213160) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 1103509461450686476) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1810621) (lf 7453223278585886048278) (lf 1810621) (lf 1810621))) (node (node (lf 14832345229) (lf 100062269456395) (lf 122058542137432) (lf 14832345229)) (node (lf 5033730115) (lf 981879283478380588) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 134703731949642) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 891813891624452122) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3391835) (lf 7674593222366639472676) (lf 73735)) (node (lf 88859811120682653817520134) (lf 1117019159478976523) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936859236700815496) (lf 981884781036519478) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16644907238) (lf 765686709349597192) (lf 16644907238) (lf 16644907238))) (node (node (lf 1695883) (lf 85771235524636) (lf 891803991590617126) (lf 1695883)) (node (lf 130304007577741) (lf 1008892085149630492) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1035937872303915080) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 8560027917512914272268) (lf 2023651) (lf 2023651))) (node (node (lf 10805764233) (lf 94564711235595) (lf 8191291214212866113584) (lf 10805764233)) (node (lf 101717107957911) (lf 981901273039798312) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1103492970118201376) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 104465953898518) (lf 3449251) (lf 3449251))) (node (node (lf 12819095703) (lf 1035930175722176523) (lf 8560289157077627813956) (lf 12819095703)) (node (lf 55531042054213) (lf 918836583665713204) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564941984) (lf 1103509465611436106) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506477) (lf 936833390794637338) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13490069641) (lf 3375461) (lf 104465954013220) (lf 13490069641)) (node (lf 57727112241161) (lf 819740897712701468) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 900822186766958650) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 1071957875511640072) (lf 893029) (lf 893029))) (node (node (lf 3288604689) (lf 85768618082315) (lf 7453277332776530870314) (lf 3288604689)) (node (lf 11879702699) (lf 1116987273641295912) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 1008926170010091610) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 7453277316283856453644) (lf 8121147447) (lf 8121147447))) (node (node (lf 87421711769747) (lf 116557292929076) (lf 107764488273988) (lf 87421711769747)) (node (lf 172627285327898) (lf 94562295382060) (lf 172627285327898) (lf 172627285327898)) (node (lf 122610245001371) (lf 134702523793446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 8191246163922941165590) (lf 3162383) (lf 3162383))) (node (node (lf 10805829789) (lf 9060515904) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 954873077803057204) (lf 1630279) (lf 1630279)) (node (lf 107598678058756990325784612) (lf 6493929528659879837704) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391803) (lf 828755800662294560) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 7305703374689027883040) (lf 155653)) (node (lf 123705863938193) (lf 136347495432203) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106405347334) (lf 1008918473160097844) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616103) (lf 8559964864919107715080) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 3408231) (lf 101166076330020) (lf 352267)) (node (lf 10920940892388331929636) (lf 954848888547082268) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928551710733) (lf 9150503897146556252218) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 104462732165128) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 1116978478555529244) (lf 936849888971980842) (lf 11879456909)) (node (lf 12819226795) (lf 112155286732840) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 9150621008329054142554) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040055) (lf 909828289194442764) (lf 2040055) (lf 2040055))) (node (node (lf 120409073885339) (lf 123151745187851) (lf 999907981276201030) (lf 120409073885339)) (node (lf 103916399583387) (lf 94564711301164) (lf 103916399583387) (lf 103916399583387)) (node (lf 990912328639266970) (lf 1103496269055787046) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 936831191771381782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3293511) (lf 104464342777888) (lf 1335431)) (node (lf 15235113123) (lf 1117004865827602443) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 136347495727156) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 7305631303900850290696) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 3449251) (lf 828755801064947750) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 7379535384781250838556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 1117002666804314176) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976881) (lf 8781559980984648679432) (lf 7449976881) (lf 7449976881))) (node (node (lf 1728659) (lf 109955994943499) (lf 882806693846089776) (lf 1728659)) (node (lf 97318457409680) (lf 1116992771199516712) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 1103492968507588616) (lf 1728659) (lf 1728659)) (node (lf 1153058410180968632) (lf 8191291194421656813580) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10805813403) (lf 900819990360948790) (lf 891820491110137924) (lf 10805813403)) (node (lf 105015844192430) (lf 9150485875051465343020) (lf 105015844192430) (lf 105015844192430)) (node (lf 6376087631) (lf 1103512762401538096) (lf 6376087631) (lf 6376087631)) (node (lf 3178785) (lf 7453232287984164061210) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 8191291205416773091360) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 123154362826848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 1116992771199598646) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258185) (lf 6494001586253917896712) (lf 7047258185) (lf 7047258185))) (node (node (lf 385055) (lf 3441023) (lf 1044936279760633894) (lf 385055)) (node (lf 97318390292645) (lf 900805694092541980) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1117015860944044096) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 1252030385236402182) (lf 94561490010123) (lf 8560172052492199690288) (lf 1252030385236402182)) (node (lf 12550824083) (lf 136347495432232) (lf 12550824083) (lf 12550824083)) (node (lf 14966907031) (lf 765696606900404250) (lf 14966907031) (lf 14966907031)) (node (lf 25636487262) (lf 828753600967917590) (lf 25636487262) (lf 25636487262))) (node (node (lf 6375612447) (lf 1116992772475125814) (lf 8191246189211708604484) (lf 6375612447)) (node (lf 15235326147) (lf 100059853537332) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 134703328460868) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457321) (lf 909831588668850202) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1237127) (lf 3162463) (lf 7453250307880231714852) (lf 1237127)) (node (lf 127005875364007) (lf 85766202261532) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1116992771199893558) (lf 1663051) (lf 1663051)) (node (lf 16040960203) (lf 7674638242969750470664) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695903) (lf 837755301926486044) (lf 8191264187117543702566) (lf 1695903)) (node (lf 8707655931444491223180) (lf 9150620974244193681436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465225) (lf 981896875664425036) (lf 5436465225) (lf 5436465225)) (node (lf 1728691) (lf 747674509863337996) (lf 1728691) (lf 1728691))) (node (node (lf 1515657) (lf 100064618266676) (lf 1071953475720118320) (lf 1515657)) (node (lf 135802505322663) (lf 1008926169741606952) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248956297288) (lf 134702926430244) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211529) (lf 909831588400414742) (lf 3211529) (lf 3211529))) (node (node (lf 35736342749213) (lf 109960491499584) (lf 1044943972181147718) (lf 35736342749213)) (node (lf 117111478853827) (lf 1035930175722176564) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778806339) (lf 1103512766159634536) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 6125057710773940551712) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 8560081971703559094304) (lf 548875)) (node (lf 2617548835) (lf 109960223293512) (lf 2617548835) (lf 2617548835)) (node (lf 13893181639) (lf 981901273039798324) (lf 13893181639) (lf 13893181639)) (node (lf 108203214782563847118798886) (lf 7231817306008113594376) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1400971) (lf 3375473) (lf 936853187104210980) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 1035913683047710748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531386380) (lf 9150539925943575281722) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 94560953106443) (lf 909831589742592042) (lf 14026940553)) (node (lf 16040583343) (lf 6711312424) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 909831587729326092) (lf 2023607) (lf 2023607))) (node (node (lf 6862900449933387776138) (lf 6711312395) (lf 111063023157322) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 819749696892747820) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 909820591069544490) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 6272613645666841002010) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3195211) (lf 7305793446681575456800) (lf 1597579)) (node (lf 55528088969251) (lf 116554944118795) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729259986953) (lf 7527109351664846848054) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394278) (lf 8560009900915381501960) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7453277330577507614758) (lf 7526974222789667537028)) (node (lf 59926672416811) (lf 8264979100320919928860) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707800064226900869260) (lf 1035940071326974016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726417) (lf 8781587002582412951560) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161240211) (lf 116553870016523) (lf 101166881636400) (lf 14161240211)) (node (lf 11879694480) (lf 981886979388424232) (lf 11879694480) (lf 11879694480)) (node (lf 48933972369477) (lf 1103512759717183496) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105565) (lf 7453178242589612261398) (lf 2105565) (lf 2105565))) (node (node (lf 12684861595) (lf 954863185889493046) (lf 108864402554950) (lf 12684861595)) (node (lf 860289795624386718) (lf 9150503889449974857772) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321423) (lf 111063023394890) (lf 15101321423) (lf 15101321423)) (node (lf 3326241) (lf 7453250302382673575962) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1155205) (lf 3539285) (lf 1044923081460219936) (lf 1155205)) (node (lf 11074289796) (lf 1117015860944044043) (lf 11074289796) (lf 11074289796)) (node (lf 114912455614601) (lf 9150485880549023481910) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731139051561) (lf 7453232278088559411208) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187979) (lf 109960223064075) (lf 104464745431078) (lf 1187979)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 918844281857867848) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 828750301761896460) (lf 811059) (lf 811059))) (node (node (lf 1302679) (lf 837764098019508268) (lf 8191246178216592326704) (lf 1302679)) (node (lf 169332575739940) (lf 109957874253864) (lf 169332575739940) (lf 169332575739940)) (node (lf 122059885166742) (lf 1103472079396962336) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195139) (lf 7453250300183650320406) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 102263910039610) (lf 8560199085085080240196) (lf 10805829787)) (node (lf 14161633475) (lf 981884780365135924) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490641) (lf 1103496271203270726) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 1044939577490210842) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 855780697229885476) (lf 9740061023700435124228)) (node (lf 1035927981531652230) (lf 1008892084880736284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893214411) (lf 981886979388473402) (lf 13893214411) (lf 13893214411)) (node (lf 15235375275) (lf 104465953783816) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 900805696709787676) (lf 8191291208715307974694) (lf 1140957193)) (node (lf 1433647) (lf 900814488306286632) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 1117004865827799116) (lf 6510223437) (lf 6510223437)) (node (lf 958549) (lf 7453250294686092181516) (lf 958549) (lf 958549))) (node (node (lf 32437539397651) (lf 102263909990452) (lf 114361961480272) (lf 32437539397651)) (node (lf 9076653869361651826838) (lf 123152013983784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 1103496268921569316) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326217) (lf 1044939577221775382) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 116557292929088) (lf 999913472794493008) (lf 53330676293661)) (node (lf 117111478853765) (lf 116553870213172) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859779) (lf 7231754255613330292744) (lf 1859779) (lf 1859779)) (node (lf 3506485) (lf 738678305724858400) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 891813892027105312) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1117002667811340360) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 1008926169741606964) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777095) (lf 693629115311538184) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 8560181053094384680996) (lf 81000833945388945089052676)) (node (lf 10994520702000933650442) (lf 7379517370382741323804) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323595) (lf 1008908577824047162) (lf 130306155323595) (lf 130306155323595)) (node (lf 909359) (lf 7453376393276635529224) (lf 909359) (lf 909359))) (node (node (lf 7674638256168252833928) (lf 9328558120) (lf 7674755355251759988778) (lf 7674638256168252833928)) (node (lf 3288719401) (lf 100059853537320) (lf 3288719401) (lf 3288719401)) (node (lf 6107586627) (lf 1103472077786349576) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583256) (lf 7453367388276404027404) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8043618172539877081226) (lf 136348502523956) (lf 114361558040656) (lf 8043618172539877081226)) (node (lf 846779546229620890) (lf 954857684640202796) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304989) (lf 134702523875376) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 7674566195271317061658) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7453376406470775062560) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 1117009265149542484) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745221) (lf 837769592960401462) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274597) (lf 828752500516749320) (lf 7047274597) (lf 7047274597))) (node (node (lf 139275) (lf 3416479) (lf 8781442903887011250214) (lf 139275)) (node (lf 59926672416805) (lf 900805692213428252) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 1035944469373550656) (lf 1695823) (lf 1695823)) (node (lf 1657385143260479568) (lf 6124994649384040972300) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1286277) (lf 9060515880) (lf 909831590145245232) (lf 1286277)) (node (lf 3959857203) (lf 1116994970222805032) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650886656068) (lf 1103490769752735756) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 2007229) (lf 720658409657204758) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638221) (lf 1008906378532012043) (lf 114361960693840) (lf 103914654638221)) (node (lf 175926222913568) (lf 8486457131592242069548) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 134706147819630) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309861) (lf 7453277323980437848090) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3277145) (lf 7231871364596804927524) (lf 1613957)) (node (lf 56628540153895) (lf 136347495727115) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595131529) (lf 954863183272247350) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 6494019600652427411464) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695889) (lf 774704900767711243) (lf 882796792335859750) (lf 1695889)) (node (lf 97318390243469) (lf 981870487385358364) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 9150566955237920948296) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 828752500785184780) (lf 2007267) (lf 2007267))) (node (node (lf 1319063) (lf 954857684640038923) (lf 909823887658270768) (lf 1319063)) (node (lf 1396180759362289686) (lf 981896874993221672) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1108007568218308758) (lf 104464343015456) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3318163) (lf 7674638250666331865110) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 981886979388424203) (lf 8781587035567761784900) (lf 10671579287)) (node (lf 55530505150531) (lf 1116992771199516724) (lf 55530505150531) (lf 55530505150531)) (node (lf 141302345375905) (lf 1103512763877933126) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391789) (lf 8560172040397571784730) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205152083120300038) (lf 3440993) (lf 7674638258362913259556) (lf 9740205152083120300038)) (node (lf 57727112241189) (lf 774704901304713244) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698537163) (lf 1116994970222854202) (lf 14698537163) (lf 14698537163)) (node (lf 129757540335786) (lf 936849886690279432) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 2214731785) (lf 981870486713761803) (lf 1044926379995103270) (lf 2214731785)) (node (lf 3154468903) (lf 1008900880973791272) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 9150593983432754987092) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 8560054939110678544396) (lf 2023543) (lf 2023543))) (node (node (lf 85232590831888008332066826) (lf 112159246352436) (lf 891820490707484740) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 136347495727144) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 1103512761596231716) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260685) (lf 882787996242837526) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516225564) (lf 119856096297024) (lf 1044957166320730200) (lf 10625756967207516225564)) (node (lf 954873085387358340) (lf 126450682822708) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930162274341) (lf 630578720528236552) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424567) (lf 7453232291282698944544) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 999900283084193824) (lf 1335429)) (node (lf 11476983971) (lf 1008918473160097803) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 123152013983796) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 6272613635771236352008) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293082253) (lf 3252619) (lf 8191291207615796346916) (lf 95118293082253)) (node (lf 11611234467) (lf 8264961085922410414108) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 1116994970223149114) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 7674755336560062316552) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570256915) (lf 102263909990440) (lf 8781559999676346351658) (lf 5570256915)) (node (lf 4362477613) (lf 981884780365135912) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 134702926200840) (lf 14295916739) (lf 14295916739)) (node (lf 141303956185273) (lf 909804096448970764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 156132798865434) (lf 837769590141796363) (lf 122058139484248) (lf 156132798865434)) (node (lf 103916332482716) (lf 1035922479140831276) (lf 103916332482716) (lf 103916332482716)) (node (lf 1826911) (lf 936845487368699952) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 6493992588950267789338) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 909815091565248544) (lf 4630585349)) (node (lf 29140078338053) (lf 119856096378970) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852041) (lf 954863182198341686) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 7453223270889304653832) (lf 7047274569) (lf 7047274569))) (node (node (lf 90119) (lf 3539325) (lf 909828290939273254) (lf 90119)) (node (lf 90673421184014633310388236) (lf 85768618377244) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449747535) (lf 1035947767908483136) (lf 7449747535) (lf 7449747535)) (node (lf 1657384043480219696) (lf 675616915825278988) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 116558702723204) (lf 126450682626059) (lf 7305793455477668479024) (lf 116558702723204)) (node (lf 12550856883) (lf 119852807749672) (lf 12550856883) (lf 12550856883)) (node (lf 14967005383) (lf 1103512759985618956) (lf 14967005383) (lf 14967005383)) (node (lf 1153055660864929980) (lf 7674584207470803320854) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 8117414157133615939724) (lf 100064887078966) (lf 127556100358232) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 1008900881242652716) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 134705745215592) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 909828290133966874) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3440987) (lf 747687704002871332) (lf 188423)) (node (lf 88859811120685952352403462) (lf 774704900767809564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 9150566945342316298294) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638249672) (lf 828759097586614280) (lf 15638249672) (lf 15638249672))) (node (node (lf 1302663) (lf 819740897712504843) (lf 8191246172719034187814) (lf 1302663)) (node (lf 103915460010125) (lf 8486511165991677591580) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 1117002666804543560) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 6494001588452941152268) (lf 2023635) (lf 2023635))) (node (node (lf 12416458903) (lf 1035922479140667403) (lf 8560226095687728234544) (lf 12416458903)) (node (lf 105015777091751) (lf 1008922871206674472) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 1103509462792863776) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 909828289865531414) (lf 3482023) (lf 3482023))) (node (node (lf 14966579351) (lf 1116994971229945914) (lf 936857580050448454) (lf 14966579351)) (node (lf 55531042086981) (lf 954865381221548084) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564843680) (lf 1103512764146368586) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522861) (lf 8191291202118238208026) (lf 3522861) (lf 3522861)))) (node (node (node (lf 900799099506311300) (lf 3391845) (lf 882806693040783396) (lf 900799099506311300)) (node (lf 26940786647049) (lf 837755296490618908) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 9150485882748046737466) (lf 44535388921925) (lf 44535388921925)) (node (lf 893005) (lf 882809989696618504) (lf 893005) (lf 893005))) (node (node (lf 5436088337) (lf 85771235917852) (lf 792726998811541546) (lf 5436088337)) (node (lf 11879702695) (lf 100059182432296) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 8486511200076538052698) (lf 123709085556881) (lf 123709085556881)) (node (lf 974951) (lf 792710506137124876) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 116553870114827) (lf 1071964475802632260) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 900814488306352172) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 1103489671985922086) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 8560181045397803286550) (lf 3211535) (lf 3211535))) (node (node (lf 123705863954589) (lf 6711410699) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 1008916274136809524) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 7231799291609604079624) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 7453250305681208459296) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 7453277327278972731424) (lf 286725)) (node (lf 15100813457) (lf 136348770959424) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 112156897542196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 6051225685288554807304) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 3424615) (lf 1044936279626416164) (lf 614411)) (node (lf 10920940892388331913224) (lf 981870486713958428) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388872717) (lf 8265096210403906191418) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 1044939576282251272) (lf 1941709) (lf 1941709))) (node (node (lf 14026940557) (lf 1116978477548142603) (lf 101166478983210) (lf 14026940557)) (node (lf 16040452267) (lf 116553870114856) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 1035951066443448416) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130743) (lf 936849886958714892) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194820755) (lf 123154631229492) (lf 1044943977549987910) (lf 120407194820755)) (node (lf 105015911276715) (lf 1035922479140732972) (lf 105015911276715) (lf 105015911276715)) (node (lf 999919527894007962) (lf 1103509463195516966) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 8191291199919214952470) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3342663) (lf 999903581619077152) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1117004867103031372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 1117019159478976564) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 7453205256490795139080) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 3473785) (lf 7453250308979743342630) (lf 112711552835717)) (node (lf 1417261) (lf 7527109337371195686940) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 954875276826345536) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 936823495189987336) (lf 7449944145) (lf 7449944145))) (node (node (lf 10403111059) (lf 109960491499560) (lf 891813893100847152) (lf 10403111059)) (node (lf 11879694508) (lf 102258876825640) (lf 11879694508) (lf 11879694508)) (node (lf 14698569923) (lf 1103496267042521096) (lf 14698569923) (lf 14698569923)) (node (lf 25502318700) (lf 999876089399148556) (lf 25502318700) (lf 25502318700))) (node (node (lf 88521223397517) (lf 918834388602028086) (lf 936856487383924804) (lf 88521223397517)) (node (lf 105015844192414) (lf 7822338316140471222316) (lf 105015844192414) (lf 105015844192414)) (node (lf 12913153249393756454942) (lf 16443228344) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 7674593216869081333786) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122437) (lf 3391829) (lf 8560226086891635212320) (lf 1122437)) (node (lf 94569074278532) (lf 123152013983755) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147973) (lf 7822320307239519846454) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258153) (lf 828753600028393480) (lf 7047258153) (lf 7047258153))) (node (node (lf 647199) (lf 3473791) (lf 1071957877524906022) (lf 647199)) (node (lf 103915728511147) (lf 9150485866255372320796) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 126450683117632) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 8559982881516640485388) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 94567328546860) (lf 7453376415266868084784) (lf 12282159251)) (node (lf 837769598262853778) (lf 918844280247222312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577716375) (lf 909811794976522266) (lf 16577716375) (lf 16577716375)) (node (lf 17249018081) (lf 7453232285785140805654) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 102258876825607) (lf 8560181070686570725444) (lf 2080595991)) (node (lf 13624729795) (lf 900819985864507444) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 1103509465208782916) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522857) (lf 936853186433122330) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1368199) (lf 3211615) (lf 765702102512386084) (lf 1368199)) (node (lf 819750800901554310) (lf 900805692213231644) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 900822184887844922) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 792708307113869320) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695919) (lf 85766202163211) (lf 8560199068592405823526) (lf 1695919)) (node (lf 8707709976289488486540) (lf 94561490010152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223439) (lf 1008918473428697164) (lf 6510223439) (lf 6510223439)) (node (lf 1108019663920054450) (lf 828755799320117260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416458889) (lf 100059182432267) (lf 107764891713604) (lf 12416458889)) (node (lf 7010591510958326464662) (lf 119853479051304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1103489671851704356) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 936853186164686870) (lf 3227913) (lf 3227913))) (node (node (lf 53328528793629) (lf 112155286831115) (lf 936859779073704010) (lf 53328528793629)) (node (lf 117111747289283) (lf 1116994970222805044) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 5903588682303826657288) (lf 1892579) (lf 1892579)) (node (lf 3391797) (lf 6493992592248802672672) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 8781442900588476366880) (lf 286739)) (node (lf 2885984291) (lf 109960491728968) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 1008922871206674484) (lf 15503794375) (lf 15503794375)) (node (lf 131407277777123) (lf 7305604282303086018568) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1663115) (lf 3408241) (lf 104464611213348) (lf 1663115)) (node (lf 10994466657705893576714) (lf 1116978477548339228) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124496039062568972) (lf 8265123232001670463546) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909415) (lf 882780299661443080) (lf 909415) (lf 909415))) (node (node (lf 11879587985) (lf 94567328481320) (lf 104465013866538) (lf 11879587985)) (node (lf 1450033) (lf 126450682724392) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 104463000600588) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 9328951348) (lf 999910180299456586) (lf 8043492070650799079562)) (node (lf 855787295844221098) (lf 9150404810258172526636) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853149) (lf 1103492970789290026) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 828750302701420570) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3375437) (lf 7453367399271520305184) (lf 1335443)) (node (lf 55528894275619) (lf 1035944469373550603) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 7822257256844736544822) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076843046387410583718) (lf 6125057697579801018376) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7674638259462424887334) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 837755299309240348) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 1117004865827602496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726385) (lf 1044909887320686600) (lf 7315726385) (lf 7315726385))) (node (node (lf 1286291) (lf 119852807553035) (lf 999900284157935664) (lf 1286291)) (node (lf 11879678096) (lf 1008908577555300392) (lf 11879678096) (lf 11879678096)) (node (lf 12544308436063486623812) (lf 1103472078054785036) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105533) (lf 693636811892932630) (lf 2105533) (lf 2105533))) (node (node (lf 14832345243) (lf 981884780365135883) (lf 1044943977952641094) (lf 14832345243)) (node (lf 21475369008) (lf 8043735273822407524396) (lf 21475369008) (lf 21475369008)) (node (lf 15101321375) (lf 134703731900490) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 7674611231267590848538) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 8781695102167609573408) (lf 11074117765)) (node (lf 94569074278532) (lf 1117015862219309152) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147913) (lf 918834386253217846) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 7674593206973476683784) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187975) (lf 136348502523915) (lf 7305793449980110340134) (lf 1187975)) (node (lf 103915460059277) (lf 8043735265026314502172) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 9150503904843137646664) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 7453205258689818394636) (lf 679987) (lf 679987))) (node (node (lf 1499287) (lf 94567060209708) (lf 8560181059691454447664) (lf 1499287)) (node (lf 1499191) (lf 1035937872303685672) (lf 1499191) (lf 1499191)) (node (lf 135254830104726) (lf 1103478676466827296) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227907) (lf 7231916392896497319958) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 900822189384204346) (lf 936856480538820676) (lf 10805829783)) (node (lf 15235375299) (lf 1008906378532012084) (lf 15235375299) (lf 15235375299)) (node (lf 123710025113761) (lf 134703462678598) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260715) (lf 1071961175254482970) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 7231916400593078714404) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 85768618180636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 1008908577555349562) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723248842) (lf 882806691161735176) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 2214731789) (lf 918820090991050763) (lf 8560226090190170095654) (lf 2214731789)) (node (lf 3288719403) (lf 918828887084204072) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 9150621000632472748108) (lf 6510223433) (lf 6510223433)) (node (lf 958517) (lf 7674611223571009454092) (lf 958517) (lf 958517))) (node (node (lf 50031738724379) (lf 4295393291) (lf 12752191576) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 1035951066443415592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 134701180977188) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178765) (lf 7305793441184017317910) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293649) (lf 116553870213131) (lf 1044949469739286608) (lf 53330676293649)) (node (lf 954875284611965122) (lf 119852807749684) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1859747) (lf 7305541231908302716936) (lf 1859747) (lf 1859747)) (node (lf 3522869) (lf 8191093047033168429088) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 909828290536620064) (lf 1106053)) (node (lf 11476967587) (lf 1117002666804314123) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 119853479051316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 8559982879317617229832) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 7674755351953225105444) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 7527091322972686172188) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 8486511182484352008250) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 7674737322161552801800) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 100064618266664) (lf 909820589123387434) (lf 1204243)) (node (lf 4362477615) (lf 900819985864507432) (lf 4362477615) (lf 4362477615)) (node (lf 6107586579) (lf 1103473177297993736) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988130267224) (lf 7674728317161321299980) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1286173) (lf 136347495333899) (lf 999913478834339920) (lf 1286173)) (node (lf 12685107373) (lf 981879282807078956) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 1103489672657010736) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 720660608680460314) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3490125) (lf 891800693055733792) (lf 1089541)) (node (lf 29139809902597) (lf 1008926169741606923) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166948361) (lf 8486340043499488362550) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 855774098280972296) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 3441021) (lf 104465954029606) (lf 253969)) (node (lf 59926672416781) (lf 918820090991345692) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465227) (lf 1117009263874179136) (lf 5436465227) (lf 5436465227)) (node (lf 1657385143260479536) (lf 6272568601973985820684) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1745053) (lf 6711214091) (lf 936853187909517360) (lf 1745053)) (node (lf 3557187619) (lf 109955995140136) (lf 3557187619) (lf 3557187619)) (node (lf 14295916741) (lf 1103492968776024076) (lf 14295916741) (lf 14295916741)) (node (lf 1941725) (lf 8191075027137100775446) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682637) (lf 1008906381418037302) (lf 999913479236993104) (lf 121506840682637)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 134703463514182) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 792718202718519322) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 7305658340891777351716) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 136348770959460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 9150539923744552026166) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 7453250292487068925960) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302667) (lf 85770967089180) (lf 7453376409769309945894) (lf 1302667)) (node (lf 130304007577765) (lf 8486484144393913319452) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1008916274405441608) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 7453223273088327909388) (lf 2007251) (lf 2007251))) (node (node (lf 1237129) (lf 981879282806915083) (lf 8560199074089963962416) (lf 1237129)) (node (lf 105015777091763) (lf 1008918473160097832) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 1103490771094913056) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 792716003695263766) (lf 3326211) (lf 3326211))) (node (node (lf 12819095707) (lf 102261292744715) (lf 999906875724726340) (lf 12819095707)) (node (lf 46734412161093) (lf 102258876825652) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 1103496271471706186) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440941) (lf 7674755346455666966554) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9731907717) (lf 3490145) (lf 792723700276658212) (lf 9731907717)) (node (lf 26940786663433) (lf 7822194192156302082076) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 7527172404258653405242) (lf 14698504387) (lf 14698504387)) (node (lf 130857051963562) (lf 101164197281800) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288473609) (lf 1008892084880637963) (lf 828759099868315690) (lf 3288473609)) (node (lf 7449468971) (lf 94564711235624) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 1035944469373681748) (lf 123709085573321) (lf 123709085573321)) (node (lf 991351) (lf 828759097855049740) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897477251082) (lf 112155286732811) (lf 909834889216999492) (lf 85232590957989897477251082)) (node (lf 172627285393450) (lf 1117019159478976552) (lf 172627285393450) (lf 172627285393450)) (node (lf 122610245066955) (lf 1103478676869480486) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7674737329858134196246) (lf 3293453) (lf 3293453))) (node (node (lf 87046201075363972919820304) (lf 123151745286155) (lf 1071984262045827160) (lf 87046201075363972919820304)) (node (lf 954875284410613892) (lf 136347495432244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076773038304280644) (lf 5903633718300100444168) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522871) (lf 7674593220167616217120) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1044936279357980704) (lf 1597573)) (node (lf 12013854883) (lf 112159246549068) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 1035951066443415604) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 6493974564656153624584) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479126669) (lf 3375481) (lf 8560226089090658467876) (lf 112710479126669)) (node (lf 12550774955) (lf 819740900799725596) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 954873077803057216) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407076245678) (lf 909801897425715208) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237139) (lf 9060220968) (lf 936842186887659562) (lf 1237139)) (node (lf 4362477609) (lf 1008906378532012072) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 1103489669972656136) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284712) (lf 8560199054298754662412) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1279039888305635340) (lf 837769595577647158) (lf 127555697705048) (lf 1279039888305635340)) (node (lf 105015911309487) (lf 1116987273641459756) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338139) (lf 1103496269726875696) (lf 6510338139) (lf 6510338139)) (node (lf 3473693) (lf 7453223280784909303834) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 8560199065293870940192) (lf 2483134469)) (node (lf 55528894341157) (lf 1035947767908483083) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 981884780365217846) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274537) (lf 7674584199774221926408) (lf 7047274537) (lf 7047274537))) (node (node (lf 253963) (lf 3359103) (lf 936849888703545382) (lf 253963)) (node (lf 11068532859376786292748) (lf 1035913683047809052) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 1117012562409111616) (lf 5302214727) (lf 5302214727)) (node (lf 974965) (lf 6272586616372495335436) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 136348502523944) (lf 7453367408067613327408) (lf 1237015)) (node (lf 12282388643) (lf 123151745286184) (lf 12282388643) (lf 12282388643)) (node (lf 14967005335) (lf 134702926315542) (lf 14967005335) (lf 14967005335)) (node (lf 210014640652382) (lf 738672808166719510) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1302559) (lf 1035927978913873974) (lf 1044957172092174430) (lf 1302559)) (node (lf 13356277955) (lf 1035922479141126188) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1103490773510832196) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 936849887898239002) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3473755) (lf 8560036937906308562980) (lf 319495)) (node (lf 100617059360931) (lf 85765396955164) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044945627757707400) (lf 1008906378800791606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136355080093896) (lf 7231916385199915925512) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433735) (lf 819740903416971292) (lf 8560181054193896308774) (lf 1433735)) (node (lf 130303739076749) (lf 9150593952646429409308) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603))) (node (node (lf 12416376969) (lf 1116987274648551468) (lf 8781587024572645507120) (lf 12416376969)) (node (lf 105015777091735) (lf 116554944118824) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054346960968) (lf 1103473179177041956) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3547567) (lf 936849887629803542) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 1116994970222805003) (lf 8191291226307494019142) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 981886979388424244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214430625952) (lf 1103509466014089296) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3178801) (lf 8560226083593100328986) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3424613) (lf 891813892295540772) (lf 1138699)) (node (lf 57727649128485) (lf 85766202359836) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 7822338323837052616762) (lf 59928820162635) (lf 59928820162635)) (node (lf 892973) (lf 891817188951375880) (lf 892973) (lf 892973))) (node (node (lf 5436219409) (lf 1035913685262712860) (lf 8560081977201117233194) (lf 5436219409)) (node (lf 12819243183) (lf 102258474123304) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 9150593986731289870426) (lf 123709085524113) (lf 123709085524113)) (node (lf 974903) (lf 8560081960708442816524) (lf 974903) (lf 974903))) (node (node (lf 120407194837147) (lf 119852807651339) (lf 909835988728627270) (lf 120407194837147)) (node (lf 105016045559979) (lf 954857684640104492) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253867210) (lf 1103490771497566246) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244303) (lf 7674755344256643710998) (lf 3244303) (lf 3244303))) (node (node (lf 15100813471) (lf 126452897726528) (lf 15100813471) (lf 15100813471)) (node (lf 12027628456416746422278) (lf 109957874253876) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304034852) (lf 7453160220494521352200) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473723) (lf 765699903489130528) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p40344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10e403747bf80b64c1443687bf04ae003c00392e2a60b016c3b5878d26094dfe02d8144a6fb065c0f9537b81a2038c1965379854e0c929bbc2d5065d4dd63c48794a5d7005406592eb0e991f4643687d09033227440c5373842e0b9a413c805104d1ede3db80caa6e3013c9b7c2cd26db085c123477d8efa032a9b5d34907694da699081f0a6cf085497c536580b603b4049806f26c71d9c3b952d380ce4b4a9b0c1d726bf0bfc1d4428d810a0a3299dc6e926754d7618c83b4a6b71b243a1535991861fee45a87faa6af1e243d4535591161f3a9a9c30907514d46068832ca69f210c4028778a69b1f444368776a69703ac1965347820a4d1a998c33526614c4e044810505aa4c4a9a4c8a310154d1e16a8328a68b0bf413353438e264d0639388a1116a22ca99fc7eb0f8b22543e252d385fa4b4a99ec50b0b854cee37b8712a6730a3c3a8c7510f994cde461885b916a216a99ac6fb0e260d4c13c83aea54f0c7c1d747f9a54e1fe2451c8a511451e0e3c180ca908f22d442353338dde0cd41a55275866a0de23e4c7c924ea0c8a998c37925570ebc95587f8a65f0cd41a4532d83ae0eb2995c63724294ca619d8378a5af040c96b53278dd20cd41bc87f91182227c389532589a603a23aac1010ea94c76377833526391f2e14780cb25d61f2a991c8ad0f911eee44e87baa6431ea43b3c89d0ecd4c7e02e8142a63b0d2494c8378a63723043fc4771915e1dc290bc6d10e4e485c44c53198ec21d0a98bc6e90ec24aea98ad20510f54c4e02780aaa60f021402f8211260e0a3c988c7b9261f22bc3e5530d80be4c1a97fc1c10332032c04a87b78ef622b43b7475581120114055474b8f6e1efc3a587550ec6209497f530b8efe032a97fd2ff00e14c2644e8820a60f084412c530580da00140a05303811e4c0626680e88f1322743c447e38eaa1f8a97fc0090801092e10a824aa5af02240d892d6a5fb22b43c24233846608ec11b8b84a5cf017497352fb80ba00ec07a92d980da032c96c8762a5f30c24033835d04cd4bde4458796a5eb20743d252dfa5be1eda979c1c702814bc6184836aa5df1d2c3c28142a5db22b43db4793915e1e4a40ec8ad10394bae457877ca5d31e940f9419181160642973c11925cb032c3bf87518ea21e240a1478b8f16222c3de52e3828201b4970c78525bf22b43b152dd8eaa1efa128c7bf01961d543c142498492007412841958116065296dc21104ad065609381948fbf0c8c06587df25b322b43bd52d7809a02aa96ac0d101a60eb2969c21504cd4b4646388938d6e1d763ae8892a59f1bdc3a092070e214b3617f9238a453012c91448bf8e821d8645f8761116322c4393520b811606521d3c6f724150e961d380e307494b2e07283a88fef1bcc1f485970a751d7e3af87f6a5334a643fc52c98de61c82963c21f04421b9a962c6f10cae1c7a961c14f06d54b0604f84b2a57f05bc0ce52bd913e1d8445f92bb8dee1d0a95cc4ef0b814ade45087e7916a1f9a3adc8a30eb64ad640583aea5670c3c1d752b18222082294fc7270b8a4a7c45952af8d8e1d0a956d25700694aae3b088068497013c125475990b61d6446192a98dfe1d0a953c761100e0ec2952c3b106aa4a8e40387f191821fc2950c5c1108e4a7e45a8872a53b07b41d847e98fd20ec43ad880aa53722fc94cc8c10fc94a5e1a592598e4e49643f4527f876220243ac88b324fd1c563748714a52b0ccc12a83529137226c3684849914a2122949c05304954a464308879100121664608858a51f1d6c3fa8354a51b1e74945c8a50fd14a262cd809f040a06f2943c30505494a1639f86b5117e230444652838b82142e45188a510e9140628080d50a154a0637f8352a4ff19f4393527d803600c41f8527b8432085c1ca5233878e48ca93cd27919df18d43218ceea4f333b431d8cea884b49e475384251d311c963a38724a4f349b475584291d2d49de3a38660a4eb22b43ef5273872e0e52938c0d101aa16d2937c7050e4549b621d84231d3549ae0348709082d00060048005000212e421183ff028649a6411926791161e2a932c4170c33184430c86e6a4c7074c2da526181b6038401a525f8cf6497637585ff24b71c9c43f9259914a22da92bc21904361b9a2a6c7090a9a01a426a8416a4ab1c1438f525389be03a2928c593095d493e36d86e10a9d4936381872290cb22b4432524b8b2612ca924c0cf01ba0822923cb9f072e31d2922c4d10a11490e196924181c6082291fc6610cba1c0c373523d80c6042c03e523b80c6115403e5239821e0cb291bc4f1103a22b441d523586021a7a919c08f09aa11e22a9c5530dba1532918c5d50ba61cf2917c5cd0b921cf2916c54f0a9a1c249155225811e0f04912522b899e01a422283bf082d48a6031810d08a601f2913c063099e113420b52258922133423c52238e4e0ebc45988b51011488634586d7243f166c1cd873ca43b166c39e521b8ad648663938859242f230445852158dd21c4c2fc9213914221f645a887ca4231c9c3ec88951171483e27b84ff01d1483637486f70c5e18c4319868d24171c4c904c741240f227c902c8c1117d480e096818ea4031b8436e862f0c560c2c13351ff8dd21bec38a451f8a3a147c01a51fd8cfe0c7435e51fb86760dda15dc31d0cfe0aea388c6e90e2147e627584ef19d1) (q (ReplayFast.packedGroup 6 0x1814a07d3272325503634482e2a817071ca04c119263d0b96408872685c30b9439c82e0a80b5014a03ce2702ca405aa02c16102c639ca123c247043619d2a01c67b10f1500618683a8a7ff0efc22383f4a7fb20ec27853f3809e040c16e81b501554fc6343873ca7cb496c2fe50e3861a03a27a3d2431fea4fcc9f28e4d217a03ec8718ee10556066401c815901263d1c3b9938182324ffa871d3e51c9a0a0c873827d20b203ec17790e321cb0a9c12450e3a17a41649fe81591e8e438c0e093f10ec61e940f985b70b7e16ec87090e5020e1344a00806f007a43442289380a803041c20c84370a06128486853fda17a065c0ac8f470232438c9f8876327fa001c14787cd27ff1e240a153fda7fa01bc21e90e0a7fb013c6c18107015602b416f82dd0942128c868873d086e1c7403783730ec60d3c97e92f2a7f70d3c1ba83a2a7e7490c7fa80fb27ca39349f98ee10556066401c93f981264fd69fa8772a7e74fcc85e53f78ece01d29fac76700d94fce07d804d02b23d1c87193f10ec601b403a803d083210f421590d121c2435c9e2c4a127894fc608c93efa5fa050a9f6c107094202ba9f5c43d21c54fa61df83f4a7cf083c01d9391851e4e4403653e582ca42f29f1c68905cd4f8601f820f27bf024c9a6828ea7bb1d4414753db8f124c7a9ecc67b27af1c9c9e0c81107614ea61e283c30dcd129e02782df094e02ba9cbc1c910554e5603692e125e54e1639e93658e3a0dca993c30d07554c1e03693058ec64bfe97e931ea5f71fc43f2526f82c2058c9e0526d90ee1702932c8371165132e43c84caa4ab065c05547bd8e1a0dba1b6d2db0f7a499c979436786ce1b7c1b6524382c642f2460c1c925cd1f2617787c88f6f02043db425180be094245ec6fb264d22ee07792fe917301a4932474b80c21d2a45bc1c325f515362a6854e916b03e49cb48af81024d92456c6f124dd10963198424914b043c921489d80d24ea20a1c1c30285226e0e19304913302049ca489585ea4c1a445c43d24d901c602d807080db016c036407380b601ca037c05b00dd01d602d80748bf71bac2fd45fd8dd617f20b9c08302e5095e02f8256812f020404b4293810a0a4a147c085051d05d6041817482f3020c0bc440380c2100a200c0610801024e040809288d3021c23443ff80c20ffa203c061080d1016030840482ef020c0bb425b80be096a12ec05f04b9096602f8258828b01740a2414180ba0502233c08708cd025604080948133020404c434b8dde0d2a1a6c6ef069914d637685348a671bb429945318dda14c21a4c6ef06910a5604282948e271ba438947178dd21c5a297c6ed0a5d0a4604282908bff1bac2ff45f78dd617da2fcc6eb0bf122263789254910f229444d4881914a221a3fac8a50fe921fe452887e90f322d444c4831916a20c23eac8b50fa91e6e45a879a8e9f22743a74853913a214a3d9c89d0f6520ae4569384902722b4415481190262042401c81310051fbe40987ee8fbb204c3ee47c790261f1a3d1c8130f4521de43c887690c321e4430484b90f2212a41bc879106d1e8643c87a090df22544444835912a20d2436c89511011b4646086d0900b20144374857900a215a421c8051085206e402881a8f6b21b43da486b911621aa42ac88b10a91eae44587aa8e9b22bc3a64817915e205a3d8c8af0f611c9e45e8726916722ec393489991661c9a41cc8b90e4d1d5e45b87268da3226436844cb9072132a00ac75700291d4e3a980148e9f1d3c00a474d8e9a00529b4c0f500b64da296dc05f25b54bce08c805d25e54d160339344a65f1bbc99753d58e064b12964c70525914a1e04692868e4b1bc4392524d8de249329e9c057247511e604784788167022405940af811202ba133c06704cd09be033826e84d7019c135426980ce09a2136c06704d90a9604682a48e3f1bc438f441780d2105a056c089015902ae04480aa81630224058453b8de614ea03ec06300f91c8e37887228e431bc439052038116480a0c7c08b031d0636045818c8327022c0c9523d809248f289ad13527a305648b547c98f920a3a0afc15f22d54da69b4806ca79f17b401a47d9912a1f6299cc4a5246144d68649135221a3d947e28119038e020c99c82a705524f36124908aa6730844178805f26714f2e0b3916aa7931a2c25453c782321d4602e8750a78b0efc1f947858232071c3b188ad0f0a050a9e1c5b526ab14842c24797a6aa1e5a9e0d12904ee39ca3c8c8ad0f214efe04080f1056600fc04953bd85d24eee082832ca77300c41fb53b782260cb29dac08b03b24e9a9d9c1cf01d14ec60ab85508f03103c2a840cb81961e04445886b0b4d4ebe031804900f94eb626d8630a7571e0406553a98226133c07453a782264e9626880e88f6f1edc04b53a386020cb29d0c81d0ec54e7e409881107694b6e17a92daa73b207c416c8af1059208604682fb01d11dfe02d939c8ef7032c3bd877f115a22743b18821273b01bc00483fea73704149ccc06705fa03a29cbc43309e14e5601c8096a727035419653918ece1f329c7c4b700b60ef42138400a71b032c3bf876700e1050e02d8142a717047c09e538981a2038c19453878ece20fa9c2c77b019509461288258a707016c139803b00d94bbe02d806f25de1d8a9c0c4a10a054c1607a827705e21efa971c05b007a) (ReplayFast.packedGroup 6 0x1d4415681970eaa0a9c15b8e6382ae3d7215bc1c105e208449e3828e855b0ab415b90ad1f6a43ec77d82f50422058c803819901de3c7c83981651cc63dc687284ca9e8f03bc3b487ab244607c278fc2af27c1132e01c80ed27bd0ade15691350ea20bc47a380fb056e3eb4762821105560a3c3e6876702ca3dc215bc4cb1e3e3bb401c81991b1a09dc0e080fb00da1d8c3b287910ee2024c15b8727100605647a68119113647ec0b94f7f866a0dda78fc2f104223c7c01c8f929e3f09dc07d81591d760464a0b8ed7222e00f478a8f1f04920a9c7bf889508a2180432e4f1f9e3a03ec13b8ebb023250ac78f5117a7de01b2889c4870129132e26581651cad132e265816502b237fa265c21105e2059408c81c11be20aac0cc828f0f2e0dd42654f9381f6066415593de9e8f1d4417882ad1e8e3eb47628f9304220aac078828f0f9a1d9c0b38f719c2209dc7a9c03900d93d1e3a882ad1ab23bb47fe81671cae09dc0788f4702ba3d327a3c03928593cb63b192fd28151d467d28f47214d0ab60b282ad215a3ed487d8e6300be08440b190070ea2454c7b8827304f641cc8ab91131e5a3d4a889c04f007a44fc250845107e63e06019824c9e5b046407a81c125de020c0e081191e5a41cc7c09154a05f0d247e8c7e71f0720241d74f81886e10ac89f9147009e4f127b8c0f50382020c7b88f5302324c1a7b8c10705ea084402f8037007a44fc25080af054e0a3c44a87cd261e18043b3877d245601d41fe91468ea303d40e087511ea705647a947c98b7e07ca3a8c2f5042204643e482730ea241ca3e4c11925fe1d8c3e480749e5b112c2289147227e0ee498f8d8fa4ce1d4a6a0c4cf0a051f2621e9154855b059489a82ad214e363c7d68e5700be0bc413b80f7009a05647a681c70232058c7fe889b069e1f2488a84a31c7a4194796911b26ca35041244f2d82b23d3407b8277260a01d422091169c7b4c149c147c982b23d347d681c70106022471e87c91d2b034c06883aa9c7b20ac3b180751b8310f488b47c9a23212e40349112855b059489a82ef272208443e48107055a09c413b82791c7a3a8c02784a306360a3c70881591bfe013c69287cd0f124bcc1a793651a8202ac94981b924f6132a6a0c2df05ba1cf2251c1070376128c05644cb8f9a0e943c48351869e4bca156c7c9020e4e4410882ef02ca508407d84cb1a8e384402681591e5a226c0e183511a820a9c15680af09423f4401e806d0ec64c8ca19829489971f24a109391205e056402681c1020e132c6a082a7015602bc0cb81b9037612842528dc11ee200f418e93689b8303ec44d834f285e37049c24d4181f6041c108805f05de021414787cd261e1d9c3c4877d00da01d425a8005007a106428284a102863dc2265c159009a070407d810709c2017c17780851d2a0a9c15680ab015e065c25091cb1a823dc47c192e30ec61da4976882b0f564c340f98f810c0e18142dd84caa39703ec8e5942f2399472e07d878500ea4b8c22091ca9d2b0844177828f27e61f349c08f828f934e4410881651d2a040c3e4827104ee38f47088e27038205646ff811902b237fc17787518ea2439414750978c2a1a7a3e4ce95020603ac9c8821100be05943e490971c223f5c0ac8f2d0386505c27290e51f3d50d619d943386f250c698d88b0a85f00f4a16c78500d950ae2209429a7de01d2a13c43d00ea50969fb8762a7df4fbc3b15423869e0dca9bec3bf07e1426601983f28f931f247c94e95a722084402f82ef02ca44d484c827104ee38f47088e9d009e35640e080ff1d2a3a7a84cd3910422017c0b2942101f6425c7088fd7009a05647968fd9038610f42df84e500ea0a9c3b480ab0f564df284bd421272240bc0ac8f7f054e0924a0b80fb1e76425ca1290989eff070407d821100be0bbc14784e50f9a4e047bf54218f92058c7c944e585de021414787cd261e1d9c3be84e500e9501e00483fea80b205c23d83e0a7bb16ec0f99357a6ae4c7a9c8cf471f49447641592e8a23312ec88e81df2231447625a84bd01d20c3488e50e38be60912817cf47226a438c06980d1020240bc1d5527f832e04f2871d1351e8e35640e0816521c5495691793c2a1c740bc0ac8dff0232013410882ef1d4a0a9c055819728413a9610882ef27b93a5604480851d2a16fc3c1882b0fa21e9414781f3054e4952750c30d0d3d3a5625a84bb097212f47508e951d4a077c03490e2a4df4c7c9ba8174a05f0d3c1af836d1bfd35667a387c904ee49bca0347c99e8e08441778085280a03dc81793911ab23b3c155828f0f921f443bb927f11314fee03680391e094fde10892ed2646095c9fd8294a72340bca0280f71e8e084417781631e0a0aac01c9390a7e703dc10882ef112a0a3c3e6863d27ed40be9f994051e8e405ca0b8fe9009e03dc17781591e62071c08c903d28460a9c8178107284a40ea817c1591e6202bc08c81c7284a40ec250902f007a4c1aa12c119038e10f49828074a84708449ee5421874a0dd43cbc1730f2e0a529f9d4051e8e4fcc89a541fa4ae093aa0ec76700e1506e26e9419877e105a9f9c1d101ee08441779419009e4fcc0b192d703620a9c14787cd0ece01d40818daf231a4ce421e918aa833505c0b19080a82f03dc17782a927cd50561dc8400a67302b499c8208a82712940575411a322))) (q (ReplayFast.packedGroup 6 0x395e0ea81270319393634584b08bbb15e490145d98bba1cb42ec4daf812636bc0f94e3d82163706025923a9b7714842c485a90afd36b609081cd034a06326c6c2f504224f7a452c0f30082121c04b4623831a0644096857e8ba7039c28243c9807601c2156c5ef279d0a5630e86230dcd057e0af87b885170f2c1e486e682bf4c3c14a411d855a04740af828b1cae03e488a88a522190a2e0af81652205057e08e815f01da03e4156828b1e362294786428b823a0ab414585d2914b0bfc9db45d3823a057c07a9021023a057c15680f9236236ec07588a50ba6028c19748a59b7603ac19285d3036a48c4196832f01ce02a42834777899e105a265c5190a750c9616d941285170bfc9a5411d823a0ab414583250eee132c88147d18a1e15aa265c2ff1f5a1f441399065268e4edc77691150072132c12482a71b8222ba3e8c2ff1f5a363418781591e9a071c08c87d11dda00e403693950ec61d941a787910ee2132c049809502e61a141ba8f47074607447fe47d182b23d3408c81c705fe4d1c71e90648eef0a2c88644cb8332058c7fe432585160ab472b810b065a042c18086730d120cba145c11d055a084417a815f05160bfc19284cb1d8a00e49db8f1f00de1d8c9918dac89970c9417f84cb04e64d1c7cf44cb864a041417f93471f3e0bfc17a937927cd0c9617f83250382132c91c901689970c940e081c70fa209cc3bb82ff05ea08447268ecf114a132a726c325038e057473947778eee3cc23e8cebb0fa20c940df82ff05ea393275dc7d1064a3cc40df82ff05ea50949c147d1864a071c0e081bf05fe0bd49fb8763270601b401c877702b23aea3bbc2ff268e3cec0ae8fe8864b0bd4108805f1eba0c94139827b0eed1e0e22384168eef1ddc17f80850f061f446d6cf71051d1dde87d811301aa0bfc3bb8dad0332132e2658f71854e0c9a6d6c113021e035417f903f207612f425c9041212e40d23bbc2ff1dae3c6c19384bd226a3c82192cf5d1ee20c9225ac4bb10550c9610882f5096a0a3c192830f1e0a405c3bb82b11b5a488a7b8cf5d064a0bfc17a81d11c9b4fdc3b193fa864b084417a84b5051e0a9c14a837505fe393419280d127ee0e8c3b1834f00da0db401c8eba9ecb01940ed80e89ebb0bfc9dd4f31a27e4202145c28b1f893c7e7eb843d1fb10a2e0af811d055a0a2c082810f1e1a40840cc821105ea132c1538f1f27993c560378e81a6c60252452ce811d760664798428b82be0474145827305ea084415688a5211645ac7868163204206647b84e8182b23a047824e7382c63d72452c8a52115384602b83f6896b0bd4042805f0f9a4c3c3b387bb0efa01b403a930d096a00f401c841907fa180478a94191e310a2e156811d02be4f441454dff8d0e19d26dcd2a3075d0a2e7b2828b05ea08441878db91bfe40847088f0d0072066403684cb05623d1a708c28b023238f49bb908a9bff058c8b5415f823a0ab40af8dff1c22042c87d4dffa1f603440858105021e37c471381991fea37fc0ac8e729feb070417f82f5042204643cb837507513e9697e92e89d03066480b4e4d83b60bfc1af83a29b030ea41d583992235057e156815f02163a020afc15f1f89229616a824882ef0c04194415f914a3a0408e82ad02be3d9417a821102ee4f1c14782a7065d22969e58e8089c701949d9428b838e3d920bbc1c1204104761568d811f4a429c88c8e4d22ae3b8401c80ed21920bfc8c688a51fea070427182f721d20cb406a811321c2434403788af0ec61da4158828b0f221eac0b9817703e604742de921aa1a3106421f8433084e439c86890d7077e185420b44e3855a3e9488c8e4d22ae3b844528ff503824634076803900b6020c88b811321c24fac03787630eca1da441587710f56025427181f2a22f445c156518d8332490c7fa517f8b9e08228abc2ad020a445a452c2ad259a43222e9c105114a0cbc2ea85d305b20b6c39e51478b2e1cf289fc2ff268d446688c82aca26b0bfc16b9006a2530eac88dc33d072944660859117a19243ee17f832ca1cb0bfc0ef93a6a15b077c3a850078d3e3ed62f386749f2714643fb4efb8b7e13c215bc3b907fd0ab615682b7225136be3b887a6856f0ab415b91029ab34ea41fa4777807206649b4475589be3a823a8c30d24a513962f3862e856f0ab47de875104220bc415b82ab051e1f443bb87cf0f5603c4042805f055a35640e081991f2607cc3c184cb013201042db84b508f6138c8bb8e73231604342298502856f0ab47de82ad1e0a35643a882ad226a0adc73981c10eaa09dc07d82f11eba076c27280d31b5d13960ed8277009a03ec108808505e2017c272918b1df602ac0578197094245dc01e806d0ec61da4976882b27ee1eac96d930d096a0c340f9834f2822464c2db84c70a12112c8bf4efb84220214178805f054e0a3c44a87cd261e1eec3be92db0d220d3ca0744e5809a03ec27282a70156065c8c68ea5887a16fc03a8e63a64207ca3aac27701f60bc43aa80d301a236be083918b284e46323aad18d04ee046402681c101f63a9415380af0f0a01b403a803d087a45dc250918a856f0ab473182ad0ea2356415b82a70eaa06ec0dc8045020202bc1788efb0382046489a80fb010a017c8c693dd231e4b940ef8daf0202018c04484b501d20c348c984bd2316129492a4efb9ab2) (q (ReplayFast.packedGroup 6 0xc7491154338d6e1d744534f319e620ffaa17c6770d0e11e2a16c56510ae1db2a15c0690aa53dc625c84271ee21012a13c03909020252a12c2ab01264d3414654218c4e09baa0bc3090239504e17f83a2a8230844147540fa6c6024a9fdc87711654fce046830501d14fbe3438670a7d716dc2af53db87120e92982c2ff07554b96095920aa5c70eec3a68764a50f20241d8518d80ba4b923cac057049905ce0e393db0f2a05ca8bfc057006944f610782af0519445e2f4870b0dcd43a6177820f05520a3a301c4c70c0610027d6c0e701aa09a400e807c927b135449e4a5b87164a1a197c105015d0c9e19780d3064d2946945880a949347fc51fd2070e8528be5178b110c8e3092517c6510c862c32511c68f0c7e1ada500c5e30bf1264e2ca85da92bb164429d490182420632245c95d0f42020c040848b034224024aed11721d1122e2458a010cf243a2245ca010cf2264c52485950916257451f8083010e020441b8861207e28bc28c87f70a76288c1e9848e9403294489e8a5b0cf61bac4c98a490b2a1d1c378873d10721f648c64993810e020c4ae8a3f25d221644c986ef14a2276e33d88b092bb294433d86eb010602144ae89db0e4e200c1bd495d94a219ec3758a010102021441c895d0fb245fa509c51b0fed25760c2913d14b6163c7d686f112ba1cf43a38a49010602040428a13053e3afa8abc30507552576528868912b9432628d853a92bb1bac33c921112ba19e48644fad810602141cd839912ba264c4ed833506fa1ffc3ec867f2319352637688389427163c0d58083010e021450984730d0e16142c18fad0dc219bc18384df0d3d284e2db8083010e0204511867d09da123441b88b31a92351c26685fd820e141a245d13d14b6284c2458747149217f4517855722ae21cc42393eb0a69455e89e8a5b09161d1c52485fd145e284c2ab92e3147e13bc9828a010e5a02042e385c103da167448085810afe06ac3828f230a96133449ec3c7082d17f6245872d22ae132a245ca130106021c04085fd149224f42458a2f0b32162c4808a3f23cf4ba4886c86321af1e8c0d0493da2ae44f452d893d145e14ec36e865d0e3d24f62fe8a49127a2574a079157142644f452d86f10aae1cf43458a230a0229441ec84eb239d24f68ab910d23cd17f649e85fd12b924f650990d7127a44f452d86f123271a2439e45fd9426435c8ab8a51099628bc1ed85fca1af16442458a2e927b0204042893d1326464c3f587e50fb24c6c86b895d0cfe08c41605193a6660d344ed82312325479e2658a2ea2af44f452d86f127de4fcc4ae868b23ce28bc29c915727de479c517853927e62574345913d14b61bc452493fb0e7a503e86b839b1002240450087a121154fee52493ef14a24fcc4ae83d314261cbc500864509de19ec375868b1166497c43c87a10452223c84586bd12020c3c05482eaa3cf4fbc9f9895d0d16284c9fd8a490aae4b8c8f38473147d4fee245913d14b61bc48abc74722ae1cf29fbd2b90a694fce1e98a510bfb264c3418081010a08fc16087d7251621fc1a486cd0bf94326040808521914fbe1e98081010e288c33e848f106a264c1fcc6ef10710fbe1f7801f07f14fae1ed8a50a7cf20e43ae86bca3cf021c0408f1d094213bc8f353e1820e02ba886c6ed0102021433f910d10714f7e19987ef0691455e041808121ae0e6c8ab52b9909622ca89ac1e30bb5122e2458a49226a164c2c4885d144628fc42483d71067143c299448b8106021c0408557257240fc51f858d144613a41eb848b1066212429a52b9810e020442f8835257228fc2c68a2309d20f5c24552b990b621cc2ab859f25714f4641a848ea79b167c2e1513da79a228489e53cf8d9a17da9e6ca510cf61ba443c53cb908e21f42fb86cb0a5d4f161ee848ea767020404282bea74f19f43ab53918cfa425a9c2c70d0aa94e063868368a27b1bdc89e8712a6f30ccc1aa537788e636ea9b2c7fd25164cca9a5c70d029e0da29a0c29f24e54cb62c684730afd4c1e3d088b2a60b4b8c2908a3ea5ff21cc2e052ef8e1a053c2a752e98b3e15ba971c083010e40fc287885d259b212429852938dee1c5292ac305075121d64398875108e228c29886c70e29494e276867d0919490e28d857ea47706148e5c5210b01435e0418085072e435a8d8c3970e79464e1cb895ca31f4d241d84205840a07f4074518d810202141cd8a0122ff257415fc31d057d455e4008901227f1e840d0513d8ca224f289ac083010e16242c88a3f207e28ba88dd31b0f31446614f8670a22f19ec528511590c215c2886c9930fb20b04118893ca1f722c419a931b06f943a645986ef1325439e14f838ea1af276c4c990d1866a0df284bc0870102425a864c2c1046a24f2853d3410e29425e276848ca117020c040908183da067a820c8a30e2940fe2878570a0770c141c5932ca06b021c261882a9ffb022408180e89feb16342c24fe980a202b27e5c05304993dae7e581c71ed53f2e79581cb1f953f66088917e9ed707247b54fd785063f161de842d1f3f10047b8d3a100e13d760e9811127493d362f3866e9e8f03c42418041012d3cee01e842108023cc69d0806e9e433c7c8a5843722793c7e210842b22853c6e79086091e31389e78d8e2701da3b3a78dc0f501de37c275dc045015939ce2d885210afd) (ReplayFast.packedGroup 6 0x54363b1881d07fd542e013801707e94ae6297867b25715426199902eaa0f0e5c1d155058fce2024a81c31f07693cee1dc8f3aa0af01a403380631c96415c13e90aaaa0301a40338063084610f472554ff80d201942a854fd84e209cc73354fba87e51ec1a454f381c20374034806529e553e638294f780d20194a7ac5190aa153ce2a894f18a4216d28b0d3b722c153bea1580e101ba01a403285b50e0a14842a848718dfa21c2936d26d0e8521c62e0887129db4814a75c68f0e7d49b693688c8a9d34aa4a73c3af29cb204446554e384e239a2a70c7e70695537e06f80cf0659537648e9332a9b709dc139906aa9b3005c012824ca9af038406785088eff1da441184270efd5356335866d0c55534e17882508e971d2c12c54d1872e0e42a67c3b9083a0ffaa66c20d05f20962a65c40101920962a0ec4f1283a20faa64c4dd082d531e24d94c5878211e2a61c2f301e24c2a2bcc579241553069638266a43b0e6490e542585de50921e7c523079e1b9aa5fc0cf019a0f0402a8034a97b15ec91954bb85ea0972a5cc58d08d639caa5bc10100f952d60d68900a967199c37354b1873606f4090920aa95f228443e85f6a95b1464a55c70d0dcd52a63668348a94f1c342a749998d8e1b244cc54a583a24fca9e5c67b0aae19141ed93caa947223c35e54a188e612c29e7d28b10fe4f3c1a5549f826200d2a4ec59f0ad5526e1cd868b01520b9a9dcc01b27710b0e341823506320b0a7dac08f011a3ed297dc6ef25f5526643f8890a92f103c31749439286191c52b54958dde1d5c9458348a9271ba42ae90a6a217442c78582ab226152461598ee6a91f08d42ff52178bc61bac90b548d811e022c2c78582a9174fec2e15489a40a1d02a43c59b095d521634f8676a9071a343a054818fce4cca1f4c3e90a1151fe1a587ef11561c52880c089003202340159100a8fb022404689b705c151ee43687eaa8ef0ccc1a547818e121e02a39c6e9074d51ae328864312714bee92c932e931f263c118823f1271263e48a8235131d40863288712944f191c2fc49c58a1e14c24d2c08f0116162c46f49998a620d2c48ec7ef1099237e28d858488ff04fc1aa42b18b3a15b2123c2b1048e247406b80d90746237c0ac847e8c1f0cb417045878c1e1b9a23fc9a51332281c484833b01ae0334047808b25f6200c1bc816f148614846dd8ff5138a161c1048a4f144e230c464859d03da21e443b85c508fe408297dc08b1196271452192a582de3ee24e2c08f011614842c389b18b3a4aa24ccc6ef1331269606d80d9011e0234a39947491bf035c06689c502b251d43968747134a082446f89b0a51f20e43ae86b4a20309341744fc58dd6224e44988389f7720e443685f685630ac439b8fab811a036c06c808f28e13e4606c80cd065928d625f8fc4936f0064015824c8d7320e43ae86b8934351ac7dc48df8116237c4d089b702de07b47c843ad8df60eb24c0d28f118925a633e88b2929b1fbc4a643ad86aa1c543af88aa8563035c06c83ad134a247409f82b1136226b44c042b19f56247412388df02de25a41238a350052055c0aa8159003200ac1a3813d0a320ac27d5c159048e247409f8fab02de022c7dc4e098a1212ba158c0db005a022c8b782b11c121064220842b1f8622e47dd4fab935a236a4b4c6e912d23e3e19a9296946b00a400c86f3027926a62cf856c934b023c04593548563023c044808d01163e3c7de8ec11f56382424280ef056225e601c806f26c62262123c91d027e02240458159048e26a451a89790e5a1cbc4d24a3581ae03641d149f98bc219d24d6c6fb06760d2c97d83549353022404587370e7226960aa81bc92f3023c3748137011202348b789a507360b9c1748a35061e08a44fc8f0122d6369c39e83af0b36202491187e7090a4cbc4bc49a5a2de04dc4d28a3513f226a44d68559136d27e64f8855913f128d6044808b13cb165410181bc934b45bc09b873b134a26a44f885590ab627e44f282030bbe176c27c859d146a27a24d4c6fb0676022404691011e020d543f987f50fce202c1d7834b0556251a4d2c73b026e26b42ac855b136e269410185df0bb613e42ce89a9146b19f498b49638df60cec952424781ae056406c8a350e721cbc1cd83a3011e022400c808d28ea258c8808f01055e091c83d4a35923a055409b8089011606f40ac872d0b36163ca3a8a27148628d4a3b8998a8f31a3433954778a1e4ccc3f6884b0a660f7452b54758e0a1c82a39c72b28e3401c339546f910e2312a36c75d10714b369668756933f4ae4297491d923a27324a6c8ab0e2524764cf813f123a25b41998089011a1bfc1aa87f30fea1f9c4058349075e08a4118830f05c22532a35cf0103324042a34c303043a09a2a33c439050217cc5a64b4996be2d4c1ec8b48a8cb053c28c853b0a9e154426d878285731bbc3f3887905720d32a31c72928c3088c11286e6a8bf0854134545da7c20e6c056545b878614641fb54598226141a3c1c3bf0f05515e14190c49bcf03c407d8de6a8ab09cc1068242a8a7041416480aea8a3075c1c5818ca89f1bf43a0544d821e512e0e880e8a893043c0e980e8a88f45ec2199194a88b0bec1945443899e1412a20c217054950fe33d8a00a87b143c2b6543b8a46150c1e586e6a8570194a155439a7e603a40458394a86f)))) (q (q (ReplayFast.packedGroup 6 0xaac789449d819e1064070850508f626cc19483fd0b9e17241d380252a6e3f2c24f84a10e7a12742ea85cc919f0c7448f45cd883200947e58329088210dc2e648bba7ea22622e6c66106e217322eac30f04ee415a2e6c30f1222247c49a8917063a19ec4a793cf072e0b843fe8919051247ea24ec73d00d2019ca6f90ab200a3be483880f500724e0c3b287711132025415382af032e066487c839d070a3eca1fec3a7083201a48f19185086e10f48e291df093a058c2ed43a781be01a41d383fd0baa17349db914c8bab01a4a6f9149087a452a1fec0df084e10ac1fe85cd29be45621fed16123d90e9e20c80e1019e019c0328059004a03dc1d38427084210ac45d8277119e475c8f68f891f96175428290a3209611ec250803b03860ff479348cf81be037403285d10b9a410c7c2889b069e0eac8da48bba1e6173487543a780d2019c45d83a721ba1734a8048bba306461421e85cd23010e9e13b88bb0e8e01a446783a72846226a467c4410e8e392a45dc06900ca3de47bd843d0b9a3dda1d3d1e30ba240da194c9b3083201a403180250652109445d88cf1d32540474b842f1d123f2c71d8e250e8e537c730827100c601a4a6f8e611a4224fc35583a6919f22ec0348063084a50ac20c80251ca63a9c20d84b91d1e37f47e58e411c46019c0318e51041a019470180df01ba01643a385d129be38ac73381c301fa0bc41388e8507560d3c12b87bb2616233c35592ce9ca722ec0348063084a10640338025084610747278e8d1f9638fc712874729be39941388e4b9c5a24fa51fca3f267538b695e933a9c4b37f4711c1630bbd37f601380170a72164c1f848bb80d2018c7388e77084639d2194c9b32856019403185cf02d2106407080cf065214123f0c7b10fc10cae74d841d1d250ca64d9942b146222ec195832887fb0bc410682b307f9296606780172a550ff63db809707fa1dcc3dd8258865701a40318d291a46107468f4329a9b217342e4841900d2018c1948e991d1e107c75793f100c639040338e5101be037433093b71cce09c448f831d12163a141cb837107450ca6a6c85cf0b9a172420c80df00d2018c1948e3b1d1210d474d86870cc248bc19593b71cc10cae033806900c6392c06f80dd04e20dc448f831d1216541c73f43298832037c067806700ca018c20e84291c9237f47118e391d2608340e1832b0e7a296434584a51d1619741948ded010e12fc3008e5f01de383e13894d28657018c0328dfd038638e406f80cf004a19847078197073606e41cc832b054a37b472f80ef2a7e00fc6d74e0f8046005c702d4f9027937be28c895c91775364aa480df019e22ec196806900c6554245dc9b3285611ec24884a1093e1064a9b9549245e173c06e8023002e37bc1cc813d117616a40c74defaa9226cca15847b0922128424f84192a6e48bc2e780dd296a542c45dc06700c6379c02c81371bde38147288e2b1d3e37d47208e1505e2021c25f88ba9bdf01a403380631c9638946f78e3b1c1e09c40cc88d09c0b019c0328063085238147298e2d1d46385c17881c3010e12fc97355519cd239842148e66aa9f070c0fc494f929e0c7c485554b929a51daaa4c4192a7954fe15582b31c6154f6a85953929f2196272acdeb1c660abc72a5537804e005c37983f4893b009c00b849d0a720fc2a6bce9d090637ca52cc0e1019e12542824a2b84e6420a4d9c9b3146253bcaa48a4a936726cc51894ef1496106407080cf00c628ac2ad953714b23a3c20d953c94b328c4a778a4b1456156c0319537083201a41e994d7084a296438b5537946253bc5258a2b0ab626cc20c950b0842109c20c80e1019e14248e749b3946253bc525841901c2033c03480632a7e26cc515855b1d32470c2199536936754fc03480632a963a6474484351365552ea9f841901c2033c034954b238610cc8ee85032a9b165c265554b888226caa9fca3129de292ca9f9549948a19244d955478d920d2a4d9ca3129de292ca7b89830e1a4cec4d995459142550e3f39476aa0301a403390db2a024362aa0d541087a10fc8f25541a3ba11048f0553f8832542a52cc8a1108e14d2005c8232612499c985800b263d28c62db8a3109de106407080cf00d2018c52c85091d2d54f62848ea694b328c420c80e1019e142452c48bb807e22eaa9dc6e10db61542a71d4e31ca5241648281ed1405296627794ef01c2037c03380631c9e3a9c2ae953b14b2182434f8eacaa6715ec2da54ed87fa0962518d5330c6613bc518842b250653b2a9ac5e30bed53b6518842b09de1064a7780e1019e019c012850921d63f2c84d8273127d28c6a77953d2a6a15742ab8a59146253dc4ca86f50e1a2704a3b94ed0fc954d627784192a6954f6277841929de54d4a9dc55d0aae28c4a9cc70929ed54d607080cf00d254daa99c4ef0832038406780692a6654d422095378a124772a9ac41901c2033c034850923c154ce215842d09de106407080cf0a1247baa98c7e706994a0e9418716aa5f01940318168aa5b10848bc552b837202aaa94c6f70e7d549e239866eaa4b1a2c05484b2aa470e641d45521877a119aa8fc1c725cd547606f80dd0755546e4af8995047e294aa8cc7e70691545e11c932eaa2b543c7384f9f8026001c7cf5513807a01bca88c3e1102e1d92a47c683291d543e213843322e9) (q (ReplayFast.packedGroup 6 0x50be2c7942ea1b712dc86d50a383b2428aa80c1d91ef153b62cd95249bcf03dc6f3543f8c6a50faa10c30b2841534e0ef9326a8bb041ca2e523b8b1e48ea7ecc1d31fb10c960838324913303b444c457983b215e2a5bc74728e952d602294b68bbb07642ee44a3809a128a3a5c6090e9550be0c28582a76706142c086e50729425e041808521a1289e26f8a01860e03a23eec2bd144e1a24a69859d14021bbc33c8083010e0204a7693b3296a20e4458883510b2425c247856f0fba0f4c1ee8957285e2552a76c6ef0cf24842a69c6ef0cf21a2490894d2944f289c15e54d3810202144a882c113f9289e50086ef0cf2021c04094d31072289c3ee87370e5613842eb54d3940219e4a5dd097106a0fe2160c23f058152d6344895a8fbb19e404080850d1225643ee8a46a95f4a2c1a654658106021c286851b0ae228daa11c21504cd289e41a848c940328043438a209403289c3448a00944f19e404280810fbb08fc16087dd0dde1c9a500c68712a525ce11c8a26857b0af434489450636244a3ebc5d70bb6055491642bd8e5619e448982bd132e1a243439423128a26344bb87d7046a191c43f8a010bfe122c1ec93d512e50af615e8912a84719e4040808528450af632886790106021c04080850d121a1c4a2898d12ee08d415e87d70fa61f7443f8859112e523c2fc86bd07a60f7436584ed0ae225f44c2897f285f146c4ae54238d1225144c6823505794fee451933aa7f318e411a868314014fd617e826ca72b00bc00d824c8ef71dec001800d1e614dd610a826aa61b19ec2fb52f38dc618ba064c0c908094b9ea178670a59f03dc3a551ed8dca0daa8f2c76300dd478e1dc84029f3f041c058474b9f3e1d2a8efc4df03be16d28ebc2112975471e029813ca38b190c31d8c9aa35f044c08785d8a29b19148a651858c8a18f43278d0a884b109431d8651169d10965a8863f19bd0dfe1bf8424a2c3042c196488b86fe3aac4458eae86ff0dfcaa0514fa29a33743288b4ca29b194c3278b74a2970f741ed8b46a19f00e486751498cf617fc888d4990d6d15e609685788ea3018c08087509d77040475d50f98a361602879c1d91201437e37393a921bb17ac01a50db877611f423350d58c2a5322867c0ed27f14336096857d241542ae0e38fa525e5428e26b953294f31a1c2f684710cdd297652e90a314ea08e453c50a3846208d45454a5d94ba29bc11f8a5ea0af1c24315504b83b60eaa81cc29f05c540b63478741118a1fd444083530d9a18320bcd37502f1401698483fe9ff31a042fb4fb38df2178ca5787129f131dbc40984688a5f143c2974e0f841a383a7bec7b904b13dee9fd85c69ef315ec0c74f77838603ec8c64f6f876a171c43b880e9e971b74372836e9e4f12fc1de84689e43072c98f4f1f83960502789c31d076906d60da873c9d3719ec3934e679b76063a731c08504221d32729c4830129392e03480670e1218ba711ce6300d937f6159809694b3083412b460b8d1e182a518c68f289d26ce3f7834c929f1b9436f855492332464738843722e92466215841d1cdd0ca6194859d2855233e38992b7069522ee21484351d11175621391948b9310f48c043a7874e470c22091c6874f10dc21c91e487471084216842b23b10dfe2158427085a47ba194c41901be26cc19483a706fe109c210842b0b920e8c2ea92390bbd175606f93b68b9337f48eb85c9239d0e8e194837f0856109c4d983a70746388c8ca43a393660ca41bf842b0842019c03288bb074640cc7ba90d51e3e226c1a7951d235117361088250874726cc194837f0856175445d806700ca00941d18f351eae3d2c7e5827705e23cfc2e68a591d7a0acc48545cd80ca10ac0338f4b041a03d406e8059072e52d4797808303824e0c3b192ed29da20aa1d1c9b306520dfc21588bb1462106406e8067004e005c01283a32162402c7e580f5038641dc9c187630ed24c8c3d581f30b9a0e5ca5a8fb707e606642508efc8b9b065c03390b114b20e7477e837503323edc1c290fd05ea44f21d1c9b306520dfc21588bb1462019c01280f70b9a3fe47e581c320ba00ec13e806d0ed21eac0f990cd07460e5c1c08a591f52066477243a381be037403394b507463ea41a793949177173c0b1919c8b9b0ca41bf842b0b9a11ec24888cf09420a9c48c88bb010e3c72467c329119e253a71dc683047e38961a68d21a8f617fa467c32904ee233a2e6c4190b99253e13b890a92330bc413b842b004a11ec24888bb1da23c747e584bf116e3b6245dc27701ee00e445d45d588321084215894f074e24642ea494faa6e371248cc41901c2033c39e86870a091756215842d0842109c20c91ef2a7a473a1bfc9b306520e9c20c806906fe175421b843d238238948c045d580d210648c191dd086638948e143fd85ea4c321bfc32906fe26cc1fe806500d23de42e7903700ce436c06f80dd276e452c44d834f075646b21bfc9b306520ff42e7806500c60dfc0b445cd81c2033c282437f865211044d983fd0b9e01a41bf90390b9a01a4a8e91ae8b9b01940348f7d00ce437c1a7889b29be453a24ec70d28c90dfe194843713660ff42e785c9074e106406f8069093a40b41bf93b71e410dfe03480651ede019c867889b069e46940348dbf019e038428280df01ba0e8c9f88069072e0dfc52c894f2222) (ReplayFast.packedGroup 6 0xe640c2923b0b66455ab61c091091d5b062078458ad7f148c2f495bead7b148c88b47598b3e1d644d44319a4460c645ba56bba69e13c2b5cc6eb2445415e3719056ad6f2164a1e46378c6e192c5b756b5923a14cab59d6850fc95226a44888cad631b1c2b656af863e191c35b4f1390f2202478956ad8efa20b486d56aba5525aa694d95aaad4f1bbc98c86c9252d5a961b88720ad470f6c29756a1863a47f4b4bd697075d5a7ea4c86bcab074f2cac144fb94a20d2a279c4f309f55a0eb41943c91bf16640c288dead3b08c45ac569b847253ee19994faad33153c2a884db0b69482618594c08e2b482438a56978eba2032b4ac0e50a055a4e18e831b16755a46291840907a15a3e9029482aa571ba4a95568d863a0c6c59e52ffa5fe15aab45c5230dcd5a26232903ead0f0c7444946b9863a1ae2b42c8590ad95a0e42e88490a5d5a0618f8af2acff0c7c57c56718e0e59c28abc39522ae0e42b3ec31d0d6d59eeb39967997320c7c57a5673863a59cab3bc31929d159d610a862eace70c6c59f567186e21c8a437c87911861d12306c8a710de1832a4bc709292d59be2078460acdb0ccc94b566b881e415ab34c1a502d1599e90c943caccb053c3de49a98a1e26a2816c6ff2059598e63085571899598619986fb06a5597e18c83aeaa4b54946008c210aae304aa92d65f2a4a15745fd565f97fa156c6074c5398a6156c6244e098112023c06680db1c11008604580212ca547d68f7904d0b7a47d2b2ed64f071d596e08892c0acb313b42778bf8acaf193c3288b02acab193c5fe565387220e4c046964eaca3022c0468392a04f59448db85bf204d59462dd85b92045593e1a1834500694a5e3779296ac9b0e3c33486e6ac9754cc2b65649a9ce1d02b23c231069159162cc84caac87539cad05641846256aaae6c6fb2b9958fe40483b4ac7b00d41a190dea42b1bdc99d921511421b34a8c563b809a02aab1cc59f263158de0f685c2ac6b1bbc9835633847e08e457a56318e1617ac373562f847e08e457d56298dc21b74b14562d84722be2853c6e9214d58ae3248b36ac53098c31856278dc60e3a99ed33d0e29589619e94acac471ba4b10c757251651dab0fc58b0a3614ecb0ec3c12c3701541f9561984622db2b0bc70921bd585619e839f071d584e07d8e0ea7bf1bbc9ef56118632488ab07c6f1067a1c1c373560d8dde21e23adc75b0e25569ead3854aac171a0c43c560984725422b03c23f04722baab02c73b09654b062cd92c0abfb1fbcafe560380ae0fd2b00c1e30bb157fe287899eabfb1b241a455fb83da562aafcc55918bd44a60c7912907254cae2f186f9265557de11c8af0abeb1bdcae655f3867a57c6385836aabdf15f4373499f8dda267aaf6c34d06961b3c36485330be61c4aaf5c55b23fd57a6384840f0a95574e37c95d2a767163c1cc93b2936726cc39353dfa7be1c9aaf3c3291345579602780acabc707b49eb55e1861e0b8aac7c55921032664ac743b38f4620440f6839724e605ac84083b301220c3c17355df916649641a5884b2bbb1b3c29955db820e02b2aecc2290691575e0b591caabab024417555d38c6e1c4aae8c6811f65573ea998532ab9b1bbc85355cb88b2012c23053c1a782232a894c18f2251572619e83a1071d571e37b86fd1a1557161c781d7031d570e3cd8808ab83029c17355bf8e121b9aadec1550aa556ee3818630ab734ccc1a58333186956de07283aaa79f4f3c3ab50418dee4102adac6e90dd63092ad9cdad0bb556c61948a1493c70ca44f155af860a56b60eb83a8a5ff216c97f55ab86660d2227dc4fb01d156a637887470e79569e370862aab4b148c01a536ba6d61c52ad1c14f0aa5568637f8740ab3f07ec074559d8e12152aacdc7090c614a6694c8f7eab331bbc7c752b7a6664adc99d55978c7653ac9fdd3fb1189565637086db0a95564ea3b929b0e8156460ea8127031d563e38a953791421f9c4239536ab1b0444284558b8fd251daac4c6430d6d551e43c875711424a2caa38712ab0f07b40d155858bc618d433d8fbaaaf74864abd5583911e1ad2a75c6fd29d55606a1f86b704e21832abfc7050a9555f61d08368aaf7143ca4e5579806a0d14445c5250dcd0dfe1bf888aaaef07b4a3b957594a20ed2a23d4471ced55ce00f824c85cb0b941d9450b8a161c5aab8d0d125324cba95ed2bd0e2955be27c85d6aadb4814518556b8cae18b2ab4c0570965559e1f584b2aa8b55148ff5565a31e47faab1c6e90dda304aab0c1cd01d1557e43c88a1267525c61948970aabb155c2ac8ac6aab7155c2ac8cdcaab30c7c9f355578e0a1b9aaaac2fb0659554e946834c91d70ca4475555183da0672aa4c121027955060e68208aa7b085c12655378a6254ce367834aaa571bdc85355258aae1564600551d83da3deaa7dc63529f5388e07a8e22a83b03e4a0e54b18b2a52c2524c6ff14913f5e25f8fd69b5f03bc6d753dd838a4f72752c0f91d4942ae07a90aa9f6718dc7d9460b8dfa182a3bfc0f90efd50960789424aa17148497754c38102530aa83c0f503e53dc607c8f7092e719ec4b95039821e08223a8c0890ea1398e34490389bfb00fc6fe43a780be398a1d1c3a3074d52862c694a0a95b1bcca5649938406264aa2ac03b28a9444e0799112a89b0bfca264173823205ca457c039115d))) (q (ReplayFast.packedGroup 6 0x132425e85c0874f0e9c7be57c588e63fd2be1c30b04d95f060a78168af7f015c12757bd8e8e2222a37d46f0e855eee26b8478af731b9436f854eaf6f169c0ba879310cd5ed6347863b28e55ece28f853aaf63142423684b0af5f11dc2bf531594624c54a1f555f8dd2557abd6c0572e6517f624b85fcaf571d1c38f57a9a52215b2bd3c0652ca6049c01a51eb898212ec26491eaa59f0bc496749818dfe260495457a58d0e48727aecf5d099e152a980c1cd0116044498041b7839a06320dac1b703691d4e1dd80430ea55e8e2a1853d28c15e860d5818ea71b016c9c6579fa58e09aabcec08d01120b84487579b8c361e0abccc4c5299d5e5e25c94cea74b043403181df27495e56046830301d15e4e25f83bd07fd3c5621b84831e29089615282250cdd5e462dd81c52a0d5e3e0939500af1b041c2668497015a007c23c577daefa202287cc58b21f1560e277867b2b055e2607b8070af0b08e42ff57758bce4462aa1d36506f1492695d9543118527b63d09550920b1c1448292490e1a0194031837302d124164989785120a1564bba813713d95dd64989785120a1564386870928561674bc69789132225ecbba9644af1b04dc4d55789a9d25aac716931704fe17c449a4905af0a1b7c49880e101ba2654bc485bb120a50ac2da870d2d8a27044ee978ba5524a6e94d9332af135e0ca15859d0e1a2704bc3d3c125515e16a7780df01ba1c341d5837322dd5e0e3828a02af0306141cc8390aeff1194337577d8ff649d2298c11b0a615dee990806eaef31fec1bb57778b2e14ea92dd25b1ff15dd61e989711f2625d4ae8898aa67b156499e4a4bab425c2c940498380ce019437186db06d524c64c18930948b0cec1a949839306291411c867b29de292c3289214a1cf0e5c87355818bc619ec46188c5118e21f4440875d2b015d1688c829f2c4d44663449118aadf164cab7477f89721dfab6fc58f2dbd1d460ef87509cc70e5c7314dfd81e237f2a50c6872941264e3a38992ade31624ba256a58b1e5bc2864c58b219156d637795b4a6731c1c3a396a4a66b041c99c48c18dd24cd2256c0831181002e02e800a895712b439b84aaaee710cc01e806e9e631dfc2139267028600440028f30aa3f020ca8f577180924ab2abad5752665582e375960aa7ef1bb49fb576f8dd621e2bb6c31f24450fc602a83f0a51b4a34999576ba31e1c4abb4c301289113ee27d83b0aecf167c95457658116023c2c2441f87463a3c20f8eae82a30544bb1c551209a153ab90d71d2e41051e0a3836aaec3053c977975f8dca4e02010c3990116023406b80d91b020082baec12f00695d6e08080aeaeb3091c0b457518b1e5d42babc6e30db60da2312c6250dcd5d562ce85daaea7077c1d45751ae06161473981d901d1598e385862e988f311cb31574fa4aa07440eb81bcae9b00d40c09652ae970cf496157139cee4214b89827321815a2e386968aae9307448ab51358b3a44d41d857478b525d140d485daae8b16a48e556178a32585ab95c2312e555d0e2d485daae83481435f8742a9230a247bf488b8e12222a839c08b011a0e5276bced720e60aac83250f7a1ee52448305107a20e44b41558f08ae67023cb99573f8b6a428cb9ec1df07215ceeb9d90fd1dfa0abc83b573bae760aa41598ef0ae773b641559066ae735c74a5556f183065bc2a55c52129555cde17d83010ce15a560689694a2270104889573583ae482ab99c3c10069314e1e68478988f314c2ae8c468fd31fa41a457319cee44b413b90c0ae5f1a3433855638dde558ab96c14f25864e0487ac30904d1413626d84169f17413475791631f16226c87a53798dfe4de2b95d65f14a24cba20fc41f1d315ca608c8f7682ff05fc2c04c47988e31242ac8c4cae231c2cb8e86e6a9b75c4471a94db20a55c9e0ef8552ae4b034c06883a8ae4744b484282a9220d0d6e1ad8550ae431c34445571d867e5c82b7cc06701be5be29f6c05127d95c46b8e9710ae430d0401a450389a2140ab8fc30b04d11c5637b8714a6b31d0c9ac837aae3b09f41388e46ae3739e4898827721895c66386852506821b9a099c13300691ef68ef85b503ba1ef2961c70d25855c5e0549486ae2b053c1b357139cee433c78450fb8dde43eab31d66318ad5c4685494db1cb95c3e1a393a88ef701843bd570d997e167c662570b8fea2312b84c5952b5131fe33e8c7eae0f048c445559f8402567ab82c1d107515ba6b7490a904f63972794ceaf115e3ca2b81c58f0afd0f4629183d0ae030cd41998c32ad535aa4ad056ff84aa4a02b7ec31f29d15bee18f84eb2dd936766ce93e6adf3019406e83a906cd5bde33e8726adeb0814074809d29615bce18f8922ade314a42c056efaa62223ab76c67d27cd5bae0a78550add309e41418e46adcf0c7c44952198dda40fc33e9218adcb16749fdd3fb2a515b8e00b802700c601a41fb845e892b125439e56e18e1218b2690cd2106915b7e0c28584a84b0104a1256dd8c8a3002b6dc40f08bd5b66385862c857708d415d55f7847e57dab6bc5a924755b562ca87470406177ab69d68511615396a728740ada320b441e52c58e061d1c96247618ec228c2a47c3db291d5b3e1ec948f8c9a523ab66c4f90bbd5b2e27e84f501d15b261e9845ea1bb1c2437385e98bd24372b63c6cf0ad94af637b92bcad8b) (q (ReplayFast.packedGroup 6 0x95c96f8074a2ff4ea48bf58f381f201c2c78c4c7080963be22485728b9b02142e658ed824e5142c75c375051963a69b292748c270b549f645878c26161ab2fc44721a92946b2f8a512c8d639e09b8900b1cb63947478427239d639620d84211d4d3fbe2df85b91fdd3fee2de8ffab1c733042ac8cb2b1c314f42a192c69e6f3ccc2dc8f3683e303d40f85273872e49ca5cfcb95173215645cf5381ae3a4e020bfc58f02fd637e9338752b1bb347cc328d24b1b7007c20b58d983626352c6bc1c3028925e60768978b1ab013409e586580a21bccc3258d380aa04f2c32c3c130c9634637883731b6561560289854a31b46340058e7980220ffa71ace35210e43141398e789c6b634413d82751c69634682982811c8d49ce93981d7071d633e0ff85d8b19307fc2ed571badd25c6aaddc5e72b75631e095818ca9c7538cc649051318e538cc6490511c65633658096071681632e0cc8daeb193538c13f828104ea3912c63c2791c5d15ce025807c893312642b997eeaf7f0fd401997beb18b007401983f4abbb577494b58c383da4afaadfc5192b7d51ae3749222928751ac4a14fb58cf23ed2c60c6f7117d62fe37482e49287250c06d80d9011e023431998bf11121cac34f8672b17f62fc3198703026e1c7c391872d0e5e630ac5fc0db0e0662fc06c80d7011e00a4046802b011618cc38f872331821cb4397837126aa4f0c8948267048e493c31658c3811200a400c808b027a058c0de58c18e06036c06c808f011a1c7c3959006b17f18ccbde8942b17b1a247da521f8d16487ac5dd2910ae162e633f943689f70cd427d505184f60a0c1409050b16f4c24bc958b5867a41cac59c08d01160cf493952f38dbe4bcaa42c0db01b2023c0469484b16306640f958af806600c41a358ad8062149c7fa97dd0afd62ae5188abeb1530e5c16482ff072a075c07458378c9660dac53c397314e0a6cb2e58a7806a062cb2958a5853e0e5c73198a385d2041405658a1871a1b9aa72d4e507615df6bbe83b0b13f1ccc39485deab1319ecac458979a56625c6ef589d89b23a82c4dd363113161c6213843330e1626626e84e2a427484ca1f5871b0e2374ac4bc4271ba56256321863b1845624e1ee8b04aa33546436685fab12310342a8588f81f203dc6cf425b841a09cc12d588d8a8a116ac45c6010cb5253637d894d2b5562268c7933ab10f4e8420258859616307411a8b82ac6719ec18f98349f03015c7c083f4ac3358ccb0c8bbcb10708e453958818de2196ac3fc44b0cc161f607a806eb0f71bc43305879903a213a90ac67b242961de9d09792b0eb182cc39c3fb0a9561c66e3805730a961be17c82f11b4961b6106986b85e20962c34c8570f59619e40e8814a46f48dcbc9586589360fdac29c45f08c2614cc31c4a11fd16186222844b1b8d617e69584471a3d617633d985b8bc63eeabb9c0f92ee55dae0ff85af0bb53d7637d976a839f073ca7f86d30dae3d74074555b99f2556c68458578ab6615ac2cccd72ab63342c2bc55d19e5615637993e8839f1b4c36b81d3039e153aa7fc6d30dae53fac29c10702021182c28c6f12ffd613e385836eb09b5b84acd840f0cc1612e37f88beb0931a24c23c5e70ce159361c685dd2c9961160909500abc347ec1d782892bc1610e7fa9841a1e615fac1fc29b24e560f634686baa133007484c583b809a02cac1cc30906ba5302c1bc23924295c86b908034aed3137cbb45835ad3e17faa17c473285d5cf60ec973cb06714846294ce38b3616542c78ce2a9c742cca718e42a16742cc13b827320f142ce82f827d216560c60e381c103923cda07fc0f701fd60be18f8af0b05b28c45ce40ff81f603fc7145151897212f48a847e181ee0bbc107803b055209f419187e1048560ae07c80f5201160a602d80f705de4eaac13c0330056009400e83992cb9609610a8fcab0471464c10c70d2dd55ece2cf9528aeb716242ca818e8b331664bd94045808a5d6ac0fc04f27c1607628c92eeb0371644c0cc0550a7557beaf78394b02f1bec81045e58d120a7c1c9838f0dc604aca80867487ab0acc00980090f721dc43d88dfd048a19ec2f283d51f75605631a92858d1e1bf4942474b898e1d2aa88c03d0776120ca88981381da01c2c08c701301f0954522580da55647eac05d80b210e44c413890c4b017602c13f82752151602e835827920a55ac62cf920510b25ac439f58098bae04442ed58078dda21e2bffd8012ffe2dd431a8b76b00b2dd4588823f15f5600e11882351849600632886430c762dca5bccb7917a208c45c64b79847208d45bc57ff8c8e18fc68557fd8cfe4f9a036c03b00d95fee1418074aff300ec03757f78072024abfad2571f955fce08c8174afe3135c2bd94c48c47075c1c58622afdf135ca6257ed8ace063abf5c5e70dcd01b613e806cafd31da442a855eafcf0ef425f8400afcb00e4037577baef607e2bf1c67f0cf62e8abf0c0d101ca1412befc5910bbd5f6600d97d8afbb07640c657db810a020c75f43a785ea0e9abecc03107e55c3e01980312e1d5f5e91485deafab066401f8094afa7012412657d187361a24b8457cf821a115c28494b50a02133425857cd8e8e177a3e4c0fd0f910c0e10e830304cd5f2e6838cf70ab2342abe4c44d00f9539e518831f29cd5f1e180939324693bee2118efa9efb) (ReplayFast.packedGroup 6 0x522435a4d8d8d1e64c23e5c0850f953606c57828a976f0c7c7c14baf8546089a5d0c36906d60c24c6d4b95863e4e7a1d3c211074d2df62f18ff895d71bb496648918a3214ec02a83f3077e22060ac85508c1736045db860b15d622045be889097274a8c1a94b7d9746195ca738bbe91032204575cd8d15da195c57c48919726195c5758b9c910318cc6f48b7d0cae2e1c37e868f2b0228c2305cbb7172a36043198ba10cae2ecc5788bb50bc619ec37e868f2b021adca7588910b3a167c4408705175e182c2909872976f2edc2ac8e550cf62eca72acbb70ab22dfc5db855915e260dc5d94e318df638be37493429c4f13b4b764df9a7ce21e42df963e976f2edc5c48afb178237a611c867b0dda20e43ab886d251625cea548972972b36045ca8de90b6e37e45cf4e1f8cf62f0270ec2390f9d37e65ca85591b0237a418f8afa9bd337a432b8b93063e2bb26f4cde92cfe2e726f4caeb063e36363198d8d15ed379e290932c9b1b19ec376868f2806223c46186b50b7253aa575c63317362bac37e868f2b0260b25cad82f172936062ab8b95305e155c5ca84ef0c662ecc33d96970d79257e40883ae904b1bbc43c93172bea20242dd83b08f9f1bbc41c872710da1fbca5485f88f77178436294830ce113fec9586e12f890a4e7c98c68849f02dc65b415f91961d0a05cc55d252502de1b89474813322241b94027b2960c340ef83a90732548c0c291df09be0264a7f87550c02534c386806500d253d406785b707160dd41a7868d032e4ce4a9d8e4b0c664e8c013922f05ce401cb7584b307a651cc529895f1c762652013c32900d2019c0328063004e005c012868d0d0e199434483f7049e02e405b987902be1f3ca39951a82bf03bc0768e1c816f02dc6c640b9852602dc05c91d705ea08440af40b99d921eec75a40b7817202dc6f38e271dba3b4c77c8eb91bd65e4c1398824852761e414980ef1bce03b470f40998eaa652c18681df2a46022ca6983a9030a06048ef8d8101320cf439896bd09fd363676587bb1d6d1f3e8328e3120ce3c54831429385261f3c6c68e5505563b5cb9d8f1520dd1f3e717905520b23c5482e4293855e083c049934d05251eee0e18fa5028913fe398872b026a4ce401a85e92e22177c131853d09fe1984b3140998c023604075830d03be652ca9183a9030a477c2db94d309be1c341c5818106ea0cf41a7808b032e179ca5686752dd611ec23896cb09660154b99820b04c65d2c0ac8165313e045486f83270a7a0a9c1fa8419013237a414987cd0f9e1eec3d591d71d92653475a4de99d963bac7778de91d6e22be25c8f30813322bc04c876f0eea4c8c3d582931c3a37e4ca6c1c303e55bae3868c53297a5baaa91d5230379652e2c7859523bd36060ef830d09be42b49f9808b1b014da60e193689a430cd469059498c2e5f0aca3d2bb328b230cb63c7fb10b65b1c1bc5943831a064c0ec857eaa7f130cc7e514b9d1a12047454b49a2962d245ac4e55812254fc72a594181220aac87b5879807200fc0208e389c47070c7114bfb97fe2fe65fc83dd17f52d265a4914b07ae2d326acc0551ab1452e8a58b488163040c05855a5898a16ec1ff98790abd560e919845b2797133423c5321886e4baebc8932130f9144e02681bc8a23033406b820884830494ad2422f8b5a1764267855283d3155c37784ef07b619ec32293cb2b0649744cf8f7b27ce21cc7be822f0482144428981ef03d20c5c9755841b0824d52c9fc121031d576e02695daaa4f04840e6818ea7f3040c8c2c04d01593fc633a82e909b2531a212d18508493f9634395269c3717bcc954e199c32386c70f82731fe1386e13e82711c3538667f38e1904ee3f92888c6470cfe1a3c88893f8b27b1a2414f839705d155f637792228297052c19e957c9ff30f747fc593b8e5a12cac9cc80930921fecbb5c28906ed41a629184130aa13bfe397873b2ed53bd633d98369db741a477f8edb05523bd2c9bc4f9249564d633e867b19c964ceb8f86709d3363942198e98b26319ec31a85e30d6a52642fb592780ce649a2e6c2f50b9964be92c9640a4df0464937592d8d120a7c33a592b88e637fabd0c4b1020e02aab33c6ed2ccd5c5e3459716a8970c34a2550ff82425e82834d06921fe0abc83c506985660aac83444b581fa12d2c94c69f09b219d2a22c10505925112970c46d02831a1c7a6406d82824b840365927842a45fa162c2c5064d649601e843331e515d62ba818ea9bf00ec13e80710ec64c8c8744795842a1e52410d4df1041648e18192d305d1648621398f2b23f00ecc8ed87700e11ed63da876a84b7096cc8dc03b25bd636e96382689f5b01f47d698daa31b0854be9400b8972070c211800b001a4632005c4230386002aa0ac4b908365052b2fc3bf2cbd4c9634482ea8c5310b4301435182264c92137c35104dd189631086290dcd187e30f8624b23309dcbc4591789e211ec91999158ace169a992c3012649644e07b806e8017002c1ff591188360adac87c5e70cd618b2c86c0f700d9642e30d8268ae4f076cb9359098f1e209c202590781f24e32c82c57725cd640e421878eb203043c27158ff896e63f61dd8468b1f712e441f9309299d62661859898a5bf4b7c03848259046209493392dd263e003c12c58f9889e186c7d68416b1ef018c08580e8b1eb))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd43198b7ca7ef0f5c2ab93f6a9171c1429084cb11124b244409841112213542078782947f1cbc51f8888a0931bbca45500fa01e40243549048a01f1acc353900e947f0e5c1cd8a3e97431b8c5d054b9a2da448c3559172947f28fca5c873b08de1c14290873528b216ccbe28e57318e5f92a2cc5213035320637686ef160d28fea5c87050e5e4f54c72888893db1cbc4f680b7313e16a42ce8397073619f4c738c81305a1bdc3198a3e9903639cc58989f0b6216a44f6867d0a4232042839459020e04340a7870d0e6a154420797f531fe2d62640c39b190262c4c73989f13da1c3429083970e7664442a8840f31e5644672b854526aa572c22c847707ed63ce4f6870d0a421544c7398b107363204c79846332074ee4c6958ff85c251a4a714b598cf62d62c79d8b1081201a44f6870d0a421cecbb2873500f25c740b28ba0b1cf0e5c1cd989f0a4243ccbe258e58a425f142398e570aa21cec39c8783089612a2163c739058e48d433958b193da1c34290814f0aa20e5c1cd8c81313e62c439780b70b52167433e97c50cf633846668ced19ce155c95e58b18b661c3439a98c729560a2c2f3904cb15b0c7c277947ab13f27b41cd83970e76627ac53cc1d151607b45f946258e6a18941b7589f8a42472c72b94a6b0f34154ad0518fa31e4a4a946d28d0339606ec0d857eb0c70524a9d4c2d98762f2454b97fb185960de2378dbb0b52175c27c981a93db19f41cd83970e761cbc4f657439cae153aaebc59d2bad27b633d89ed189e2b2c6558c072bf6562c67381e32e8527b6c1b84730a4215fc2c28dbb0b3a05acc318bd1153e30d44f68c5eb0c74aa446187e70ff64ca4a3b8be2b06f14846388c4117e65f140b597d5a6ca4ca2640cc810e760e5c1cd95b388e61484c214c81872e1cecc31872f2b66132c1f683e5306e2224c1580250cfa148439d976507360e5c39a982d30f2627c5538c69190257ecbea8c2cb13f19f4c3c839b0cf632ac56584fb03da339ac3cc39b0e722a0c5f58c050dee07b4a7285ef053a5cbac31c39b072e1cecb0f9862b0e719b437358638a426102c1bc72f0e760e5c1cd867d0c66148429d95b33082587c2239823110260b4c1b986291031c1444092c8b0c72fac95b8c68b06f60dc5418bc9180a07b47ae5837a56e320461695fb154d60b66058acd190a32bcbfd8ce8b0571484bb295b32e9a60a648294f6b03714848e58e570a99605636f855086af0d5c1d2529ba5364aeac09c22926395fee0f684faafef2414a7957e5917215424f6d27513da2002bedc73b072e0e6c39791cb1cae36b4a858553088e112404c8168ab675bc42d495b2afab17bcb9c579597c6322464a958f19391e2e994837728161e2c1fe5771b2861612ba8c12b03255d3609881390069551e0e09546acfb19fcb3e57478b223be2990c03d2641002e07e800aa6ff070c9bf55bf8de656fa237c46f315917961cb85e4a16719ecc0a5051a0a242ca0f8c1c303e15cfe0429828ae7703bcbea56ed81ee5fea7ebc5951fad515e13b9456aa4312fca9056eb88fa63fa8e0c43f23815b4e25c991082ef044c0bb539b81124e6ab66c0f730555a5e07697e4acff00e4c09563f85fe5c122fec4cd0bf958c60339794804300b401056178e8e55ba9fcc1b127f1549e0d29526ab830204bed549f8a32606a0cac1d5032950260839862a4b31bccb0b524380c65dc28f5c4d72e7d45ae1cc974c8f7b137c3de46b98cfe1ae28b3c6ed24b13f5e397974685831a0c1604f6b81ee3f5a010c01900413d6e2c996cc9e030cfcb1841b7836e1fde0b1916e836f167409b851902aa154c2a78709036e11ec3fb85972eee24f40b0941b245a0efc0b1857f23d649aca9380d501ca3dac1048e6d1eb645b47dc85b701f210f42789903281106de2ce81550aa650ac09b851902c604e40b081b712ba164477c81ff077e3c04bb2858131ce527c3979166836f058409881370272058c2ce8155303a06da500c66f0cea13745005167854659720dbc59d0a32153c38497b9249e154ca1585111e0243e4864858b036e55041df9243314e034ca5f82a304da09241134f01a7f216742a9952724663dac7dc8e6d1eb645ac7809409098203b43c79267100a1da42d397e50b7210dc8b6922d22cd569ea0d866e9a8311146a052ad80a64ab2aa3c0ef3161548e17e9448aa370aacbfb51ed80a20f0424d83f2a387019404581d5241d470601d828131e53a660eb93f28aeb076409081af0ae93a5e36e91ec9d133a24c72842b084610747464e899d323a2421b842f1d2d3a268e0843d1d113a6674c91c2aa2b54548c054ff88ae1154a7654a9861209b2a41c6e92a8d51ee0f68f6ea8672244964541f8d1e4a3a1c6c68b071a5704b27526d8b3e49b29d1c68d27f54e7e0f69786a69b51a41c753438b222242951c6fd23bb1a3cac094eaa22305bcb695065a8661c4a831c709081e569a82cc68f28e5415635283ae9f4b1a2c8d84f318cfe1d5a77cc5190fae257274cce9923b93bbe32b924c9dd7014ca0f47b984363f2a2fcc5f928f64cba1eac271041a017c159803f01021ee41ea87710f621d346fe824306723b7633e92969daf1c242a84ed38cf62af2765d75108ea03a40bfc5b302fd3b2618d911099a31bac3768cd09d731bc438298330dcd3ade33a8eb58cde3956183869e9bd3) (q (ReplayFast.packedGroup 6 0x55bc14c86710d3a1dda01bc03700da3c241ab85cf00da0e6c3978df502d20b2e0a498d480db00dc2e7808306ae05b41cd875300b601b4768978d059e0b7416c98d5281240f47ff8fed2016045c819820f00764b8cc86406d8b5e00dc3a9839701ea05640368ebd28161e3493392dd0ed20b2c77e82d31db24e0c7728f0f05fa0ea2165c397321a3b6478782cb26ce0e947788ee5069e09dc96d406d8b9e1d4c03585af0b5a056407a81c100b60d5c0b6839b072e1cbc044978d059e0b7416c95db31aa50240838f5b0046045c0748e2b1b1e0e94184834f016e19848288f8b00da419c79f836d20b901b603694671ee9363e02d80831ed246cc887908f2352502c1dd820f0076363a715c08321fa41dc8aa91431eae083cc6f940a9c071e24a054753806e1d4a6facebb1eb652d23a9c16d1c06502c933875302ca37d416782dd1cb6083c72047539c06046402e808302ca0e6c6fa978d05ba502474f8e410ea63a3a01bc5cf06ae16dc0b6839b072e1cbc15380371c5606640e095471b5e1ea401c87892816380e0ac81651c0538ae2e78e2b016e0e948124e2b86e6053c79a940b0f0e499c3b8876902ca38ac44c969708f610646aa90330906108481e9233206d355693e98d2806f00dc6aa4f538e1a4bc49c0403787360a9c0a4901b033207046d7803702790d5e1cd83970e6a1cbc15385192e8e37bc09890f30b9e50241ab8065029e05640ab8547048e5c3cba692ad258e3f0480d8f0903325c4a1abcdef0e5e5d1c2e790f3293e16dc1ab81651f8237bc2db949f0e5e5d1c2e7835702ca5024784872f02ca5d1c2e785b71aab3d84a0587890f52551c80d4357a812146439a872f02d23f8c1ab8d5496fb03b47a943578a32150c91597eb02d20d5c7878b7d2092380c79a803931954126a0587890f52551c8124fe382d243cc098872f209248ac0348fe306ae3f227f1c5190e6a30b47f1894321b9412628c8d559102608c1b94c2d8a3256fc3088ed696fb071c7b44abf883201c24f6c19d0f3a1e6494588592c9525763088782904b1464916895c8b47078cbaa41b7a9ba27120b6c397073605b40db85a30e5e1cecb788e5702d616a46dd89ed0a421ce4c6498370a9e175cc0485db2856493c0c687092602078c00d82992e6e02b41708229157e2b044128bf6957f2df455f932b15792df6aaf8825130b190c5f94825ac6a06722d1c72f0e760e5c0db839b2de2395c2d48dbb0a421ce42a785d70bb650ac92786f52602078c14c86710d1a53920dbc397073605b44f685210e760a9c5be87090e1a168c0db8c2d104a26146aa95992c462a426aac6e92bc52616374853b07a6578c5468fb31515209661682a7072e0e6c4f6816d16fa1c342d181b70dd21bd4290873b104a524c98c8be90a761674bed4825ab32588c61441b78e7606dc6108c9918c25c04bc5859d239605acaa141b7874a159c0db8825130a56649234985abc64122412ca8f2bc62fda0dbc6ef151e2fdc5ea81ed273e06dc6aa45a396fa1c3437a816d072e0e6c4f682a7185a558c4c285a3104a4126b368aa0904b20942ac952a904b209455c45a38e7621e445888092636578c98c859d239605ac2d192752a5615646354985aac64124af18a8f130a1564542504997ee54ac2ac8bec985b05b45be8709185a3084bda8c1e985b2df438683972e0227b494b4b7d8e7614845be85810b3a4d540b68397073627b415395d7185a4124bfb948b259a5574b098bd52b3230e2b09c59d273d55765598a8f2f162a82a45d7f70b3a308464c978b18c24b36290873b0a7601541e097650e6a5ce4397948aa093491cacc8bf6985b1cec290858102da27b415395630eae4a2c8248c2d248d41261cb839b13da05b42ce9563259a4124569961310dd41261cb839b0a4227b40b6859d054e4124966956310f2230c954886f26321bf4b098ae515425574b6ec14f0f01584eab181ed253e1aac17252cdaac61d5c9458c2126663262824d5632092584c98c86c72dba4b3467a56dd90f221ccb1b92cd15a5584eab187572bbb4a2c61655d78e7614845be85810b3a27b498b548b8bde60aaa18c091061e0b825bec397073643cc5be53f791624c6498d86c906f1412664c924715662f9c0f69048a6b74d6c1bc4c2da6662fda5bec39b072e395c556c5210a9d2a8e92a82e0947f03bc04b4985aa562a3a2d1c5a324ea30e22d1d329248e4a7455945a18c865b72298d43124e905b61cd839702da1c1429096f10b525d0a0b6c72f0e760e5c1cd8a3f291627b40b6853117ae29f45ee8be1300e07b440483b5063e2bfa298c397073627b451f816d0e5e14c42d086ef07360e5c397873b291627b4393881118d64a7464345a18e5e02dc377872711664a5c3f7884b06665c04aee8c2d07ba56e2298c6ef1546238c55688b1240a1fc405b8a9106664aa49ef928114c616842d1957d27ae0954b09416d8e5e1ceca45959902da2a2446c8a8514fe1bb4c0393d7244622c445987f311864c6c42580b714f60cec95486ff2b4247ec1aa85a10b760bdc2988f7682db2df49fb86ed300e1fcc40488c311624c6c1d783b103da261405b8bcf06764aa4c2593290dfe47ec1aa84c905ee05b47bb53f7981e07b41d893d71012201c35f86c30ff648143a195d706f12df65f58bf117da1bb441c886d27ee2fa49ea888917e6) (ReplayFast.packedGroup 6 0xa4e39787350e760e5c0b6817103ea0a9c32a92470d5a4a5c63886490d020a4c6334655872e05b40b8872f0e6a1cec0fa86ad066a4ccc3f2931b11d219544c2ccbf02de49d22f0d4ad0bc25c7232ac1710d5a0cd494b86551f26261432586811671261633e8caa8cab2614325865519452616b158b4091d30e6c5609297157a19243408ab51f262ada368c6ad0e5e1cd439d839702da05c40fa86d11286273495b8a068da317bc2f381710db653dc6f783c50d5a1cbc39a873b072e0e6c0b681f507a6527c28c82a7006a047c2a7953b245641342ef8f9303c61b4493c88bd238a491a45ec3351db91b4637786d1066a4ccc94b87ed117a1e8495f8ed2917b32fc443c6f7119d1b46638985d18e51ab60b683970e5e1cd439d817103ea13de27b8bf68bc30efcc1144f7930a557c33d8bf283eb37bc28c87052f7a52dc4408159088e0efc2a7904d0c2230b49a19707016e058c1a385df28c248946ff417183ea2fb40b897bd0c6632cc59d84e38cf6387216cc15d0bb505c61cb81f518d605b4658839b157205bc0b8873b0e5e176c77f819109c6154c0ae82d91f71138e0fa81710e761cbc2eb839702da32c45f6839b1572138c64f8cb718d605bc32784f7117a30f227bc1f502e21cbc39d85d7301250ac0b689f11dfe1ce40a7924f00db01b450044e398d605bc37784f9194e19f429841f582da05c439d872f0bb6175ca1598090e6a1ce477f81f50e0a5ef4a5b815d0aa65ee4927844b051608de03690d50cdd07d61cb839b02da00dc0b881f50e761cbc2ed81e3054e08dc36884e3248e0b1c5fb44e38ab6319c5f482c782de4a3211bc397073605b40b8873b0e5e176c0f198090bae1ce4153956f09ee08dc0a7815d048e056c2718ef1058e57a4629836d8d3a3d32163c72f0e7600dc2eb85db09ee60241cb839b02da07d411b82c708ca4894c19923308be152c31986f50e26143c450889f0fce216c9028571315605bc77242c7872e091c27182990e723adc16386732b2a6264225971b168a5ed45a142378e5e1cec2eb84f70aa6493c20792330e723ada0fac73b0e5e176c6368bef066a0db465f855b194255bc2f04171806e05c439780b70d5a05b40fa8237197e32c45f7855b066a328427c85e19dba32a211bc1f50e5e05c405b859d073608dc2878cb71da22ae211bc1f50e5e05c405b95630b3a0e6c39c8237196e2fb455c86f7066a05bc2b6885d10c62184443880311921784868952905125cba11bc1f50e5e05c405b9563072e16bc167814f0e1a08dc35646d19582156c55a42378b3a00dc1cd82370da2156c560911110a319ec66446d187362ad488885178cf6328a11bc16d0b5a16bc2ce84f91c5608dc28ac67d0cf632aa11bc39b0e7221e488888c3158223a4a94920f053251e20fac72f02e202dc1cb80370d5a1674153924718d6156c63384f918d219f472d41718d5a05b41cb859d006e0e6c39c82a702e20dcc0fa8c2917ae31b46358ee50dfe1bbc199850f0fca481442c86d10ad61cfc23285e10d1a19ba0fac5b703ea08dc5e28c3f187a05bc28796b3266508de38789f9196227bc5f689eb167615840b788511dfa4c7428b8515046e08ac3a649f993f25e2c5f749f982de143c77e41f595762a4c53f8ab90dde143c37f833b0e8651bc46187fb10b647ec4fc856a82e3167439785af074a173c0c885b728ea05c49238c2917ae3b9437b8333252e1f9474f88ce82e305c49528cbf187e49245f7417195762a4c7dc9011067605c40fa898113db380c3d446ad8e5e0e5c4f683a50e76177c0f1816d07360a9c356836d1de13c3e11c8abc93f3119414489f89dfb5ea49944ef1a48e2b0465f8c4502de067488d93288d5b16743568e2c9dcb30a4a3b8bd68d5b3b642ce916d0d5a4c5a76cc70f06e527b639d872f0bbe078c0b683970b3a0e6c15380b713da38b47728ed90ca22c9a772c65114c93b6694d8bef1da305bcca349eda48e2b045fb8cbf02de27b275ed7ff27f53a7e90286a12a51396e98b92468f7f03640a7949f1bde608c0b183bf0f7d38ae9198c530aa1363e1278bf7036e32fa167c14f0e1a019c03480df0aa20ea43729664806f3bfc397873b006e175c2ef85ad040e0b3c1cb8d8f0ea538562a88df5aebe0c2474b4d8f829e1c34103949f1bde53dcc118163077e1fdc1d480e92e2a250cbcd91bc8fef03643dfd71d1ea51d4e1cb81632df20e6c3a9963f0752495418492c3068263548e382e08ea7058c0a7839b0e6a5d5cb8a97192c6204f4c6a91c70032548c17042cf806e0e5c167436d82c652da1abc05727fd0b3e39783a50e761fdc2ef4037859e0e5c0b6839b1dfe064401b935f1f910b4e3c3930f051d0b3e1cb816d07363bfc0c88037059e3edc7e082d305e23f241ae8fa885a70e5c0b6839b1dfe064401b82d305bb059470a42d3872e05b41cd8eff032200dc167814f1e5e0d3c7db80f71f920d747d4889b04ee3e5c3df8fd903963f82167c39702da0e6c77f8191006e0e947e440378e5e1cec01b98c92856176cc04816b02da0e5c16782d90aa6493c16984cf00da5294a0b83a885b3053c1d242d3a856154c26794a50e72493c2328674859f1cbc39d8037319250ac2ed98090b6e05b48dd81c9059e3da42a9924f281601b43c791b3100a15a426085a6859f05748b7406d8e5e1ce498183c72466))) (q (ReplayFast.packedGroup 6 0xdc1cd86fb00da1d0c1ac81f503c60ec4a728cb112c6202c2ce813f0fea154c1a9840f0c0a190c61141f58df60cec2ed859d2576231446588a30fea2044460863b03e91d0e37d8f5d0e26078c44f85db240a167495d435982e208dc011806d2cad07d619d88c3118a1fec3fa83530f160d52036c6fb067626b41a588cf0fca1fbc3f387f1263622ac4049661118218ec3c54023846e0e5c397873b03ea00dc0b88783004614646f787d70b3a4aec71688c30fce190cadc8be2804705c411b872f0e760e5c01b878302da008c39c8eff06b216742eb98090bb6078c0aa8f5d0aa6493c4a1806c86b31cbc39d839702e200dc11b87832ac638b43a183588f072f9cac5947703c61f942ed920513611d0e35486a124450d669fd886f0d5e53a211bc17103ea0e5c1cd816d006e08dc5e18c390e5e1cec37b86ef06b2176c0f193c131124f5c350874086b305c40fa8397073605b401b82371872167498b8e2d2576232c40886af075d08de11b859d06b24a6c5508c5d02de1d0c93a4359979a29ec7688bd4846f1cbc39d87390bb6078c11b42d382de5df211bc4fb179a29ec5ea816f257e1bdc3cc920510b24c6c3a0837906f61a3436782890ae211943394037a96e5ef4382802302da1cec3978739006e16742eb9809130a0b6477f844b0a9e493c2918236806f0e5c0fa94b72f7a1c1439d87350e5e00dc28c8def1df205642a884472e1e16b43c1965f1172048c1a39461309100de1cb8171054e00dc95486ff29d2230c46287fb0fea0d6419d8a4523f64ca44c082f104220b4ca054359a552230c3f394e9063e51dc57f4037872e07d41d28171296e00dc2db816d07361ce477f815902ca06441ac870f193e2f3453d8bcb02de143c59c8f2b1c1615b40f2814510ba1e3c42488570a6610dc2b247439002200c43088cb0c4b4abc2b6435998622f0c617850f2d4e0d643f28845069a14cc2fa8c3486b3481442c87450e8615ac34686fd08ca3d3461b40238736005c0118e05285616740fa81710c4a0194031839706b205a43dfc1e32f0d18960fa837286b3266c4b2929b138109be1949787134507d638680370b6e05b41cd83970e761cbc77f814f032207d42958def29ee5d1cc1183bf0b5a0d6424e922b082e177c20c8f9308921efc10381630abe46141d480e906ce213c42a802b12864bf43b4826f1d8e5a5c70b426f84de3db21acc72f03ea5d1c2d698231bde0efc098870d29ee527c28c83971dfe053c05b87350e723c0401a9733011a03644a190070752189437189f90b9e61341ac92292f8127e639d872f0bbe058c1b3990b22e11d4e18f8a72859f0ea4bb04293a6924cea0fac3971dfe329c39780b70b3a05b41cd8191029e07d4386834f02e216dc39d8e030bbe0a4c65889f9059e1b941a085511d3e61fc3a949f9803200a409e42cf873605b40b881f50e5e02dc653859d0e760e5c77f8e03052632c42ef8191029e0d3c2db8e151d3e0b3c3a9c39b02ca471cc6a87531eda3a1c7e68f11033242aa3a9c39726be2a8a167c3971dfe0b3c2d6814f0e5e02dc0b687350ea6198432d953b241e5af44fc4e9f945e0cd41a587e50fce481440487451cb71aa41d74e158e5e02dc2ce873b1dfe0b3c1498cb10bbe16b40a7870d0e6a00c429297190aa21d4c70a80b70bce5ffa70ac1650e761cbc2ef81910e72396cb928e149cb70d3c2db872f0c4a3db47438fcd082e42ac0cc8f5b2bb63c4270ad255215a179c20b8f5b246619ca149c6d106820a4a701c1f502e2329c39780b70b3a05b41cd81e3196313ec1d88809100e1e6c90292bb1941329e0b6839b0e5e02dc0fa81710e76176c0f184fb07622024405879b11463284517933a9943306c95f8a8e993f4ccc3f287e7240a20243a283af0d4a5a9a59cc16f257e1e64902931b26b52ade1449848956b19ecbb64a93a90220220fac72f016e07d24f5c4e3155d261616c85528ea71cd429e844b287622e20fac39703ea27843a9867b13b11d4e4a1955e83eb0e5c0fa8b3517ce1bbc64e8239069a1fbc74d41f5872e3bfc167873b0e5e26142ef81f5293e37bcc1185e10bce48aa0fac73507361cec39789850bbe0e5c77f8753059e16b40fa8165029e1c340b6873913e227ac01785252e320d049ca85510bce105c91584f9241e560caed8299156a19ca4f5c73b072e1d4c4c281f507361cbc2ef8eff059e16b44f88165029e1c340b68739027a6354c6991c7003a27ac371953b0bce2ad420b84f9241e560c14c867293d716b42ce816d0e722a4c4f5868d1d7927ae33789eb2d9638aa55ac39706a25c7c17092552cc92a4e2d6859d02da1ce44fc96cb241e38ac7a6868d27f6281e321914e93f31a744f549f18062007c09e49ef8cf619f464149eb85324b9a4c2c16303e923a632d94e28ea705b477f81f50e761cbc39c85d7301250ac16c924f00da154a32ac70d1c2907d61cd83970e6a3bfc0a7865503ea0a4c1a097b90da216b43a94887802e008c09e46d1af821ab6023813c8cab1cec39782070bbe0434be04293a6964d4c96141f5829e1c3428c949f1bde53dc09885e10bd22e820b8c39702e21ab436886490e5e1cd439d839b02da07d4153829306961f943f7931b1156195444389851581195699d92468c930cc419983350c910a4e36886ad02e20e5c32a829306620ccc324d4ad1851) (q (ReplayFast.packedGroup 6 0x5b439788db17de2cf4444863309c632ea46dc72f03d2008c0b6839711b602dc4758c5916ca23b63c18cfa91d707b44758c9116ce0c7caba48eb8dde239633d95e291b73054460cc170b4719ec37595e28a2f1e0c56a41e980da008c1cd872f0b4607a405b8ade83d31cbc1cb839b00da168c46081e927aa2acc571867b31064bea0f4c72f073601b428b85a3118223ac46d8909120e240c563884515a607a457148e1ae6e4eda46dc72f016e168a422c73b0e6a2112460c0b7151d213618f84ef1edd168e397839b004601b428b85a315122a745368adb0f070c7cb0445a38e5e0e6c03685170b46297c545831f0ea719ecb5c45a38e5e0e6c03685170b461bbc3a992230bc319ec57145a38e5e0e5c1cd806d0a2e4f5444486330b46298c19a85e08b470e6c1cb89eb0b4617c62718a9e8bc329bc33d92968b470e6c2718ac5063e13bcc0683af05122034c24875d3079145e53f8ac1111218cc242ca651da6387455e42b18a320ac217bc6fb119d0ac629d98230be26072036c2b105ee4adc32782b105ee0cd4011839b0e761cd42d1848500da145cbfd85e109963e4c94b878307da23f434088f08f072a5c3408a9e87db60a41f283ed02621e0a2f0c51911d623b44268a948a2f0ac417b848526661fb43d085a302da0e6c2f098c30a2d178615885a30736563c17b8335252e19ec5684517ab1e4ccc3f38809253a2b3a242c5a305620bdc19a92972b1e145c242867b1965121615882f726661fbc45587e52636008c0b6839b066a4a5c39d84cb07da3e4cc1484851182178455e8cbb02de0de22f0c6812ba627a465685e70bc1121699987ed0f421f9442c8335252e0e6c37d947f0cf62af465d8cab02de4afc0d085bb090a15ba460cc410d0230ea43ac4ed0d792136c11981d0f7e14ec1df8f0120991b460a786d1005e149409187812e59168e15882f7004605b41cd85a315b633ec324c16f31d1168e33d82b12b320bde2d182b1072e008c17b864918f2193c64a867b290519267c989ef192a190ca4145a385620e5c01182f7190e168c33d8c948b471ba443c875711424a2c42495ed19290bde1cb85a30562008c32482f70ab21c3c5958ef52f290bde1cd839721022aa40f682f68c93168c1cb82b12b1e31aa2f8c3bf2099168e1cb82b10e761cd42d185f10c9255146144649872e0ac439a873b0b4617c44e689c9109a31cc37c947f0c9217bc3df484d8e6a1cec1cb85a3139a2724422c5191e021efe28c98232e9a1c5e1df853a8be327344e485190aba14ec63383d31f260f946348c712e9a1a04ae8962318e63c0461445a38a320e5c1cd82b10e761cd42d188e511c217c42ae853b154a0f4c7c983e5154e2abcba686812ba2588c5588f01152117c647088e50a3204c409c853b252622843f3834b06620ccc548870d27521e0a2d1c2b103da168c17bc2f7076a4dac40486c929c10bdeafa86af03da57d438b88a910ee0bda2d1c1ed072e0ac42ae85f1139e168c7c9830f13a6276434098be8be31cec1cb855d0262008cc1485190a7601540f682b10dd21efc18783b51012202c3f388a306960d3436488790e2617c463d83e50f0656e23dfc73b072e157401198290a3214ec0f682b10dd21cd494e880910161e6c3f388a303460d2c1a680910d9208a4af1871305c217c463d83e52b725d34c0e97a33045168e1cb808d0112250c4e782e11f2608a44e989d90d021f3a158c6e9004605b41cb873b0e6a168c1588be117ae25ac5ef896d03da1efc5ee8519026214ec1e988450aba2f647c983e517b62f8cba686812ba221e43938be510121e8c38483b503464ab4a309430908b07b41d89565101e2f0c43b981d0b3a58da3dfc1ed0ab221d49e642b180461ba43df82b1116215b633d8c1c85631ce439d839b02da008c2d187bf0562211460a8c0f0a1e05bc3748859263640fc2b6932908ca16745e7884d11421e6c43c81a1012212147268c04909b230442695a291831c3ca928962909b103c46d4845982a303c287816f0dd20f4c2998845109a212c42c87a3116640fc2b681a108ca12142ce8091180a23042574963acaa1c5a460d8d30a4a047c91642b18b46008c0b687bf182a05bc4c38bf112621cec28c81310a7604e415887f3101222844b185e1179e0cec4608b0a92c7261c49885e911b73074ae98c1e85631fec42d932906f22f3c36782b125dd1efe2d1816d07361c3c46d8bef03da1efc4b1859d1961258e28c981d179a258c1d8813f1016153c45187091832574c60b47bf8b4605b446d8bef03da008c3df918e91b7167c76885a380460e6c374873b0e6a2a2446d88d70b4615742ac8a81150a04c42658f9307ca2a0c545974d0d0221e43f98f9315060f4c28c813911ae236cae88a8d1e021e0492c8a7b027e0cc437d83548b470e6c0b68a870046168a3ebd2292f9d168e2d18a888f7f30542ac8c0c8f075c7401a85ef29591d0e37c86410e2518160f695028b8f421489682712181168e2cf92bc86b307b416942f78d62171a11bc4ef2a3907d617a941082e316743df403789b211e2011c23702e2008c19d872f0e7600dc0b6839b03ea0d641a587e50fce48143f8931b101247ec99490970dfe13ec3a092a926f20ebc26482f72e510d6660d8a8f02de4ca440088030f42232c65085a3255107d611b817100460cec0b6872f0e76) (ReplayFast.packedGroup 6 0x67464c864919fd0676036816d03d606dc0f4839703da0674163950516d506760ce816f036e07b403681eb072e2cd4a8281e9072e06740b7806d03d62cd4127852b00460d3411c9794833b07a412781b703da01b40b681eb072e06743ce8799251621644d482c7a666324a127c24f058e1cec1cb81eb00da27840db802303d2079c169837c858f1cec01181e703d606dc0f6806d02da07a419a82c71a0a290c5b582d30fc23172169c51905620fb429d42c783d20d640db424f836e07b4036816d03d607a41cb8cf105a632320f5c1b703d2079c1cb873b0e6a1cbc15381eb049e12142f881ed058e12246458b2b016e30bc19987e18e0209542fccb93076112260f481b7049e12141ac85f0858f07b4163850f03da1bbc2fc87ed0fde1f9c3d0884b0e4e20240d1819d138a14cc1da80f10aae01042449475012e25e43b987892816058c0ac81651bed17e6a3b834d016e2c4c11c95b88be312140db839b0e5e1cd439d839703ce07ac0f480b7111218cc3f085f90be229823f0c82914d117e6199850f0fc221142fc89ea908b138c57047e194e21c043f08a6e9053222431984e315a112160db816d07361cbc1cb81e7090a2aac56b8a6b016e2a6c2fcd8110fea202c9534485849e06dc0f6816d0e5e0e5c0f480b709f630c4596831f2aed093e0b6802307361cbc1cb81e703d2093c67e8c8f16ca4ccc3f287f1302202dc62c424f8e5e093c64b80b72e0230cc1a587e5165e1fc4b7f424f8e5e192456e80b7153a4ccc53687e50fe260420dbc1e903ce008c1cb81b718de330c66085e3167e08e431c867b0bf106de0db816d0e5e0e5c0f3806d197e31b465e81e9167a02dc61f870126661f943f8980e836f01b40db824f196e14640f38ccb0e7607a43778cc90c6a61741e9853a849f1cbc39a873b072e01b40f381b703d6093c39787350e760e5c1cd806d03ce06dc24281eb18d605bc65a81e9187a1c0493a87fd0fea603c59d4485958207ac55c41b78a1e0e6c0f481e7072e1cbc0db88290e0a1c7c3198851108a1212428cc73016e30a4638884d86661c043f0484582de0b1c99985bb2d6e1f92414c06d004605b41cd82a7248e2b040b7970d287a577442e41b7854e0e5c0b6806d03d214ac39781b7016e363c92341b7836e3b9411bc91d138907a60f3816d072e1cec39a872f03d207ac11b8bed17de2fd45eb850f016e2f1419d870117e61f8633d9216846f1cbc39a873b072e079c0f481eb004605b43f0823683d707ac44447e18e5e1f8405b8afd16162c2457f81ed02de1fe23f0c72f016e20a20f5c0b70e0a1464265888103d65c3c3f04829863e20a47c187fb0886211460a8bcf02de4ca2422c31f03da0ed440587f517a260446114829863e2f845ee81ed076a2024c03867b17c51f86223904c88871baca014237872e0e6c53e81e7151a07a43978a5f063e02dc53d8db9302107ae382851903d507a6011816d073601b41cb81e917ce2a3c60d816f17ee30840f6823710e6171427784ed1802302c7c98c132cce19ec612423797ce2a3c5fb8c2103da1e6c65041e9804601b40b68c1b0b3e30820f3c06d004605b40f382371842306c2cf806d03ce0e5c11b8be703d205b460d816f17ee008c61081ed2d8e4a1a11bc06d03ce0a9c11b924703d205b465f816f0046331442884428fbf4a449744443854e491c37790fb11620a24b5882dd8d1a612211bc02300da079c0f4839705ba326411b837dabf630e211bc39703ce01b416e89e113ba211411b42dd846e008c036816d03ce07a4bfd8931149e33fc0b797d5108a318211bc02300da05b40f381e9072e08dc64c8c93191a07b416e8809076a0c7c59a42dd8a1e1bbc3f3884710f20d3429985f5193908de99987e50fce4c6c404927502de4a7467f41e783ce0b740f4864911b5079e16e81e900460e5c39782a706fa079c11b88890c66110a11bc88927aa18cc0f686ef0fbe08dc426867b16611f7e59484e318f507ae96481590a9d079e63793d518ce13bc4e389cb0dde31c4322867b09c622cc7bd928f27ce21dc0f381eb05e63df43ef437d85ba1c241cb872f0e3e18cc1be8c7109c62c9a1bec72f0e121c7c31982dd00460e5c1be8443965e138c64a437d8e5e1c2438f863328ea0b740f488db27aa0e5c0f686ef06fa2cc4594867b09de167c94f437d8dde0c7ca818df9101e19ec43b8c7b0aae13bc2f38c890b8a56fc0ac859d2f710b760f4870900460e5c39782dd17c22f5c1be871f0c662bfc5f1831f0dd619ec6fc437d97ae07b49ea8bd9109a2bfa16ec8db03d205bc39793d500460b745fe8be903da1fe405b8bc685bb236c0f4802302da0e6c1cb82dd17e60e5c1cd816d004607a439788db02de0b74c5387f9016e2f4216ec16f0e761cbc16e837d0b461bac55a8b0a86fb1c2438f863328ea1bac5f885570cf613bc5f688790e4e1d5c9f38519099622040ac8c2d1052200c43f83d307f60cc42ff84430fc20df216ec72f02de1cec16e8bf111e22fb41ed859f2d0523c637585190996220444492c902b230b41e9861b0c665d4433d84ef24be3ea4580827127cd0b760b7872f0e121cd447888fd0a32220444492c902b230b4bfa861b2ea23e847d4827305b923f637588fd181e143c1ed92b8920719ec3ab48fdb15a23c60b7872f161607b43fc80b715f91fe63fc932891b7)))) (q (q (ReplayFast.packedGroup 6 0x60520cec2711a2d037e2cf933c81bb095431f902c819f1a243384069863e5622033c16b2651018e9768763323101662b38478804b54ec317401781ba01a4031826f06e201640ce8017127e24d449d867b0cb65b247d94017804a005c06e826f049a06741b880df019e019c031832d11d10ce6270983c833b03741378371123e067452989350ca20c7c194c6f70eb5067648f8329063e0ca406e826f06e2247c0ce899504720ebc404833790fa1f9c4b9419d833a09ba194c0dd04de0dc449f819d8e1601a403385e72419019633d86431c5d0166194892312e2016411c8a0c80b30374137897106e256c41948923069e139437a8a110e86228443e87e706920cdc19c8329124619044b888cd00d2019c032806300b2005c0128a0d049a067484a8e4320be3d0401e83b90c0e1d343c38f1e8deb01a403385e72cc51396319891f01ba09bc4b883712b620ca4491831f205e1b243ad426f865209bc4d18917142a231c06f80cf00ce018c49194d9065a538a137d4d91216221c7c9826e85ef0ccc17b426f81ba037c067806700c60cb4137863329c624d431a837309ca24ea137c0dd1db2018c37a806911ae09bc1e9845b09c21bac48f892927ce0c7cb36891084df1bd4485826f0e96221c46b80df019e0cb4468892a91af262c1998929252d2346137890b0dea03741b984e5125224c446b88ff2d362342498c91f03da24c43a385910bbe13844bd9535127638744c8497b923e220c43e87ef111e51dc35e831f122124ae03380631c3224fca7c892a925319ec33e8a1e9217260c06e890b12520dcc272c65709c924a6187874b123e01a40338063125218cca71845f08c224ec1e984e11b1924a6375831f125624ecb2283d330b9242e48f831f126924161cd89a68e97260c4bd86f501ba247c48286330e961bc432b871d063a0c7c488893b121624d4a3b921f0bc61fac494886d1ff1269e05489658d160baa482c52b00d2018c2308965120a01a403294f30aa5260e03480650aa6167437a94e9123d25ee295888692eb3cb4b4b496589f25b8a3a5c37301b91bd637a891713821d2c4b249179db203723a5d7bd122e18cc27189b88deb24c4a7789c1305226ac2ac908112c909be0b180dc81c31a042f1925a81bb1bd406e893101c2260c137806900ce019403185532a5e16740f1897b120a154474b89ab0df60ccca3b88cf0fda18cc43b846109c2171206ec0dd019e01940318169026e082237ac0690e96608c070874b12ea018c032826f02d21644101806900ca018c7c984cb29ea54e42a983d30dea3f642308633119e0ccc4dc89a72ba226fa4bac26f0b223e4c2659539131625d41e995d113210386031806502d203844ca81e3123e27fcac589c0940707140f9474b80ca018c3a549838a560194031942b02d2221c10197f68e971d2c0b446078c12181c9fd426faa5e27fc0f1826f123d1d2e101888684df50ac2ce826e81c3019c03280e11d2e260cb0796f881c31d2c07088ad118f18cc48f8329141a19ec50195a1118e1d74b7986b6940701a4033868d0d1e56ec508474babce038648f88ad0cae037c06e83ab01c21a7c067832d083201a40338063224645cc8b48e6d216e0c7c18b83210e95139603480670e0613924ffc0672e965be2306c5e30c1927ee7f286e12659247e48f806900ca50aca9d859d29e62b3cbc149e384fa394248fc9e300d20194a15953b0b3a2b3c50197bd0e8e4f54319891f13fe4a8c4fd4acf959e565c4ff4acf80d2019c725959b0c664e8a560c5e30c6a17da55cc2a307292ac614f934107261b8c19e81df264e4462554c6eb2b092a9e37186df0dca18bc9049056954b13bc2768c7695470cec19a8bce953b120444c4a97808e01f254ad61931092a4635386b322c92a3e045956095032fec60883d7180d29f66d98a07940e45348a7864716a129ee681859f1a1129ce26a983294db0aa476a4a6380460baa527c4870082106c1dc941530ce0f824d4c9a90289290e0e19022944f02040438ec48aef15dc26b8c5293f3209cbcc49ef872e0e3a4f5c4b7090213c49a7809693d35a2cb9049e1832e54024eec59d13ba16ec79b49dd9f0a16f479a49d98dce273e29489ce93a709043c049cf8a4e00d24e6d1a10d5644b24e4d4f10aa5271e3459936936304fc0e1983103963e624d4c4c732110fb69db80e707d9266e09291c685b316243a38521296e1c142d482d90a9d261e1b68eb6930b64b426c91189303013c126496d8d1217bc14e867092d70e5c14f93e292c71bbc4d9491d889e63e430d80331f5a034c1344909a49e5b8247ec08d144d23c6041939691b7075c1c498c69103109c967485181a20394284419d8bc608e40ce48459052132c39b85190de619d4a3096912e9920a62f685ef2e991f8637991468c9347fc90395a08c7318e482385b923e918e62dd91f48bf71c24382865a8be347c435491588bc30e94b279156891349a4a054485810a0bbc98543ed822614221bed16706950d663058bb085a754849ce9792858f4cfc143424fa78228c20f5c6df0dc618b20f4c1e919da1a145e041e98d061a045d641e78472191c69041b78cfa22c20cec6390bf505b63238e1c80db0a742f78226804707ac1cd806d0046079c57281e902da2b8c53986391c3905b60f5839b00da1784011c02300da05b40f581e9072e) (q (ReplayFast.packedGroup 6 0x2dea79bc09d01d13bf60768efc991b1c246464ef98dfa3be279ac0ed2a353bae26b8eea9dcb10647724ed581fa3b52457c0f5115d31e64d28c788e9717ac3a548cd83ae2332560c67b1581245e1cb89169e5f16bcc67446f8b1a11ba513c083144d3cae1c5964c9e3f3fc43384f158dd61d5a788c05b25b13c0e3829432871b0e0c1c64b2b81122caa77fc6472b013bf60208f149df70724bdb4bd58a422f5277cc64723b93bc61879940896b071425a4eeb879a641212dc27304b53b9621f98709dbb1a24c524ed98b1a610a76ac4b91df5073e08881ce9da75944bd34adfaca22b7a768c41307a13b2e9d48ec780aa0fda762c6e7275214dc1f84a91863a0eba2f8ca910be13af63288b209d3f1cac39782e2865f0b541974e9995e20c7459d4e878a4257a2728cc5f18aa563c5e84e4d82ae154a725d3a12fcd390e08f81689c63075c9934cc39022578265ad32f2b5630d20c4c189196a160c372973c996b06242c24aa78db22a9a31bc70f198618dc65a497bacea25ea012c709081e009270ac6852b99335666a82e2884b1c3c2124e0b9162481495485bb27ad1f8634587e09c0b16bcba34e03aef2230a6fcc6f70e81061e4e781871fe937de2f4862c9b7362e45734d8fa8d2363a292c0a1095d0546292815099171cac6454b618ca218ec5b08b6e9b1f09a417e82e29a43034c07385069a0b51a4c9941518e1a0542678c1d72801337eb4a92b099ab57941734ccd81aa03941044c7998f24322099c3e50265332e14f949a998b0cf49a696649987156466197ca96c315645b04cc38c822d7a65accb516d932fe5c28bb32b1e2ef265bd75f31b532d63208d0682ff14840bf4cb182d204d403e4ca78a36162cc204ca1b03200d264fc30f191d32661cf83a101d1325e01182e89927165c649853b07ce2f62649c51d17b1323e171898105cd3236370853d0c55322e39b85de990f527c1f98dee98df146c6374c3d83be03a24c1c6430e1e5ffc3878c3d140e053c4a186330f02103c37095a32cc616bc2d6826501d2260c03d966e98fb0f8c2544c7987ca2f620a3c341028d31de7e8932e8c9321e491188c30c9131ce131966298df1bcc7754c678d1a1c5261ec70f140e30f438797ff081e608a61ecc67187a31ae3288b6c98d319445374c678ca22d7a61ec70f2b1e28ba619c3972e8924ae2918bb0921311dcc9644258b4224ac61984250c8630cc6518bff18760ccc31986e9121130ee35786a12c8530ce6198c3999464ceca3988ab0d1a1a3c4088cdb075e5dd418e8ba29257312c4958a4898575d9c2cf816f32892f1e28796b526652e962d48aac956f164c2ef454d8aa61534209893c92770e6c3c5c0a90b3606f22d0c78b0b4233746268c7d0dd619ec55b8ac71276335445889ada40a4c6c954859d135a4ca255bc1370f151fe6bc387f90b3a26b60b590f8927f167cbc3493b82de50d23c5ccd10b4233746268c7d180219ec19d872730961fbc401868d0d1e0d248fd8cdf156e2e922d0c93b185624fc19d8bc70b4218ec3259477135a1f943f8931b0f152f1e49d8a49185524fe49f8bc698571bdc6258bff0676564c94b86a1256d1e2e3c59660927731ec615893b186719ec7184a498cf6557a324c6a90e81173619d86f70c9247fcab288a1113e22ac52481c50ff61fc440884c923f60d4c1d780fb0b99242637f887926321fcc461859d06a60d543a08253027e1a344844c318d361a740744c2f8076388a616c6eb1f75304e34387e08ba7034c2e94c0d81a64902605c67d0cf633325fdcbfb1816120423e8f02981745dc2438f048c0f181ca6b847d090e37c25fdcf072316120c8bc4be5847e34825efc64720f12e965d28c00926b0e6c49a4bdda77a0b8a14ac295299124ee49d8c7c974b08fc5d2484592620eba00bc017108923f600b88fc951f005c54749d9802e27624e7c017139d27a600b89e893a7005c4e94829802e20a23dfc0170f7d2f6e00b92ac97b3005cba647f7802e1fda2f0c0170bc1280600b8a0097ab005c7654bc3802e3a621c6c0170719090600b82408bd3005c2f44bb1802e43725d6c01722fd2ce600b97ac86a3005c1a84b2d802e512a595c01731512c9e00b971095cb005cabc4599802e166256fc0172cb92b7600b976895af005c8b54ad3802e5d72567c0172b3d2ac600b97328267005c0994a53802e5b2a50fc0172e39285600b96f489e7005c2794a11802e593a506c0172c7927fe00b90de9383005ca5249bf802e51224dcc01727e526ae00b9438934f005ca2649a3802e3ff2102c0170409265600b90ac9323005c872498b802e4ed2074c01701d1260e00b920e806b005c01a497b802e48024b9c2ad2231138e32384e292e30ebc144830f293524fe33d95989277190c63d49358d1602a41744931863e2d32495c643189924a68ed91cd0ad23f52491d31b036d247e1cb8ab0922f0a7cb13992c91bf005c1cc818511be11dcb29490b92160e2cbe2491189be4f0a485c68708e664ac33985e70ea9188e996942f0dc21634239992b0c46160a47fc017139e5ebc01a48e98dce0ab600b82ac91af04fc556451f802e0224c6a80350a3e23461f39776919b0e2c0c848c7802e1a244b5829f325a19cc371927306a1221e08795548e97098cb6c46f582264e62303d14b1bd913961dc83de80cb1bdc032426f8dca) (ReplayFast.packedGroup 6 0xa6414e93b702420cb4a4394bf09654b5e9b1967e92230e6496586e1122123fe2c796a511fd4b3e56b8bdaa59b043496052cb88e65b7a488c59b08e63f94a1781850312244256bc0332ae527ee4fd8ad691bf04ec46f528d89fe3f94401868d25194afe1cb829f1cc664f44688089014e284456f903716553d861a682291ec1240e3758902a5770a7c83349fb85462b7a292c59d13f5061e2f386870b1a188c958847308de0db40a0992b053a00d40c38c3109e6149214bc29701d14ae640993fca563029c1f594a0a4131a34bba4917af664824a4e462388e664b448b86e10c454abe7f2932d0d1a5b92956c29f2eea1a7483352a587b614ba75ec29f0765320e75e864b180e192c75e8cab254a313c4c1933b2536320c455881111421f9c1a6969d1ec22eaa952d66d18760bda951c65116cd2ebe1a18baea5375204450529184aa308a946c8cb2b414a1e3288b309d7b19f432592472abe4a1cb368ebca50f18cc3748bd10df662543278bff2287450c868527980460e727cbc3dd0a650aee14482ba9ec34acc7314f15869a17d4ae7475b861e1d6a325c64b1306292277ac5e7164d2c661ee8f148c973e5c58c864b1dea1bec38988a10fce3d843748fe310f13bd677a8bc8a41f159c9194f978d022c64325955e9633190c7cb8b190df6552c5824f978c863e5a824c303309140ce34491b09f772a1c8648a849e2b1ba478a86c51f750ae615c81a29fc719ec33e8c069e571bc48194baf8bde2eba775c58f2091061e00d818682a300c40a8488184ee2202485c6e11dd523462f68fe28a3b14744684385870a3caa28fc04d0a3d061e06b818691ff483c47f46239216188a440c4b91101079e33d81e68c73167431c438d81160e3293ac0f729bd2cae0828b2aa4d319ec3e752618ab61c4292dc333066a2c4a92cd92d130a11e2924c6812c19491e4c1955ea483190c3288af6a45b4cecb0588a0a45735cc6c382731a55485ec5783cea41f022c0478582a3eb47d46c749eb81e627aa904c68d2efd481e07392ca86df098c1b74ba18dc22e82445c88b006a1b942098554a4031ba4c60425f84be3f224ccd8330cdd1c464cc95370e2147feb5a947690eb19f443a4ba98cfa19fc5d451f9a10a39dc13e912ca3ef626c5be51f5a8d2097c5ee51dd8cfa5db2297c55b0a5d476e1388a449e3f0a7478f4edb811a3b6a8ecc6112a753b6e4a180891db547360b084608c1f023404480cd01b2183a76dcedb29c65e72690cd21276d3e7e98881f4816302c47cf85dea38b059cbeb51bb927a532433951b3a40656442a7517fa4e6063a8bbc64717810cbe027832ea2d719f46734b598cfa2d628b3c27106a5459633f867b15ed03861ee80e0a05f342457181ed1991116622c845f099a40ba8aaccf507ba33a25dec67b1779453e33f9686a297294c92850ad853e42b28a3c30f2ba943f618690fca2871a3445f511b8dd64f92888c6710ce617b423c4edd9dba0134c9e510f8076648287ed5ad2ea6160287dc4df1d6d439633d90e489ff4ca427f91faa1cb19fc5c84bbd8cfe2ef286fc67f0cf62e6a86ec6810e4d43462f3966a89ff0a240b584fe994f587c65350cf9a1231946648ae31a06167c9cf50b18dd6616a856c39520be64fa855d3d71949425643c87271012200caf05067871e0eac82fc38f03ae0e5282ec93d2b4d415e05380349c3f19fc70f46638bde198a720ce410bb54146666958c8cc70ab4331808d1d1d4126a4689cf0b0140f60c2858f0a4e11dc2c2503781ce56da819c5232aad40be0868506a05b0aac8674fed81a6035434f4663855a19a433180d91fd94046c2c98572ab52e9e80886810d062e9a815c67d0ec14096c5182e2a0232ecc3428ce09f831a1c6ff8fc10cdd400e204854a96a347e45a84fff89f21a1c9254ffd8cfa19ec6764ff58e8e1c827f8d00320561aac8114fed8bda3a3c930869e9fc711c46ff4fe189ae19ca7eac3e50812117a739c4751ce53a8e33f867d0cf62eaa145c28b0aa1321e6f783bf190d3a4e2d994589c83134428248bb84e643aa20fc5691d450e8e7498e41088210d421d8e8c8657107c1d188bb065524ae2f3888b911624ac01a4fcd8bce56fa749ce411d2610dc2178eaa9d273a4c21e91d29d5f00c41fa4b5789de13ac5ab4e419c823f3421884331d5d3f36753843923dd2d4666784ed19b11756aaf8b508b9317242ea4fa19f9a391a20dc41b0b41246648c8fa09fa3641c9c680ed1e0d17568c185d51ced1ed63da94549f9b42ec21390be9f9364a43384fc1860e0a927dcce8f246a64a42f692609f6f0dfc2d04e8f8ce219cc04782ac9c8347648e7843f1d1d278e4f194fd1c8209dc83b49e3a162278c82e4fb380aa0fd27d6d0531dbe0abc8524fa981ea07e2195c3a3065525ee37086dd12f5106ea8a841b2a5a39d22e4c5c91cea108c73845c9885617222f8c5f123ee458c35591ee9f433e848bd441baa1e106c7374fa19cee10848c14f998f860a1a2fbc6ed107221b41ed85f70d96267a5d2c70d029e2e927cbc6812abd3e2e2ad908089fb4b5c05584fd0bbd3e0eafc8c549e2b1c4c4518f149efb1674b004f7b811a02241744f7581f201ba7b7d4b51c7a0baa7b6c6a52abd3da6029936c9ec308e4ad54f5b91162ec27abc905110e24d27a9c25517e93d06a768ab12e2d3cfeb0398cd046a))) (q (ReplayFast.packedGroup 6 0x24c85282a71ed10c8e3b287710ec63ddc85c811321520bcc0868e4700b6041c76f8039010204447f980eb064620ac85b81c31e8a049c3b58483217a15ecbc78195032e3cd41c590a48ed7025c04a82ab032e5144852432381a2034c06684c7098642ec85e94bd0af6294c93841e58ed61f8c3b287710ece42a41798e4700b6536c8298dfd277e0acc241819703320c8c85e8fa303ca0484a6195010992430a7bbc11321520bcc0868e4700b6041c76f8039010204447f980eb1af63ddc85d84c7218210acc3e87630eca1dac40e882b0ee21f8c0e281c10386430c7d18f452556414c9df82b303ca536c19152ab824e03342a3853f07fe0edc5ed4f77888a03541df926b022642a4179810d1c8e041c76f8039010204447f98d7b255615147a28f77098642f424892250b5214027bbc1c3077e03ac0668f111eee536c08b8f6f27194aae0868e4702223fcc860811321520bcc02d81071dbe020407580d1218616ec26481c5223a032c0cb81990ace46cc7d149db8dd6276a15dc7d5057619c227fd2ab09fd2eb6380868f2c91262e05494a1262211cc3458fe512da19cc37086e30daa1b6c14c97c513162eb499253b3830a0a7c9d94e2d930638b2988c1830a525f128a3c68907360baca0680a32621342e124832720f1262e2cd9717131615fa613c1ed10221e8c1da91472b0d2dde6858b77184d4ece48f93b2a3bf477c8f5867292e34ccc3f287e7263620244b88f7ea55b0e6ca06525195260ec41d781e3061e1e2c482816b3025483637695dea1033fb491a8cd489e71a2c27992511e81416637f963896ef138c5bb4c3b93062c8461d945c8b9b065c2e69081161917362e68b310e1e156c5a6920d16e65ffc82c520d8e12103c9068b2113060cf4c1095a32abe17749a09164a41b179c374834f3172483457b83972eea4ab4ca48aa68b9b1c3c3748f6d31722c8457b833b2f6a2dcc2e685e70ab62d34384840f241a094c181835330921674ca494589edb260c823933b115620447b683aea8b32dd4a2c955f28bb51ac3549200a8b32dd437b9459075e5924405868d1146418cbff8712a8b330ec352947297d32fa459b84e319455136875915904ee3a9aa25c6170616517aa24c57b2f7530f62688c3ca6f31bac9bc46f997e20c745c1460d8df21834ae9517d856e10148be8609217150f60cc8f0aa86b6014a1a98032c5e2e22a1cc33506762bf2a1acb7530062f02a19c7272bfa38ba94cd29926650d4e37f83532e164aa2a18c8470fce3c54c03542f95ae4962a15c23918ed505e18f9508a823403ca0854138dd61bbc5ff436f8dca1b741b7541196820c6c5cd41b383660e72a01c397053e44a2a00c0f500e92966178827114b14ffe3b99309311650529d4c11f27522f6a9fec72b32754fee31988ac87ab08341ea827130d54eb679f98cd17e608c45cd52cd8aa2154c2909270a5970ba417582fb85f64582488c72f0e560c9c9bd882105d11dde29e88b886570e8c3bb832a8313062448848fda6821b8cc9647bb8d9a5dac3dd41898732163c3438473259650bc0c486d70dc248bc47e4c77863e31da712c2351649193628c977707a63e4c6848cd916e2193433d8c21047238927b7c5430a7a495a6a9d3f32da2436a16fc04f28ba607c16f922e9a0b228444f885b240a245a078c0f10909097ea34825f1a09127624e8661093a281c80f449d915a52dc5a68d5316961c143908b370e561cb439793fb27fa19ec23d82a7093a4ffc533813501524eb403e92cd1f023dba9ffcb371aa2578a24ec927026e12745338b032bf62c5a9fecb37064e2bb418e9000a7f72d2c5a3850109da40629f9c4b708fa22d2790c38925c939e697e881d098a39e47904495892612529a8d41305fe4d429f2c2d7064d221e44385d8a727039c9c953c1ae9253425a7cb37049e2d3a757c01b1d5d11e61e78478a76b1c1c7fa53ad9c4247dc76653a389be4eb2827d0bb098a430a823c98328e5403e18f831d15ed40368079047209e1aac806539daf4214029ccc4d70b694d0e4d182eaa543167c95089c4893b1efc24e4a13942631e428d801d1beb495c9a147f79bea1fda0a3c70d028d380e7018740a72f1634239977089d313a494f52838b3e4a0a158c7bf05614e3602b8034a707167c66953818dde2c329bcc6ed0dde30427dcd7371f7124262f6890921594dae344847721f623fa9b3c2291ead323631997ff191a281a9add75f0aa10b3e99c80db01b2035c047808b016e1cb439793c3316a0b3a4cfc99f0d9630b25c3d62d170d1efe28c8f010f7d4d4ebd88500996f1c1c3788cb706cd4d3e0d382e6a69b0f6c60140e18dd603829a5d4892cf94d2619e90e6a6875184812532d872e42b27f7cfef21393ffe343932d08e643ea316cc310c593a5e0a7878113a6098c74b41a389f2164c34384a91ffe1194048921b1efa068a99fc68d1e994cae61893ee965b3a3c33a84d916591396c3384e4a62f1a2c16b8c82a6230a7447f4c8d829e103c3c095a30a425d7c8ef8c8ca6070a6cc1353019f26165c15852f18cf61af24e3c0a707d6271a973d395238d1fde1d4975e8b331fdc2048654826704cc2cc52e380960fd296dc59b014a55a296cc5e7186259aa928c59b014a559a47ec68724a219bc6ff809f11f943ee87d866e9eaf02a41cd86870b363d5c49a8905037a) (q (ReplayFast.packedGroup 6 0x34408081091dbe3fcc2df81752172121c0fb819703323e8c14a993f064742f42b384b72572436a0fbc1011dbe063485f81752172121c86081091fe616fc21d80eb22261dd43bc87ab108613c406387c882eb05d485d810b21520a3c0c690bf01aa35ec1df84490eee0c8a0bac1011dbe02040848ff3021642a4860828f031a42fc07580cd1af627ac85c804b1fda11ec24090bd078215dcbf794490ace3e8c0cc81c103ee05d408b811911d2151c7a241f7897201842df92f70f224eac3d2831703ed3fb60c690bf097204247f990c1051e10ec76a883f107a4c244168771280e1a560808edf02123fcc07580d1012a1a540cb81990ace3da6c9f8fa293d704247f981011dbe063485f848731f63b5244ccfa30fc75fc485e469581d6034404a952128f118760808e47217610ec075803d00de1d8c0c690bf103a5b4a147c18d217e430c188828e86471acc86243118b724302147c18d217e430c25d843b064642ec30e8edf1ed23fcc084810f1c8e42a401c8013217a1204a2089eb06225072009c1091c8e043c8548695031a42fc25d843b01d6004c278883d0ee2399c44c4013821e42a40848e47031a42fc25d843b090e19ac85c90a5002603c63f187cc80270aac1778061051e43a4105801320a62ce480280f10392072c7d181271e893da60408061031a42fc25d843b01d6071488784b5261620ec7f684f11c8e11ec2408487021642f485c90a900961acc86284551ed1443e34a818d217e12ec21d910f1c8e042c85482ef214a4dbc41f930926214dbe21d818d217e03ac27884811eed443e0e2818d217e12ec21d80eb01aa3fb441f886909e211ec2408487217a42e4c8a94c49fdb10ec3f1c7672d2d1a56863945d2152042c08780610d2a391c7f98081031a42fc21d84b50ec65a5a30ec3232176430c30e90bd0202391c0c690bf21863fb43f190b89fdb4fcc41e882d2dd51f8e85e83bd02063fcc0e28105215201840c690bf097610ec07587e3214a401424247e380a242f40828101031a42fc3f1936f1c8e536c88790528fc70ef40c690bf097610eca86461d82063fcc0e28105215201840c690bf097603ac30e8767090a1aac3f1461d82063fcc0e28105215201840c690bf097603ac35590c70cd642942428fed261218727f6c1031fe60404723843b119b0024c3e461d8876063485f84bb07fd0c8e7f690c329020c8c85e861d1c8e042c85482f305de1f8e3f190c68c3b0c8c85e80c5031a42fc25d843b01d618743b1876d10ca210cc8b461d88765a5a191c18d217e12ec21d9467107e20f43b3882d0ee21874854810502160c8c76f461d8876063485f8d7b05e60bbc85b90c7214a522476f84811bfa414c10b88cd2172597c02b94570c3a391a466d0db2226159c2b48197119a3e8a30ec0d5019a0efc2248035082e49ac30e9706a8af515cb3f54898876040472394892dda4312a44d0c7031a42fcb2f96eb2171519e21d818d217e03ac278848108fa3b7c85c810521520bcca33548180f63fb676f81050ed642a2505c05b107e20ec3b384b5000601ba3b5c18d217e1aac35990c7218a18547f6407b831a42fc86184bb087603ac040807b1e8a01740e58a0a80f7063485f90c3097610ec07580d501a6033403d8ff30212640472390a900b600e4a4088f11f4642dc3b5941d090e42e435594678d66431cb2f90c48ed7049c7238039215210ec0c690bf01d6515cb4b87650ee21dac3559466a90300e421d818d217e03ac3b1883b00e213c4355945728cf121c863965f21715106723803900b642a40c690bf097610ec07580d3090227ac278941d054e0aac41d94db214a23c4a208fa3071642da03dd0c3038a02040c690bf097610ec075807b141720ac065883b0ace13c423d848128cd01ee0f1843b031a016c723807b0bb2282a21dc18d217e430421e842f084610ec72390b921764314085965f215251fe35590c6a8f30a5485e546f821651ae35990a8a8cf48cc85e545d831a1aac85f4f898d5642a27b4c3c107e507967c48dfc831b03ac0898107021a3b7c723803903ca431c0c6806f16fa3da4b98418d83ca431c0868e47031a3da486052ab877e3eca7bcd4511f453da621b8441085642e4862965f217506363b1881d2646079486381071dbe04447f98d7b031a031406381c50382070c86190b71f463d140138e5731da0dd4852913d20a64aac2a290ba852b065c0cc8fa302423de20c6c18d05293d1e4bc8e6785561f8e33590a4831b1d943b8876326460794863810d1c8e04447f981071dbe044c85480d10cd642941778f350556065c0cc82911f460dd4721818c852b1d943b881071dbe044c85490bd30ee42ec14a84452172120c7a38dfd054e0aac8298f6921490a5685e9877217607948638d7b0fc600c4091812505291f8e85e87690f561d943b881e5218e043472381111fe6041c76f8113215203443f1945d0b6e551ca838fa3032e399a3f1d4572cbe1f8c85c545d821a04448608ff302d22d2c2a294598b76430a9c6d0a31f454c46bc98f778cd642f23f1c31b1e8d07960f290c086475a5c72341e59eee42e408990a905e60434723805b020e3b7c01c808102223fcc075843730fa1d8c0f290c30992071441541e581d6044c08681071dbe04447f98f772172391c01c843730fa07943b2877121520c8c7d181991e6a) (ReplayFast.packedGroup 6 0x3e4c45691851dbe0f7c2048bd9090a21543b496971c8e11240b090c91fe616fc1c244859af6157c2b185b919063dbc86143df915a1464862846102ae1e04bff43859d7648cc5fd8ce90c96339a01fc03f0a020e1424290bd083242e41dd852b0996128c76f804109060f7c40a881b103a1db4bc99697217614fe2268e46890b00fc21dc01308510e1601f8013070a10a62668506870b0e142298e47083200fc0098d412176430429590bd0852430c268850688530ef4ad283071fe60fa69fc8ede870b140401fc013007e42ec26783e92a990c4615991f685df0eec1ef403faa9a430425084911dbe42f401f8157062100fe24890bd097e128476f83851fe60184860847b0a563d1421d8429218a3fcc7a281c301de004c098813702d24f4c71e9053215200fc6fe82b30ee61edc3c482ef281642dc7bc90a488770ef4ad2979305a6430c411856709a216d493381d9070f502c7d14385a182553425084911dbe42f40b083119c8e0c1e21582a5877a12fca869696851f05847f94223860e42920c6c481246d04a623d83ee820b26dc96740f1ada642ea062c4bd0976431c56e90c280f712042784013818a3b7c0808e4700b604148548129218601ec7f981c5031a42fc2de8013097603c421d80eb01a20a3c8528223059a536ca0087630ed242dc3d58f2103f23e8c18b88f0851f016c0e285bd09765cfc24287ab0ece07e418f9400844703c40698223054a0e1c85b40c58252430c03d8ff3038a063485f85bd097610ec07580c509e221043d581f300f63fcc00980d1032e06647b440c5831a42fc24390b90026063485f80d508f61204a6290bc80f7004c09490c301e2549c7d181c900f6031410c824c818b034406980d513463b7c04081091c8e00e408790a9031a42fc09490c3097610eca6d90532cfe3f44159876505e60bbc3b890c7214a2a747bb407b821e42a406880d301aa268c76f81091c8e10ec0c690bf00a60154a6d9053217259fc15993631149004e09480f10dca063485f8567002601ec7d185810e6e1cec2c680c51dbe06647f98109021e42a4147805300aa536c82982eb21720acc2438aee851f03c42b3801300f6048c09490f924fd031609480f10ace01ec87c8013032e048cc6a407b8026065c07888db216d004e0c690bf0252430c188828f1fe6043c08483851dbe04a4861853f018a01eca2090bb002642f229fc0eb031a42fc21d8129218612ec1c28edf051e3fcc0848e47021e42a42d3803910d2219c3b387712cfe0c6c049428f831a42fc09490c3097603ac1474499890e5aec8894385831a42fc09490c3097603ac0818ff3051f16f40e285a7100a1eb40f941f782323d12094c18d217e04a485c81f71c8e5dcc3b1881d25fa5b4c85d85451e8a0a3c85b4363aa4e159c2bd90db217907de09490b90876063485f80eb0216040408481f721523b7c7f990bb0a8a43047a285bf0d56431c02383630ee61dd43c488530f56502c2af994d1f4614ac0cb954886c703c436f818d217e35ec88988a5032e06641558fa3214a0e1487941f7825242e40808edf0082063485f84872da6207c41687710d2904a60c690bf0252031c25e84b9096e431c85d90bd2cbe151486290c11e8a07dc0c6946f217d07de862818d217e035406980cd03ee3fcc4df946a83ef391c0c690bf0b7e07dc3b1876925fa1eac0a1940b2a0e045c4f08fa283ef391c21d969728023b7c082971a8253430485b812901e21b7c37280cd0096055c2a883bf1422287c96a4129a16e03c421d818d217e391c0fb8ff30b7e12647a283630252151485d80550efe1eac42a855f0a5614fc0e08fa307124b5229fd27f0f9112660c690bf03ee3fcc2df843b01d635e40e1828f0f1e1e2493388430f521da427881f923ba5002147c1f71fe603c49bf940b069e4f6c7d141f781e210ec06a80d101a6268c76f96970ec64bf40fb8f4528163e8c1c495ac83ef03c41b18e9482eb16fcbbd40f1831a42fc147817501e242da0bacd7b097a12e425b90c7217642f429e8543296503c60788edf03ee42e402890c102ea391c0818ff3031a42fc2df810521520a3c21d80eb1af61264c3e876d0d561acc42190c7218a13c43aa847b28b6161a24cc1f7217203c476f81031fe605d4723828f031a42fc0668d7b000a00ec8298499218e15dc85d88af1e8a151c29f93a88aef07dc85c80f11dbe040c7f9810502ea391c147843b01d61514b2f8f452e3650a224cc0f11dbe063485f81051f1107de0788edf020a42a43b5861c81e3126485c80f1019a035414780d303ee3fcc4df90a902ea391c21d818d217e5a5c4bc87630556204c85286ab218e19acb7590bc893303c406680d5051e034c0fb8ff3137e42a40ba8e47087625e415382b30556414c852805726d90a4625b90bc81e3033406a828f01a607dc7f989bf2152063485f947f08f60a3c0c690bf090242f424390b92fde15dc24c80cd01aa034c0fb8ff3137e42a40ba8e47087619ac85282ef05561de407882908ef30dd487e90b683ef05d4723803921820a3c21d818d217e16fcc3e87650ed21db43b887ab1086551c7d181f721721de423d84810fc51de621d818d217e03ac068809509e212dca3c41f782ea391c8608039087661f43b688430eca1dc40c690bf0b7e0a3c068911327e651e20bad0c1051e10ec0c690bf01d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40e38fa3034a5522272c4811dbd12660ba90c303a60c8c85c90bf028e004c223844909b64314723894301f203a417684e48003430485f814708320004008876309323dd4723449982c201ee19190b9218242fc0a38ff300f6112422a8157217643147a2800b05da1acc14ad1612151004640e92fd07fe004498f407ba17e3fcc07e817521860c8c85c81470832391c24c85431dbe5a5c25a81690eda07744218295217a12dc03d454381fa004c8c2847b093642f425b84f1107e20f43b3882d30fa11a600484688933391c85f8ff302ea430c19190b92182051c20c8197096a3b7c0d58fa303821f243d487890932121225ac0fd00725a5c3b287690ee21eac04a94272a8e11ec44c4499832e391c0ba90c3218242fc0d58fa303821f243d585450efe42ea0bac3232172430485f814702ea065c24c8f4502ae391c2a184b51fe5150e24c864a896b16e420c81c52f223a943d487ab10a61dfc2b290bb0ca21a5224cc175032e42fc25d90c10b720c8c85c81470832072c24c8e47096a4bf42d3931f1fe600149754499827e167419190b90932051a0bad0bf097643042dc859d064642e40a381751fe605547a285a7096a126472344b5883212d42a190bb0d2b111c86245a783964bf4432940b0b4e3e8c2b395268a8703e42dc8763109e01d43288564896b03e40e580011cf247920bac3232172051c0ba81e30b3a05a424cc4490aa505d60e290bf01fa12ec86085b9064642e40a384190026055c723805b093213c423d8fe91dbe020401c969702ea1d8c2a184b48933071407e883f1082282c3b387ab2d2e01d4bfc8fa91dbe0c4c829931321510c8e86090bf028e106419190c30b7212ec3bc8ff309323d140ab8e472ee64c843b681971086187445a4499838a03f425d85b90d2a169c2b384991f460464a0593dd0f1e065c421861d09e112660908499031e075c85b4499832e06ac24c8ede8d2b03f4435880510821eb4278869532991de685f8323218612ec86085b902aa3d143bc81cb1f46549c2b385a702c221a472387672ee51de685f81551e8a502c93387692ee60d8e0b08e4686470c8c7f98161028e0f4c1918ff30ef23d1485f8e472ee61d8c97e881306c60e1a191c3d3028e0c8c7a2877982ae6232191d0bf218216fc07e814708321e1c30e87791f4604840ec95010646063a3bcd0bf028e1de472390c10b7e106401f940b09121e3c85d8857089e103c2b28b6121891e1e0e190bf2182065c3e487a70ee2444c76f81ab13da3e8a3bcc13f03c61dae03581688d2b065c30e448989125b4a30ec01308f6121c8c28ede8a8f4d1c71a454385da0c5c19690a8828f051c1f8c661140e43120a3c3f10e1e43040a390b90026491485f842f0c3a391cbb987630ed2207497e88552da6159485d85bf0a8a3fcc7a281d3281608240d28fa287e31c3c00994750e0a1cac396872f07e2128e54b8e4687e3430c86081472172004c6bd803d086e0fc47f984a30b7242fc9a98851009a06c499a44a3a182430c0a390b9007a10dc1f88ff30aca05544278f45155a4bf42a143f18b7650b4c3e42efaa923e8a0a3c14705de42ec01f90c10946391c21583f108f6140c85f84b90a8e3fcc34a88270eda5a5cc6c8ede8d2b0bbc85d803f07fe0edc7d9464b82aa3d122a3c4b908563b5441f93090ece23341ff45038942124476f830721790fc617790bb085600fc00983f1078242f418397931dbe208c9fc8fe903561eac7f981971f465e440e090c30f92140c85f44a380aa004c03e4385a5ea5e4a0a3c2ef217600fc092811f024249f47a28fa308f6051ca0587870f1e499c3b888432182154c2a8859d0e0a311ca9283851c8e05847f98ed5217e128476f973b2d550e163b4842b0efe5a5c85f84a11dbd0bbe02a803f27d1066e2b98168807f14ac01f90bf21820bbc2518f450b66192c72380f9070a04dc0b48bfd1586078c2af884f10aa4bf43b4940b2d2e5fe4aa9819a870b0e1485d8547077e14dc01f90bf0c96391c07c90c105de128c7a285b31af616fc2dc8ff32186136c826926b0d2a3e8ca0592670ed25a5cbfc8edf20a602247b78bd88d2b015404581a50242283487945478c96391c01f90bf21820bbc2518f450b6614ac85c90c92ee61d8c97e86950b7e151a34ad7e92ee5192e177861d80262a5a2d9c013085e10f485c85878ae6391a2bbc1571c8d128e0ab8e47218200fc85f843d01f20e1485d82ef0a56151486185b90abe05540a7885310aa2ff47f98c490f521da40e294012ff2505c7d44385a18200fc85f838509461464860803f217e108c1fd82ef1e8a154c2a8859d0e1a158c72381611fe616fc5fe8c4906660d4a2b1c77f115e499c2a3cff30a87502ca938fa28947430401f90bf09720fec00989a509463d142a985b30b6203a4176800b1fe6058472380f909cb547c7d181a52a81128e860803f217e0e161c285bf07bf05547f94385a18200fc85f84230a56157c0ab88550efe391a177c137007e0e1417790bb1f26106486090bf0a56004c8c28edf07be42e41f284551c8e1dfc183926710aa42f42af85bf0b723fcc86194491f460554242d40b1e890f7eb698041090e1392177cf93083242fc2958013089e111c72390b92192591401e9773246646143b290bd17f6205c17743858832430401f90bf0a56004c8628943026e) (q (ReplayFast.packedGroup 6 0xfc76f81b11fe606ac7d181c10106065c00085b7217e03f40f987a90f5a1d9c421807b2176018425c911d018e391c7d094012ff2025418a9053065e42a2063d0bf00f642ec25c803f1dbe06c47f980010b6e065c07e90c1084605d203dc01300f663bc723407b807e3b7c0d88ff303563e8c0e080010b6e065c85f80fd03e61eb442187a90ece06e42ca801300d601eca0097f920a6129cad48095065e5c6c2238660812b11ec24d829109e101ee06390be807f00040cb85b7007e42e403d8e47028e3fcc04a90bf018e03b4b4b84b50ed2430c3d58a02812b066c7d181ad028e3fcc03d8e47007e42e400090c10116065c0098095034a42ec21596970eca1da43b887ab2f22430c85b84d1178626448528f35215106962229442812b00e40768d7b08f6127c04a922f0eea430c3d597908337051c7f9807b1c8e00e40768091000216540cb85b7002605acaa381bd0f521e9c39787670ee25a5c04a841908f639042ca85de828f080c00040c7887a430203dc28f018e42fc000803f217201ec00990c1032e16dc0f185d9028e42ec21184b902eb05d40bbc1571e8905d60e1994d00221e920a3c4490a8a066a063c03f2172004c229815702c2066a03dc0ef04063fca01fc03f01da03bc1478e46807f430401f8f4500f615dc05dcfa3000216dc21b96970ed21eacaa383de812f48cc2a5407b807e3d141e98197000216dc6bd81a5035a3fcc03d90bb083a025c2438483217e42f40ab8e4726425a5c86187630ed248bc40e87ab03e61994063917c812f0104152857680f706947f9803f1e8a01040cb80010b6e01ec23d80950eea1eac0f981c5055501ee0d28ff30082065c00085b700f602543b7877510261eac0f980c7038a430ca5e98fd217901ee2438483217e025c85e403f800201040cb807b10461dd401f9113012a42ec85f847b090642f49198567012e3e8c0e3926e812f133c0cb8013297a06948618ff3264214fc282407b832e00042db92670f56502cca68fa3034a3fca01fc3b9083a01042db97972f320ffcbc990bf2186031c26390bd0b9e431c7f98daf054e05dc73390a88003051c20c800100f642e40ba803f032e025c23d84971dbe01041528e47089a055c85d8f45017602543b9876f0f1239e4a05938d218502ee0a38001083200fc0cb809708f605d424b8edf00f642e402082a51c8e113485d90c102ae3d1405d80ef299e3fcc41181a524ce0e1a152d69701da3a0204bc001087605d201fc1750002004c01f8497230900fe000817500f642e40a384191dbe00fc7238457089a431485d81611fe603bc15290530be60ee476f8041099a004c283847b07c2205440c881d0ee6180c04b90c70cd63eb2152c03f1c8e051c000844d02ae115c862804702ea023c6bd88ad2a763234bff92f312f63d6a0e6c7a5062607e201fcedf007e04847d1814708325a5c3b192fd023e121201fc00102ea13340a3803f238e106476f96970eca1dc400990530a0e11ec4bc8dfd054e3eb48549389104105d686082a51dbe00fc0e682cb02ea07340ab807b028e117c1528edf1c8e42e40cb81b11fe64c84155c54521850a960ba90c5128607340ab807b028e117c72390b9217a0eec00084191dfa5a5c07684830ec625e4a898813054e17cc829805302aa4db47f990a503320aaca9f8fa32152431c0ea8301113905d60e681571c8e42f400081470832112c85d8175217a051c000844b217612fc03d90b9002607340ab8e47007a016c043841901120a940cb81b103563fcc7d180f530fa4c840e08763218620ac26881dd05da03a2152c04d007e4e2c0e6d0bd00f642e400081470832004c7a282ef0896115c86090bb1c8e00f419182a52f263b7c4118827230a499c3b6847b281661f41698fa31fe6159c0e690fe85df42f403d90b9028e106486290c105de013402380531dbe391c8298e350be65442177cf45217a01ec85c8001028e1064177844d21765e4c40f88230ee2499ca058fa307d2065c0d281ab1fe63b7c02080ef1ca50fa60a384190002113485d97931046499ca058fa300f642e40b08ff303864c7c00283e908f6120c75d8ede87d3051c20c97931046215440f881700f642e41dd82d307c2159c032993f0aca0764a2c42ef9e8a42f403d90b9028e106401f8e47007a0c8c1c2876325fa502c17743859c8e01ccb4b971b1c6a4c4c76f432380f642e401e81470832065c77e8edf036206ac7f98fa31e5a61f203dc001028e106422984451c8e42ec03d8f45064642f415297931dbe208ca04926703560e1a191ce4721764304281843a80f70004009807b092210a203dc1470002111485d84531c8e106485e807b064606ac0ba407ba17a051c00084452176114c723841900f60c8ea048175854a3b7a03dc013028e000422890c5128605547f98fa30382111485d90bd097e114c72380f5218210640cb807b218613440ee80e905da1dea03dc3852f21000685f90c1000216fc7f981551e8a42fc86080010b7e3fcc0ba90c3064642e40a3841900f642ec24c84551c8e158c3bf856724ce502c7d1857b217a0b4c152847b07d112667a290c100f6051c85f80010b7e47347f9407ba17e000486085bf1fe6139c24c4001864642e485f814700f605547a28001097212dc85d90bd088e023c86280c528d5000603d83232172015401f84992176) (ReplayFast.packedGroup 6 0x502c3c7878910ae1ea42af856503f21f2432886430b99032e02090bb000205842ec81230062006c014802f1af624ac826407b808e048c018801b005200bc02090bb1af624ac9134061824a048c01880412176025485c90c11af61064217843500f5011e04a90b92182004c0238419086e128a023c13f012a00fc00080610ed6391c0238def027901860308fa3218200042db940b0f1e499c42b87690abe14ac1b180c7807e5a5c05dd8d51dbd018602e8095217202ec86181cb018e058472380cb217e12ec03040cb807e36b404a95272192058472383750ace010485d8013099e2a3c09e82ed000216dc02680531dbe414c040969701da1d8c0659323099244f411190c6818f02ec09f80412176000400985d902d2011cbe440bb811604fc02e80412176025485c803f0026136c0ec9501327e03a485e856705da021c05d8ff302d2070c023807d089a42fc25b80fd2d5902ee04a90b9000216dc2e78161217e354c72340418002010404a8dee808300fc05d8edf00820b2c7a24041827e0104009803f01763b7cb1d868b07f6025485c80011af6154c2d485af004643fc9178fa3091242fa05dc3fb007e00042db80c7217e02ec7a285530b5216bc2e7993f1fe603cc7d140bb8082000404a80910b2602ec34384b0808303c485e84bf002600fc8c28edf012a42e424180410772430420e80010b6e0adc40f8823102e21541f080650ac903c6009803f230a3b7c06390bf07f600042db80bb1e8a03c482785cf1fe603ccc228fa281e727b4aa340bba182025485c841d007e055c72396970ec62074bcc90c32f1e02ea078c03f2182025485c841d000216dc15b882324ce2154a0585651f46320c09091c6818f430404a90b9083a00fc00085b70972187407998fb09e1025604a90bf018e42ec86092291c8e10ac04a90bf2452391c01f94091dbe0154b4b87630ed24bf442a80f10a5604f408f8121070e3d12078d0c127d6000204ac0c72176430401f80130972108c04a883f10761d9c0ba90bd01e23b7cb4b8e4702ae05847a28ff303860042078c49b2309025606390bb01e2025486084230972015400085b702ee391c07c84f108f60fda0bbc0c72176430421184b9000216dc0ab81611e8a3fcc00581c301fa0bb400887a52a9e0c5c14a4095a182108c25c803f00260f0485e8175107e0254723857302c20f8c7f98fe909ca3b5204ac0010b6e03e404a84e509e105d68608423316d03c685d90c1084612e401f80010b6e004c07883c10a3a42f47f48edf01e60632078c52b2176430421184b909c200042db855f109e214c40e883f2f2642f40a385a901e1051eade85d881e3135cbdd94c708f63b7c07984f0818f430401f80010b6e031c0a38e4708920584c6981570a563d1407890bf0bb216cc2af884f1e5e16a497e993f070d03c60a38e4702ae3d14063803f31a600040788edf02c23fcc6bd8175104a127c9bb922f0b5e49e4c9f83751f4606640b941478002051c85f8445296e0fc20bac445099e004c282414781e23b7c0638055018a11ec24090bd011e13545588147218e1a9c86284472131051e009965f218a1acc854830126f603a2062d0c1087a5a5c3b688430ed21eac076803f000216dc27884bb097a12dc86190c7217a54040478f471f4642a4aa380c51fe503c6860803f00264614a04849b08f642fc85e84b701e2391c07c843d012a20fc41e8767105a11a403740f180aa004c224807c818f00fc00085b70026045c08f81211e8a3e8c02e8083038e031c76f9185281242fc078931f0f1e210c2c38095807e502485f8013230a430400085b701f210f404a40f1893642f425b84190892111c72390c501f2025441f883b0ece20ac03a82ed0a8e5ba2063c11f1e8a04847d183bf018e106422489751c8d031e08f8f4502423e8c0e381250246045c86080010b6e35ec98f878924ce1ea43b495471fe605847239697087a110403dd0bf218a133c45c4061807e00042db861d2ee64e1c45a403fa182000401f8edf028e01ec85c8061217e06c47f981ab1f4607042db819701fa07cc3d487672ee6391c3d68843261210bc2ec817501e2031c91984f108fa42f20bac07b2172018485f803f1dbe06c47f981ab1f46070400085b7032e03f40f987a90ece5dcc72387a70f26159cbf98176828f01ec85c8061217e00fc76f81b11fe606ac7d181c1000216dc0cb80fd03e61ea43b397731c8e1eb4421847b2182176421784f1018f12f48638751216d018603d90b9007e3b7c0d88ff303563e8c0e08001032e16dc0308e47007a03d40f987a90ece01bc21b90c080c300fc76f81ab1f4606e40cb800100260184267844d02ae3d1428281190b6e35ec24b84a5217a48bc861856909823bea030c03f1dbe06e40008d7b21760184252922f1c99018603d90b907724304030803f1dbe06c47f981ab1f46070404181b9009a065c00080131af602bc063832505aa514c9179053214a430c021820f2f32207c3a6815703ed031e15385b7002635ec85480fb03e61ea498487b32f32430c16f84d1245e414c28282d10086115c85290c53016083c871407b807e3b7c0d88ff303563e8c0e081970002004c03d84a1034a031c9148e46818f42ec2db80f503e61ea43d58767018e414cbfc842b2181031e9f684a11af6184c16682df21524294827973e80f7))) (q (ReplayFast.packedGroup 6 0xd8c1978c1f0bce3ae21c3c363065e307c2f38c050cfa03c41cb9119325a0a7c4c2868d240230843788703070e0cf4b0795ef18a50e1e1978c1f01e22f3c1c3920513b630721ddc3df184204dc0798363180a19f41dd8633163230721ddc3bb065e307c1ef8c21026e03cc1b18c050dda06dc90285e72cd61a346fc43df877604dc07986ed01e20e6c3448363180a19f45f8832f183e195c60e83df05a60f841149671212a2f3a1f0c363180a0b4c07986ed036e4c6c90283dd01e21a2433e87bb22350f7e1b18c05026e03cc60e83dd065e307c2f380f117e24464c96868d08ca2c2c33e8647063e1adc8a4888f045220c4b61993c877704dc07986ed06c630145f88bfd183a1914b7d8b0a876b32649a4436386c62c2a1c3d2092b410e1642389c486c70d8c3238c1c86f34b44ad0436386c61a345f88b0b063e4a9c406875d0ada1ada1b2c36517e10d8e1978c1f0bce2fc40789775019e3f941698289182a0d8c1b2c7fb10124a9c585436397e203c41bd837702d605bc3618a8907361e2c60e81e327b10726ad088c30ff64ca40e491fb118a1fd45228355278e07d2197cbf129ce2c2a15dc397257503c60788c1f17062c2c7648c1c81e30cbc61080f106f22ff2078c3850bce307432286f917e20cbc6108b8316160c9c54a824906ca41dc83580f10e3a0a1c1b187c30e720aea1c2cc1d0dd62fc45c1868d070a2ff4322914e870b0cbc61083798cae0d9637c8c1d16160c9c54a824917bd0d8e5858b83183a2a5414387c310fa5b3ca478c05182603ca197c06518390ca69238c20864b19ec8b542138e4e200c9fb837906f6169410987ca86471bbc33f88b2862b1a0c11f896286271774c5042ef8cfe367216fd39326f6044c9db88212c290b1e18d8231058e591a169cc9517c2138c59742cba8c60ba215bc6af252d0aae2718b6a83f307e45c742a5ae1e586a14ac5911e050a4e39393e7102213841da81e32f990a462c98fa4851f5cdc9dd425d9f8650f480f423da2de45a42158e6c84672de457e8ae9047e2c82111ca5d152a07b49d641f99c4a31920fbc51d1941072e1b298da838316c491d41a598625dd20cdc6ed0dde2f2a0c7c57d240506362878d0482ef444481b8c328197260c0654097b066025a0bac0a305cd03f62c995a881e7303c67984e316b903c633d8437087a60d2065d047267622ac4089054819333d4923867b19e5031e377992e817708e418f867b2ede3e62057c31d06362c02022c045015602ec5244045815602ec12483272822011405780f302c63f9a057d41104920c9c063906a808b03c433084190cb6504405d80ab04920c9c022817502ee0dcc0578e330192032c79c835f20d9032e20c80cb30f9032601e906f08a2111c0ac907520e222bc79c40afa75a02bc1198af7047a2c32057c0c901d603f407780f503de39946f58a95009a13e405740c9883205dc0ac8601031a063c0cd8dfb1cd6398430b98d71c8a1e343c7820d25ba209c064825c83371804c3e825b0ec64bf40cd861731ae3d620cdd8d71e85063e30086150c3639ac12d90b4831b10640bb81590c0206346fd81c31352103c730418d82b21064300987d04b61d8c97e818d0336063c30d937f1e85066e26398d71e763d3a0c7d87d0ec64bf40c7418da5fa10640ac8447031a063e9bf8f50831b207430098f082ef1804124906b1cba00ec07a987d04b61d8c000881d0c2e186c89998f1224d05d6124834f0df60dcc389906b1156257c9d6404581e2198420c865b0c025044124832708aa115c227816520d6449489591270086293ca0a83b91dee207ca02804481e74eb4a0880ab01760ca2078d411017602ac124832720f20ca49d640cb8ec64bf49bf40c7a75a0a4c1da40c58b26320a05dc0ab0ca2190c5a086430ca230ea055c0bb015645dc57d40abab6a62e405540bba86a387cada80bb018a031c3e78b10818f1f3cb088bf6818b2e240b68afa8177387cada8bc116ea584466440ab968a2fdc2718cc8812b381c7cd82771f3901ee92d834a80c310ac03780110ec5011e10c83468083006c1a29341015500fe1e384d524d600fca808aad031d00fe49e808f005e006c095892a802716441f74001800200fc04a90b9008e3d1408f8013217e18746f781571c8e031405d4013812a00040098def008e3d1408f8095217243040ab8e47086e031a009c0471e8a025485c90c1000216dc3b488550026055c72384370aca025485c90c1008e3d140ab8e47086e053c21240138eca205c02090bb012a42e401f80010026106422684f90896391c8c290c50e4a00f476f8061076e0f1c20590bd090633bc1f04061808242ec22590c51286000439284f9089a011c7a2811f012a42e46bd80610dca1b7c5ed90531c6a320c2f98b7480c3010485d8013007e000427c91851dbe1da43d58767008e3d142db81551fe6551c7d18545008e3d1400091c305da047c0ea975b007e395c0098041217605547f9844d1c8e13e48c28edf01da020402d90c30bb60714397930b05421324b0a838f1c62431a023c0412176025485c803f1af6011c0188123024a04847d1806100f6391c01e80cb217e03c4796838481e3133c22588b8819701ec723804702423e8c04a90b91e5a5dca03dc0412176011c03d80cb089e431400081611fe642fc07e806102423e8c0e390c10b6e) (q (ReplayFast.packedGroup 6 0x4dcaed8ebb006e0f44026961b23da0f141df85c9325a1682026c3d1026e16c49fc8ebb02d204c48c28e9501aa0344aed804d011200dc01185190de637bc29d90c90e6e64fc938841b0a9637d404b80350826105c6c083cb3259106e36f85490722106a2d8c3d1026e461474a80d12bb63aec01b80230a3205642ea8def219264fc93896992f721c241c885b10b41175609b8159230a0354aed93f9006e1464b0d91ed078a0efc76b85d52fbe1cac75b45d58aa604dc01b9271325a329a2e7c1130a021a2c9a945cda4ae17bc1f445b380461f8401b8f028b63197c1d14459a6e60baa208c65b08c5041601985b0806f00dc6f783d1020a1164045808f01b251f420888fd22c25d6222cc03721923e4c22c85b117b111660828ad7006e132c39692c902621cdc6f78139026e3e4c1e880230de63b747bd902510520a745ec83472d7e1024b48865b08b1041601b813109961cdc28c8139026e3e4c1e8802302ca05643c091011052041476e9025053a2f641a38fd51e56196a082c1310a320f4437983730e0a04122d8c6890bde16c201bc68907ca04e47c9813107be16cc63c8035011a00da2d9c68907ca04dc7c980230de60a744b68675006e11d45098709210116c614e80368b4b00d4508983e8a8741cc2a180348a23146438b4411826e14421e8c5a5067e0d0409c83d1011e00d41e3982287a31694371833f068204e434485190cea023401a83d1077e60821e8c1390b4a0cfc1a086890dc619d4046803507a210442098eb4806f19c401b86748b4f1d248c945a58e1a52b409885ed0bde1a2401185190de604147bd8bd88b0f1d243f0457b84e6424a2bbd1f52cc915b602b804908b5158e9ff88a48abf08544c045479d5243b413b915a8a87086410b917f24f514fe2dd8fee8a070c0c9fa82e289ff3fe43658f9689fb0fbc1fa805112c913c6b838a11068d139e11c8231175513962909202805300a4bec44d78cf659b2260c6eb270112f699982d289770c7c55e44b594de2aa453844b181b617a49d1444988922c7a256c7b53219129e5158e74894b59cc57a44a386665aaca74827106a5127699782d28933387407844898c364dd2014c02f0052324c757448783022344156868715be38c433844858736464a241c643242911f636489830e25031e33f80c688d31bbcabe92fb0e4e0c3c114880329220b8a229c59f10dd0eee43e82392a310c8643c88c310121d5c3fa922307620c841dd4449962a07b45304237846e51da0bac39b02e90b3e1b882ce87c71b6c1f141238246471a21dc5eb18e510d60eb8f2088531a6c97044258e12222a205c6e927ad0fc602684fc87d31a2478f428b8a460a2a1f1c6d517410afe33f82be87bf179c331435580ae5efa0f7c1ef16522cdc1f18b030dde22f4c5c8b4712e22bb20f7c3df16962cdc1aa8b17160624940f7867b019507be377887927ae55f43b087f3118607bc1dd435587be0d541f1870506e2053c0a5974b0e460fa40f197c11962247496643e996061bbc59b98b915da0f8c493849d169e08040d243e387c62c0a158c72d05610f8e1aa83e3162e1c1c59b8a6707be2d2c0f684fb16520cf41b8814f02964b0c456849d04124b3430d8b4e87c72cdc53383df169607b41d888090fce51dc58143df966e0d5499c8b1716060e1e1999477252e1f943f39205101261e21b2c67d0dd250ca1aac0cb140e19ec2ea40638076018c52c432f8dde3cc411894ae8653260c99d41c98686323a065cca3169a0ca466b80cb1896072419796fd158a167491d9382865f57ec5ff43298196109466e81c9065e3344c5c8ba3072e0ca433c80fd18150cbe5ff85910196109466e87470de2312c0e48333169a29448198ba28197032c19741c983920e1c0e49339065e072663d8c4b0b421bfc19d8365039204dc66887570e4e488c45f93190fea200c19083170d260d5425693288393312c1b28ac507be072466b43dfa73e578c0f693830ff233421b2c6792fc6302c1ef8ac506ca336c2f3928d19a630ac66b83e1804603f21efcc0b2fc65f4466b8b4d063e5bf427f9382870f337437b89830e2622ac408884483930724bde4365a9ce2d32197cbff19ae0f7c33c97e318160cbc63d89712ff62b12197ca0f067a0e5c3119349053e4d0482f91df073e0cbc4688cdd0de21c1c1b295912806480c2aa802f003624ac8dd4365853e234419e9341141e24d4a4d8181169a0fb4a7394ed25b6336cb0185371419032e1c380cb06c90e1e5ff94130eae4a2c1c3933318f50f7e5ff89312af90eee19995a125524f7c94084c9038a383a1c3c32f06cb4ce466e4363863e0a4a197c983187107260e48ba3169a5cac5ff41c98cc207242c88cd106535db45a641c98d12008cad44191a4c203ca078c191179e1bfc1c382d315462fc41978c1f01e20a9c1b291fb0512612434681c92dfa22541a9419186c6301433e8329070e0d94169836301e21a24602867d065e307c1dd83770d860cc43648191267e22fa1ddc36317e2301433e832f183e03c41448b0b30920c7cbb6868d0d7e59220c8c4650de20cbc60f870b070e0b4c1b183bb1512179c602867d17e203c4373850d03221a34067828907be305428d80f30dda5db458543df82de62ec1bd4191870e0b4c1dd8a89065e307c1ef80e701ca11d434d83a9032230540b78fce87bf) (ReplayFast.packedGroup 6 0x218497440c1800603040bd894b09e22512060c00312a2272c0418085018105ee0bd8809152105ee04080850faa0afa061c371221103064b795710462248205fcffb220902d6381956a801b125c9f04003800602d40608a270102021c0428eed017e3c34b928bc28007000c05f80b5018200343448081010e02147768a2701ca482c09692e50de2030c33495568187289c0ca924f0cdd030600680bf0006030407380e5075205ec23685548183030c05a95c1017e0e6c060936127c5030605a80c081871c1405f80030de2030c92a817b25ca4334c39417b816a020c0408ec2818702fc33580b50736020c04080c30b365d3c7618a7912da01fc0bd803500a63d5a061c00318a648ccabf800d800602d4382800d01ca07640e981dd144e24ec715400d800602fc05a93990e0a1bc4513920b25ca15e401786e70b6a020404380e709be136c2f3800d091502fe05f80c302fa07ec49d40c3816a02fc061893b010602040b18ec0818702fc05a80c30716526c0c1930481874c0c05f80c30542526c1808c328187060405a80bf0186084ea7680551e81030e03f818109e6030c2cd84910b9e25aa061c68700fe231ca4340bf816a020404380bf010a0a7c77640bf853e000c05a95c102fa060c05f8435206e030a0c1c081010a0dc477340c38de211e44b587072609030604080851dd102fec9e8c330cce50ba006cf1b04d23b82001d3b30b1e02d41cd8083010202140018ebf2e9e3b0a001c087001a02d404080031b5a3b3a001c1e3030602d4001800da14602fa001c5210b1e021c040857f1e0a05946f8808701023b3c03f80851dda0a743448003001a007e09a8034801b007c2f68ed126d5000e0068003018601fc043808100aa0f7c01a90fb077e180478c8407104e1db478e842b30f902fe2c78e730a4202d40c1807f2e0611dc344839b0de204d447f8459053a25b491a82e90e062f6a05ec4e9272102d605482a7016a02f405f80c10106021c04282c9059a0c1450e8a3705a619f41bd821310021b0488a43058106021c04080850bb90b361cd81ab013a028c05482cd143a19f49a0833d136a59b407842cd80fe020c04293410d1223f414f86e3068a17f47478faf07262cb44ca8f8d0b7a3ec2164c1ab0b1e149c294809d0152020c04293b30be63ebc7e382cd05920c14ba991468be701fc041808509de13b450489d106f6200c4658a31091605fc32b92d88a5317f49aa45278356028c05486f1143a19f49d9858f0a4e01fc041808505a60dec40188cb1462122c23b85e70a523bac4e7859d164e4aa44da45298106021414e8d450e4d149e03f8083010e351c2c285830a52149c2ce85a527ee0b4a2eec5dd105e494c4e88a1b0fbe0dea2eec083010a4c6c2ee837b13a9177642c85d58106021c97445a187be64b22aac19524661bc4382894f0aaa11e407290cc857b027405180a9276605f40c0829f1cc6069408283df1f7106cebe885a112de0af44a297090baa06cc4be45a18bba16822f5c081010a0afa2eec3991326167499c8083010a17744a589490dfe4d622eec083010202142ee89cb133a59dc48d41b39fae0e642ca87471bde06cc0dc81ad0bbe489451345dda12e55c43ff82310fb20afc49045d58dda17360408085057e19fc90845b18fb20afa2d3c231125916863ee97088a93425c4cb453bac822502278d365212d13a641b8968897b188c512868114a90fa630b971e879708c449943c5a3f62914953889486ff190c91643078e1e011211ec67f1709051e84588d8823f12f40784097812e023c026851d26ee527c6f783d100461464379811f0e12179c7e685cd09e1047e6f7804d012e124401b91ed011e04dc9bb868b07a2008c49e8659028e16bcc9f891f0b420dfc4148c9308b248f41f44097809a1a2c04b80890142047c2d685af01d220a44c3411f809a37bc250868b006e14642ec814702aa153c927870920b9025e026868b0046164437984af245e1644026868b095e04dc9bb949f07a2008c28c8825023e1a2c04b83df048e19d414e81f6812f64b437190ac809b04dc01b83d10046146404b816102aa013420d961d0aa63b5c2a881d31fb21b7c11e8dbb2a4e19648ab8fb6847b025c0aa804d0a3200dc20d85510dbe04dc2a9961d0a72586c0118ccd24c62424c20404d806e025c0b0804d026e0f446f78cdf0272058c864823d00ca032c29d944717f61574673409787a20dcc04b423dab6a433c1e2823d060e3134652958b18010f160788c61078a33a211ec23d0b3e5c3456c8c5d2bf6306a11ec23d188a2a8462881ed0d0213a211ec23d195e2fdc1e2c6812cd908f637f978726321a042d84097806e0f4404b961b083658741e28549325a16841d29169047a45bc21183cb22d9152629c80230de6169a04bc097009a04dc01b8def02724324183853b0a9216c42808bfa8b632b3465781ed19d11526864813919060414126453ba46624640ab855324e201f2183c0cb00ca336456381ed1949025e01b8d51060e14ec065809700ca1a04855453b806e58746f785010a764062183c04d1d9a00dc80b83072032120404b853b8a764054211901a8a77406420d9013085e406a20dc3bf2c350c1e01b8307202a321c2804307a02e00dc280804d1d9a00dc80d83cb060e38821e5c157021a08bc282409781960194667404d8b62)))) (q (q (ReplayFast.packedGroup 6 0x6540328a3a832b188c0c3c7fb0006019403f4183810e020c42d903f0ff61e6c0408a1b12ee425c0d089d1276623ba0bfc5eb003d05ee3ea801f010205ec0bf8955058624b20bfc17b0faa007c040808502fe0b04161891282ff254c4a280870106216c81f89570ff61e6c04090970342252c0c488d482f71f540bbc01f010202140bb40c3801a030a0bbc2bf12b5030e23d81770452030a0bbcc830005030e3f380a5131a000c4c18364817f02fc0329021126d02fe37b8002817b021c0408681278902964dd95ab131901fe4c6909713ad007e4fe800d80ca000e001808301020684006896f0f42007c006832312a1003600f80a5128a007c052890d0006007c052800d00fe2562006c00d014a007c99c8949121a029400f94170472256a052c081010a02942d8879e814b02f4001c00311b2000c47386ef003e173446a407fa11607b43d0880f2a05007e00f807f001a020c04380a5017e28dc06180f302ee1e743cc87f510b215bc2b894650b3a1b1c367870507a2153c23f89b482ef02f405240c3946e020c0438081221a40fa05fc07f0106021405f8a3b01860e5c4bf89d506f61ff49459517125d030e03f8689001a1d1c378919301fa164450d817b145102fe0068747014a1bc40418087017e030c01191930b22486451640c38106021c04086eb0d0204ec45888b30f46216441b819f0ade12340f1859d09c2176205fc0bf10c61e8c05e40bf8106021c81f80230d1200343a386f1232603f42c88a18814b000c00f88f70186218405280be818700343a3807f000623d40418087207e23cc060c5910b6502fe00188dd0d12007c47b807f001a200446480bf2b420e5c14f868d01fa05da052d3390019007e03f800d0006020c04380850b6e029447a802325d2167c00f886311ba200c05f833d0fba0a7c87391df018502960418087014a422c3cc885925d21e8c03f81331475029603f8083010e02048f389f280ff000c03f858d0c4656ca03fc07f0182279c9c8867d106a02920bdc08701021a041ee93d11a9104ee37590dc80ff020c04280c100fe422c3cc931b06f61e7c41a87a3010e020492981331442188c4eb41338dd63a6a03fc0c10006021c040807f0c4623bc47d86eb0d024994929407f8006236400180c111c602fc40188cb0a42003438287fb10121ffc41a87fd0fea4a2c378807f010e0204099872d1462494c24588ef0bce061c23797c50dce3a4cc634133801a000c05b88dd11a656ac37f91db075d0306344800d0de2000c04180810182239c4fb87470b1246c44e5896f212e44fc40040c18d12003400180c1072e188c0998a1d148e1a0447b86eb0106020486b872682671624ad440c1801a030416c82d28183020c042837b0ff6202400682d9254e24ca05fc003010602141bd88e2814b0fe44b7400d940a000c4838083010202140068961057e44fc3ed400d801a281405280bf097a277c2a487fb176e250205fd3070006241c05ec08301020682052c6ef132d003600189070106020452081a1140a020c0438081010a1e7c3cc87d910b20afc81f89611466175404b8a4c8007000c05e8a41140a00344b080a50fa6216404180870b9a1b042b840a5800600344b085eb1409003605f93b30006003451280bf00fe021c0408a41014a217c41a829f020a295406086810146123c1ec83dd142e04cc51940c1814a2164001800d144a02040428d31036d003605f80030046003450280a914aa030452080a510ba217c43f875d327a08a44a0867b287e5abc904848a818302a403f8185251224ec51395c103fa11ac14b40bf8006008c03f80870102277c2a4880110c2029452080bf144a02a4239898b1e1a33c451340bf800600342a4931b012e28cc37681b6814b00340018083010e40fc04b8a32801b000c5268997017a29042ea88631006003484b89de801b000c4cb8a4d017a290437780a512c2175443088b30fba008c00689c30102021419e859f053e4d2452a91df0d023bcc0548a24817b000c0528961017a4ecc4ef40bd800613c44cb40a58006265c0018a050dde1732006c003132e000c526800d12c2000c05289df2766007c52040a580062814377808312e24ca44918a24801b000c5028081010a14ec2d887ea800706cc0068183000602944ac89b501e20ccc5288932814b000c0c180bd001a02944ab89af12fe0ccc528892e814b007c0418087129205ec4b3401f8106021c97493372ecd003606080bd001a0dc4041808701023ef4782817d21fd0036060800d054601fc378833d0e0e0f3c3369707003d00360608003017a0dc419e8399072a060438386f1010e020404291031dce0f3c8f581a7221204ec830800d014a4f2c05f400d810a4184043910301023b9c00680bf817e25641e580f082770214378833d0e0e021c88183cf01023b9c03f804f006a0854ba540bd81821bc405e870706e2065205ec0c1000606240c1807f027602f407989590dda2ea4a1b40bd83b225144a986ef017904ee0c2903d0732237c09d817f0bc107660438081010a076433f82bf0fb620dc92983f912ed076604080850b61060e00180c112a227dc0c189f30312279c34294bb12dd060e4fb8003030625420cac33d073201fc04180870102163cbc0818507420e7c7de8ec1072a11d44d182a30cda144c4ec418392de020c043817b8646) (q (ReplayFast.packedGroup 6 0x36f2200c03b096e13a42a484190c0202ac22f84011b2e09f407b80710ec62074976986d1afa185cc788dc8880300ec20c860101560ee4201855d04e636546bb86171b4a131c20088270eda61f40b18d4e8abb00ec20c8601015601cc3b1881d25da10042aa84c71aee185c6d24073883201ca201c3b900761064300827d01ee01c43b1881d0805155610694ca8a9313a409f86f1019615242aa86611bc5155668e8311819602ac3798437085636fc6cc83ef094209f423d83111a69152668a8d69085635ba274c4b709d21bc4c3f44e99a56378c207848f8196123c02a84e88a7749d46c84529a7f203b2293c27d25ae37f2076c0ab01ee03b469944b7b10236f2245c48b1a3e010c68a413f896e04fa246c0ab04f609e468c413f827e1bc4bff813f091a103c319845e892f1804bff413f891a106424b80ab027e112cc308d2b1b4600f4c128d8732321d8c3b2877125fa02ac6d181591a8660946c381631aba226c1a78dbd03861bcc98f940b022e352c8e381ab2076065c69d8f351b2104fe246813f08bd142e6478248827f123437886d70cb6142c09f87808a171bc424b865b04924e544db80ab0e661b5436987350e521bcc39898251f96471c0ac81630c62116410b949b09a6041c28385db132a34fa281d395049202ac39a86f30e62100c4118fcb238e499c22c940b03563442246d87b019613f4695848f091913f63788a0689e31bcc1e0849107ed125e24b84b71b5113a6379844527d112de02b80ab0e6a1bcc398824915ae09341fb84a108b1125e11480ab0de2365468d803d092e36cc330865b089610643008dab096e0004c8c84bd8ec620748f144b78156365407b944b1b6a12762638f3a892f02ac6ca86f1145e1abc4b1448f888210dc6e3448d9b8a10e46f1448b807a00ec6b3447d8b92032a1b9c62f2ffd063636b81570f0104a636a86f10c66525c50340ab81564dec3788373260a369a055c6d901560bfc17e9664815702ac37893b727764584094818d30f6281c6d9835d1b79063636b96dc82531b5cb6e86f1008a0a9c37980cb0cc2281c6ef8d3b1a5610cc7728dc7245604a48fb40ab8de2196c37897ff31a24dec0c680ab0daa1b6439897c704be44649af9664831b019424598510de60c3c36a87310dae33dc99d88a70eba11f4683818d10ea34047ff8cea88fb61446d987310e66058c23e448b8de25ffc36a87312e6e3f24245866b0d1e3792245c6d50e621b4c36b90fb1d6e19bc26e854a89031b54398808d011e19d223fcddf1a56032cc4b941b0866371a23ec6d50e5223842ef447985325cdc9f14475a53a570caa8425d8b2a0972065c0cb17d107bea8188110265032e0f792a71012110c065446fad521a94a84446b8dd65882233c09d01464d2419e8c99268226140c082ac886b596407844079462060a1fcc6ef0ec2000a006c59f001906460c880f087b32b9c5bd860514e90f3e046808f1bfd0f2e1a18ab8836f156c0db43918b2a12121bdc30f0452451a1b2cb5703dd002e87b800b14da3bda191ce4302790c8628585c2860b2a541604301a8fa26dc98b8f7a859b580c27e42c383a24c12016d4e9179500660468019005a0364c5a82c28593412c76942c3a0ce1b8c36f8ae515be035c1d542c1893a03c215fc1d916010a861cb8c0d199a2a3c10493c107420e4214bcf9f23ad060ead092a909920ccc40887ef0ebe0ebc1d895ab250203ec0e2818284bb0e64ad4423f873227ea03bc23f00ed09466598b3b09c62fb211ed1bf0b7640a20eed2970d9e2baa0eccf53178901ee3f7807a839b19ec11e41b78aba03ca0d9c33d073e0994b3241a78e1e5f2c1bf8bb483430924641419f8aae17da001c00306410656001911c830f000c78841838006383a00ac003002905fe001882a82f7000c3a74177800609420afc003116d051e55282d281d71504af840bfa6ea140a05ed84716ed0296a4b840f30c617a2043cbf907b24d32042c31b2ff901de34187ce80bb5a34b408b96807f197445640118cfe07b4789400ba1ee3bc4157906a8013106496f4005a96a3c2c54b80d101d604340858109233244c4005807702ae0214001901f1ec6070c02e919f0b7e3c2c6d98005032e0974c9f803f0ace464425b848100121e9c3be83172a9d0026416877108ce002451f4005838636bcca6800526ad002e8c38a97021a466425c8109203e042c89880eb233e16fc21181ef02ae3d8c00581c300220732042c2a70566442c9b6908681031164be9407f9a0e2db412a8c5e803f1bb4393400d853e0ecc0af40038006003445080be801b0034001832900fe08a400f818700064afc641407f81021f9c03f8002810300341948002803f1f5400f8081010a021c05280bd12aa169c4be40bd814a20c43ea817b017a05da052c00d0ff61f54001817f128a256c84b86432ba6252c389848b0df6179cb128948810f0afc00687e700062514ad5834908fa252203fc06501490036043807f001a1e6c00f818301e204dc0a3418380061c3c04b408780fe1f5400f8081010a0afc4a2407f810e1fec84b800d0fce060c4a5807f2b560f444ce407f8ff6425c043807f0472246a0c1c7fb0faa020404282c100fd030e5088ab90069021e04383070005021e00f88ab010720443f38f60801b020c0068a2c8107030c0bd885b0006020c043903f0306) (ReplayFast.packedGroup 6 0x18c378808d01f204fc01d860100e261b49768763323210648a680910cc2377c278992530aa371a09fc601011a01c468a8d5f1ada220435986ab1ad235cc30a8d7481f303e409f8d1504ee357a09fc27d033903e60558d191ac609cc6bb40ed80c618043788661083203b4319808d00e202ac8b280f91a32358c6bb988f04b60f24a1a86fb0ec6419497694cc81f318cc30086ab01f234546af8d75110218546b440f98de251cca1a40ed811a01c40558d271b0a367c6b6988f04ee646cc364063811a01c405586f10cb65ffc6958da31bbe361c13b86ab1bca11fc20c80ed0cd6376c07c80631ae503e61249371054e34ecb3f9363153903b637897ff0cb602ac6d1827705e2623c6c8821131a20d3cc7a408d80e202ac39a86f10e62094c046865b2ffe51a46958da31bbe03b407c8d7305c609f4a1a8af915ee1aac30640f981561cd439882150a1503b615382490156368c6b982a91b21023604680ed0901024603886f108321984c4b408d81220234038861b0c4e377c3558de481db0244046807101da34ac30b8d2d0d56349a076c091011a01c40768dcd1ba6185c3558dd481db0244046860100e202ac39a873101f2185c6ef9897019611743ca82eb1ae6619401d854901da376a07cc2a70122180403886d50da61bc43158661083203e409f81b11b9200f4a0a881f104e1dc43b688a50a9234f42af8d7483631aac048413f8156623c6f0849d1b8503e605587350e621e54175986501f235b46eb803b1c96152207cc6ab1aea377401d854901db4e849c74091815601c4300808d1a32368c30d8d990c2e367c0488d3322a21b5439880ed1b2e619433740ed81f23cea048c0ab1b46367c07687350de21cc4048835c81db02ac37887950abe09246cb8d33054e158a046c0ab011a34640388d9f087e032c31986010d4e36943138d9908ba10fc05587951ac6470425c9886811b18cc3008071011a1aa43598de10c4e373421680cb08ba1e5414180ab311e1cd437887311ada00ec51a8dd730ca34e417582b3248250d2046c0710d66349a038c373011a01c4319845f081e073a046c08d09d237641b9808d1a5202ac6d0813f1ade00ec2228dcf00e23dac30081ce811b0dcc22280ab03ca06fc188808d076e03d42948d4e811b04fc07680710c660dcc2229853037e0794046830b0832250c201803b0a9210043b487ab032e041c0d88d572f2236dc61e8dd08807065c0838445061610644a181b11a9a5bb43b48d650f5630f4bc88d7081db0c440df81e5027e01c41b9844501da0edc2018d691a5e00e420044038de64ee420c803b0a921d943b884011a6a4efc0cb98d288031bc424b8f6a876f04fc03880ab0de236646b182810076125c51a4311837e079409f807106e6111420c80ab08f6128407683111b32358c140991e862303b414183111ad234bc01c991c862300ec2a487630eca204c3b88dfd1e4e34d20dfc1e506e6106409f80ab037e11ec24884a11ad6366c2938d36837f079409f807106e61114046830b0832250c31980ab0de60c44083985330ca01440cb8dcb1ad6366c1fb803b0a920edc3b18769103a1eac3148ddd09a6141c07485b7040a06fca838d5a86231bcc9dc81e5027e01c41b9841931a603b40558197062235ac6cd8d3704fe0f249b193be86231bcc1e08ec683cb01c41b98445011a0c2c37981e51a4a0f042488ec6861718cc36a86d306160c420f2c1e500e20dcc22284c7128618cc39987290802041cc29850701d208142ed81df1a3910060f28373088a348c09f8d150156346420c80710de234342008197277e1dcc98484972fcd1006379990283cb0dcc2228d23077a12fc09f8d150156346423d84a103ca34321b9c4fd00e10c46378862b2ffd073ec288070811b01c431986d50da61bc41b940718da61b5c03884cf097901c624783110832100409f80ab039e02340388451091614ec268855d08061d8c2aa8d633232357a2aac419015615246bb827300e5100e055881d25da15bc20185548adf02ac6b18d5f1ac209dc1fe44d1883215bc3b1881d25da134420c80ab0ae215566cc8d771b2e0ee413985548ae31064201c27d30da100c8f18d7c8a7704fc1888401091e073c046807108a2122c20c853b043a4be42ae856f0ec620746d591e31b5115be055987d1a9e15246a6455d822227022a4c27d2f1114ee05587350e620b8c24044d1883235a48f18d6689031bc40224071883202ac6d18d7304fa03dc01d8070811b073c24783110832100409f80ab089611146d18d73091609f407b807180e21d8c3b292fd25da1dc4c368d870a760c246b980ab1b461cd4398821d011a04440838d5d05d634ec52d93bf0332352a046c08d1eca2f0c6a1940b1a95073e1888419027e1344247844b1ae618042008481039d13c605587350de21cc41aec2eb0089073e0558da3039e361c031c063069e63420e7c30904da073c1ae97c089a3123c1888419027e02ac2688da31ae6117c6e9827d01ee00ecc8e8ddb09d3015427844d18c026202263c6d30dae12f6268854a891f1bc4695865b06221b5c3c081591a350c4609f86f10cc234ac6b98de3091e0c4225bc627284200cc20b440381563664c368d7e880312dc300813f09d2152420c84011a2a35cc6b484510916359c25e80ab3226358a200cd1d09d236dc2a4840108a2))) (q (ReplayFast.packedGroup 6 0x1a40ae97d1031b03845cb8c3f17de031c59e40e181c2063460b42ab9b264f9a0cfc6eb2ed9063633d86eb01c25db458440e1831a135c155806901c218ccb3840e180d20aac99c818d02ba138c12d867b05ce0c3c18e87cf04522d6c5b28af3033e24140658b552ce2195c07042e78ea6063216fc67b033b191c0ce831f29450aae0c684e3163906360c6833316ce29445dd815d07f264d49b39416855318f4065418d831a316a148c3330fd102ee32380ba81c303845b44285863e44aa0c6c06302ba06345dd839b147a01a43838b67050a64d4054925119223d5c4b5833d272a0b7ca76992706e24b0a142c31f2af9063637798b8830708a43ad8e6280d30634032806916ce316c0c698171156227c9028c5b197628c40c18c1680d301a40c683291156204465d92a716cd01a60228069045205747ab818d0cf60ca445086e9050a08e4bb68bee850b2c249248b5480d3063419488a70eba1f14450887d13060574022868905220aa45f78c1916121c2c2f3831f00d219ec35e82850d1a17fc27082530cde18c41e994ed24650aa6241818c85230634909832884b704dc0ae40bd8d1a1a3c05e41bf8cfe0f6c3228be482db13ac065415d82ba06340df933902da096c58e84e318b509663f287e7240a202489a92a882db05b412d825907f1096e60b816d16120c7c12c96b882db32ec59e8bef02da096612c867b0cfe2eea12cc25902ba19ec68142598cf206fc33d867d07c23392127c3db019505760ae8f6d0652228412c824f04a250c465d425980ca305a127c70f008a0f440ae41e5872e150a0e7ce63072e0a7cc9e92bf2c2a4eea0dfc1bf049e2fba0dfc1bf150e23040e741bf839e06fc4758aab14d650ac56a41cf837e32e407882d319f650ac5b241bf837e073c5b280f111da32e20e7c1cf037e0794afd824f967a138c65d41e591822fba0dfc1cf037e2f3461f8c59163a1814404819d18b5073e55d81bf15362a1c28b8a6a837f06fc5358a8709c62b520dfc063067a073c0df89f5172e4d241cf83a12682500c9018cbb003600c42218ef5118628c465e41bf837e073c19e824f19fe2ee438381e529a2564412c41e580c6093c67d867b039e2ee451c81e50dde0cf41cf83a12682500c901801b00623bd43b08cfc849f07940e7824f1776138c579425986e20da2127c06331660e5c0f6833d26924d0414f8689073e0e841d99129049e480c099801b00623bd468041e5839e0cf40788b8117de0a7c3448c17076604ca0e7c1cf01e22fbc00886eb182d073e37783151976004467d41bf8652228c45086e9037e110c7988bba837f0ca445081bf11560cf49238679088632ec75e8cfa837f110c56a41b180c60a420cec239066d063668182ab183505760328c5b25460bdc60b413f8d9a459a094c5ef005e0a8c1a183cb3256571207cc06501da1bec5f98333119e19445a040edaf6a0d3c03286fb0e1e03b407c813f02524aa4bc3939f1186231446581e30fce1fec3fa88112ffe504463582a70d120634c23815d29a6179432883c516610636144829f23f64a1a094c06501da03e409483b103c64a742ce8c6b0df602ac0aec70f140e176427c8c83045256ac51741298df6201cb478128827f1beca7496490d1a04a62ce86330e1e5ffc8318a0681f3019463440ed8df61ba43899473114222ac40883af0d4a21e2055c7e50fce48144048e5b0e810246328863b01222254b308a4b0fea1aa495a40919efe603440186a9119637e2046c72b0606611a031c06302ca0244046816500c5024604880631b661bc40c697fe8123018c22780630da61b5c9d8408d8de219843788a7c80e310bc0654063811a01c405586f100c6180407680f9012234646c58d77311e0ff4976876300ea10648a686611b45024637880f901da018c300808d00e202ac39a873101220924647820b0252623c09f8d8530d64bb43b18075083245343308dde827f02acc47815d01961cc405587350492323c105801d05ce2b5c9ca860100ea1d8c976986b027d057637884190cc23b92094c0ed0e6202ac39a80910492323c10582e70de203e40318601011a01c46938d170d661aacc358d2b1a5a1f043308615104e10640ce40f981da018c300808d00e202ac39a86f10e6203e412482e7025206c46938d171a361234695866102ba06fc2078d22837f0f4c1fd845a82bb106456b86f31a3e617cc328e111a4634a4692847b077a5f9c28193091a1e20fc0ae8ed51a2506c639880ab0e6a0924647801d05ce2b5c9ca86f1050609dc6c28d870cc204fe300813f1afa5dcc3b1881d282a103c6bf413f8de604fa094c0ed0e6202ac39a808d01f20924647801d05ce2b5c9ca806300e21bc43798d9f1a3235dcc47848d1b4619840948d97027f3844054813c82531804055840f1b3212e479d40ed81da085c7e540ed80c60234055809101da04a46d140ed815602446b1808d1aee083468c803b00e2623c6cf86f101f2018c300866108320f243b192ed04b261bc30a8f711b310246378808d01f2018c300807101561cd4398813f0122349c68b86b30d5661b46958d2d0f8219840768615104e1064175819d9a465f9ca0a98dc8123018c378808d01f204fc300807101561cd4398988f0122361435986ab1b0e362433080ed0c2a10641758d7f07921d8c40e938f282a360cc328d7c8123) (q (ReplayFast.packedGroup 6 0x8040c1811e898f080c07882d325360ca20c1c02103051146101832103c61142190c1e3065222a443b8983064216740a7870d279a06a6556805c832b080c09b81e30e760e6401181a9032a0dfc27584c7231e2e62263c983098d13ae1bf89830e1e62245cf4195865222ac40888a10fce11ec0ca898308a2131e190859d2396167c02e447b87620942228d18f19810f5e1eb80ca863313749c241e98b1613aa0c4ccc9184a01140c4805d03d22b8c294847b19d907a60f483190a3601121bdc203127507a664e86ef1f1e32741bd8555193a07a45e0437b8a9206261bd84510312342457195b5098e578a1bdcc9d184a0624c7484fb02d65bc48174189ab6a30940c4837b1f1e32721bdccc92dae0c620f4c33514a22dd20c4c521184a0dec0f481892f8a32740b5856e86f73094664839b06f65b5c64e92511ff914c618a824c898f387c3118ffc86f70c6464e837b184a008c3448ffd08d10dee18c854319390c661bd8d0914ae15742988bc1098e07a409b9563063115c61d893d72e82201a263c37b067a0e643868a57025e04d42d384c707960902298c33d27664d04233805d02d625ac2b892b286f731941bd85b119390dee37f8d092b6a30941bd859f2c725d9ca7496ab0cf2230c4658229056a1fec5e0802319850dee612805d2f16163c290859d0b0205ac2d3853126624c741bd81e88b633194684855d2552230c3f394771849169e612816b0a6219e42b78c9d0e920eda2b8c809100e216c90286248adf33249988971263a0ad45e045319a123094ada816b0ac601740c285311939158e2cf963911621b1cb42451b8ac63324054868b053e25ac05e830f0a3630922b1c56319921cacada98b907222f022b1d6d700ba158c66496d700ba3ff4ada816b030215bc67c8571207e11942c698b9178116360c0829f0b4264b433981750bce5f1a2b8c8590abe30922b7ca57293e3094156966d2c4a31922b1ccc92b6a62e45e08567123e23f49a092330dca1b7c2a5455f8dde22c22aec5b70b3a48ec53d45298ace065c2a48c9d072e1a2c14f8129017a327c28dc29f0d16295c1d7964910121b2437f95c70fce0d246328529085208a419e93491656325a23dcb752b6a2edc23d8ffd10f111465ba84512b6a011495388112dee188c6764451993a4a9c52b8807102248145188b770bce36ec23984771ffa007c67c851b135a3194a4f84508aab25c47fe454980ba2b8c0b798e91849150e4b88c248a770e5cb0a8bdc8a5310a49a4896b01423262293c5371f650b6616c805c8a2f4eb458a8b41160253ec5a1450b8dde5b9a22dce0d0ad23a2a031ce8908b6032a009c747156e004cbe6401980c600621c8c0630721141e03192168a07018c6fa431380c60c4a158c06305610a9603182a4890b018c24241cb80c6072a27ec0630eed1256031849489e3018c7b744eb80c61efa274c06331b5134e0318ef489a3018c8c9442580c61092263c06311d112f60318eca8973018c762428b80c60a2a24ec0630c31125e03193f0891f018c4f4448d80c65e92245c0631761120e0318d588903018cc70447f80c6649a22ec0630c3d11460318b26888b018caf7442f80c65fd2216c06330711026031921e836b018c0da440380c65e8a200c0632f3d0ff6031924287f7018cb8c43e180c65a2a1eec06329550f6e03197068793018c50643c580c63c021dbc06324390ed603191b08767018c4ff438580c64b1a1b9c06329810d76031946086b7018ca1d433780c6445a18ac06324ad0c46031922e8617018c91842f780c648fa179c0630e790bae03186e685cf258cb36823281c31b8c50f840901c1096e34498b326920a7c1da89951fc106fe2a9859d1c5906562ac8304831b008cc598183993233120aec0f10ab20ca4450844318210386031870d06b61b9a05cc6ab1cf501a62c6805c80cf0194006c067001a310409b80f8801b0c1c3878067019601a407c8bd1001a30d494d80b9012e317a006c0f90dee26f454f86890e1e0a7c0268097257e188c468805318be0174508800c80d304dc033c0cb00ce03e45e88f8b18a9019e033825118822fcc2ad954480cf065c034898917a230442ad95eb2aca4af438a88a1115616740e284c90ff620441d780fb05e606542cf805d2476163c8e5806717c501a61838689073601a407092931142227c45587e70ff648144088cb5075e08a418782e305123dfc2038c3481c3156c644864f256d01a6034855b18aa1bec3278183129901a694988a1113e22ac9028069080e3152034d3b3070a0176031818d0196038465d806904b6094402e815d09d613bc6548cb919c61d1cbd28c6d090a2e5c0df8bee80bb038465d82e7197a0634065864504b609441ed85e70cf62cf45f7823903ce0bacc1a8c6d061e017492c8ad71cc50bae0708b3d031a032c322867b02ba08e40f3983518da0c3c665805c85cf03840ae82e71b1a0f4cb22825085cf063406583db1b1906360708069031a0b9c65e86572ce10b9e0708cbb167a1bf43478eff289d06360708cbb0cf6057461f86ff031a0b9c1758cbd0d1e18d455483d329da13846f442eb831a057417380a90d160e6c03486570bce3d5ca4b847928450b9e0708cbb05ce191c59e42e780d2038465d82e7197232a4276815d026e09441ee8d8d197a195c61f86ff0cf643443468de885cf) (ReplayFast.packedGroup 6 0x4814450885b0fce245c08f41938bce260c067868d28e5054e2f383cf01a6038c14c932a818b001418380230bce1c2c1758687079e56fc1ee83e107f61c3c06281b7032606fcb328263091e271c053866102a6294c8a5924b16720b340ca85e705d6535429e888682a7054c2d7806703c106fe2f383dd07f606dc0118687079e56fc1d497052ea64dec0df829d091e029c8e39324837f008c2f383dd0cea4f8cbc685d8836f0a7c9399402818b019421485e7079e0fec19488ab102222843f380a91eae081449d822900a609040a7834d06de2fcc0629734834f00bc0d341b58656032a0d9d29b191106869d38b5281db379c02e409180ca2d047b68090818b4acc4b5409180ca1c3c5868b21008a0ccc0328b4101da1bec153839b018a600405580910bce0d245988229053e065634482e3051e0ba20c6c33709a50416958862308e604144e78ed883071a2c1cb829f0252323a0b3c4f90b2611c463e415d936e183a082c29d1c3503862bf805c819343e402e40c5a676227c90284071155001606280c913061c3c33081650009031606280c90a02032c3878c83008a198456b804d2c060e8a064c0c5029e1c343878045009a052c09a80e10c1e0324834840f0f02274c50f85532c52148413187bc81931c3c02280c513060134064814b026a04bc070860f032e1d2401182a70832196c082815d09a206ec7944105826a053c386833d020a0a2c0d585a482bb0ca445087e71306047c0ae855929064ccc63f41058046053c386833d198a0e841cf828b097a00d422f84630536227417040e18e1e011456b89b71f96086c50f83dd020903263878067130601140268165008a053c1a786d102d2065c09a859922c251f474b865b1ec6407c8cf91310386051407d87890f521f240f991990b7645c49d291a2818b1c3c022870d029e019c1178ba51c56031479785af2fc2568c927840f248e19e475b40c58e1e025c011814f00ce08bc38680c501b61cac880814b01c20cf4064828b01d20274763813515a60a6c22c853b276e63dc8d784f100c50386033870d029e2e94011870f012e031406d872b2202052c1178e2b296228540518167294e0c44298818301c209948fa4183a6be4954a0640e1b0425c54b328a1f01c20efc0659277296a0e8a0b3c6e1130d052e9738c82818b03142ca92e68193034c0d9818280cf1c3c06480670ba2172c02280db80461342033c70f019207fc1038067174a568c0a7924f25de148c06d814b24f21fdc0b3830706021a24500830b09aa48cc074829908f24cac8dd849b0821052e06d806701922e940ff870d2366053cbdc870f2682011206fd2a50ab61c445f940c98192037c033814f0e1a260c06d8163032a57cc0d9814b04c6333410484eb031a4b320cac1630192037c033814f0e1a260c06d8c0d2e0a0da4b8a975f067e1e0406581b704de0636c85919e8193019c06d80c9199a06540c68103021e25aa0cac1b501b6303413480db181a5c1403381b5199a0684064802301be0ca44558811115221dc45087e7029e078cb328f4b0662529c2ce81d3137e268c2da93250ace08a4126805705820d240ca8fbb253a2fb20dac0db181a0324033801d005e00cc19f81b5043608541ee966503ca5c120dac067067e036c6068ccd034203240118c830d1615dc0e889a72685069e1a0972c8343032401183008193037c033832911421e6c06d81e303421674a85805d019232fc2cf80f105722b6a064c59f0652228442387e713061c3c06441a181be019c19488a910ee228442387e710fa260c0f1870f0342069c064c0f101923c54aaf41a786fe170c0ca81a716fe57dca1f41a1865222ac40888a910ee22843f38cbf034206545af935d04a106860788a95069906562ac85c281bf019c0a7870d07a2607428c81d32d3226940f48c6f2602320a033c1e301b6037c0ff820700ca03e44de8c4100ce1c3c590819518c6103c2f38c31008a4124acd41958e862e5445540df81be019c01b8f930341037e06d806501f2394206dc1950406019409b81e301b6008c06f81b50762102c405840d208106d65f98c4131c632ac70a8b9a81bf04dc101806503c606d437b98e318ce037a0dac19500ce080c0328137040207ec0f183b11016228c9498f831eba250c0df40db8e1e080c06d859b0e92125a06fc2511982037c99e852500b9036e19081950406019409b820103f6078c06d86e30db61bdc0da82470b1e5d940e0825119822fcc62098e3267a0ccc1d6859d11ad10365d48559174d091e0ca820300ca04dc10081fb03c60174b4c80df048e07020dac1950406019409b820103f6078c01096c50819036e0ca806700ca04dc06d8321036a05543c041b58e1e080c3a486f7290a114456781b51d45114685386371c5d06d634481b508f1036e0ca820300ca04dc10081fb03c6036c0738bd5081b01740e080de86431c3c0ca8203026e08040fd80450d12078c37083212e6e48e2190c0650a42017406f947d0381037e12886f701be33020e0c06700ca0ec440588a325263e0c7ae81bf8c664b645b04195826e078c19488ab10220654190855908f5065619488a1108e04dc10180f3032a131c0e081bf00ba1034065855b08a106fe0a781be88a35a8c2284195832a131c01081b3159d13ae0db80cb0f02103c4e441958406065419488a10fce))))) (q (q (q (ReplayFast.packedGroup 6 0x37bc2658339241e0eb406b8016803300dc3828249064e14647c98ea303c2006438e815902ca1e0420094e30982145c1738db880330b0439684cb07ca1cbc01b8705049214640f08eef080200645d78bd885831cb426583d3006e1c1412483271f26146409b983b026207841d282c11dde22b4200844708aa536c2a585512fba05544d084b485831cb426583d30e8e00dc3828249064e146409b8f931d46078438e815902ca1e0420094e30982145c13295e309690af609881e117b20d1c06c82c885633dec281803484832a0c5f5939f1791086e0a395990869080e06b93c283c3080c39680b703c1080e0f084cb059e02dcc119671088e0ac20fec661213d07861e88044836f138c0db41d38a7a018a0e6c3b102da1af20c0c31d12bd016601780330bde00d41518e8f0cea136402c417d80b251c20bac4df075902f60138044813b022479b4027817a008404e817d0302074c04881cd02ea0e7c185896b24720cb40298973004e46ba0bac68900424c14993817483a702f404b90e7013a0cf40c2816b03a6217446286890b1a30cc232868d207e56840f041d3a5160544198809d2bb207363448021057a64f204ec399013a028e14f8392813b247c05e837b017a080c05e8595073206f404e830b206e028c28285d8814702f42ca83990a260734051802122ae178436f9002839b02f401085950732038c07281fd03b6144c0e6812f0b4907361cc80bd0b2a144c010803300620b0434f89728147148c05e80210732279405181250b4902f605e833f0e92121205ec0050cf6074c3758689053e4d0405e833d02a2114c0e641d38872074c20f816b087210dc0a88005026e191c33d821b01e60eec2ff88c310f62164b4482408873107c100816b000a1bac2b1417582ea25ca20fc74909190e8e0c2833f0745073623581cc87431bb4a3642b39d62107c70b412b9e0e44ac159908281c303841d0812b2fb90f9e1f283e70a01038619c80e0886f001411c815088673a5481b8508886310ac591864718c510ae31f863516410aa615483b1164510a60559476884f16ecbc8986903f5108e266805888330e2c0348fc10742038401797dc80df10640374075883201d20fdc41903f50ffe20c83fe880b106420240cb8846032a210c4210195109621380ca883b10ac06544118866032a206c43f0195102e21b80ca880f10c406543fb8872032a1f8c4ef01950f8620e80ca87bb10f406543cf8882032a1e1c55701950ec632980ca875b159c2da43a98ace482a02ec58100b90e8e2c1805c8743161402e438b88e601721bfc57d00b90da623b805c86b716ac02e43418b5201720c5c18b00b906160c2805c867f163c02e43398b16017219bc58900b90cae290805c86530d6c27e401980560062190c1e30a7d0a563a3829486231c0494a430b8112119a0d2d8bd0349072e0e594a8860f0f0c293430189ba12da166c70920d10b062f4842485730e5c9e040b187e202c20fbc59703ed072e18481ca82a356d414884f72eda0542148c67b000906ce2ce81b2848364b42f38a3104810a3e32280ca837f11a40df428ba96a298a137ca95275a578c52e4269953e29bc12a8ae084cb03c41698a9525f5091e30d94da8393579476e4041872e04a404780a7006a04840204189872e0722002c005031102f600280bc83f300140fc4241800a2dda117c0050c99086e0029154840b00145a84201800a3ff20ffc0051c3d07ee002856483e700142b041e9800a31d20f2c00517cd07860028c5683a700145b841cd800a31820e0c005190906fe0028ab2836f001459a4151800a2c420a5c005164904160028b6281230e2cad74067852216ecb5540658b26125a002c067060e001407c80050122194499d889f240a228c03286e9274e28c467540f9873602a47ab8fcb0d1217bc4b6829d08f264a2041c30304d652a4c134067836e0c1c002809100ca019c07c8c4118c6041432092b7114222ac0418c34820b001404880650e86318a033c30707a2052c0a883291142211c3f3830707a2008c03386d1060e0c040db800500ca1c3c082816526660d2c198932d1912563cae782d307a613e42084151860e0f44002870f0cbe27c47d981510d5a06d2040d4b5247a02020dbc065000a5ed461141b38b3e03b20c8c31b063e2e720b3c31f1715037e20785e721a2525c553897b08b900160028306818b3a1c02e400d8bce0c0c133869d019d001604880050d1a1944a3940058e12179c00280cf06060194006840f0c610016062800506620ca4455881111421f9c04880df069208a464140df80ca4a9c5f94005818a1b944c185e7255e031400285e7079e0c1c0b380df0195059e34389c702ce287a06fc329018a0cf40c88005060e06cc02e85930dca229c3ae88a1108e260c04881b701be14bc23283d302824f2418f8338836701940d98c10836f017419488a110b61f442ce92ee832300142c985e7079e03141a0833f0dca07da002c0c5067e0cf4194889f240a228442d87e71146179c37480050d0e06441828fc108e601743ab89172a6607320c8c005018a06dc1e880cb06820cf4372898300ca1c3c80881bf272e0644277928300b906fe3878749081106de37296dc83270bac4c2992d18a60e5cc96829f08890316002830702a6031434385e707ba017438582eb0a1a0ca40c9829f113e) (q (ReplayFast.packedGroup 6 0x212066ca6509c629fa064cc6318460fe466340c1acda317a05eca6f16822db459095fb161902b67878a64808b39dc8bd84212305001600b8004803720e43ab886d109213fa002c04502a200141489599017900160a886ef052226cc114804502a202b4148801b0d12001401181be800b0544148801b0182032437788b310961c9c3f7929726661b3c0e08f97000903260a886ef05221c9c3f780c11166212c3d18689252e573c06486cf07a6001412781a309f20132064c7ef0036047c0118c26818303040a882912af9030618f810480830f0c1278040817b006c0f440adaac602b41488f8f02a102b600280bd036e079204dc6870716179c0a086750d1a0a24701409783be0eb2020c28f133d00c6880847f043a09845ee4027991e085474f401b804e010419e9341003664f409080530061006e013801b014e026c0e4401b804e010400d833d26820a7c1cb96150d123eac018812d024e06341f18fc880630cf49a0829f072e5854ae486891f560ab42d08fc9031e063200dc041067a4d0414f83972c2a1a247d58027012e006c018818b018202b406a817c81831a247d58041012e0cf49a0812d26920d7c14f80a11932096c23683190ce5025e14f8027072e025c09488d120ad025e19e829f26920d843448193055a013c29d4041804e0a7c3448fab072e025c37183450cea03041c980c90082034404d97ed06d22842064c3431f9664f2060c29f012e1b8c06789850d1219d474a8ea1034a01049bd896a808301040e44097853e1a241cb82bb21ce49cc0699305061a33544b58673008311c4020404d80d20e2c254403787a6483200bc017006e281c0268249002e0784060804d03fe0014375872724ba1fbc0fc947702a1013600b804d0046025c2c340c187a6030401b80171bde553410240c1819200dc28c80c10b2e04dcaa698190052124424f80cd09ea3eac1ef8c930cea3adc384835c819b55342cb80371c12324c066802301c1033601b85971c12324c00b822f2a9a0f4c0f0851903fe20a433a82a30199030606480370a02005c0a88def07a6030400b80050dd64f3a070c68b1ef60a7441482e9093619d2066c0050dd6106443c925d11865d9c0fc40c9802e00140f080c9086e054426b814a819300dc00b81fc8183005c10040b39fbe47cc2b491e8812b00bc1a1927b042e417cbf64037806e005c022408fa75a2a541198223127d005e04780170e8e030200bc08f004604c409c8519026e005c38281e1012a0574064959d1dae05640a694750e561cb421780e7099603340598ab123da0b2a066c5e900461c1428c8e5706260f2428e902481931464382808f012a05742098bd9026204e42f48023085e0d740ca40b3875a0ce49e140958a32005c38280950a3a5d8c0ac803e81633a742b48ea8812b005c382865d007e1c7c3968890811f0c9c04a84c1049204c409c8519026e005c38281e10162023c456871f02b20594395872d22ca153c2a884cb1122136c1df8e0928320f241d2826f212238dc1e7908e811f02c409881390a3204dc00b87050166132c047865d02ae01f48ec82cd0a9e033406880d507e60f241d684188167146400b87050e6e1cb419c8597259205642a7855109b60ca4907865d0dc61854337408f8272146400b87050996197406494750e5e023c2a7854b0a221054b2f895d0836127415e946327dd023e0649475002e146409b865d099602c409881390e0a07840f98ed7029a039c04783ad01d2122c059849b0a3e0d0c07040e781ce0dcc25840e98a323b5c0aa814d0e5604dc26580b1026204e400b870503c2023c1d685e903ee0f241f383c1022a0db407441f788320a920f9c0c90a3204dc00b865d0162132c09c854509b60efcb2f849d02d2023c5088c0d20a25c14a5c40c9802e146432e8159059a02c4382854f0aa2136c0478bd90996597c8ec889106ba4fba047c08b011e080a058c095026204e428c8137002e1c143a397ab296e37bc14a863302c60f4c28e8ab70cba127c07e839d0792245449c8e3b121d025612481310272146409b80170e0a078429580c90b6e1d1cbd594b71bde1644702829501624714ba3815902c614742ce85ad0682154455b83270cba5fb4bcd849f13c6386407e81f3073a213c42983c925fa1ea404a93ad16f2263c2518946812b0254a0595471d65032612481310a3204dc00b870503c20c9c06482c9065a0594160871f29c61cb41b98385112203640fb42c1802e1464382832703c204dc06482c9065a05642a882490616136c0b28329066218cc0b1865d0c36278c1678e19058216fc1ee82c701e10cb6124831b20d50c2e382854f0a9605640ab803f048e22b2064d3ad152a29745bc8475273e05ac2ce859f01910b261248139002e0784164816500fa3a5483d42c9849204c400b870503c2146416482c1059e0dcc1c280d903ee174a167c0170e0a1464a7194db02b21c742a7855109b60ca416784cb2eee0ce4b4a83ac859f136c09b8017083614e4248849f10a20bcc9e1838307390b2612480170592536c4f1816307ba386471985bf2cf10b2628c80170e0a07842008373070a03645ec82cd0826056483f80cb23f10b0628c80170e0a420c71f909b20ea05641e782770aa2427c82d80d78c36197200cc40b1c7d005e3828f930a320064964888902b2153c2a89891088e) (ReplayFast.packedGroup 6 0x167c1d68ea91e4a456c2a3902d2241006e002802d002a0dc40eb8121011605940ac80510b6e0134c6998d50dda0f0c23186330e3613942a7859d214612ac7f18241253e006cc53408b800a00b400a8371074a0dd481b8e9502c605940ac805101163e147539043038604fc7ed83810712048404881d7030a26ac8e398d5223e4c14184909b1e460abc8ac84ad21d504fea05811902f1022e9508bcb0dfe49b2023c7392c0900b6002802d002a058c0ac816506e201448da8e831ece408c023817b23721c7404583c3083a102c02691ab234e04d4246937c811704fc029824915ae09344db8140808f00141ba801506e201445808b0715fa07b452f81731f8e1d640c2402d800a00540b1815906e201448da90270b3a00b45838afd15fe50e41e1835304a60094045402d800a00540b1805106e246d4813859d02ca3a0c0bd91b9008e423409f827d078600b41284047800a1c7438d87b907b6011c1ed8053027a0bac0e9818f897a4884124417b9d060f3c141827b027e44dc96990ca827f04fc7414171802a055c877828102ca393a0abc01504ea09cc0b28eaa827f0014846827d04e60a0489b90cb2372195c9fa4051800a005402880f081172c348598b0e80bf5ef4002405186e20014b6a804d0dda01445e28afd156a2f42028c00500a21c0cbd58633258a5b5402686ed0dfe022c02f8fe326323df49eb408b8dda2c045f984430cf6093c9f387f324ba04fc6164051800a5b5402680510dda022c5878bf500be4774604408b80a2022c06e8b0081170014b6a804d00a21bb402f902b29ce2c1202fc0050e8e164c55b81710bad01465e28afd29ce2f4a026c0fd1509010e343804c802b00140ab80510326195c0c79083008600548cd97c70d1244ac13881950001010e0c79083064e0a149d6401580a2064c0c7908302ae068c346823b045a08d400a808b0d1225b40d2800100be010c25391050ce201e422a844f03ea0ab48bc91810f9a045c1dc817a834b001402881930cae063c0118d8e8347055c0d18005233601440c98657031e420c00a816b0d1e308c6638231063e2efc89593312726326cc9e911918661b8c59541a3800a055c02881930cae063c84197c7225609c4a0880010d1206561f497c30442097a0abc00500a2064c32b8633031e00546d881950e0e1c84395872f02ae2dcc5a0868f229e466ca0f8af72f8e2d6405f940d1eae069ca28971482af005c002867b00a2065438387210e5e1cac095834f232a064c32b8633031e36c4a0f8b0f16de01dc305928f017e055c14b8000832b001402881930cae18cc6d88195164204e45914195800a51d4a5b9195031e420c00a8db1031a45b481d81d7260a3a7a0c9c8ad0009063e00280511dde001400a808b00a24e5412482a70326465c0c791810ada154cabf84c5049a0754195820b042e08541d4910500020dd40a582f5051a1f3498483ff080a0ef4304918b313a466a0c7c005002e0144382818f233200542278053049a0c542a096692a91064e00294b70e0a0054851918b032613c47e5419384920a9c00a8051230215b425f83bd049a0ffc1058217042a0c5440f9105000215e498782f531d5063e9fd8004802b001400a88ac831b4eb454a91651c15005600280511dde36c4319818d2106005419393ad2256403c33d831d283e2e1a00ac005031a01447778015220a51a4000804302ae466c72a829f240e45b20abc005220a0144777868f053e2c3c94c8b328087420c13884a705f644aa00ac18d21060054021800104e2129c895916105fe45b2021c005031a01447778689004602fa00ac005054e06340288eef002a000402187210e561cbc05fd1f5017d010e00280511dde1b740e5916c802b01440c69083041e46547df805f031e1d8c3d780731cea1154227815722f2460402183b9048a0e9c00a89f9216501ce01d8072831f4c8c0fa418d936e4e5456b8053006a085410c82490b4a45b496183a482af04640ab8f5e82574ed40024051800a00fc38187210e561cbc02894b501024b2c002803f00a21c0c390872b0e5e020484194b51fea49348ca8327152a04ac1e1801706b10206040824880a3005c002803f249a465473a841d2302186c000840b22f2597c8cd860106ae4fa484184a700a2533478392ed0ec62df20c5c4af07dd00fe01f800482a3005c7c0414b80660506508829b13dd04ee33e867b189d033e1d8867d019d03f609d8141000a4de46088251063e4a9c403880f1022481443b957d31725bdc33c8bb319c2008c07e80f303da052c2b887450d4617120a5c1b319c24de4b7b414196be04ee0a080f302764ce4002413b828203cc1288151031616740a58593180604ec40892a7160d062e5e592a90886230a0a5c0050e8e09442ed81e3029607bc583417d85b200120aac02300c905460a080f302970014bde86330cf611ac70e8b1a8283168c12841398cf6507a096d4b70009049e12781e6810f021c540411f87e221c2059c4950a0e108a058c0b3023e049c09683fb0162384a096d1c90ad23f4a093c40d080e116a08fc11f081a101c748411f9d520fec8e840b3856624a420880b2820b041408f8e7f081646b208fc3e108423a12082d1a91cfa10748d240e9800a09741db8500804b001432b802481cf1f3c07840e1864a2db467380cf82da5562042c6ef07e2))) (q (ReplayFast.packedGroup 6 0x1432b80150e3605640b1805b215e3d247fb937b064e03d401c842f002e01cc01d806f0ec61d9497e877101b2001407a80150e3a024cc6a81b903760b6c1794093854e3b8c049819703323e9cc9e8900807342bc19382a701ea049407b82d51dc6005c01c91c700de065ca0740f78dca42bc193939321964d44595993c80b7001432b80150e36016c9fa982528d2652420094a904da41d47aa96cd22be0bb401d8a4300de1d8c0bf90350992454c485915a80e7416c9fa9074801f00240078073000a195c319802103b2025c33d86bd112e20449534097a5222f42044c327049241d2039c00f04e6005400496ef0c664bc4002865700e6331c12a8371188101ce1a680618fce2eda007c0050cae18cc004800f00c254c444786bd0d7619ec0bd4061961e2c3433d969f287d003e00787b10eca01ca007c20d007618cc004800f048a0a9c19382ee801f18cc004867b0dd64f9a004c061002e003c00d802d00120ccc13b80f700762afc3b287b10ec64bb40bc82b506f9003e010800e81072224002400f802e003c030407b88de4f7a007c0f704ee005400d80750ec64bb40b1815905e20c3c00780531f962b5c9ca8249027a082c0c794ed04ae2d649ef400f81ee09dc03a876910aa1d8c97692fd05e2016c84d8f3d1fd6070c846817f263e07ec007832130d6534c34890a0801309dc07b803b00122962030c017000a03dc1878015032a01ec02a8061005600bcc69837102b2058cb6a808900ea1d943b487710f56006c04b821d01064f5474f916505cd020e002819500f60154030802b005e634c00a837102b2058cb6a80f7011201d43b287710ed21eac0198117012e006c041811c812f065c82d90eb1fee4efcbc88ee3219643b40dc81ab037640dc04b81188107020c92d82b6823b43bca5491b8822f00141e9830f0c66195c1fb89052822459428b831d21622be2044c033050609f484f905b04420874ca493ef07ed01860ca801500c209f482d92f921190186002807b032a00540448657088e068c02a80f7002a416c87590d900762afc3b192fd02b2058c7a48ff703864c7c0308117097e2ac4870408980f601540ca80f7061e01ac00a808920b63b6c01d8abf0ec64bf40ac816308c23d247fb83bf006a036608b81428113001400a81a3000a015403580150e060dc4133846101b20efc31083db006901ee0358463000a065403d819d01ee01ac00a865700c60694869905b21d600f455f87650ed21dc442a837102c63fdc044805d0a5a04740af8b0116822c542fa966c82bf07b40fd411d94e229bc52f884d14c10226002801502c63fdc0ac8f49007a43ac38e8197025e04d49df8e2326424da477190cb21da0c5c18e8089037206ac0dd875502be182c01a82f321e2130c1e382d102390696002801503470dc4135419d800a0a0c13e909f20b6195c87a908c80f700bc00e819500d6005409e8163032e018c03d827d2136416c8498feb2642120484e407b800a01ac2318657005e007409e8063032e00540b1815906e2065407b830f00ea1d943b487710f621eac03d9949295212048da91b7084e3fc203dc633032e082c019802f00560074869905b1e923fdc875803d185e4efc0f88ee32d4206ac12182450c1604cc2d2807a832b01ac00a8053032a3f2cc12939502c6434c7fb813d00c643ac0cb932109e243b20cac30f15ae063e0298fcb04924e541fb8217293604f20c2c0050e361c747e5842f0432063c4cd417b8d1e2dca0bcc03b041a2964a2a84d7048905ce18f93ac82ab05bc2158b21164619ec0aa416f8dfe10a20aac0372d8105061df801725c504fe1df801707e903f60b79330805b0014016805101e65b54002874701fa2b4434186811592055453b402d800a014407996d5005903b6b6a8004805b022c002805101e6006c076802d0e0e00143a38251033a01742ca81210c665eaa090c251033a1bbca36805d0d7a121474c40ed84a21e0c00296d500b900b600296d50059030e2af87f10dde0c440014091867e036a028c02104a2006c028867b09c60fe458d405180a2008400d825118aa2d7c37f83f9094649b433e859d01da3382028c02100360944377805100ce382c11498b90cf619f45d98ce11eae022e07e8ad080bb03f453440519636138c62a402d81fa2a62010c00506e2005200dc00500a216dc00a802d02b20dc41d2801b0122022c09781350732008419f8119074601741e680c28233001481b81df27861c141958551078e1782045c0050122006c045802d002a0dc41d2837502c60564028804d078604fc0ef81190b7627740908f94827f001400a8371074a0dd41d5830906561e0409f8a5f151a539c53f413f800a00541b8814102423e5409f8fa682833ccc7a4813f83da0afa090c1c7027d0246002801b005a00541b883a506ea40dc0b1815900a216dc2cf8091012e04660028f87208a3f740b981991e4a1c1492783db31a9024600280510b3e00b400a8371206e3a540cb8119012226e208cc005005a00541b883a50732065c028859f00360dd481b816302b216dc1ca86e50dbe10b404883ab075a0bb47c389b11fba43b4890811904221e5a048c005003600b400a8371074a0dd40ac81df1f0e05cc7ee401b800a00b400a8371206e3a541d2816500a216dc1c083890122075c4d593050612006c0cb81850356) (q (ReplayFast.packedGroup 6 0x3540078103021e044408484170c36005cc6286330c02001a01bc013006a1a1c0164029990200a201ac03301aa003c081810f0222042420b861b002e63143198601008e008c10393790492001e0038028805b081c00980d50066003c20b8103021e0444084861b002e631401082f308b218cc30093790492001c01491650956596c094806908ca0174abd8264800f278c003807107ba38e46f68e5f07aa3922014cb4906ca3c5c8a090d307aa424a010c72b0e5e036407b93fd08b2005412494db06c9004e01980d5001e49ac20b802f005600740418df70e960232007c1110212018c004c0173189001e00a800902ca058c003800f01b22adc07697df1aaa00e4016400f800e0054004800f010618cc049802101e21bbc00983d300aa00dc33c803d060e00a401a815d0d160ecc198834b0fd621b4bc280e1198100d654a967b0111004e0038013002a0594031800f0106001c01e861b006a005c03340359d1a434c01a827727ca4502033c02101e6002400a867901e2046412780c0806f004c0034021802e00b4004801502ca003c0418007023214ac1e18ea70032018c8e78013007a186ca2693e5004100667c0909b04fa09cc8ac90eb318a4d12003c017000e002400c89f11f65001e00b801502b20464076800f000e020c0498037163e03cc07894770fda212c033883307a60062033c33f06560bcc2a783990b3a5e2c1694037802e03b400a8007001e05640b280371d4e3e1403a82f3037206b40334075802a05647c281bb035e019e7918fdb0f0a2df201bc009002a03b400780830c66005c640811907862c1c58d825128ee1fac945875d23fa2bc420481a0800f19e400480150e56020c033816302b200b401b800680cf005c00d403d80121cac32e8082807303640318ab7028a17642ca83370aea136c4f8920f24d6105c04186110c360ca41ed812331aa00d401086071be6093c7148e1303322b2a00cc0150012006408c815902c6036400380988033002400a800f02b2058c0418007802a0594031865d0c02185430d80191d1a40c48ea8f7321a6070c07a82f90d2605dc0038186803300540b28019007238a47278ead03860be4349803d02ee03fc0778e651be60c9ca2282a7112a396201ec20b041a3f2c71f4039881600f482190eb23e2070c07a82f90d26061a009c0150232005c00940199c02102c7c24013802600540048165003200961d291a7074a46d42058e828043102c45d909a803300540048165001e0264049801300c6197430883db0c36185401098d5238e00d401284b300d25dd4193808f00325132012c025005a093c1eb8ce7189e301cafd8aca804b009412840359d1a15ec8694025849e0f5c6554021801e0edc1cc82f3067e483c3374013802a0024007809901263ecc1f798c51d5e120c1a383b713e1003e0078009002a03dc00b83b1002a0594009400f802e005400480f702ca003c009ceab23de107420591e12556474a007c02d003600540ac811900ea00240b2800f07863a9c95083fb0a6a211c43985c10b3a06a2007cb3f02de2c7a004c0150012003c00b8021002603dc755801b005a0464b3780388027003c00b8013010618cc0a1801b1902005408c81630bb22adc2ce8b59250a2d0c0018b228027005c007801b0012008464080150026020c09b8ea70c66009408c81631c5216ec01a80bd1642382c033818d08122d6201ac67b216659b4591402596da04e45b74013990204dc5a08b430cf61d82007c017002a05940128013001200d40074157872e014c56b939505ae471c2d281af05e5003e7278375002a003c73282711c7e014c7e58ad7272a26dc1248185238e169410582171d1a065c0d58e59284a37ca01ac013001200d49c9803b246a0c9c9bd8025002a04649828c32806b393c0ab8e3f272a092401a91c6804b002400a802102320e94741402182ca0052009c01502ca002400b8025002a004c01d805b05fa60940108303022e1cac39793bd064d004e08c93f4800b004c002417986c600120b9d671000902d605a800482e30a4c002415f996e001205bc0b700090556bd5800482975f440024145af9a00120a1d2c5000904de9ea8004826355fc002412fac2e0012092c99300090476a3a800482374934002411986e2001208bc71f000903de38e800481b31d1c00240938e36001203ac719000901ce383800480d71c14002405b8e06001201dc657000900c63908004804b001400a98251c7e399413f8eab0cae05cc01280050cae51a417092ad31a90096002802f0345003e7558e4f04f23992004c06b001e00c400480250076016c01a806f80a64e5400b813c80b705c482d827b213d00d6002937b1f220054231846100aa0efc04187470e32005c763971706e205640b1812f260a24ec01a90a3029643342a7403b864e0022012c021000a0024007806b002a118c2308055077e020c395872f0e320c9c0128f93026e04c429b842f05610096007802d003600540ac8009006200949bd9305237200e60aa8b410c6a2d0a004c031001e0024035801522ba42bc13d815902c6118c7aa90092d9a0f4c0e180750ec64bf400b801b005a051498f811b23fd00c6002800f0012005401c8371000a01ac9fa93450e0600bc10f871f0e561cbc193803108c500e603580212cde52a489b400f800a002400a800f06e2) (ReplayFast.packedGroup 6 0x167c8ce8175139900d60c98633025a01fc2cf806f0d461ac48978175226500b60038059008e064c319811d0e5e1cac01a9101005a5cc4a6d800115ae012c029806d00df025c06482550d1e142c620406d802e4de402c81930c66019c0418ef91c3a01b2033c1930c6604b424c404b800e011c01694db15ae5cc408e872b0e5e00d4880804b00a74b0c0298a1e80970474395872f2202064c025806f272a02a4a4d8459053213ca025c12d064a3f8c09d808309461452016c035000e0164096804b16b219ec5b68b0d16e606cca7588c30fce00b4a3b8b20805b0164096806b029e5f0401680f91819012e01a800700b20474397872b00822d0c5878b7308d62c8cba584691665010634786fd002e4de445f4035802e001c9bc8059008e064c319812d00d60924a6d916510f2221444788c3006a1a3ca7586b70b3a1294a08859f0bc60cacc3a4035961e2dcc03b8af8800f011c01a804b006e001c0c98633025a005c9bc824929b645949f384a51d320104a084007806e005408e872b025a01142678509020e001c7e58a62808b00c4022404b808e047439594b5006a00a4531872f010100a61248017025a047439581930e5a1f5c00a816d296a4ff421a86330cba180401485c709ce01c483e4035823a1cb4395812d002e064c0358035296a05043eb85730096002496681491562062a01ac1930c6604b400b80471f02536c6408025023a1cac02880150942298c0008035225a421478484a507aa06cc08f4035808e005c0c98f8129b60474395812d00a2009400a84a114c6320431980350d1a4a3c33f860b15e900d60968047002e064c7c094db004a005408e872b00a212447a6865c804b064c270803500ce0f7400980252cbe02e2033d1832cbe2732023c11d025a005c03383ed002a011c01b8eaf318a0fbc1938213002e634a023d393008d019e039801726f20c3c0c986330d1e224c03e80730002095433d94e700ce3102041c59d0b3e16e41958015089604c203ec073061e064c319868f00fa2d040339643164101f6347867b1f8901ce02c8073161e2dcc33d846b00ce2c8a039c01726f2016418781930c6604b40398d07198e308c7138ceb00ce318c03ac1b3094501ce00b937900b219ec271806daeda2fd2033d7152e964d7a02ec0cb07c2107400a91252452397202cc03b0235015608d803700260544123405186ca140400a4047821648f4a5a8910807b5cc49d785c6807301ac96692450aa500de01b807107ba39ba01bd17b082239da01ac0cb084a39da019d3ed002900c60188e71081645d2018c3e1083a39ba017c07107ba032c73794191ce100b61b58367067a5c12015c3a51d2a40dc4e082c305724d3c1504025802a0f7472e400f80fa018a004c007004a00740048119006600ac50f800f123a4b0a007c12b00e6003a012c025002e00bc00e813d1d2a00cc015801d047d00960038165023a002400b80070202042c08680330e561cbc06c80f708b20054971937927fa3a8c39387ef07e20c12004c19302ca001e00480070cb9008637686ef0099004e1ee80cb1ce100260038033001206d2007c14f259900160028062800f004c343802100261ce4019802b003a001c50882a3071d001e019801d07e6001c0108104800f004c39c87370e56003c015802f003a17a402d803321aa001c28098090a7a100c1a083c5016619da003c033001e00741f98021002619e40038c8b005a0f14012402d8c361b942a0984f004b086c01240219d2a016c009872b023200c2009c013004200d4083811304c600b201ac01304c60074019802b143e5992016d725175e25ac12440218026098c00e80330056287c007802f0bd2005cc628063023203ac17b4013800e00bc00b98c5005a00d4193811500264b04c6a4013801e004c01980d500424354015802f003a17a44cc40358066008400790d512d900b60898107005a003c0038013006600842a0861b02d203dc270853d21aa0cac00b86e50a1a00ac017801d0bd2034c1248227027a0a240748125044a1404232803503662ef41324035a6f215ac90d885d10c62ef4872928b10064bfc8fd933307862f2a010c009004100b6011845880273a5400b98c5020a00cc02d835d001e4354c23400f805600bc00e85e900b6001c06a80d101a600cc08d81170e561cb439780d9001e0f141c282eb06ba18bc6fb8a11200e04fc00981590a9a0eb4851838b037a140404e80251d46086a009c017005e007409e400f80b6045c397800f002600b421d854106de0f2cb92402d80b6045c395800f00261b9406c872d005600bc00e85e901aa034419583ad006a087410b862f1bee04fc036866b005900d600b86e5001e00ac017801d0bd200d48e38226806b016c08b80170e5663140108301308d00b69ce80b080433a54082401381a21392007c00700b600ac017801d0bd2003c19580d1005e0ea402d81170e5e1cac015801d054601640b98486801f1b9408b872f0e5a06f4083809f0972018c29e8a7301620caa003c103021e03540078033000e4354041801700be105c313811102121cbc3958459318a09249fe94e3175e3a8c5a4826506ca473c1e18050800f081c0098035005a19e401980d5001e040c08781110212105c30d8017318a00840699379006e001c1148219042e02dc8338025086a4bec0a340078066)))) (q (q (ReplayFast.packedGroup 6 0x2e00580f080230044078802500422c7c2718c5e804303c4a3b966d0fce19ec40480bd254e3302008c0170042010402c802500ce003c034801103da13ec4728b8d164230d4b7392bf027501a658a84e31881019ea3b95fb2cda1f9428a920503664aa202cc04100ce01641fc807b0cf600745374059804a0162033c0cd1579016653084e3153d010602080af061e009402a84431012230c1ec8e63074a46f401790290b764aa4007874480ab2c3418f8bf28083005c0108e2700b20154685804104464eb400882e500bb19ec5c2405997d63f8c9114055802e008401292bf074a44ec9bd90392052629c33d922316022f1437f92bf17e62f5c33d833b20b2037404d8bf480a72b5c012868b015204d47e5823f000e1162028c64717e5013600b8c811b722c02025cb0d1846539c5f94049802e021a023c05f01e1010652e8d0a803f08f48de400f803e1a3c3468041001e2c8c6218c3728562f4a007c67b0dd6003c57e976d1789003e0238c29162a01240068127001d012658a82390c8e0c9c1248017002641e4128803b024d011e0238233064e092427183a515d20c7483640478cf61a2401184e3008b11a4589404198c62c846208bd1186a5cac953833532722e3200fc68f0d1a01046318c412eea005c5c68c550cfe060400f40418d1a005c023805b008a18cc1478647022e023402040478d1e2c8c2718bd2808b011457e8bc517965dd418f82331a1600ec01a40458cf600f411987ce80831a3c3468b230bce02d2006c68912da016c01d9849001a643c7a6403d92da1a241cb829f007a30ca01fc06901b500f60038c8e8073398c6199119053e4c143719272806f015ca9e400181ee000201ac24f24bd00ce0268121011500c64b180f0805f058c000402d80b6179c31640298d5e21e2013c4ed17d5009608c8000803b00040568a5d054e08a408c823904562a7c47c86ff0666128c00e826915c217e452592810d2e1a640e287f30fea1fec40583af061e03ec73187cb06ee2aba00ec001015a046411c8a9f14ba0074565868b0976590c34698472eea0a24c068aae803b000408c8239153e02b433e80c28013143c004824f12062124299400980121bb406c8b0d019e301cc5c859301b62e12004c00102320024012852b01b20074a3b87e71012009c9538b48804f164c12c401d80020464004802507ae1bb406c801d189e2c842c9831f02f20cbc07e8679171a0ed461a40258a1e036490691ff178e19f46278c350cfe06c45c6401d8002046431982a900b6055200ac72f0e560c0c01382fd25a62f72009c31b02cd003e00b8250801713b45e44009849e19ec9064007a6f64c12001d3af009200241264001823a1cac3978001000e003c1818003004e4e4c9cd9922800700040078303032604b400b8327002a007400183c3004a035c009800b2cf201748934013a96a01140098032804b463424483550061000e0008327001e0c0c001910704965c8a001c1930002003cca491a10606047439580030d1e611c5ce4003864e00048968193001e65248d0801d0dda1a9418f868f15ce000c574401d802e04b4193819304a200741ac982f2259007600b812d01e6005419381930c660fc433f96930555005608e800f000201ac02c84010e560c0c0c999490dc219c2007c001023a1cac035801d001e016427486e104bd003e01f8025001e00040c9812d0c2e00a400a814f007100a619389cd019646243559126804b0074000811d0e5e1cac0c98029007600948b0918d051500a6a2f80be804b0474395872f2202003c0038001004a4e4c37a847c804b003c0228017023a1cac7c083ef000e04b453189050142029c1048322803b003c0a78654801f053c0c980010c36047439583e304bd001e000819301c60534003800f0c362474016815e801f001c0a6806b2e4e4d6a003c0d101c600040c9812d002e09b4133803b0c360074c628851001d000600080e501c6001c02c869f004a064c2279727023a1cac396812d0fae4deca5c4007800203440c980251b820474395872d025a1f5c0038051296a4ff2012c00126f6064c09680290076214400a8025006d00a6014800101ca038c34f802d22e600040a6868f161e2d0c000937b01c6057c59183f90d4a448a016c1d103b605a2014c00101ca038c34f937b29b609244b68fca800f00049bd80e501a20474395812d10a200f400a8007296a15cc01493af14c5001e02a802e8003001c0c9802d089e000496186e5304100060258007005a064c22b801508aa0164023811d0e5e1cb439580010082171c01a867b00ce13b404185bf1df2014c18f86ab04e20644656908905c619ac254405382c2400201ac12d032618cc02c8457002a113c035807f006a01bc2df832b0d6240040ad8550808304b40c9800700b200b422b8015002e4de40298b4116e62c8402086b11759014e33d80530cf611ac2af956d1645014e31980f1161e2c0427686fd0d1e4d2caf18b0515ce53fc52f404b805a001c0c9844f08ae011c096806b136e4e5456b83fd00a60cac025807100da2db2038c06b272a26dc56b83fd065608a40c98457089e19ec0c98633025a039c036c0150b3e01b48ce85530b7e056c80e406d825a0eb426f90372971012e035802d000e4e544db8ad707fa0cac0c98457002a0164023812d000200d433d806700da) (q (ReplayFast.packedGroup 6 0x12c09b83c301e2007c5f1980d2c920a2416e401f836248247f18378802b0084006400f8cf6067c006c00f001a004601d8002801b2c045fa800d16f63b245f9400f97e6005c58083b104a2093c0068b7b0d063cfc2ff887d111e220c3e38249064e0c6c83b828707ba1af2006c01717e600345808251000619ec007824f00762fd41d08a22801f2fcc33d8003001a2c04007803b17ea2b04a4c8a22801f2fcc33d8003000218cc344800d16021974017800f0d1a4824c238bd70512004444781cd0d7a2fac27083f1156e03c2008c7fb004a47ec5e2400f80062fcc33d8633001a1adc447888d10fa481498686c50e8100360068bf5004a003a006c601004a0032007c017000e0c7c5e286ff06362dec128830f000600042fd802f00760154127801117ae0cec344800f0d1a1aac7a6801b0046036c24980b3066e1402007c0170cf60c7c128824f0dfe18cc0078a4b04e217fa008c67b007600bc3199209001e17fc1148e62801f18cc43d887d240a223c39f86b50b3a13841f885d901e10036003831f0019001e00b800b160e2c34001800f15ce001c008803b160200041c88a5f002700240be4011961e005c34786fd0cf6320445f4007801603c4586800300160044009830f000d004e00b867b160232049114011802e19ec5838c81078600ec3b08b0e800f005c33d80030016003c5738b011902001c114863327ae005c5838b0103da297c4cf89053125003e00b800b1602320433f80af2445002e012800b00262c52005c003070e2c8400b8b1b190218cc33d800f117e1b1437e800b1859001e003801500f6005c0018633160e2c3498a8010802b2c04003801386664a5c33d8b408017002c5914007800e009457e4011a4be2c3c005c03b049d001e0018633004a49a45904003804a002c11480110006258c33d8b21001608a4008800312c619ec03d8b408007004c005802504924e540018689053e00f4be3896b0312013c4f7989d0b41000e009800b0492482402f8011001608a4001807b000e330433d8030800f00440058229000601ec37f86ef2b561f943f792050e4e1cfc0d985148007004c0058249072e2b5c4db805f002208a4012800f09c6317c001937b000e0b1496989ef15be0e4c19881eb00ae05aca4a834906a204ec3f296b10085000e0128015063e002c06f8002802b009403480108007005c7c083b1228a458c001840b1cd1004e00886ef001608a401280130e4e4bec40887ef2b5630a49538b128027017c008800b0452009433d867d196a00543f280130dfe0ccc03d92051956330463897670135005633d801f002a0044012813b188225c461a401f8492002a00ac00b04920094005822900220d34009805f0dde1fbc39387e7101204cc3f29205074a00543a0868d0d421a9489d82c53091005636486ff18821fa4953844880271f949028a31004a0044005822900261d0437f8c37188631dc59140138fca481451880110dde1fbc39387e7101204cc35283af198d00460088046801b2c040068bf48023009400a80170b6e0044012801f003634847f1800b04924de494780130d1a00f200fc01726f200447f188791012009c27692a7160900460128011074a005400f91bd0b7e00bc814401f802e009400a800b136e4de400d801f061e4dec969811327ce00b433d804a803f00940088013002b005c9bc8015003e1abc354831f117e1bfc57e401f802e4de4911867b0d42590c5e8401580a22c02009c017004a0e949bc913b237a015433d89db005e4a3c9029029001e16ec9544011802e002c56b82490b6e00941cb801107e2006c21983ed01460e348734011802e002c12483970d162b5c9ca89b70b6e0094008803700ae2b7c12685a514223a54003903703ae26ac0158459061a128480685f10b7e006a008c00b04920e5c4db80530022002c12481830016092401297c700790046005939515ae26dc01280112db6016c1fe844d12f5004609b872d00b609241cb8ad7272a26dc9e484632fa60ff493d809506fd0036a7380dd1789002e012800b001a1bac323828f0c6a19ec008801315fa1bfc3244013801a002c01286eb0c8e0a3c31a867b0022110c1fc88c3001e10c43a281430b3a2c7c22980c480232c545a186ff2285003600b800d0022002c0129379009610c437f833301560d240098b7314622eb401488c280274a9c13a8b92801b005c008800b004a4de4009831f0762488c09b86a12c8600345e84013804a2c840b78b0c8023004c02d81550016250c0128bf3188200445a04013804a31045a080dd198d00461d880c7026e00445cd400d81b2002c1d886ef128600940178c5f001a004600a80a5081e01e422f95cb29c60fac690400d804a003c18f832716f22e3483b8fe70b7e1ae2005c05f0016007cb36867d0cf6007c009800b002200947ab8515064a2d64251831f01ba590c675868d005e00342808638803f004c008801f1eae3f8a00fc01726f203c4009800b0dfe009498c88bf0b3a1a3401c83a5005e007a009c32700260104010804c80834eb45bd80af20f1008600b9379063e62e402e92228027002c0098bbd21be3a8c03a916480271bbc005875707f24a2c9d695aa801700940058327046641e4a0880130cf61f3c57e400b802e0094007819b00220e6c7ab86890276224c947830f1cc6002c03496e70089) (ReplayFast.packedGroup 4 0x7e0008017003e164c0018633003200140178007156e1384010867b0065008611c80030c66093cb19401f800618cc0028019000e08e401a801701e60fc416f4019800a002c00c801b89c6001200cc001001e331c01780050dde00945a08019000618cc01d801b156e138403280232822437c9f3401b802e000462082511982031c1e18b9b046e00fa00cc02518820ccc28a9296801f0094007800d000e037462040158cfa0f5c906400fa9ce001a000c0010005003600284e3000d0016003800f004200140088c22800b000c3198021002a003c0068c23063e0014a5a801909c20094b508b850bce1a24470896b0051006600b8019002e003c0178c110006000400a801e800b005c007802f1822000c0008015000a006c00fc5df156e0cdc7f180492bfd006e00b8005003303c41f8801a800b00840078c230006001430d8015001a0c7c00084e1003e03c428083ed28f6278c54584090491001600b8003002a0034007831f26f20004319800501e20fc4a3d8a8b0032140420497fd1709006600b80151d4e018c0128018800b00bc002801f801e003418f80211846000c0008633002a13840128bd12d422e142f38689003e2384014c3a52271009e32e80028043539c0064015802a000c3198001004a003c5e880170dfe00340078c11063e))) (q (ReplayFast.packedGroup 3 0x8e00680090b2a009c33f80230025009e001859500320014005831f0c661bbc0b8400180020242011c0010909005e00b80f28043005c9bc401f8002123200ec0010811005600b8ce08027005c5d94009801a005c0458009003200140128007002a008c6274009803e00240128019000e001454f801d282d002600b8019003e022c00280090786009400980070046317a004c017000a006400f808b004e001c01781dd1f6a00840f68019000a077433f80070012008e0309476801300040128fb5005e2e3462f81530b26002455b85db06b6294a010c001002e0064002831f2a06402c40483270fce0094adc8157039d) (q (ReplayFast.packedGroup 2 0x4a9c09788112dee33aa001c02500320014010800f0002000c00386330022138c18f8e2718c653a40d98cea80030034003800b0012001400c86ef063e033c1978013003a052c0008ce707860fc495040139756007c5c88a93075d002e004800500321bbc001800b0c6600340118017019e021400a801d0025) (ReplayFast.packedGroup 1 0x40088003001e001c00d8cc7004a0014631941706661bfc95382731725000e000800300320014010800f0022001c00080bb1a0e009463184a30b3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40344 : (runProg 6 (evenMask 217) (s40344,get4 s40344 0) p40344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h56 h63 h64 h74 h76 h84 h90 h96 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R Z7434 u28 28),(R u1 Z3 1)⟩,⟨(R u76 Z795 76),(R Z4451 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1788,(R Z5361 u90 90),Z1788,Z1788⟩,⟨Z2613,Z6759,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,(R Z7525 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,(R Z4940 u90 90),Z986,Z986⟩,⟨Z1928,Z5535,Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z6850 u31 31),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4103,(R (R Z7643 u28 28) u31 31),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u120 120),(R Z5823 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3033 57),(R (R Z6992 u28 28) u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z631,(R Z4284 u90 90),(R Z7749 u28 28),Z631⟩,⟨Z1476,(R Z5200 u90 90),Z1476,Z1476⟩,⟨(R Z2344 u125 125),Z6425,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3386,(R Z7279 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3645,(R Z7455 u31 31),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z4531 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5401 u90 90),Z1822,Z1822⟩,⟨Z2655,(R Z6783 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z289,Z3859,Z7560,Z289⟩,⟨(R u117 Z1064 117),Z4964,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R Z5590 u96 96),Z1963,Z1963⟩,⟨(R u56 Z2879 56),Z6871,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4139 u84 84) u96 96),Z7679,(R u74 (R u65 Z418 65) 74)⟩,⟨(R u56 Z1202 56),(R (R Z5096 u84 84) u114 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6001,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3120 u108 108),Z7026,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4320 u96 96),(R (R Z7765 u28 28) u108 108),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1591,Z5248,Z1591,Z1591⟩,⟨(R u63 Z2409 63),(R Z6518 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3456,(R Z7316 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,Z7478,(R u1 Z42 1)⟩,⟨Z884,Z4643,Z884,Z884⟩,⟨Z1838,(R (R Z5437 u96 96) u114 114),Z1838,Z1838⟩,⟨Z2675,(R Z6802 u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z309 7),Z3881,(R (R Z7593 u28 28) u108 108),(R u7 Z309 7)⟩,⟨(R Z1101 u30 30),(R Z4989 u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),(R (R Z5632 u96 96) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),(R Z6922 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4183 u84 84),Z7707,(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),(R (R (R Z5121 u84 84) u96 96) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2230 107),Z6209,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7213,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4362,Z7798,(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5301 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6606,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3506,(R (R Z7358 u28 28) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R Z7502 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,(R Z4906 u84 84),Z956,Z956⟩,⟨(R Z1869 u108 108),Z5492,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6832,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4066,Z7618,(R u71 Z329 71)⟩,⟨Z1123,(R Z5042 u114 114),Z1123,Z1123⟩,⟨Z2030,(R Z5711 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6965,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z4247,(R Z7727 u108 108),(R u76 (R u74 Z583 74) 76)⟩,⟨Z1374,(R Z5152 u84 84),Z1374,Z1374⟩,⟨(R (R Z2265 u12 12) u43 43),Z6354,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3341,(R (R Z7253 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z754,Z4416,Z7825,Z754⟩,⟨Z1735,(R Z5333 u90 90),Z1735,Z1735⟩,⟨Z2507,Z6686,Z2507,Z2507⟩,⟨Z3546,(R Z7392 u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7439,(R u1 Z7 1)⟩,⟨(R Z808 u96 96),Z4471,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u107 Z1793 107),(R Z5368 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2632,(R Z6769 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R Z7530 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z4945 u90 90),Z1023,Z1023⟩,⟨Z1943,(R Z5545 u114 114),Z1943,Z1943⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6856,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4116,(R Z7649 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),(R Z5841 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6997 u28 28) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z641,(R (R Z4289 u90 90) u114 114),(R Z7753 u28 28),Z641⟩,⟨Z1485,(R Z5206 u90 90),Z1485,Z1485⟩,⟨(R u126 Z2377 126),Z6446,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z7287 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3653,(R Z7459 u31 31),(R u65 Z28 65)⟩,⟨Z864,Z4559,Z864,Z864⟩,⟨Z1826,(R Z5418 u96 96),Z1826,Z1826⟩,⟨Z2659,Z6788,Z2659,Z2659⟩⟩,⟨⟨Z293,Z3863,(R Z7578 u28 28),Z293⟩,⟨Z1077,Z4969,Z1077,Z1077⟩,⟨Z1971,(R Z5600 u96 96),Z1971,Z1971⟩,⟨(R u56 Z2885 56),Z6875,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4146 u84 84),(R Z7691 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5103 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6014 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R Z7032 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z681,Z4328,(R (R Z7772 u31 31) u108 108),Z681⟩,⟨(R (R Z1603 u96 96) u127 127),Z5261,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u107 Z2428 107),(R Z6538 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,(R Z7328 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,Z7482,(R u65 Z64 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4655,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1848,Z5447,Z1848,Z1848⟩,⟨Z2680,Z6810,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R Z7599 u31 31),(R u7 Z316 7)⟩,⟨Z1105,Z5002,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R (R Z5641 u96 96) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6933,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4195,Z7713,(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5128 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2235 107),Z6273,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7222,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4370 u96 96),Z7803,(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5316 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z6626,Z2482,Z2482⟩,⟨Z3517,(R (R Z7366 u31 31) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3753,Z7510,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R Z4911 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u53 53),(R Z5510 u96 96),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),Z6837,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4072 u96 96),Z7622,(R u71 Z333 71)⟩,⟨Z1127,(R Z5058 u84 84),Z1127,Z1127⟩,⟨Z2041,Z5736,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6973 u31 31),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4256 u90 90),(R (R Z7734 u28 28) u31 31),(R (R u76 Z597 76) u108 108)⟩,⟨Z1390,(R Z5167 u84 84),Z1390,Z1390⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3355,(R (R Z7261 u31 31) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z768,(R Z4428 u96 96),Z7835,Z768⟩,⟨Z1749,(R (R Z5340 u90 90) u96 96),Z1749,Z1749⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,Z7405,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R (R Z7444 u28 28) u31 31),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4494,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1802 107),(R (R Z5376 u90 90) u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2642,Z6773,Z2642,Z2642⟩⟩,⟨⟨Z247,Z3828,(R Z7537 u31 31),Z247⟩,⟨(R Z1047 u53 53),Z4952,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1951,(R Z5560 u114 114),Z1951,Z1951⟩,⟨(R u56 Z2831 56),Z6860,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4126 u84 84) u90 90),Z7660,(R u71 Z369 71)⟩,⟨Z1183,(R (R Z5086 u84 84) u90 90),Z1183,Z1183⟩,⟨(R u57 Z2091 57),Z5966,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3092 u64 64),(R Z7007 u31 31),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z649,(R Z4294 u90 90),(R Z7757 u28 28),Z649⟩,⟨(R Z1496 u125 125),(R Z5229 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2386 126),Z6486,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R Z7298 u31 31),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,Z7463,(R u65 Z32 65)⟩,⟨Z875,Z4582,Z875,Z875⟩,⟨Z1830,Z5423,Z1830,Z1830⟩,⟨Z2665,Z6794,Z2665,Z2665⟩⟩,⟨⟨Z297,Z3873,(R Z7584 u108 108),Z297⟩,⟨Z1086,Z4974,Z1086,Z1086⟩,⟨Z1975,(R Z5609 u96 96),Z1975,Z1975⟩,⟨(R u56 Z2894 56),Z6881,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u76 (R u74 Z470 74) 76),(R Z4162 u84 84),(R Z7695 u28 28),(R u76 (R u74 Z470 74) 76)⟩,⟨Z1235,(R (R Z5109 u84 84) u114 114),Z1235,Z1235⟩,⟨(R (R Z2159 u10 10) u46 46),Z6053,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u126 Z3204 126),Z7196,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u74 Z689 74),Z4340,(R Z7782 u31 31),(R u74 Z689 74)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5270,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6549 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3489,Z7340,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,Z7490,(R u65 Z68 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4675 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1856,Z5462,Z1856,Z1856⟩,⟨(R u56 Z2684 56),(R Z6814 u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4050 u84 84),Z7606,(R u71 Z320 71)⟩,⟨Z1112,(R Z5015 u114 114),Z1112,Z1112⟩,⟨(R u71 Z2012 71),(R Z5666 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6942 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4203 u96 96),Z7717,(R u107 Z535 107)⟩,⟨Z1355,(R Z5136 u84 84),Z1355,Z1355⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6309 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3322,Z7241,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z739 71),Z4379,Z7809,(R u71 Z739 71)⟩,⟨Z1706,(R (R Z5321 u90 90) u114 114),Z1706,Z1706⟩,⟨Z2490,Z6642,Z2490,Z2490⟩,⟨Z3524,Z7371,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z164,Z3758,Z7515,Z164⟩,⟨Z971,(R Z4916 u84 84),Z971,Z971⟩,⟨(R u117 Z1903 117),(R (R Z5515 u96 96) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6841 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4080,Z7626,(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5063 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z5766,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6978 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z615,(R Z4266 u90 90),(R (R Z7739 u28 28) u31 31),Z615⟩,⟨(R u76 Z1430 76),(R Z5176 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6390,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3373,Z7266,Z3373,Z3373⟩⟩,⟨⟨(R Z779 u12 12),(R Z4432 u96 96),(R Z7845 u108 108),(R Z779 u12 12)⟩,⟨Z1760,(R (R Z5345 u90 90) u96 96),Z1760,Z1760⟩,⟨Z2573,Z6725,Z2573,Z2573⟩,⟨Z3572,Z7412,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7448 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4515,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5392 u90 90),Z1818,Z1818⟩,⟨Z2647,Z6779,Z2647,Z2647⟩⟩,⟨⟨Z271,Z3833,(R Z7553 u108 108),Z271⟩,⟨(R u117 Z1053 117),Z4956,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,Z5570,Z1955,Z1955⟩,⟨(R u63 Z2843 63),(R Z6865 u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4134 u84 84),Z7675,(R u1 Z398 1)⟩,⟨Z1193,(R Z5091 u84 84),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5986,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3104,Z7016,Z3104,Z3104⟩⟩,⟨⟨Z654,(R Z4308 u90 90),(R Z7761 u28 28),Z654⟩,⟨(R u126 Z1536 126),(R Z5240 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),Z6506,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,Z7304,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z7472,(R u1 Z36 1)⟩,⟨Z879,Z4624,Z879,Z879⟩,⟨Z1834,Z5429,Z1834,Z1834⟩,⟨Z2670,Z6798,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z305 7),Z3877,(R Z7589 u28 28),(R u7 Z305 7)⟩,⟨Z1095,(R Z4981 u96 96),Z1095,Z1095⟩,⟨(R u7 Z1984 7),(R Z5625 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6906,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u76 (R u74 Z481 74) 76),(R (R Z4168 u84 84) u114 114),(R (R Z7701 u31 31) u108 108),(R u76 (R u74 Z481 74) 76)⟩,⟨(R u57 Z1245 57),(R (R Z5116 u84 84) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u74 Z2180 74),Z6082,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u126 Z3208 126),Z7204,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u74 Z695 74),(R Z4346 u114 114),(R Z7789 u31 31),(R u74 Z695 74)⟩,⟨(R u1 Z1663 1),Z5285,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z6577 u31 31),Z2459,Z2459⟩,⟨Z3500,(R (R Z7353 u28 28) u31 31),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7495,Z88⟩,⟨Z940,Z4702,Z940,Z940⟩,⟨(R Z1865 u108 108),Z5481,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6824,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4059 u90 90),Z7613,(R u71 Z325 71)⟩,⟨Z1116,Z5034,Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z5691,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6955 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 (R u74 Z575 74) 76),Z4227,(R Z7723 u108 108),(R u76 (R u74 Z575 74) 76)⟩,⟨Z1369,(R (R Z5142 u84 84) u114 114),Z1369,Z1369⟩,⟨Z2254,Z6325,Z2254,Z2254⟩,⟨Z3331,Z7247,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z746 71),(R Z4400 u114 114),(R Z7813 u108 108),(R u71 Z746 71)⟩,⟨Z1724,(R Z5328 u90 90),Z1724,Z1724⟩,⟨(R Z2502 u108 108),(R Z6658 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3531,(R Z7384 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3763,Z7520,(R u76 Z182 76)⟩,⟨Z977,(R Z4931 u114 114),Z977,Z977⟩,⟨Z1919,Z5525,Z1919,Z1919⟩,⟨Z2772,(R Z6846 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z341 7),(R Z4097 u114 114),Z7636,(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5068 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,(R Z5777 u114 114),Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z6985,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R Z4272 u90 90),(R Z7743 u28 28),Z625⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5193 u90 90),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2334,(R Z6409 u28 28),Z2334,Z2334⟩,⟨Z3380,(R Z7274 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z783 u12 12),(R Z4444 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1764 u114 114),(R Z5352 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2582,Z6752,Z2582,Z2582⟩,⟨Z3589,(R Z7419 u108 108),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7435 u31 31),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),(R Z4462 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1789 u43 43),(R Z5363 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2619,(R Z6760 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R Z7526 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,(R Z4941 u90 90),Z989,Z989⟩,⟨Z1931,(R Z5536 u114 114),Z1931,Z1931⟩,⟨(R u62 Z2790 62),(R Z6851 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4113,(R Z7646 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,(R Z5826 u114 114),Z2078,Z2078⟩,⟨(R u121 Z3046 121),(R Z6993 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,(R Z4286 u90 90),(R (R Z7750 u28 28) u108 108),Z632⟩,⟨Z1479,(R Z5201 u90 90),Z1479,Z1479⟩,⟨(R Z2345 u125 125),Z6426,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3388,Z7281,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R Z7456 u31 31),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4535,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,(R (R Z5403 u90 90) u114 114),Z1823,Z1823⟩,⟨Z2656,Z6785,Z2656,Z2656⟩⟩,⟨⟨Z290,Z3860,(R Z7561 u108 108),Z290⟩,⟨(R u117 Z1067 117),(R Z4966 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R (R Z5592 u96 96) u114 114),Z1965,Z1965⟩,⟨(R u56 Z2881 56),Z6872,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4142 u84 84),(R (R Z7688 u28 28) u31 31),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1203,(R Z5097 u84 84),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6002,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3121 u108 108),(R Z7027 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4322,(R Z7766 u28 28),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R Z1600 u96 96),(R Z5252 u114 114),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u63 Z2411 63),Z6526,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3458,(R Z7322 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R Z7479 u108 108),(R u1 Z45 1)⟩,⟨Z885,Z4644,Z885,Z885⟩,⟨Z1841,(R Z5438 u96 96),Z1841,Z1841⟩,⟨(R u56 Z2677 56),Z6804,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z310 7),Z3882,(R Z7594 u28 28),(R u7 Z310 7)⟩,⟨(R Z1102 u30 30),Z4995,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5633 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2937 57),(R Z6923 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4184 u84 84),(R Z7708 u108 108),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1279 121),(R (R Z5122 u84 84) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2232 107),Z6226,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7216,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4363,(R Z7799 u108 108),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5313 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6610,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3509,(R Z7360 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,Z7504,(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R Z4907 u84 84),Z958,Z958⟩,⟨(R Z1870 u108 108),(R Z5494 u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u117 Z2746 117),Z6833,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4067,(R Z7619 u108 108),(R u71 Z330 71)⟩,⟨Z1124,(R Z5045 u114 114),Z1124,Z1124⟩,⟨Z2032,Z5725,Z2032,Z2032⟩,⟨(R u121 Z2962 121),Z6966,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 (R u74 Z584 74) 76),Z4248,(R Z7728 u108 108),(R u76 (R u74 Z584 74) 76)⟩,⟨Z1379,(R Z5155 u84 84),Z1379,Z1379⟩,⟨(R (R Z2266 u12 12) u43 43),Z6358,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3351,(R Z7255 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z758,(R Z4422 u96 96),(R Z7827 u108 108),Z758⟩,⟨Z1739,(R (R Z5334 u90 90) u114 114),Z1739,Z1739⟩,⟨(R u57 Z2509 57),(R Z6694 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7393 u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7440 u108 108),(R u1 Z12 1)⟩,⟨Z811,Z4485,Z811,Z811⟩,⟨Z1794,(R Z5371 u90 90),Z1794,Z1794⟩,⟨Z2634,(R Z6770 u31 31),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,(R Z7533 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R (R Z4946 u90 90) u114 114),Z1025,Z1025⟩,⟨(R Z1946 u46 46),Z5546,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z2818 126),Z6857,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4122 u84 84),(R Z7650 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u120 120),(R Z5855 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3059 121),(R Z6999 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z644,(R (R Z4290 u90 90) u114 114),(R Z7754 u28 28),Z644⟩,⟨Z1487,(R Z5209 u96 96),Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z6450,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7288 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R Z7460 u31 31),(R u65 Z29 65)⟩,⟨Z866,Z4562,Z866,Z866⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨Z2660,(R Z6789 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z294,Z3864,Z7581,Z294⟩,⟨Z1079,Z4971,Z1079,Z1079⟩,⟨Z1972,(R (R Z5602 u96 96) u114 114),Z1972,Z1972⟩,⟨(R u56 Z2888 56),Z6876,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4150 u84 84),(R Z7692 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5105 u84 84),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2136,Z6022,Z2136,Z2136⟩,⟨(R u126 Z3201 126),(R Z7179 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z683 74),Z4330,(R Z7777 u31 31),(R u74 Z683 74)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5262 u114 114),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2431,(R Z6542 u28 28),Z2431,Z2431⟩,⟨Z3472,(R Z7333 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R Z7483 u108 108),(R u65 Z65 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4666,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1850,(R Z5448 u114 114),Z1850,Z1850⟩,⟨Z2681,Z6811,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z317 7),Z3886,(R Z7600 u31 31),(R u7 Z317 7)⟩,⟨Z1107,(R Z5006 u114 114),Z1107,Z1107⟩,⟨Z1998,(R Z5645 u96 96),Z1998,Z1998⟩,⟨(R u57 Z2945 57),Z6934,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4199,(R Z7714 u108 108),(R u76 Z525 76)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5131 u84 84),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6286,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3318,(R Z7223 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),(R Z4371 u96 96),(R Z7804 u108 108),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5317 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z6630,Z2484,Z2484⟩,⟨Z3519,(R Z7367 u31 31),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3754,(R Z7512 u28 28),Z141⟩,⟨(R Z967 u84 84),(R Z4913 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z5511 u96 96),Z1899,Z1899⟩,⟨(R u117 Z2761 117),Z6838,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z334,Z4074,(R Z7623 u108 108),Z334⟩,⟨Z1128,(R (R Z5060 u84 84) u96 96),Z1128,Z1128⟩,⟨(R u56 Z2042 56),(R Z5738 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6975,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z599,(R Z4258 u90 90),(R (R Z7735 u28 28) u31 31),Z599⟩,⟨Z1391,(R Z5170 u84 84),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),Z6378,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3357,(R Z7262 u31 31),Z3357,Z3357⟩⟩,⟨⟨Z773,(R Z4429 u96 96),Z7836,Z773⟩,⟨Z1751,(R (R Z5341 u90 90) u96 96),Z1751,Z1751⟩,⟨(R u121 Z2548 121),Z6720,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,Z7406,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R Z7445 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),Z4495,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1805 107),(R Z5380 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2644,Z6774,Z2644,Z2644⟩⟩,⟨⟨Z268,Z3829,Z7541,Z268⟩,⟨(R Z1048 u53 53),(R Z4953 u96 96),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1952,Z5564,Z1952,Z1952⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6861,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4127 u84 84) u90 90),Z7667,(R u71 Z370 71)⟩,⟨Z1187,(R Z5088 u84 84),Z1187,Z1187⟩,⟨(R u57 Z2093 57),Z5970,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7009,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z650,(R Z4295 u90 90),(R Z7758 u28 28),Z650⟩,⟨(R Z1497 u125 125),(R Z5235 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2388 126),(R Z6493 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7301,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,(R Z7464 u108 108),(R u65 Z33 65)⟩,⟨Z876,Z4583,Z876,Z876⟩,⟨Z1831,Z5424,Z1831,Z1831⟩,⟨Z2666,Z6795,Z2666,Z2666⟩⟩,⟨⟨Z298,Z3874,Z7586,Z298⟩,⟨Z1088,Z4977,Z1088,Z1088⟩,⟨Z1976,(R (R Z5611 u96 96) u114 114),Z1976,Z1976⟩,⟨(R u56 Z2897 56),Z6903,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4163 u84 84),(R Z7696 u28 28),(R u74 Z473 74)⟩,⟨(R u57 Z1239 57),(R Z5110 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u10 10) u46 46),Z6058,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u126 Z3205 126),Z7197,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u74 Z690 74),Z4342,(R (R Z7783 u31 31) u108 108),(R u74 Z690 74)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5271 u114 114),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u107 Z2440 107),(R Z6562 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3491,Z7346,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3727,(R Z7491 u28 28),(R u74 (R u65 Z69 65) 74)⟩,⟨Z917,(R Z4686 u114 114),Z917,Z917⟩,⟨Z1857,Z5466,Z1857,Z1857⟩,⟨(R u56 Z2685 56),Z6816,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4051 u84 84),Z7607,(R u71 Z321 71)⟩,⟨Z1113,Z5019,Z1113,Z1113⟩,⟨(R u71 Z2013 71),(R Z5681 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z6948,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4211,Z7718,(R u107 Z538 107)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5138 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6310 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3323,Z7242,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z740 71),Z4380,Z7810,(R u71 Z740 71)⟩,⟨Z1712,(R Z5322 u90 90),Z1712,Z1712⟩,⟨Z2495,Z6646,Z2495,Z2495⟩,⟨Z3527,Z7372,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3759,Z7516,(R Z165 u12 12)⟩,⟨Z973,(R Z4919 u84 84),Z973,Z973⟩,⟨(R u117 Z1905 117),(R Z5516 u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6842 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4083,(R Z7627 u108 108),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5065 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,(R Z5768 u114 114),Z2057,Z2057⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6979,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,(R Z4267 u90 90),(R (R Z7740 u28 28) u31 31),Z620⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5178 u84 84) u114 114),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2323,Z6394,Z2323,Z2323⟩,⟨Z3375,Z7267,Z3375,Z3375⟩⟩,⟨⟨(R Z780 u12 12),(R Z4439 u96 96),Z7846,(R Z780 u12 12)⟩,⟨(R Z1761 u114 114),(R (R (R Z5346 u90 90) u96 96) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2576,Z6726,Z2576,Z2576⟩,⟨Z3574,(R Z7413 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7449 u28 28) u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4523,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z5395 u90 90),Z1819,Z1819⟩,⟨Z2649,Z6780,Z2649,Z2649⟩⟩,⟨⟨Z285,Z3837,(R Z7557 u108 108),Z285⟩,⟨Z1054,Z4958,Z1054,Z1054⟩,⟨Z1957,(R Z5572 u114 114),Z1957,Z1957⟩,⟨(R u117 Z2863 117),Z6867,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4135 u84 84),Z7676,(R u1 Z402 1)⟩,⟨(R u56 Z1195 56),(R Z5092 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2115 121),(R Z5990 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3106,Z7022,Z3106,Z3106⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4314,(R Z7762 u28 28),(R (R Z673 u10 10) u30 30)⟩,⟨(R u126 Z1546 126),(R (R Z5241 u96 96) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),Z6510,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3452,Z7307,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,Z7474,(R u1 Z38 1)⟩,⟨Z880,(R Z4627 u114 114),Z880,Z880⟩,⟨Z1835,(R Z5432 u96 96),Z1835,Z1835⟩,⟨(R u56 Z2671 56),Z6799,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z306 7),Z3878,(R Z7590 u28 28),(R u7 Z306 7)⟩,⟨(R Z1098 u30 30),(R Z4983 u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5626 u96 96) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6911,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4170 u84 84),(R Z7703 u31 31),(R u74 Z484 74)⟩,⟨(R u57 Z1248 57),(R (R Z5117 u84 84) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u108 108),Z6094,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3209 126),Z7209,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u74 Z696 74),(R Z4347 u114 114),(R (R Z7791 u31 31) u108 108),(R u74 Z696 74)⟩,⟨(R u1 Z1666 1),(R Z5286 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z6578 u31 31),Z2461,Z2461⟩,⟨Z3501,(R Z7355 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,Z7496,(R u7 (R u1 Z89 1) 7)⟩,⟨Z941,Z4703,Z941,Z941⟩,⟨(R Z1866 u108 108),(R Z5482 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6825 u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4060 u90 90),(R Z7614 u108 108),(R u71 Z326 71)⟩,⟨Z1118,(R Z5036 u114 114),Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z5693 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6957,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4231 u114 114),Z7724,(R u76 Z577 76)⟩,⟨Z1370,(R Z5149 u84 84),Z1370,Z1370⟩,⟨Z2256,Z6326,Z2256,Z2256⟩,⟨Z3333,(R (R Z7248 u28 28) u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z748 71),Z4403,Z7815,(R u71 Z748 71)⟩,⟨Z1726,(R Z5329 u90 90),Z1726,Z1726⟩,⟨(R Z2503 u108 108),Z6666,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3533,(R Z7388 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3775,(R (R Z7522 u28 28) u31 31),(R u76 Z185 76)⟩,⟨Z980,(R Z4937 u90 90),Z980,Z980⟩,⟨Z1924,(R Z5526 u114 114),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6847 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4099 u114 114),Z7637,(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5071 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,(R Z5817 u114 114),Z2069,Z2069⟩,⟨(R u57 Z3022 57),Z6986,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z626,(R Z4274 u90 90),(R (R Z7744 u28 28) u108 108),Z626⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5195 u90 90) u96 96),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2336,(R Z6410 u28 28),Z2336,Z2336⟩,⟨Z3382,Z7275,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4446 u96 96) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,(R Z5353 u90 90),Z1765,Z1765⟩,⟨Z2584,Z6753,Z2584,Z2584⟩,⟨Z3591,(R Z7424 u28 28),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7437,(R u1 Z5 1)⟩,⟨Z799,(R Z4463 u96 96),Z799,Z799⟩,⟨(R Z1790 u43 43),(R Z5366 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2620,Z6762,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,(R (R Z7527 u28 28) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u28 28),(R Z4942 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1934,Z5540,Z1934,Z1934⟩,⟨(R u62 Z2792 62),(R (R Z6852 u31 31) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4114,(R Z7647 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),Z5830,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6995 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z635,(R Z4287 u90 90),(R Z7751 u28 28),Z635⟩,⟨Z1481,(R (R Z5202 u90 90) u114 114),Z1481,Z1481⟩,⟨(R Z2346 u125 125),Z6430,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,(R Z7283 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R (R Z7457 u31 31) u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4547,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,(R (R Z5406 u90 90) u114 114),Z1824,Z1824⟩,⟨Z2657,Z6786,Z2657,Z2657⟩⟩,⟨⟨Z291,Z3861,(R Z7568 u28 28),Z291⟩,⟨Z1070,Z4967,Z1070,Z1070⟩,⟨Z1966,(R Z5596 u96 96),Z1966,Z1966⟩,⟨(R u56 Z2882 56),Z6873,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4143 u84 84),(R Z7689 u28 28),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5100 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6006,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3123 u108 108),Z7028,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u74 Z679 74),Z4324,(R Z7769 u31 31),(R u74 Z679 74)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5256,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u63 Z2415 63),Z6530,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3469,Z7326,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,Z7480,(R u65 Z62 65)⟩,⟨Z887,(R Z4650 u114 114),Z887,Z887⟩,⟨Z1845,(R Z5441 u96 96),Z1845,Z1845⟩,⟨(R u56 Z2678 56),Z6807,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3883,(R Z7595 u28 28),(R u7 Z314 7)⟩,⟨Z1103,(R Z4996 u114 114),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5636 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4191 u90 90),Z7710,(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1280 121),(R (R Z5125 u84 84) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2233 107),Z6245,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7217 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4364,Z7800,(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R Z5314 u90 90) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6614 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3512,(R Z7364 u31 31),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,Z7506,(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R (R Z4908 u84 84) u96 96),Z961,Z961⟩,⟨Z1871,(R Z5497 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6834,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4068,Z7620,(R u71 Z331 71)⟩,⟨Z1125,Z5049,Z1125,Z1125⟩,⟨(R u56 Z2036 56),(R Z5726 u114 114),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2963 121),(R Z6967 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R u74 Z586 74) 76),(R Z4254 u90 90),(R Z7729 u108 108),(R u76 (R u74 Z586 74) 76)⟩,⟨Z1385,(R Z5165 u84 84),Z1385,Z1385⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6366 u31 31),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3352,(R Z7259 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z761,(R Z4424 u96 96),(R Z7828 u108 108),Z761⟩,⟨Z1740,(R Z5335 u90 90),Z1740,Z1740⟩,⟨(R u57 Z2515 57),Z6710,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7398,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,Z7442,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4490 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1796 107),(R Z5374 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2635,Z6771,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3826,(R Z7534 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R Z4947 u90 90),Z1044,Z1044⟩,⟨(R Z1948 u46 46),Z5549,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2825,Z6858,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),(R Z4123 u84 84),(R Z7654 u31 31),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7003 u31 31),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z646,(R (R Z4291 u90 90) u114 114),(R (R Z7755 u28 28) u108 108),Z646⟩,⟨Z1490,(R Z5216 u114 114),Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z6469,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7295,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7461,(R u65 Z30 65)⟩,⟨Z868,(R Z4567 u114 114),Z868,Z868⟩,⟨Z1828,Z5420,Z1828,Z1828⟩,⟨Z2661,Z6791,Z2661,Z2661⟩⟩,⟨⟨Z295,Z3866,Z7582,Z295⟩,⟨Z1080,Z4972,Z1080,Z1080⟩,⟨Z1973,(R Z5603 u96 96),Z1973,Z1973⟩,⟨(R u56 Z2890 56),Z6877,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4151 u84 84),(R (R Z7693 u28 28) u108 108),(R u65 Z431 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5107 u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2138,Z6026,Z2138,Z2138⟩,⟨(R u126 Z3202 126),Z7182,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u74 Z684 74),Z4332,(R (R Z7778 u31 31) u108 108),(R u74 Z684 74)⟩,⟨(R Z1605 u127 127),Z5266,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2432 107),(R Z6545 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3475,Z7337,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3715,(R Z7484 u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4667,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1851,Z5452,Z1851,Z1851⟩,⟨Z2682,Z6812,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z318 71),Z3927,(R (R Z7601 u31 31) u108 108),(R u71 Z318 71)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z5657 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R Z6936 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4200,Z7715,(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R Z5132 u84 84) u114 114),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6294,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3319,Z7232,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),(R Z4372 u96 96),Z7806,(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z5319 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2488,Z6634,Z2488,Z2488⟩,⟨Z3521,(R Z7368 u31 31),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3756,(R Z7513 u31 31),(R Z162 u12 12)⟩,⟨(R Z968 u84 84),(R Z4914 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1900 117),(R Z5513 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2764 117),(R (R Z6839 u28 28) u31 31),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4076,Z7624,(R u7 Z335 7)⟩,⟨Z1129,(R Z5061 u84 84),Z1129,Z1129⟩,⟨(R u56 Z2044 56),(R Z5741 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6976,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z605,(R Z4260 u90 90),(R (R Z7736 u28 28) u31 31),Z605⟩,⟨Z1392,(R (R Z5172 u84 84) u114 114),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),Z6382,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3359,(R Z7263 u31 31),Z3359,Z3359⟩⟩,⟨⟨Z774,(R Z4430 u96 96),(R Z7843 u108 108),Z774⟩,⟨Z1753,(R (R Z5342 u90 90) u96 96),Z1753,Z1753⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6723,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3569,(R Z7407 u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7446 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4506,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),(R Z5390 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2645,(R Z6775 u108 108),Z2645,Z2645⟩⟩,⟨⟨Z269,Z3830,Z7550,Z269⟩,⟨(R Z1049 u53 53),Z4954,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1953,(R Z5566 u114 114),Z1953,Z1953⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6863,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z386,(R (R Z4128 u84 84) u90 90),Z7673,Z386⟩,⟨(R u56 Z1189 56),(R (R Z5089 u84 84) u96 96),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u57 Z2100 57),Z5974,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7010,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z651,(R Z4306 u90 90),(R (R Z7759 u28 28) u108 108),Z651⟩,⟨(R Z1498 u125 125),(R Z5237 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2390 126),(R Z6494 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z7302,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z7468,(R u65 Z34 65)⟩,⟨Z877,Z4584,Z877,Z877⟩,⟨Z1832,(R Z5425 u114 114),Z1832,Z1832⟩,⟨(R u56 Z2667 56),(R Z6796 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z302 7),Z3875,Z7587,(R u7 Z302 7)⟩,⟨Z1089,(R Z4979 u96 96),Z1089,Z1089⟩,⟨Z1977,(R Z5612 u96 96),Z1977,Z1977⟩,⟨(R (R u56 Z2899 56) u64 64),Z6904,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u76 (R u74 Z477 74) 76),(R (R Z4166 u84 84) u114 114),(R Z7699 u31 31),(R u76 (R u74 Z477 74) 76)⟩,⟨(R u57 Z1242 57),(R Z5113 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u10 10) u46 46),Z6074,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u126 Z3206 126),(R Z7198 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z692,Z4343,(R (R Z7787 u31 31) u108 108),Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5272,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R Z6566 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3495,Z7347,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3729,Z7493,(R u74 (R u65 Z70 65) 74)⟩,⟨Z926,(R Z4687 u114 114),Z926,Z926⟩,⟨Z1860,(R Z5467 u114 114),Z1860,Z1860⟩,⟨Z2686,Z6818,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z322 71),Z4055,(R Z7608 u108 108),(R u71 Z322 71)⟩,⟨Z1114,(R Z5030 u114 114),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z5685,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),(R Z6949 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z4215,(R Z7719 u108 108),(R u76 (R u74 Z573 74) 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5140 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u107 Z2241 107),(R Z6313 u31 31),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3326,Z7243,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),Z4391,Z7811,(R u71 Z742 71)⟩,⟨Z1718,(R Z5325 u90 90),Z1718,Z1718⟩,⟨Z2500,Z6650,Z2500,Z2500⟩,⟨Z3528,Z7375,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3760,Z7517,(R Z166 u12 12)⟩,⟨Z974,(R Z4921 u90 90),Z974,Z974⟩,⟨(R u117 Z1911 117),(R Z5519 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6843 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4091,(R Z7628 u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5066 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z5772,Z2058,Z2058⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨Z621,(R Z4270 u90 90),(R Z7741 u28 28),Z621⟩,⟨Z1447,(R (R Z5181 u84 84) u114 114),Z1447,Z1447⟩,⟨Z2325,Z6398,Z2325,Z2325⟩,⟨Z3376,(R Z7268 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z781 u12 12),(R Z4440 u96 96),(R Z7849 u108 108),(R Z781 u12 12)⟩,⟨(R Z1762 u114 114),(R (R Z5347 u90 90) u96 96),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2579,(R Z6727 u108 108),Z2579,Z2579⟩,⟨Z3575,Z7417,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7450 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4527,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R (R Z5397 u90 90) u114 114),Z1820,Z1820⟩,⟨Z2651,Z6781,Z2651,Z2651⟩⟩,⟨⟨Z287,Z3854,Z7558,Z287⟩,⟨(R u117 Z1056 117),Z4959,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z5575 u114 114),Z1961,Z1961⟩,⟨(R u117 Z2864 117),Z6869,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4136 u84 84),Z7677,(R u1 Z405 1)⟩,⟨(R u56 Z1197 56),(R Z5094 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2117 121),(R Z5994 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3115,(R Z7023 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4315,(R (R Z7763 u28 28) u108 108),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5242 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2401,Z6513,Z2401,Z2401⟩,⟨Z3454,Z7309,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R Z7475 u108 108),(R u1 Z39 1)⟩,⟨Z881,(R Z4628 u114 114),Z881,Z881⟩,⟨Z1836,(R Z5433 u96 96),Z1836,Z1836⟩,⟨(R u56 Z2672 56),Z6800,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z307 7),Z3879,(R Z7591 u28 28),(R u7 Z307 7)⟩,⟨Z1099,(R (R Z4985 u96 96) u114 114),Z1099,Z1099⟩,⟨(R u7 Z1987 7),(R Z5627 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6913 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R (R u74 Z491 74) u90 90),(R Z4171 u84 84),Z7705,(R (R u74 Z491 74) u90 90)⟩,⟨(R u121 Z1274 121),(R (R Z5119 u84 84) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2226 107),Z6098,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7210,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z702,(R Z4348 u114 114),(R (R Z7792 u31 31) u108 108),Z702⟩,⟨(R u1 Z1672 1),(R Z5292 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R Z6594 u31 31),Z2463,Z2463⟩,⟨Z3503,(R Z7356 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R Z7497 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z4904 u84 84),Z943,Z943⟩,⟨Z1867,Z5486,Z1867,Z1867⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6829 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4063,Z7615,(R u71 Z327 71)⟩,⟨Z1119,Z5037,Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R Z5696 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6960,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4235,Z7725,(R u76 Z578 76)⟩,⟨Z1372,(R Z5150 u84 84),Z1372,Z1372⟩,⟨Z2259,Z6342,Z2259,Z2259⟩,⟨Z3335,(R Z7251 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z749 71),Z4414,(R Z7823 u108 108),(R u71 Z749 71)⟩,⟨Z1729,(R Z5330 u90 90),Z1729,Z1729⟩,⟨(R Z2505 u108 108),Z6670,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3534,Z7389,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3776,(R Z7523 u28 28),(R Z190 u84 84)⟩,⟨Z982,(R Z4938 u90 90),Z982,Z982⟩,⟨Z1925,Z5530,Z1925,Z1925⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6848 u31 31),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4100 u114 114),(R Z7639 u108 108),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5818,Z2071,Z2071⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6988 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z628,(R Z4275 u90 90),(R Z7747 u28 28),Z628⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5196 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,Z6418,Z2339,Z2339⟩,⟨Z3384,Z7276,Z3384,Z3384⟩⟩,⟨⟨Z788,(R (R Z4447 u96 96) u114 114),Z788,Z788⟩,⟨Z1771,(R Z5356 u90 90),Z1771,Z1771⟩,⟨Z2585,Z6756,Z2585,Z2585⟩,⟨Z3593,Z7428,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,Z7438,(R u1 Z6 1)⟩,⟨(R u76 Z802 76),(R Z4464 u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1791 u43 43),(R (R Z5367 u90 90) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2623,Z6765,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,(R Z7529 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z996 u28 28),(R Z4944 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1937,Z5544,Z1937,Z1937⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6854 u31 31),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4115,(R (R Z7648 u28 28) u108 108),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),(R Z5838 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3048 121),(R Z6996 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z638,(R Z4288 u90 90),(R Z7752 u28 28),Z638⟩,⟨Z1484,(R Z5203 u90 90),Z1484,Z1484⟩,⟨(R Z2347 u125 125),Z6442,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,Z7284,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7458 u31 31),(R u65 Z27 65)⟩,⟨Z859,Z4548,Z859,Z859⟩,⟨Z1825,(R Z5410 u90 90),Z1825,Z1825⟩,⟨Z2658,Z6787,Z2658,Z2658⟩⟩,⟨⟨Z292,Z3862,Z7572,Z292⟩,⟨Z1076,Z4968,Z1076,Z1076⟩,⟨Z1969,(R Z5598 u96 96),Z1969,Z1969⟩,⟨(R u56 Z2884 56),(R Z6874 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4144 u84 84),(R Z7690 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5102 u84 84) u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),Z6010,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7031 u108 108),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z680,Z4326,(R Z7771 u31 31),Z680⟩,⟨(R (R Z1602 u96 96) u127 127),Z5258,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2423 u43 43),(R (R Z6534 u28 28) u31 31),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,Z7327,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3708,Z7481,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4651 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1847,Z5444,Z1847,Z1847⟩,⟨(R u56 Z2679 56),(R Z6808 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R Z7596 u28 28),(R u7 Z315 7)⟩,⟨Z1104,Z5000,Z1104,Z1104⟩,⟨(R u7 Z1996 7),(R (R Z5638 u96 96) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6930,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4192 u90 90),Z7712,(R u76 Z522 76)⟩,⟨(R Z1282 u90 90),(R Z5127 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2234 107),Z6269,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3302 126),Z7221,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4369 u96 96),Z7801,(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5315 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6622,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3515,(R Z7365 u31 31),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3752,(R Z7508 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R Z4909 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,(R Z5509 u96 96),Z1893,Z1893⟩,⟨(R u117 Z2757 117),(R Z6835 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4071 u96 96),Z7621,(R u71 Z332 71)⟩,⟨Z1126,(R (R Z5057 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u56 Z2038 56),(R Z5732 u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6972 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4255 u90 90),(R (R Z7733 u28 28) u31 31),(R u76 Z589 76)⟩,⟨Z1388,(R (R Z5166 u84 84) u114 114),Z1388,Z1388⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3353,(R Z7260 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z762,(R Z4427 u96 96),(R Z7833 u108 108),Z762⟩,⟨Z1743,(R Z5338 u90 90),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6716,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3564,Z7400,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7443,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4492 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),(R Z5375 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2640,Z6772,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3827,(R (R Z7535 u31 31) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4950 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1949 u46 46),Z5559,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6859 u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4124 u84 84),(R (R Z7656 u31 31) u108 108),(R u71 Z368 71)⟩,⟨Z1182,(R (R Z5083 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R (R Z7005 u31 31) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z647,(R (R Z4292 u90 90) u114 114),(R Z7756 u28 28),Z647⟩,⟨(R Z1495 u125 125),Z5220,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2384 126),Z6470,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,(R Z7297 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,Z7462,(R u65 Z31 65)⟩,⟨Z873,Z4571,Z873,Z873⟩,⟨Z1829,Z5421,Z1829,Z1829⟩,⟨Z2663,Z6793,Z2663,Z2663⟩⟩,⟨⟨Z296,Z3868,Z7583,Z296⟩,⟨Z1082,(R Z4973 u114 114),Z1082,Z1082⟩,⟨Z1974,(R Z5606 u96 96),Z1974,Z1974⟩,⟨(R u56 Z2891 56),(R Z6879 u108 108),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u76 (R u74 Z467 74) 76),(R Z4159 u84 84),(R Z7694 u28 28),(R u76 (R u74 Z467 74) 76)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5108 u84 84),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2157 u46 46),Z6046,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3203 126),(R Z7184 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u74 Z685 74),Z4339,(R Z7780 u31 31),(R u74 Z685 74)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5269,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u107 Z2434 107),(R Z6546 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3488,Z7338,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,Z7488,(R u65 Z67 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4668,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1854,(R Z5458 u114 114),Z1854,Z1854⟩,⟨(R u56 Z2683 56),Z6813,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z319 71),Z3967,Z7605,(R u71 Z319 71)⟩,⟨Z1110,Z5013,Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z5661,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z6940,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4202 u96 96),Z7716,(R u107 (R u76 Z529 76) 107)⟩,⟨Z1341,(R Z5133 u84 84),Z1341,Z1341⟩,⟨(R (R u107 Z2238 107) u108 108),Z6306,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3321,Z7240,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),Z4376,(R Z7808 u108 108),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5320 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2489,(R Z6638 u108 108),Z2489,Z2489⟩,⟨Z3522,(R Z7369 u31 31),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3757,Z7514,(R Z163 u12 12)⟩,⟨Z969,(R (R Z4915 u84 84) u114 114),Z969,Z969⟩,⟨Z1902,(R Z5514 u96 96),Z1902,Z1902⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6840 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4079,Z7625,(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5062 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),Z5745,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6977,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4263 u90 90) u96 96),(R (R (R Z7737 u28 28) u31 31) u108 108),Z609⟩,⟨Z1393,(R Z5173 u84 84),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6386 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3372,Z7265,Z3372,Z3372⟩⟩,⟨⟨Z778,(R Z4431 u96 96),(R Z7844 u108 108),Z778⟩,⟨(R Z1759 u114 114),(R (R Z5344 u90 90) u96 96),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6724,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3570,Z7408,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7447 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4507,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R (R Z5391 u90 90) u114 114),Z1814,Z1814⟩,⟨Z2646,Z6777,Z2646,Z2646⟩⟩,⟨⟨Z270,Z3832,Z7552,Z270⟩,⟨Z1051,Z4955,Z1051,Z1051⟩,⟨Z1954,Z5567,Z1954,Z1954⟩,⟨(R u63 Z2842 63),Z6864,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z387,(R Z4130 u84 84),(R Z7674 u108 108),Z387⟩,⟨(R u56 Z1191 56),(R Z5090 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2102 57),Z5978,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7011,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z652,(R Z4307 u90 90),(R Z7760 u28 28),Z652⟩,⟨(R u126 Z1535 126),(R Z5239 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z6502,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,(R Z7303 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R Z7470 u108 108),Z35⟩,⟨Z878,Z4623,Z878,Z878⟩,⟨Z1833,Z5426,Z1833,Z1833⟩,⟨Z2668,(R Z6797 u31 31),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z3876,(R (R Z7588 u28 28) u31 31),(R u7 Z304 7)⟩,⟨Z1092,(R Z4980 u96 96),Z1092,Z1092⟩,⟨(R u7 Z1981 7),(R Z5615 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6905,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u76 (R u74 Z479 74) 76),(R (R Z4167 u84 84) u114 114),(R Z7700 u31 31),(R u76 (R u74 Z479 74) 76)⟩,⟨(R u57 Z1244 57),(R (R Z5115 u84 84) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u74 Z2171 74),Z6078,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 Z3207 126),Z7199,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z693,Z4344,(R Z7788 u31 31),Z693⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨Z2454,(R Z6574 u31 31),Z2454,Z2454⟩,⟨Z3498,(R Z7349 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,Z7494,(R u65 Z71 65)⟩,⟨Z938,(R Z4688 u114 114),Z938,Z938⟩,⟨Z1863,Z5471,Z1863,Z1863⟩,⟨Z2700,Z6823,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z324 71),(R Z4058 u90 90),Z7612,(R u71 Z324 71)⟩,⟨Z1115,Z5031,Z1115,Z1115⟩,⟨(R u71 Z2018 71),(R Z5687 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6953,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z4223,Z7721,(R u76 (R u74 Z574 74) 76)⟩,⟨Z1368,(R Z5141 u84 84),Z1368,Z1368⟩,⟨Z2253,Z6322,Z2253,Z2253⟩,⟨Z3327,(R Z7244 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z745 71),(R Z4399 u114 114),(R Z7812 u108 108),(R u71 Z745 71)⟩,⟨Z1723,(R (R Z5327 u90 90) u96 96),Z1723,Z1723⟩,⟨(R Z2501 u108 108),Z6654,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3530,Z7383,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3762,(R Z7518 u108 108),(R u76 Z178 76)⟩,⟨Z976,Z4927,Z976,Z976⟩,⟨(R u117 Z1914 117),Z5521,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6844 u28 28) u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4095,(R Z7633 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R (R Z5067 u84 84) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,(R Z5774 u114 114),Z2061,Z2061⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6982 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z623,(R Z4271 u90 90),(R Z7742 u28 28),Z623⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5185 u84 84),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2332,Z6406,Z2332,Z2332⟩,⟨Z3378,Z7273,Z3378,Z3378⟩⟩,⟨⟨Z782,(R Z4443 u96 96),(R Z7851 u108 108),Z782⟩,⟨(R Z1763 u114 114),(R (R Z5350 u90 90) u96 96),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2581,Z6749,Z2581,Z2581⟩,⟨Z3579,Z7418,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7451 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z4530 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R Z5398 u90 90),Z1821,Z1821⟩,⟨Z2652,Z6782,Z2652,Z2652⟩⟩,⟨⟨Z288,Z3858,Z7559,Z288⟩,⟨(R u117 Z1058 117),(R Z4960 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,(R Z5588 u96 96),Z1962,Z1962⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6870 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4138 u84 84) u96 96),(R Z7678 u108 108),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u56 Z1200 56),(R Z5095 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2119 121),Z5998,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3118 u108 108),Z7025,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4316,(R (R Z7764 u28 28) u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨Z1590,(R Z5245 u96 96),Z1590,Z1590⟩,⟨(R u63 Z2404 63),Z6514,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3455,Z7314,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7477,(R u1 Z41 1)⟩,⟨Z882,Z4631,Z882,Z882⟩,⟨Z1837,(R Z5435 u96 96),Z1837,Z1837⟩,⟨(R u56 Z2673 56),Z6801,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3880,(R Z7592 u28 28),(R u7 Z308 7)⟩,⟨(R Z1100 u30 30),(R Z4986 u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5630 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2933 57),Z6920,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z493,(R Z4182 u84 84),Z7706,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5120 u84 84) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2228 107),(R Z6198 u31 31),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7211 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z705,Z4350,(R Z7794 u31 31),Z705⟩,⟨(R u65 Z1689 65),(R Z5298 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6602,Z2472,Z2472⟩,⟨Z3505,(R Z7357 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,Z7499,(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,(R (R Z4905 u84 84) u90 90),Z954,Z954⟩,⟨(R Z1868 u108 108),(R Z5488 u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6831,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z328 71),Z4064,Z7616,(R u71 Z328 71)⟩,⟨Z1121,Z5040,Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4246,Z7726,(R u76 Z580 76)⟩,⟨Z1373,(R (R Z5151 u84 84) u114 114),Z1373,Z1373⟩,⟨(R (R Z2264 u12 12) u43 43),Z6350,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3339,(R Z7252 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),Z4415,Z7824,(R u71 Z751 71)⟩,⟨Z1734,(R Z5332 u90 90),Z1734,Z1734⟩,⟨(R Z2506 u108 108),Z6682,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3545,Z7390,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z194,Z3778,(R Z7524 u28 28),Z194⟩,⟨Z983,(R (R Z4939 u90 90) u96 96),Z983,Z983⟩,⟨Z1927,Z5532,Z1927,Z1927⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6849 u31 31),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4102,Z7641,(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,Z5821,Z2074,Z2074⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6990,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z629,(R Z4283 u90 90),(R Z7748 u28 28),Z629⟩,⟨Z1475,(R Z5198 u90 90),Z1475,Z1475⟩,⟨(R Z2342 u125 125),Z6422,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3385,Z7278,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z791 76),(R Z4450 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1787 u43 43),(R (R Z5357 u90 90) u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2586,Z6758,Z2586,Z2586⟩,⟨Z3594,(R Z7430 u108 108),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40344 ok40344)
