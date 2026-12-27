import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436177510) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 17046683700) (lf 1417261) (lf 1417261)) (node (lf 52232641470487) (lf 1144019866924793920) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 8191291202118238208026) (lf 2089087) (lf 2089087))) (node (node (lf 6346382602072256233604) (lf 105558888153099) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102266595197074) (lf 136354877866086) (lf 102266595197074) (lf 102266595197074)) (node (lf 1585320401457250336) (lf 891794098334777364) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473693) (lf 118760007991358) (lf 3473693) (lf 3473693))) (node (node (lf 10604445847) (lf 83568521297944) (lf 10604445847) (lf 10604445847)) (node (lf 9371810785588751483038) (lf 125351036895284) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66527500755045) (lf 8781325796003048243212) (lf 66527500755045) (lf 66527500755045)) (lf 3342667)) (node (node (lf 12819095703) (lf 837755297430192156) (lf 12819095703) (lf 12819095703)) (node (lf 12175256455500754599946) (lf 1144019866924613686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 972859992816402452) (lf 811059) (lf 811059)) (lf 3473789))) (node (node (node (lf 1335443) (lf 981879286095626284) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 119859250413626) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765696389844702937114) (lf 1026940568519524424) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153061708313116862) (lf 1071971067906097184) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 3288473613) (lf 119852807929867) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 94563637575724) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 134702523793446) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 972886383914434622) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 1035911484024733720) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595545776) (lf 1116998268757737524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040878251) (lf 101164465258508) (lf 16040878251) (lf 16040878251)) (lf 3391835)) (node (node (lf 2885984291) (lf 1035913683047874588) (lf 2885984291) (lf 2885984291)) (node (lf 114362766885004) (lf 125351037157430) (lf 114362766885004) (lf 114362766885004)) (node (lf 958549) (lf 8560027921910960783380) (lf 958549) (lf 958549)) (lf 83568521052171))) (node (node (node (lf 13221601413) (lf 119852807651335) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 704584) (lf 11879702699) (lf 11879702699)) (node (lf 1843421) (lf 1117012562409111636) (lf 1843421) (lf 1843421)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 1117019160754192486) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 8486367059599694495788) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 59930162274341) (lf 134704671522884) (lf 59930162274341) (lf 59930162274341)) (lf 3506485)) (node (node (lf 8043618172539944263818) (lf 139648446742556) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161633475) (lf 123151745466420) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291535) (lf 7453250294686092181516) (lf 69826438291535) (lf 69826438291535)) (lf 3457381)) (node (node (lf 10773348923200854310916) (lf 9150566931048665137180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040730831) (lf 8265006138411358617658) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 1044953870872936470) (lf 16712130791) (lf 16712130791)) (lf 85771235688476))) (node (node (node (lf 1155211) (lf 119852807667723) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 15301640278) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862875) (lf 8412724223781565628506) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178773) (lf 1044936280029069354) (lf 3178773) (lf 3178773))) (node (node (lf 83418980732527781374738436) (lf 10201251864) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356211743) (lf 1026915279752052780) (lf 35738356211743) (lf 35738356211743)) (node (lf 108203214782563847118798918) (lf 6124985642184786214924) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440961)) (node (node (lf 990878240020267148) (lf 1026906483658752028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687883331) (lf 1144040757645852724) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315726417) (lf 7453376395475658784780) (lf 7315726417) (lf 7315726417)) (lf 3424627)) (node (node (lf 126455515504802) (lf 123156845821996) (lf 126455515504802) (lf 126455515504802)) (node (lf 123159329751184) (lf 9150566947541339553850) (lf 123159329751184) (lf 123159329751184)) (node (lf 9445854497302812360888) (lf 7453250302382673575962) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 12482723851)))) (node (node (node (node (lf 286731) (lf 94561490010123) (lf 286731) (lf 286731)) (node (lf 59926403964965) (lf 688182) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104419007622332438) (lf 9371954901322555981888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544902398014) (lf 8781650062872800903194) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302673) (lf 1026926274868150283) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 864785690750517292) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025179345) (lf 101165137092630) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211553) (lf 118760544862278) (lf 3211553) (lf 3211553))) (node (node (lf 1261025489527685140) (lf 1035911484024471576) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738356162593) (lf 102259413696564) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032805) (lf 6493947545257412608012) (lf 8121032805) (lf 8121032805)) (lf 3260753)) (node (node (lf 53330676293663) (lf 9150422815860589019164) (lf 53330676293663) (lf 53330676293663)) (node (lf 1663171) (lf 123151745351734) (lf 1663171) (lf 1663171)) (node (lf 2007267) (lf 7010456383720266088468) (lf 2007267) (lf 2007267)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 136351925076026) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610379350171) (lf 1035951066443415624) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067201) (lf 828753601907441700) (lf 17249067201) (lf 17249067201))) (node (node (lf 5436219409) (lf 136347495612427) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909018) (lf 1116987273641377836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876195) (lf 101166881923120) (lf 1876195) (lf 1876195)) (node (lf 3260715) (lf 1044953873557291070) (lf 3260715) (lf 3260715))) (node (node (lf 87421711769747) (lf 10469408796) (lf 87421711769747) (lf 87421711769747)) (node (lf 1153027620096901296) (lf 119852807815220) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15973761194) (lf 118756651302924) (lf 15973761194) (lf 15973761194)) (lf 3244383)) (node (node (lf 11476967587) (lf 1026906483659014172) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 1026940568519524406) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 882806691967041556) (lf 2023543) (lf 2023543)) (lf 1008889885857349643))) (node (node (node (lf 188423) (lf 125351036878859) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 15435874376) (lf 11745452199) (lf 11745452199)) (node (lf 53332690034775) (lf 1144039658134208596) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 118759605190694) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 8043483061248158040088) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 94563771940908) (lf 12953559227) (lf 12953559227)) (node (lf 128108474179749) (lf 134704671621200) (lf 128108474179749) (lf 128108474179749)) (lf 3424567)) (node (node (lf 18143888236565) (lf 774704902646890524) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 1008926169741606964) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911055) (lf 7453277316283856453644) (lf 16040911055) (lf 16040911055)) (lf 3424615)) (node (node (lf 125355869642914) (lf 9371954881531346681884) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972615) (lf 1026922976333332538) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 855768595756744730) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 981870486713761803))) (node (node (node (lf 1155085) (lf 139646432886795) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 123159932829786) (lf 97318457409680) (lf 97318457409680)) (node (lf 140202699612367) (lf 9371972930014716657754) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227927) (lf 855785096081817648) (lf 3227927) (lf 3227927))) (node (node (lf 85772108734610) (lf 126454038577176) (lf 85772108734610) (lf 85772108734610)) (node (lf 69823216672799) (lf 9150566939844758159404) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407277777095) (lf 7010429357724455305228) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 990895282651824268) (lf 837755296490635292) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13826056386) (lf 102260353220662) (lf 13826056386) (lf 13826056386)) (node (lf 1657385143260479568) (lf 8781541968785162420236) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3408249)) (node (node (lf 1400875) (lf 139649520484396) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 9372062984415078187066) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 7453277323980437848090) (lf 1040507) (lf 1040507)) (lf 589835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764092583575559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 15301640246) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136354476007576) (lf 5772050504) (lf 136354476007576) (lf 136354476007576)) (node (lf 141304358756543) (lf 1044931877552914464) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1433739) (lf 139646433034251) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 1008900880973856812) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 141302345441489) (lf 16443179040) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178789) (lf 118761215950928) (lf 3178789) (lf 3178789))) (node (node (lf 14563877015) (lf 83568655663128) (lf 14563877015) (lf 14563877015)) (node (lf 175926222913568) (lf 1026922976333217844) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904835916005) (lf 7453178237092054122508) (lf 136904835916005) (lf 136904835916005)) (lf 3424597)) (node (node (lf 53330676293657) (lf 8412580074508629049372) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027415749) (lf 139646433034294) (lf 14027415749) (lf 14027415749)) (node (lf 2023635) (lf 765693303332274196) (lf 2023635) (lf 2023635)) (lf 3539327))) (node (node (node (lf 4630683653) (lf 102258474123275) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 12885606464) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 119852807929940) (lf 120410684874907) (lf 120410684874907)) (node (lf 1157564758855778496) (lf 8560081973902582349860) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1450129) (lf 1117012563684425818) (lf 1450129) (lf 1450129)) (node (lf 105016045559979) (lf 8043618180232095678508) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007363) (lf 108864000188486) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 8560289158177139441734) (lf 3457325) (lf 3457325))) (node (node (lf 120407060603027) (lf 10469572636) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 136347495497780) (lf 5033746499) (lf 5033746499)) (node (lf 893029) (lf 6272640659568023879692) (lf 893029) (lf 893029)) (lf 3408225)) (node (node (lf 12013854883) (lf 981870486714236956) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 1144037459110920246) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 1044936278552674324) (lf 8121147447) (lf 8121147447)) (lf 774704907143184412))) (node (node (node (lf 1179780) (lf 102258474139659) (lf 1179780) (lf 1179780)) (node (lf 16040452263) (lf 14630469716) (lf 16040452263) (lf 16040452263)) (node (lf 53332690001999) (lf 1026940568519524438) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293453) (lf 7305766428382346068006) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 9371648634557661675544) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 1035922479140896812) (lf 12953559197) (lf 12953559197)) (node (lf 1099004218327990436) (lf 122060287205470) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440955)) (node (node (lf 1279039888305635348) (lf 8486276978811053899804) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369543875) (lf 1144034160575987764) (lf 15369543875) (lf 15369543875)) (node (lf 140203773452463) (lf 936849886958714892) (lf 140203773452463) (lf 140203773452463)) (lf 3375473)) (node (node (lf 1368103) (lf 11543150636) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 1026922976333430842) (lf 5436465225) (lf 5436465225)) (node (lf 141303956299993) (lf 6272631660065350516762) (lf 141303956299993) (lf 141303956299993)) (lf 1144000075715018763))) (node (node (node (lf 9887652997286160605194) (lf 102263910203450) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3691421747) (lf 139652607492186) (lf 3691421747) (lf 3691421747)) (node (lf 1144037465621479582) (lf 16443179131) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162395) (lf 999900284157935664) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 8412490000317058220056) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 9372062976718496792620) (lf 140200686117051) (lf 140200686117051)) (node (lf 9076870068535266394310) (lf 7674512144379207122956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661)) (node (node (lf 6375612447) (lf 85767678771228) (lf 6375612447) (lf 6375612447)) (node (lf 126457663250626) (lf 1116994970222805046) (lf 126457663250626) (lf 126457663250626)) (node (lf 1007735) (lf 8191291194421656813580) (lf 1007735) (lf 1007735)) (lf 3506553)) (node (node (lf 11745468587) (lf 589876) (lf 11745468587) (lf 11745468587)) (node (lf 14698569875) (lf 1026926274868215872) (lf 14698569875) (lf 14698569875)) (node (lf 208915397509228) (lf 936849887898239002) (lf 208915397509228) (lf 208915397509228)) (lf 704523)))) (node (node (node (node (lf 1597573) (lf 94563637493771) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 105565599039546) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794139) (lf 126450682986568) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 118760543928352) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695919) (lf 125351037141003) (lf 1695919) (lf 1695919)) (node (lf 12886417560) (lf 1144008871808237612) (lf 12886417560) (lf 12886417560)) (node (lf 1153045214564942032) (lf 792723702625468452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 127557845844072) (lf 3162407) (lf 3162407))) (node (node (lf 14564139161) (lf 1035911484024717336) (lf 14564139161) (lf 14564139161)) (node (lf 141300197744825) (lf 105558753935412) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080093924) (lf 8559982881516640485388) (lf 136355080093924) (lf 136355080093924)) (lf 3408215)) (node (node (lf 87046201075363972919820304) (lf 85767678918684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14832722061) (lf 126450682986550) (lf 14832722061) (lf 14832722061)) (node (lf 1728691) (lf 936830091722489876) (lf 1728691) (lf 1728691)) (lf 774702701744422923))) (node (node (node (lf 1351813) (lf 5637570571) (lf 1351813) (lf 1351813)) (node (lf 4228243499) (lf 126456722931776) (lf 4228243499) (lf 4228243499)) (node (lf 990912328639266970) (lf 136347495612500) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260675) (lf 1044953871812460580) (lf 3260675) (lf 3260675))) (node (node (lf 1812111379) (lf 1144037459110920203) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 9371783753541599313964) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 122058139721822) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 8781695128555888640080) (lf 3375413) (lf 3375413))) (node (node (lf 120409073901723) (lf 123155772080156) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235326147) (lf 126450682986548) (lf 15235326147) (lf 15235326147)) (node (lf 8523735143) (lf 8191102043237306908684) (lf 8523735143) (lf 8523735143)) (lf 3539297)) (node (node (lf 1351717) (lf 1144000075715493916) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 1144050653250650166) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 828753600967917590) (lf 7986798679) (lf 7986798679)) (lf 85765531074571))) (node (node (node (lf 106507) (lf 5637586955) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 16643981396) (lf 4362477615) (lf 4362477615)) (node (lf 69825364418639) (lf 1117015860944044118) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 8781587019075087368230) (lf 3244303) (lf 3244303))) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244535) (lf 1035922479140995116) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 1103512766159634536) (lf 61029942616103) (lf 61029942616103)) (lf 3162431)) (node (node (lf 86322065875085) (lf 864776894657495068) (lf 86322065875085) (lf 86322065875085)) (node (lf 47833655337027) (lf 1035953265466703924) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449976881) (lf 7453340366678639755276) (lf 7449976881) (lf 7449976881)) (lf 3482023)) (node (node (lf 10847144907794593103878) (lf 11543314476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510223377) (lf 1026922976333447226) (lf 6510223377) (lf 6510223377)) (node (lf 141303956185273) (lf 7453232287984164061210) (lf 141303956185273) (lf 141303956185273)) (lf 425995))) (node (node (node (lf 95118293049477) (lf 1116994970222805003) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405347) (lf 139653010145376) (lf 3691405347) (lf 3691405347)) (node (lf 1843297) (lf 1071933685383413772) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 972891880533131312) (lf 3326235) (lf 3326235))) (node (node (lf 84023517438318590189256710) (lf 1035911484024455192) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551866527) (lf 5637586996) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266164902) (lf 8781316788803793485836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424585)) (node (node (lf 6375858207) (lf 1035913683047727132) (lf 6375858207) (lf 6375858207)) (node (lf 12101532530700077023300) (lf 981890277923356726) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1007715) (lf 8781695091172493295628) (lf 1007715) (lf 1007715)) (lf 3375485)) (node (node (lf 11745452195) (lf 15033172020) (lf 11745452195) (lf 11745452195)) (node (lf 1531287650685304852) (lf 1026926274868314176) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007261) (lf 972886381498515482) (lf 2007261) (lf 2007261)) (lf 15033524320))))) (node (node (node (node (node (lf 155653) (lf 16643981323) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 12482723894) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 8412697187890150195264) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 8560226083593100328986) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385035) (lf 981890277923356683) (lf 385035) (lf 385035)) (node (lf 1387172460461703204) (lf 139654620758136) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 193520556703776) (lf 134704671129620) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490077) (lf 1071961177267748926) (lf 3490077) (lf 3490077))) (node (node (lf 10604437650) (lf 83568655515672) (lf 10604437650) (lf 10604437650)) (node (lf 1144019871287591070) (lf 136347495350324) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 8121032807) (lf 6051225687487578062860) (lf 8121032807) (lf 8121032807)) (lf 3178833)) (node (node (lf 14966579351) (lf 8043618171436002656284) (lf 14966579351) (lf 14966579351)) (node (lf 14698537163) (lf 5637734454) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987)) (lf 3506557))) (node (node (node (lf 1597587) (lf 1008900880973791243) (lf 1597587) (lf 1597587)) (node (lf 846773498580123812) (lf 123157785346106) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12765696388194831515674) (lf 1035947767908483144) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148553160883421374) (lf 127557845188640) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5435957261) (lf 119856096297046) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 94563771793452) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024067) (lf 101166210834470) (lf 6913024067) (lf 6913024067)) (node (lf 3162411) (lf 8560181067388035842110) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 8412697165899917639704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231151800) (lf 1144019866924613684) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040681643) (lf 855760899175350284) (lf 16040681643) (lf 16040681643)) (lf 3440987)) (node (node (lf 2886000675) (lf 1116978477548503068) (lf 2886000675) (lf 2886000675)) (node (lf 120960239353996) (lf 136347495612470) (lf 120960239353996) (lf 120960239353996)) (node (lf 958517) (lf 828753600833699860) (lf 958517) (lf 958517)) (lf 83572212531224))) (node (node (node (lf 11074183301) (lf 119852807651339) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 14630469704) (lf 11879702695) (lf 11879702695)) (node (lf 15101304989) (lf 1144034160575987796) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 85772107743256) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 9150449846254446313516) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678076773038304280644) (lf 1103509465208782916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522869)) (node (node (lf 8043618171440365453450) (lf 774704901304713244) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235375299) (lf 125351037157428) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291503) (lf 972870987395973132) (lf 69826438291503) (lf 69826438291503)) (lf 3506533)) (node (node (lf 125905692565667) (lf 9371927859933582409756) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 8412580091001303466042) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 747682203089240090) (lf 17114783975) (lf 17114783975)) (lf 85767544340491))) (node (node (node (lf 1269899) (lf 123151745204235) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 15435874390) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025195679) (lf 8486511200076538052698) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 7453340383171314171946) (lf 3227925) (lf 3227925))) (node (node (lf 86321931657363) (lf 119856968712216) (lf 86321931657363) (lf 86321931657363)) (node (lf 69823350956087) (lf 8265123224305089069100) (lf 69823350956087) (lf 69823350956087)) (node (lf 108203214782563847118798886) (lf 6272559594774731063308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473729)) (node (node (lf 990895282651873428) (lf 1035913683047710748) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56630687948871) (lf 864793387331960886) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315726385) (lf 972886380558991372) (lf 7315726385) (lf 7315726385)) (lf 3506547)) (node (node (lf 15436406946) (lf 125355869110316) (lf 15436406946) (lf 15436406946)) (node (lf 1728595) (lf 9371927876426256826426) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 7674611231267590848538) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 12483387450)))) (node (node (node (node (lf 286739) (lf 94567328546860) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 704566) (lf 26941055082509) (lf 26941055082509)) (node (lf 136904298930329) (lf 8486529200181396406336) (lf 136904298930329) (lf 136904298930329)) (node (lf 141304358953199) (lf 101166210138144) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1433745) (lf 1144019866924613643) (lf 1433745) (lf 1433745)) (node (lf 30239992635415) (lf 94562832252972) (lf 30239992635415) (lf 30239992635415)) (node (lf 141302345490649) (lf 118757323137046) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244321) (lf 999907981276201030) (lf 3244321) (lf 3244321))) (node (node (lf 10268893333) (lf 1143997876691976216) (lf 10268893333) (lf 10268893333)) (node (lf 175926223028272) (lf 102260219002932) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258185) (lf 828747003226963980) (lf 7047258185) (lf 7047258185)) (lf 3342673)) (node (node (lf 35736342732825) (lf 9371783744745506291740) (lf 35736342732825) (lf 35736342732825)) (node (lf 1794251) (lf 125351037042742) (lf 1794251) (lf 1794251)) (node (lf 2007251) (lf 7305604288900155785236) (lf 2007251) (lf 2007251)) (lf 3408255))) (node (node (node (lf 2483134469) (lf 1144008871808172043) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580074636) (lf 139650460008506) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122610245066955) (lf 1117015860944044104) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018081) (lf 972870989006585892) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187981) (lf 139646433148939) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957843482) (lf 1144008871808253996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789635) (lf 134704671359024) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 1071975471321563198) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 10469425180) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 123151745351732) (lf 4765294659) (lf 4765294659)) (node (lf 15973564586) (lf 1071933684510359564) (lf 15973564586) (lf 15973564586)) (lf 3318163)) (node (node (lf 12013838499) (lf 1035913683047972892) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 1035947767908483126) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 891813891221798932) (lf 8523817079) (lf 8523817079)) (lf 10469212171))) (node (node (node (lf 319495) (lf 136347495333895) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 16643981384) (lf 12819226795) (lf 12819226795)) (node (lf 53332690034767) (lf 1144040757645852756) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 8412417942723020161048) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 981879282807144492) (lf 12685107373) (lf 12685107373)) (node (lf 1099005867797004484) (lf 118761215451216) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3522871)) (node (node (lf 18143888236557) (lf 774704903452196892) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734143692805) (lf 1026940568519524404) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911023) (lf 7674638245168773726220) (lf 16040911023) (lf 16040911023)) (lf 3457383)) (node (node (lf 1026915284114751620) (lf 8486529180390187106332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 102260353433658) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 891797393312579610) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008892084880637963))) (node (node (node (lf 80999653353768227677749252) (lf 864793387331960843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995960976) (lf 125358956118106) (lf 105564995960976) (lf 105564995960976)) (node (lf 140202699612319) (lf 8486529217773582450784) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277079) (lf 891813893100847152) (lf 3277079) (lf 3277079))) (node (node (lf 83572884127876) (lf 136349643374616) (lf 83572884127876) (lf 83572884127876)) (node (lf 96114251522628260181950494) (lf 9371927868729675431980) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407277777063) (lf 7231790286609372577804) (lf 131407277777063) (lf 131407277777063)) (lf 3178821)) (node (node (lf 2214846491) (lf 864776894657511452) (lf 2214846491) (lf 2214846491)) (node (lf 126457663250626) (lf 981886979388424246) (lf 126457663250626) (lf 126457663250626)) (node (lf 1657385143260479536) (lf 8191264172823892541452) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3424633)) (node (node (lf 90067113590792198824411146) (lf 442420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151171) (lf 105558754000960) (lf 5839151171) (lf 5839151171)) (node (lf 1007707) (lf 7674638252865355120666) (lf 1007707) (lf 1007707)) (lf 1138760)))) (node (node (node (node (lf 1138821) (lf 837764092583575563) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 15435874358) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16644776088) (lf 119852807913544) (lf 16644776088) (lf 16644776088)) (node (lf 140204310388959) (lf 1071953475719790624) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695883) (lf 5772050443) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 1026915279751774252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9445746397716005191888) (lf 12349038624) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195173) (lf 999913478834339920) (lf 3195173) (lf 3195173))) (node (node (lf 12416393365) (lf 1026904284635660312) (lf 12416393365) (lf 12416393365)) (node (lf 106115691421881) (lf 1035930175722176564) (lf 106115691421881) (lf 106115691421881)) (node (lf 136355080093924) (lf 7674539165976971395084) (lf 136355080093924) (lf 136355080093924)) (lf 3490133)) (node (node (lf 53330676293649) (lf 8486367050803601473564) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027415693) (lf 5772050486) (lf 14027415693) (lf 14027415693)) (node (lf 2023603) (lf 101165002129428) (lf 2023603) (lf 2023603)) (lf 702645106632753163))) (node (node (node (lf 4630814725) (lf 105557411659787) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 119859653066816) (lf 4228259887) (lf 4228259887)) (node (lf 999920078253867210) (lf 123151745466452) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162371) (lf 936849888569327652) (lf 3162371) (lf 3162371))) (node (node (lf 1712273) (lf 1144034160575987723) (lf 1712273) (lf 1712273)) (node (lf 103916399648939) (lf 8264979109117012951084) (lf 103916399648939) (lf 103916399648939)) (node (lf 15504007331) (lf 114361558278224) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 8781650087062056714310) (lf 3522861) (lf 3522861))) (node (node (lf 120409073885339) (lf 10469670940) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 5772050484) (lf 13356277955) (lf 13356277955)) (node (lf 892973) (lf 828753600296828940) (lf 892973) (lf 892973)) (lf 3440993)) (node (node (lf 15235080355) (lf 1008892084881113116) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 1035953265466703926) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 972886381095862292) (lf 8523800679) (lf 8523800679)) (lf 85765396856843))) (node (node (node (lf 1245316) (lf 102263909990454) (lf 1245316) (lf 1245316)) (node (lf 16040583343) (lf 15033172052) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701911) (lf 1035947767908483158) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 8560145025396877279270) (lf 3326221) (lf 3326221))) (node (node (lf 46732801122323) (lf 94568200896536) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992669) (lf 94563772039212) (lf 12684992669) (lf 12684992669)) (node (lf 1099005867796758692) (lf 134705745428584) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3473723)) (node (node (lf 1279039888305635340) (lf 9371720694350722990108) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369543813) (lf 1026943867054456884) (lf 15369543813) (lf 15369543813)) (node (lf 1144045712428351662) (lf 118759604977676) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3408241)) (node (node (lf 56628540137507) (lf 11543167020) (lf 56628540137507) (lf 56628540137507)) (node (lf 6510223439) (lf 1035930175722389562) (lf 6510223439) (lf 6510223439)) (node (lf 136905775456473) (lf 6493992588950267789338) (lf 136905775456473) (lf 136905775456473)) (lf 11543085063))) (node (node (node (lf 95118293082253) (lf 102260353220619) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 125359358771296) (lf 3959857203) (lf 3959857203)) (node (lf 9371954918371161129118) (lf 134702523580428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244315) (lf 7453340386469849055280) (lf 3244315) (lf 3244315))) (node (node (lf 47832447000599) (lf 83566508015640) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117039) (lf 102258474139700) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076870068535266394278) (lf 972858892767887372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439)) (node (node (lf 2080595991) (lf 981870486713974812) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 1144016568389681206) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 8781587004781436207116) (lf 974947) (lf 974947)) (lf 3539321)) (node (node (lf 102815948431523) (lf 688180) (lf 102815948431523) (lf 102815948431523)) (node (lf 119860928987282) (lf 1116998268757803072) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105589) (lf 1044936278955327514) (lf 2105589) (lf 2105589)) (lf 14630469643)))) (node (node (node (node (lf 1204363) (lf 94567328809004) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 12482838586) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909840411) (lf 136347495596104) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708850118878) (lf 1044943972181000224) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 927837191354318986) (lf 136347495596043) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16644571321) (lf 837764092583657516) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214564909264) (lf 134702523777060) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 130856380727406) (lf 3211559) (lf 3211559))) (node (node (lf 972878684850667668) (lf 1116976278525345816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197744817) (lf 981890277923356724) (lf 141300197744817) (lf 141300197744817)) (node (lf 16644907238) (lf 8781343810401557757964) (lf 16644907238) (lf 16644907238)) (lf 3424599)) (node (node (lf 87046201075363972919787536) (lf 981870486714122268) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14832771269) (lf 136347495596086) (lf 14832771269) (lf 14832771269)) (node (lf 1108019663920054450) (lf 118757188173844) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 83572212269080))) (node (node (node (lf 1613957) (lf 9328820276) (lf 1613957) (lf 1613957)) (node (lf 4228243495) (lf 136352327729216) (lf 4228243495) (lf 4228243495)) (node (lf 15101305051) (lf 1008926169741606996) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 828755801064947750) (lf 3293443) (lf 3293443))) (node (node (lf 5570207763) (lf 1117018059967332363) (lf 5570207763) (lf 5570207763)) (node (lf 105015911211163) (lf 864785691287486508) (lf 105015911211163) (lf 105015911211163)) (node (lf 59930162520133) (lf 134705745166440) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391797) (lf 1044957173837004894) (lf 3391797) (lf 3391797))) (node (node (lf 120409073868947) (lf 125354795368476) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 136347495596084) (lf 13624729795) (lf 13624729795)) (node (lf 7449927727) (lf 8560036924712169029644) (lf 7449927727) (lf 7449927727)) (lf 3375461)) (node (node (lf 55528894275619) (lf 8265123215508996046876) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027448523) (lf 864793388674187322) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 891813891356016662) (lf 7986798647) (lf 7986798647)) (lf 837755296490422283))) (node (node (node (lf 221195) (lf 9328820278) (lf 221195) (lf 221195)) (node (lf 4362477613) (lf 17046683732) (lf 4362477613) (lf 4362477613)) (node (lf 105784551419033653416149022) (lf 1144039658134208598) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260687) (lf 8560289140584953397286) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 105563317338136) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244527) (lf 1116987273641623596) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273252903) (lf 5534689831825006821388) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 103914386186381) (lf 85766739230748) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 1117018059967332404) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944145) (lf 7674701295563557027852) (lf 7449944145) (lf 7449944145)) (lf 3506545)) (node (node (lf 88859811120685952352403462) (lf 11543412780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396644407632502259728) (lf 1116994970223034426) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303956054201) (lf 6494019610548032061466) (lf 141303956054201) (lf 141303956054201)) (lf 1138740))) (node (node (node (lf 10537246853) (lf 1144016568389681163) (lf 10537246853) (lf 10537246853)) (node (lf 3691405331) (lf 126459138850916) (lf 3691405331) (lf 3691405331)) (node (lf 53332689952801) (lf 1103472078591655956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 1044953872617766960) (lf 3375389) (lf 3375389))) (node (node (lf 84023517546408279781031942) (lf 1116976278525083672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144299262110) (lf 5771804724) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870067985174806694) (lf 5682272791614206427148) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162443)) (node (node (lf 10671579287) (lf 1116978477548355612) (lf 10671579287) (lf 10671579287)) (node (lf 1477237857281687620) (lf 1008911876090232886) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1007699) (lf 5682272796012252938260) (lf 1007699) (lf 1007699)) (lf 3391869)) (node (node (lf 12550791339) (lf 15301640244) (lf 12550791339) (lf 12550791339)) (node (lf 12544308434414017740820) (lf 1144019866924777536) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007229) (lf 972888580521803802) (lf 2007229) (lf 2007229)) (lf 15301640203))))) (node (node (node (node (node (lf 286725) (lf 16644137080) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 12885426230) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248672326) (lf 9150566950839874437184) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902529118) (lf 8781587012478017601562) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 81605370723245044590002182) (lf 1008911876090232843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 94561624293420) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025212121) (lf 118757188919316) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522845) (lf 936856486981271620) (lf 3522845) (lf 3522845))) (node (node (lf 1253401) (lf 1008889885857595416) (lf 1253401) (lf 1253401)) (node (lf 1144019321196232862) (lf 139646432886836) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7047274569) (lf 6125012663782550487052) (lf 7047274569) (lf 7047274569)) (lf 3211601)) (node (node (lf 14966841503) (lf 8264979100320919928860) (lf 14966841503) (lf 14966841503)) (node (lf 1695947) (lf 5771952182) (lf 1695947) (lf 1695947)) (node (lf 111830139851395718072385586) (lf 6272586620770541846548) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539325))) (node (node (node (lf 1597603) (lf 1026915279751708683) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 125356808634426) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 104576584825607806998102042) (lf 1117012562409111624) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067257) (lf 130856380121120) (lf 17249067257) (lf 17249067257))) (node (node (lf 3288604689) (lf 123151745466379) (lf 3288604689) (lf 3288604689)) (node (lf 32439015923739) (lf 981879282806997036) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913024035) (lf 134704671277094) (lf 6913024035) (lf 6913024035)) (node (lf 3195179) (lf 8781541996272953114686) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 9371972893730832941080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231151792) (lf 5637734452) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15235375275) (lf 891789696731185164) (lf 15235375275) (lf 15235375275)) (lf 3490139)) (node (node (lf 3422871587) (lf 85767679016988) (lf 3422871587) (lf 3422871587)) (node (lf 120959836651660) (lf 139646433148982) (lf 120959836651660) (lf 120959836651660)) (node (lf 2040053) (lf 8191120062033862934548) (lf 2040053) (lf 2040053)) (lf 981868287690473483))) (node (node (node (lf 13221666949) (lf 119856096297012) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 15033172040) (lf 12819243183) (lf 12819243183)) (node (lf 1810589) (lf 1117015860944044116) (lf 1810589) (lf 1810589)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 702645108377616408) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 9371810775139363586092) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280612) (lf 118760544362566) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359031)) (node (node (lf 8043618172539877081226) (lf 774704901438930972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 126450683002932) (lf 1613893) (lf 1613893)) (node (lf 13503584176538181550126) (lf 8560054939110678544396) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539301)) (node (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 9150449853951027707962) (lf 14966972619) (lf 14966972619)) (node (lf 139654621749478) (lf 765696601867157530) (lf 139654621749478) (lf 139654621749478)) (lf 85771235786780))) (node (node (node (lf 1400971) (lf 125351036895243) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 16643981398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202833862863) (lf 8486529214475047567450) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 8191210146121038413866) (lf 3162391) (lf 3162391))) (node (node (lf 86321931657349) (lf 123155503644696) (lf 86321931657349) (lf 86321931657349)) (node (lf 69823216705591) (lf 8412697176895033917484) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777123) (lf 6493920523659648335884) (lf 131407277777123) (lf 131407277777123)) (lf 3506497)) (node (node (lf 990895282651873420) (lf 1116978477548339228) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98530627489893313900199942) (lf 102259413696566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315529777) (lf 8191246158425383026700) (lf 7315529777) (lf 7315529777)) (lf 3252619)) (node (node (lf 15436464295) (lf 126455380754476) (lf 15436464295) (lf 15436464295)) (node (lf 5839167571) (lf 9371954898024021098554) (lf 5839167571) (lf 5839167571)) (node (lf 9187586568371679461560) (lf 8191120065332397817882) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 12885426187)))) (node (node (node (node (lf 548883) (lf 94561624227851) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 14630469686) (lf 59926672416781) (lf 59926672416781)) (node (lf 16644833497) (lf 9371972915721065496640) (lf 16644833497) (lf 16644833497)) (node (lf 141304358887647) (lf 936845484885409824) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1695889) (lf 119852807815179) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 94563637559340) (lf 34638307581975) (lf 34638307581975)) (node (lf 141302345490641) (lf 101165405528090) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277089) (lf 1044943977549987910) (lf 3277089) (lf 3277089))) (node (node (lf 101715094462613) (lf 8412580072309605793816) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028256) (lf 981886979388424244) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500738633) (lf 7010456379322219577356) (lf 66527500738633) (lf 66527500738633)) (lf 3375445)) (node (node (lf 53328528777241) (lf 864776895194464284) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698537163) (lf 126450682888246) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 7453178241490100633620) (lf 2007219) (lf 2007219)) (lf 3441023))) (node (node (node (lf 4630618117) (lf 3624304651) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 12885491776) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 1117018059967332424) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018049) (lf 828759099465662500) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456909) (lf 1008926169741606923) (lf 11879456909) (lf 11879456909)) (node (lf 11585104749883086422042) (lf 7084387488397454164012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789603) (lf 118759067967536) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 8781695118660283990078) (lf 3391789) (lf 3391789))) (node (node (lf 120407194837147) (lf 102265050841116) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 125351037042740) (lf 5033730115) (lf 5033730115)) (node (lf 15168258218) (lf 7453223273088327909388) (lf 15168258218) (lf 15168258218)) (lf 3342687)) (node (node (lf 15235063971) (lf 1116978477548601372) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 1144034160575987766) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 936849887495585812) (lf 8121147495) (lf 8121147495)) (lf 10470121500))) (node (node (node (lf 581639) (lf 136347495333899) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 17046683720) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701915) (lf 1144050653250650196) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 1044936279760633894) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 8486204919017992585240) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 1008900880974020652) (lf 12685107357) (lf 12685107357)) (node (lf 1099005867797004452) (lf 1103509466014089296) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359035)) (node (node (lf 15944730714125) (lf 8043555121041219354652) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868501719538221060) (lf 1035947767908483124) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17114718415) (lf 972874285930905612) (lf 17114718415) (lf 17114718415)) (lf 3285391)) (node (node (lf 125355399856260) (lf 9371972895929856196636) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 981886979388637242) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 909811792090497050) (lf 206716307161204) (lf 206716307161204)) (lf 1026906483658555403))) (node (node (node (lf 9887580933094851559428) (lf 102259413696523) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105564995944592) (lf 126458467762266) (lf 105564995944592) (lf 105564995944592)) (node (lf 1144037465621479630) (lf 9371972933313251541088) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408153) (lf 936849889374634032) (lf 3408153) (lf 3408153))) (node (node (lf 85771907383428) (lf 139648178307096) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405487) (lf 9150593961442522431532) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805324288199) (lf 7305577262904345001996) (lf 135805324288199) (lf 135805324288199)) (lf 3195205)) (node (node (lf 2214846487) (lf 85766739247132) (lf 2214846487) (lf 2214846487)) (node (lf 15436669122) (lf 1008908577555300406) (lf 15436669122) (lf 15436669122)) (node (lf 1657385143260282928) (lf 8560199054298754662412) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3449251)) (node (node (lf 10994466657705893576714) (lf 12482723892) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107586627) (lf 105558888218688) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 8191147086930162090010) (lf 1007675) (lf 1007675)) (lf 688135)))) (node (node (node (node (lf 1204357) (lf 864785690750451723) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 16643981366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 136354476007576) (lf 123151745450056) (lf 136354476007576) (lf 136354476007576)) (node (lf 140204310388927) (lf 108863999754272) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1433759) (lf 9328836692) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 1035922479140732972) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1013431976714764496) (lf 16443441184) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227941) (lf 1071971072872398928) (lf 3227941) (lf 3227941))) (node (node (lf 14563877013) (lf 981868287690965016) (lf 14563877013) (lf 14563877013)) (node (lf 106115691421873) (lf 1144016568389681204) (lf 106115691421873) (lf 106115691421873)) (node (lf 136355080093924) (lf 972862191302819852) (lf 136355080093924) (lf 136355080093924)) (lf 3539285)) (node (node (lf 87045020344130017658339344) (lf 9371810766343270563868) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14832722117) (lf 119852807913526) (lf 14832722117) (lf 14832722117)) (node (lf 1859795) (lf 855765297221861396) (lf 1859795) (lf 1859795)) (lf 702645114081869848))) (node (node (node (lf 1155205) (lf 4832264199) (lf 1155205) (lf 1155205)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (node (lf 999920078253867162) (lf 125351037157460) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195139) (lf 118759605174308) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 1026943867054456843) (lf 14027202705) (lf 14027202705)) (node (lf 103916399648923) (lf 8412553061706957799468) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 114361558327376) (lf 1859779) (lf 1859779)) (node (lf 3178801) (lf 1044953874765250640) (lf 3178801) (lf 3178801))) (node (node (lf 102815008776339) (lf 10469687324) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 119852807913524) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 7305658327697637818380) (lf 7315693613) (lf 7315693613)) (lf 3490145)) (node (node (lf 12013887651) (lf 1026906483659030556) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 1117018059967332406) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 1044953870738718740) (lf 8523800663) (lf 8523800663)) (lf 85771235524636))) (node (node (node (lf 1245328) (lf 105557411676171) (lf 1245328) (lf 1245328)) (node (lf 1450033) (lf 15301640276) (lf 1450033) (lf 1450033)) (node (lf 69825498701903) (lf 1026943867054456918) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 8781505954281794551846) (lf 3162383) (lf 3162383))) (node (node (lf 29139004497941) (lf 10200973336) (lf 29139004497941) (lf 29139004497941)) (node (lf 864795044787617948) (lf 981879282807242796) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 127557845344360) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 1279038238836817932) (lf 85765531271196) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125357547602052) (lf 1035951066443415604) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976937) (lf 1044936278015803404) (lf 7449976937) (lf 7449976937)) (lf 3441009)) (node (node (lf 56628540203047) (lf 102266124582956) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223433) (lf 1116994970223018042) (lf 6510223433) (lf 6510223433)) (node (lf 136905775456441) (lf 6272640667264605274138) (lf 136905775456441) (lf 136905775456441)) (lf 11543085067))) (node (node (node (lf 10537279629) (lf 981886979388424203) (lf 10537279629) (lf 10537279629)) (node (lf 3557187619) (lf 126458870415456) (lf 3557187619) (lf 3557187619)) (node (lf 1144037465621381278) (lf 134704671064076) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277083) (lf 8560145030894435418160) (lf 3277083) (lf 3277083))) (node (node (lf 47832446984211) (lf 981868287690702872) (lf 47832446984211) (lf 47832446984211)) (node (lf 140200686117023) (lf 105557411676212) (lf 140200686117023) (lf 140200686117023)) (node (lf 8781695141208057757862) (lf 8191020978444014092300) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227975)) (node (node (lf 4228112411) (lf 1008892084880850972) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 105558753935414) (lf 57729796874311) (lf 57729796874311)) (node (lf 974931) (lf 1044953870201847820) (lf 974931) (lf 974931)) (lf 3187075)) (node (node (lf 11611234467) (lf 704564) (lf 11611234467) (lf 11611234467)) (node (lf 46734814781461) (lf 105558888316992) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105565) (lf 7453340374375221149722) (lf 2105565) (lf 2105565)) (lf 14630871130)))) (node (node (node (node (lf 1335435) (lf 94563771711499) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 12482936890) (lf 103915460059301) (lf 103915460059301)) (node (lf 12765696389844703002698) (lf 125351037157448) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153061708850118846) (lf 118761215098912) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1187857) (lf 136348770959444) (lf 1187857) (lf 1187857)) (node (lf 16644513944) (lf 864785690750533676) (lf 16644513944) (lf 16644513944)) (node (lf 1153045214430691536) (lf 134704671260708) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227943) (lf 1071984267011932264) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 1143997876692221976) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 1026926274868150324) (lf 141300197695665) (lf 141300197695665)) (node (lf 16644907236) (lf 765688905285763084) (lf 16644907236) (lf 16644907236)) (lf 3490135)) (node (node (lf 1335331) (lf 1008892084880998428) (lf 1335331) (lf 1335331)) (node (lf 14832771213) (lf 139646433132598) (lf 14832771213) (lf 14832771213)) (node (lf 991349) (lf 1044916484389994516) (lf 991349) (lf 991349)) (lf 837753097467133963))) (node (node (node (lf 10000375941) (lf 5771788299) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 139650862661696) (lf 7449468967) (lf 7449468967)) (node (lf 1810651) (lf 1026940568519524436) (lf 1810651) (lf 1810651)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 8043645201829859950636) (lf 102816351084699) (lf 102816351084699)) (node (lf 59930162520101) (lf 127555697860712) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424565) (lf 1071984269159415912) (lf 3424565) (lf 3424565))) (node (node (lf 6862900449933387776138) (lf 126454307012636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 139646433132596) (lf 14161600707) (lf 14161600707)) (node (lf 8523735119) (lf 8781397853597086302220) (lf 8523735119) (lf 8523735119)) (lf 3391845)) (node (node (lf 55528894341157) (lf 8412697168098940895260) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448519) (lf 864793388808405050) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 936849887629803542) (lf 7986667575) (lf 7986667575)) (lf 864776894657298443))) (node (node (node (lf 352267) (lf 5771804683) (lf 352267) (lf 352267)) (node (lf 4362477585) (lf 14630469718) (lf 4362477585) (lf 4362477585)) (node (lf 105785658228184424664121374) (lf 1144040757645852758) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293455) (lf 8781650069469870669862) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122309) (lf 10201137176) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823350956091) (lf 1144008871808499756) (lf 69823350956091) (lf 69823350956091)) (node (lf 56631493189671) (lf 666609712812425228) (lf 56631493189671) (lf 56631493189671)) (lf 3375425)) (node (node (lf 121506572230797) (lf 85767544537116) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 1144039658134208564) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449944113) (lf 8191210129628363997196) (lf 7449944113) (lf 7449944113)) (lf 3359091)) (node (node (lf 127005338427555) (lf 11543429164) (lf 127005338427555) (lf 127005338427555)) (node (lf 15101206735) (lf 1144016568389910586) (lf 15101206735) (lf 15101206735)) (node (lf 136904835801273) (lf 7010528444612839030810) (lf 136904835801273) (lf 136904835801273)) (lf 442379))) (node (node (node (lf 11610988677) (lf 105557948629003) (lf 11610988677) (lf 11610988677)) (node (lf 12550824099) (lf 136354743648356) (lf 12550824099) (lf 12550824099)) (node (lf 193520556818512) (lf 134702523645972) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391773) (lf 1071975470382039088) (lf 3391773) (lf 3391773))) (node (node (lf 86871620378770) (lf 1143997876691959832) (lf 86871620378770) (lf 86871620378770)) (node (lf 1144019871287689390) (lf 119852807667764) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1908841) (lf 7010438364923710062604) (lf 1908841) (lf 1908841)) (lf 3195211)) (node (node (lf 12819095707) (lf 1144000075715231772) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1026926274868150326) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 6272568606372032331796) (lf 1007667) (lf 1007667)) (lf 3416479)) (node (node (lf 12550758563) (lf 15435874356) (lf 12550758563) (lf 12550758563)) (node (lf 1531287650685190164) (lf 981890277923536960) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1810621) (lf 8560199061995336056858) (lf 1810621) (lf 1810621)) (lf 15301959780))))) (node (node (node (node (node (lf 548871) (lf 17046683659) (lf 548871) (lf 548871)) (node (lf 24741897609229) (lf 589878) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 8412724209487914467392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902529086) (lf 1044953871141371930) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1187979) (lf 1026926274868150279) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 837764092583641132) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123710025212113) (lf 1103509461987557396) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178785) (lf 936857586492899398) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768341) (lf 1026904284635512856) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 864793387331960884) (lf 1581121) (lf 1581121)) (node (lf 66527500755017) (lf 6272586616372495335436) (lf 66527500755017) (lf 66527500755017)) (lf 3244369)) (node (node (lf 999903581552459926) (lf 8412553052910864777244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14698504387) (lf 119852807815222) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 828747003763834900) (lf 2023669) (lf 2023669)) (lf 3359103))) (node (node (node (lf 873787397950750852) (lf 1116987273641295883) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 846773498580123788) (lf 126456320278586) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122610379350219) (lf 1026943867054456904) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249067233) (lf 1071984262045827104) (lf 17249067233) (lf 17249067233))) (node (node (lf 5436088337) (lf 125351037157387) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909034) (lf 1026915279751790636) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 118758396878886) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 972891881472655422) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 94568469331996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231119024) (lf 5771952180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15973761226) (lf 909804095509102604) (lf 15973761226) (lf 15973761226)) (lf 3539291)) (node (node (lf 11208532131) (lf 981870486714220572) (lf 11208532131) (lf 11208532131)) (node (lf 120960239304844) (lf 1008926169741606966) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007269) (lf 855785094202769428) (lf 2007269) (lf 2007269)) (lf 981868290979348504))) (node (node (node (lf 13221798021) (lf 125351036878855) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 15301640264) (lf 16040468655) (lf 16040468655)) (node (lf 1826911) (lf 1035953265466703956) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 702645109585575960) (lf 14161191059) (lf 14161191059)) (node (lf 855786745484361882) (lf 94563637723180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304034852) (lf 1103509465343000646) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408183)) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 46734143692867) (lf 139646433148980) (lf 46734143692867) (lf 46734143692867)) (node (lf 17114718439) (lf 828759097855049740) (lf 17114718439) (lf 17114718439)) (lf 3359079)) (node (node (lf 94569074278532) (lf 8486511165991677591580) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 102260219117626) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 101165404782618) (lf 2039929) (lf 2039929)) (lf 85767678558219))) (node (node (node (lf 1663115) (lf 125353654517814) (lf 1663115) (lf 1663115)) (node (lf 105564995961004) (lf 17046683734) (lf 105564995961004) (lf 105564995961004)) (node (lf 140202833862815) (lf 9150612001129799385178) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211543) (lf 1044953872215113770) (lf 3211543) (lf 3211543))) (node (node (lf 702645114753925252) (lf 125354526933016) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 69823216672815) (lf 8486484153190006341676) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805726957799) (lf 828743704692031500) (lf 135805726957799) (lf 135805726957799)) (lf 3522881)) (node (node (lf 8117414155484147122316) (lf 1144000075715215388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 102260219002934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047094321) (lf 8560181039900245147660) (lf 7047094321) (lf 7047094321)) (lf 3375481)) (node (node (lf 126455515504802) (lf 136350985551916) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107603027) (lf 9371972912422530613306) (lf 6107603027) (lf 6107603027)) (node (lf 9445854496202495295672) (lf 8781415875692177211418) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 12886040640)))) (node (node (node (node (lf 548899) (lf 94567328563244) (lf 548899) (lf 548899)) (node (lf 59926403915789) (lf 15033172022) (lf 59926403915789) (lf 59926403915789)) (node (lf 15034163352) (lf 9372062987713613070400) (lf 15034163352) (lf 15034163352)) (node (lf 141304358887615) (lf 118759067353120) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302667) (lf 123151745351691) (lf 1302667) (lf 1302667)) (node (lf 65424633159703) (lf 981879282806980652) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709890961617) (lf 1103509462390210586) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326241) (lf 1071965575314260038) (lf 3326241) (lf 3326241))) (node (node (lf 12416393367) (lf 83568521445400) (lf 12416393367) (lf 12416393367)) (node (lf 1441187619047604256) (lf 1008908577555300404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8121032777) (lf 7305604284502109274124) (lf 8121032777) (lf 8121032777)) (lf 3391829)) (node (node (lf 53330676293661) (lf 8043645193033766928412) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698504387) (lf 136347495497782) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 972862191839690772) (lf 2023651) (lf 2023651)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 9328574516) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 12885590080) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 1117019159478976584) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248821441) (lf 972874287541518372) (lf 17248821441) (lf 17248821441))) (node (node (lf 14026940557) (lf 1026940568519524363) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124557991190806554) (lf 837764094328520748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 1103509463866605616) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 8781587036667273412678) (lf 3440941) (lf 3440941))) (node (node (lf 102814874558611) (lf 105563585773596) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644342851) (lf 126450682888244) (lf 6644342851) (lf 6644342851)) (node (lf 130857051963562) (lf 972867688861040652) (lf 130857051963562) (lf 130857051963562)) (lf 3375457)) (node (node (lf 11476983971) (lf 1144000075715477532) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 1026943867054456886) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 118759605043220) (lf 8121147479) (lf 8121147479)) (lf 774704900767711243))) (node (node (node (lf 10201727108) (lf 139646432870411) (lf 10201727108) (lf 10201727108)) (node (lf 12819226791) (lf 704596) (lf 12819226791) (lf 12819226791)) (node (lf 53332690034719) (lf 1008926169741606998) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260685) (lf 1071957877524906022) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 9150287705672744402968) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 1026915279751938092) (lf 12953559213) (lf 12953559213)) (node (lf 9003056068993060733092) (lf 134705074339934) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803)) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 1117012562409111604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114718383) (lf 8191147079233580695564) (lf 17114718383) (lf 17114718383)) (lf 3342703)) (node (node (lf 125355869642884) (lf 9371981903129110954012) (lf 125355869642884) (lf 125355869642884)) (node (lf 1712209) (lf 1008908577555513402) (lf 1712209) (lf 1712209)) (node (lf 206716307144808) (lf 118757590827034) (lf 206716307144808) (lf 206716307144808)) (lf 1116978477548142603))) (node (node (node (lf 9887652990688889487364) (lf 102260219002891) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (node (lf 1008928926708908190) (lf 9372063005305799114848) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490073) (lf 118759605272624) (lf 3490073) (lf 3490073))) (node (node (lf 85772108734596) (lf 8043555118842196099096) (lf 85772108734596) (lf 85772108734596)) (node (lf 106115691405471) (lf 9150611975841031946284) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143297191) (lf 7453151215494289850380) (lf 131407143297191) (lf 131407143297191)) (lf 3227973)) (node (node (lf 4228128799) (lf 85767544553500) (lf 4228128799) (lf 4228128799)) (node (lf 15436726471) (lf 1026922976333217846) (lf 15436726471) (lf 15436726471)) (node (lf 1657384043480219696) (lf 8781559983183671934988) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3473785)) (node (node (lf 102816082665643) (lf 12885426228) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569923) (lf 981890277923422272) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 909828290133966874) (lf 1007725) (lf 1007725)) (lf 688139)))) (node (node (node (node (lf 1335429) (lf 94563637493767) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 17046683702) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 136354476007576) (lf 125351037141064) (lf 136354476007576) (lf 136354476007576)) (node (lf 140204310257855) (lf 114361557975072) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695903) (lf 119852807913483) (lf 1695903) (lf 1695903)) (node (lf 136902151184537) (lf 1116987273641361452) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564942040) (lf 134705744511008) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 122060287705182) (lf 3309861) (lf 3309861))) (node (node (lf 119309428007061) (lf 1026904284635758616) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691389105) (lf 105557948629044) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638249700) (lf 8191048000041778364428) (lf 15638249700) (lf 15638249700)) (lf 3359063)) (node (node (lf 87046200935750735069642768) (lf 85767544700956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713357) (lf 125351037141046) (lf 13624713357) (lf 13624713357)) (node (lf 1859763) (lf 891794094777696276) (lf 1859763) (lf 1859763)) (lf 10200743947))) (node (node (node (lf 1220741) (lf 4832264203) (lf 1220741) (lf 1220741)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (node (lf 999920078253801626) (lf 126450683002964) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227907) (lf 1044936279626416164) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 1117015860944044043) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 8486340038001930223660) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859747) (lf 14497022075) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 1071975472529522768) (lf 3244337) (lf 3244337))) (node (node (lf 120407194820755) (lf 119857237147676) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161584323) (lf 125351037141044) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 7453232280287582666764) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 15235113123) (lf 1035913683047989276) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 1144039658134208566) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 693636808134836246) (lf 8523800631) (lf 8523800631)) (lf 85765531074567))) (node (node (node (lf 1138699) (lf 105562444922934) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 15435874388) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825364451415) (lf 1035951066443415638) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 8191246172719034187814) (lf 3211535) (lf 3211535))) (node (node (lf 46731190542357) (lf 10200989720) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 1026915279752036396) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 134706148081774) (lf 61029942616135) (lf 61029942616135)) (lf 3522875)) (node (node (lf 1279039888305586188) (lf 837755296490618908) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 43435608825923) (lf 1144037459110920244) (lf 43435608825923) (lf 43435608825923)) (node (lf 7449976913) (lf 7305766414088694906892) (lf 7449976913) (lf 7449976913)) (lf 3457393)) (node (node (lf 10846928735012479320070) (lf 105564659515436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750363153) (lf 1144016568389894202) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303956185305) (lf 828753601236353050) (lf 141303956185305) (lf 141303956185305)) (lf 425991))) (node (node (node (lf 11611021453) (lf 1026922976333217803) (lf 11611021453) (lf 11611021453)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (node (lf 1144036915530023070) (lf 1071933684980760588) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293467) (lf 972886382974910512) (lf 3293467) (lf 3293467))) (node (node (lf 84022336846697872777953286) (lf 1026904284635496472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551866543) (lf 4832280628) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076843046387410583718) (lf 8559955859918876213260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408201)) (node (node (lf 6375596055) (lf 1026906483658768412) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 105558888153142) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 8781650055176219508748) (lf 974899) (lf 974899)) (lf 3219847)) (node (node (lf 12550774955) (lf 14630469684) (lf 12550774955) (lf 12550774955)) (node (lf 1531287650685304900) (lf 981890277923520576) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105533) (lf 7453376403172240179226) (lf 2105533) (lf 2105533)) (lf 15033171979)))) (node (node (node (node (lf 1597579) (lf 981879282806915083) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 12482953274) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765696389844703002650) (lf 136347495612488) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153061708849987774) (lf 1044949469739221024) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2214731789) (lf 139646433132555) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261784) (lf 94562832269356) (lf 136352328261784) (lf 136352328261784)) (node (lf 1859683) (lf 101166210785318) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 972885284402790462) (lf 3260711) (lf 3260711))) (node (node (lf 32437673631771) (lf 981868287690981400) (lf 32437673631771) (lf 32437673631771)) (node (lf 869299194305118384) (lf 1035933474257109044) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040878283) (lf 792710503452639244) (lf 16040878283) (lf 16040878283)) (lf 3359067)) (node (node (lf 2617548835) (lf 1026906483658915868) (lf 2617548835) (lf 2617548835)) (node (lf 120960239354052) (lf 119852807929910) (lf 120960239354052) (lf 120960239354052)) (node (lf 958565) (lf 828752501322055700) (lf 958565) (lf 958565)) (lf 864774695634010123))) (node (node (node (lf 11074117765) (lf 9328836660) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 688200) (lf 7449600047) (lf 7449600047)) (node (lf 14832853149) (lf 1035947767908483156) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))) (node (node (lf 5570224147) (lf 1144039658134208523) (lf 5570224147) (lf 5570224147)) (node (lf 855787295844221098) (lf 8412580083304722071596) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 57731139018789) (lf 118760007491646) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 8781695136252470034526) (lf 3473717) (lf 3473717))) (node (node (lf 8043492070650799079562) (lf 136349911810076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 119852807929908) (lf 15235342531) (lf 15235342531)) (node (lf 8523735087) (lf 7305676342096147333132) (lf 8523735087) (lf 8523735087)) (lf 3424613)) (node (node (lf 55528894275589) (lf 8486484144393913319452) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966989007) (lf 8043645209526441345082) (lf 14966989007) (lf 14966989007)) (node (lf 17114800375) (lf 118759605059606) (lf 17114800375) (lf 17114800375)) (lf 85766739034123))) (node (node (node (lf 614411) (lf 9328836662) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 15033172054) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123710025195727) (lf 1144050653250650198) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 972874287944171562) (lf 3326223) (lf 3326223))) (node (node (lf 83417800140907063963435012) (lf 10201235480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738356211759) (lf 981879282807259180) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808136231) (lf 6051198665889813790732) (lf 61029808136231) (lf 61029808136231)) (lf 3408193)) (node (node (lf 846763051944411276) (lf 981870486713958428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687899719) (lf 1117019159478976564) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449747505) (lf 7453367388276404027404) (lf 7449747505) (lf 7449747505)) (lf 3391859)) (node (node (lf 11678310562) (lf 119858310889516) (lf 11678310562) (lf 11678310562)) (node (lf 15101206673) (lf 8412697184591615311930) (lf 15101206673) (lf 15101206673)) (node (lf 9445854497302812360920) (lf 7305676349792728727578) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1138742))) (node (node (node (lf 11611119757) (lf 105558753935371) (lf 11611119757) (lf 11611119757)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 193520556818464) (lf 101165002874900) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440925) (lf 936853188446388286) (lf 3440925) (lf 3440925))) (node (node (lf 10201784466) (lf 83567715991576) (lf 10201784466) (lf 10201784466)) (node (lf 1144019871287689374) (lf 123151745204276) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7047274597) (lf 7453160222693544607756) (lf 7047274597) (lf 7047274597)) (lf 3244363)) (node (node (lf 14966579355) (lf 7084387479601361141788) (lf 14966579355) (lf 14966579355)) (node (lf 1486230763019452426) (lf 1116998268757737526) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 811091) (lf 828744804740546580) (lf 811091) (lf 811091)) (lf 3441021)) (node (node (lf 6862972516324592599178) (lf 16643981364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232641470535) (lf 1026926274868330560) (lf 52232641470535) (lf 52232641470535)) (node (lf 140753864720572) (lf 972891879056736282) (lf 140753864720572) (lf 140753864720572)) (lf 15435874315))))))
set_option maxRecDepth 524288 in
private def p28945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa60b586a8a02f02ac01a804e9f7b168c7de4fe38bd63f8a304c5e90c113cde0328f369e5f169479745e78b4a179a782c5a51e093c9e0328f269e0f169478344cd8b4e13320ffc06503fd3b6e0328eda8bbf16942ef408180c20202265c5a70995134e2d384d2899f169c26744d18b4e13422f0c5a50bc117962d285e48bc716942f14ecb80c63b2a09fc063027d04f6031813c8287018c0a14f0d86763c3280ac0391df5404e0598f9ea023189c2ff46b184a63eea354c05b017205240914675896a009a0b0c7590d61057e0b085fd02bd097e11980a50612097a193c6a90ce90c7e19385f7063d1c0636d87009e4700e4791410b806e042a338c7750ce103de05b810701ed403e056826aa01b018c0bf9004a017069c804c25103bd401e0d381cc8cb702240468476810b196c0425005816a0efc04d4fa59f4a01ba801c96905c625fa085c10b009d4006123826a9fff09141824ffd93ae275416e89e89ff7026c056816883af08dc0eb46fd8eee1bf27fcc0650482026a7cdc0851f3603e27fbc08d013209a27fac30913193fce046826a8cbf197c0424ff1811202541344fef85b2065232ac6550109073e0e781d88ebf1df43af85849fdb0b745014f918cd219ca31ac011010a3e4431a46ab8e561aaa7f5c09907c11bbe3b286ee9fd306a41134fa59f4a02127f3c1a9038d195e32b80849fcb02b413241eb854607aa7f1c3e90892107a7f0c44918d93f7e12283009faf02547eb4fdd80ba07aa7e1c59d1f853f6e16e830a9fb31e2c367c77d0d9d1aa63a686a89faf02241354fd58e161b6c3294fd3877a3f4619983689f9f010c07546518d561cac3284fcd848609aa7e5c5ab089a1b2a7e4c76b0dc13f1e12181de8b97172c7e2c5f10ed21df43bd46438c861c4a7e1c5ab0b953f063c587218efa1c823b5c76d0ed53efe38e87370f1d1c3e3be870e9ed7168c13982848d9b0c2c7b586cc8c1316d422986089f7b09cc1414f7b84ee0b9415447878f121e1c7bd4fbb8782026a7dcc3cd08e53e8e0558fa28d4b07b40428f910d491a8e3ba86a29f6f00e40294fb5812e0264182469d8eca1a727d9c7890d993ec62d182831ef2172a325c7770c953b762c285f11dba1d727d7c6470c113eb6767873a9f57131432ec5850cba1cea7d0c05d0096068c7d081ed1f531a6c3bb86a49f4f05ac0a5808500da3e9632a87750c913e8e03080350101196632c80848deb1d9437a4fa1834607627cfc03900a13e7603383bb01353e667cc80848cd31d943344f9b8cd21d9432c4f998cb63c6407b46658eea19927cbc24f03bd3e563a686749f2705cc07b46998eea1a62379c7750de53e463bb86568d0f1a1c0cb414180c60502350c305048a0ca2335c66b0e9a1a7a32ec7890eb918f631e86a0839f1a84042863d0cb907260e48017039d0516031814483af068c0eb41458192051235ac25f010a1ad43ba86549f1f022404583049f1b069c0ef47578ad6190632087569f1716ac3038f899da217227c3c33306d93e1600c8025038d3d6601d8ef49e67181c323c7870c8e1de63bc85f09da7018c0a244938b563b4a17fc3c909250bf617f809505f91b2e1ea850f1e65191632286ca83673d6436641b1836206cc2cd4f8385a23cf2321c6430ee13e060c6847e9eff01d41d34f7d824205427bdc5ab1eb93d267a486cc9ef31da435dc77d0d7518fe3b5863f1eef1b841854f758b420f941fc4f738b720d7c2024f71813211d27b7c7350c861b941864f5f9ebe11fa7b6c1ad004d3dae32386dc9ed311fc2d083e50e661c441fc4f678b6e18227b2c19106193d8e36e86c58f121b127b0c47d1ebf1c3c3be87309ebb17a430446bd8d7a0c3431f86e09eb71e1c7acc7890d713d5e1428f0f8be23c3c35e45cd8b3a17327aac0f305251d863b085849ea719fc388c76d0e211c7e38f87890cf53d462df861c8cdf190c3374f4f8e4a1cdc36a4f4d8e1a3d2e3c4871e9e931e243b34f478c7e1b241494f45880a3d0e38687178f121c5a7a0c67f1e7f1db435e4f3d888a01d40b24f3b8b7a03cc2034ee58b123b9279cc2d10bfd3cde12581fe9e6b10f41c5839e9e671724798c47d0ed61db43994f2f8c4a1782796c5b705c60a42795c5a107ca0fda794c1ab03520b12793c1a9043a07fa792c2f105813c8e058804e8bcf18ac2f34f2185960b1278fc089011a11ba36cc7750db13c763148f1b859e17fa78cc74d0cd53c5e0c181029e2b024c0134f138a62167c2638f118be21cfc787c76d0efd06b60d581ad0b353c361e183689e1716fc2364f0988820e8a783c62d0bcd3c162e085e49e0716942f34f018b4a16fc2f14eff877e0f8277ec51d0a2e17042cd4efb8162014277cc3db0de61dd43814ef78b7e170c289448d848e154a238c48d090e17fa1b5c3bd06660daa236c471012e11b277ac0b300a13bce1de836a9de30ef41b44eef8be20c2c3bd877d0dbd3bb62c58eeb888a3ba616985fe9dcf162c772c2d11dc711142ff4ee1883a3b7e2f8871f1dbb1e243bc4edb835e07fa39ec77d0e7908461088ed98be21ac43ac87809daf162c76ac4410bfd3b4e2e586071da31d9c767c7890f0d3b362ce85af0b993b2e067813e9d9316742d885cc9d8f14cc12d856e9d8b17b413b82d9054d079e0d7824903cd3b0e2f5844907d21072760c25b0a6608422e4c59d0b91) (ReplayFast.packedGroup 6 0xf841d1514984e63d5a8a3c01b002603b28a2c44d083d219e81b8866a2870184031844302c9450632183f8a27f1d243c6513d8122021c13450aba1561d7289dd0d307ed44e62fe8328a26f16742e48769226b1cf437d8579098944ce3b985c89b1336240a78d0ca25b05240a58ce89a5305346944243848644b2898c5730afe1012107c5a30d761bec1078288a25f06d40db859aa25b069c0f0512b80be0ecc32a51298b66181a893c3cb06dd44961208268a247090410c9121835207fa878c53121e11e1e3c38766a23f0f9c20f511da21a026c03182c4a23716747e28ec8a233096c77751178ad64456320876ea2273f0420f4fdd88360e02328c20500d619447ee51119f2a193c036510f8e6a1dfa886c0650496026a885c0cd1da53e6e0248f9aa213189c30d510784c60b3c03b8226834308bc0d0820303d944160bd91038192040a86cc3c321b144060be82bb04960bea87fc2bb1e6d09b616b81e9057d099e136808b04cd43f679f86e0a1f70b947648ed11eb943e6222807f02d143de4ff850913f543d619481811ffd43ce1949049093943c625084c49f5712847d550ef88fe43b639a878ea1d71c443c650e98816439e221849681df030c09e40e981de005407450e5868a0fda871c5310ef1438616b83229e4f093479350df879a154a86ec62d21b70a5c2f150d986760dc286bc68502a9435613886c30505434e389877ea1a3113423f50cf8e1e1cf4261857f07ed109622b8424a19b0f94865c70f07ed432616e82aaa18f09c41718292a18b1b4479f8f6aa18707dc79050b1a1620fe2860c4a90a4d42fe21e838b086542de21f90b6a17b1a0c3bf50bb8e1e114c85cc73108f942de0998434a16b12b401350b38ab61812210c44d084142c638990af8ee21732856c05b00be41fc1f3872321571c441fc50a98b561732853c24b060142963b485cca1470fe40688168a1430b2c2ff509f9f920c32109c25b0425427606d8154a1370b5c18650999f6619ea84bc1f70a51425608b8162a12717c42b885cca1231de41398fb30559423e0fb82bea11b09cc156508b9f8a1732844c6170581421e02d8059210b063c0a950839fc61c8c840c76b0b990abe13b82e5055d41fe1f38422a0fb00540e3507b888a3e0c168809b00c20592344c43d087106560ca868900d541e602181cca0ef00a4024809f20ea03dc3328648a0eb053c03550738b4e0732838c4af0a4d1dd6050802d0ee941be2218168893735bc26f8d60892b126c2fa8494a0db01ac3448196a0d702c4834c03b00a1419e09e8141019e10ca832c0b100a9418e04482688ceb12dc33a5061883211ba82fc3bf08e9417619f833d0b35416e1f3841ca0b302d41355057875a19527d0c18101351d3e0218fa10e9d41567b1830aa0a7005402750518952132a827c18505f54136122826aa0970bbc04d5049848a06148024789834207b43c481c0a08f154c822c4af0a59410e19583648183030408146b183021ac2820c0fd00460da281fc19700da1a263258688a07b0ce41aa5031879a40c281dc3c906e140e61e4836ea06f12a42965035895e13da819c33307920da2818c619203d40be13982a6a05b00dc029502b8116022417d50299ac2136c6b65027804a0732812c2830d761b7c185463981f23c6431c4221844217fa811c27705523ecc3bc4319863217fa810c5a50bfd1a1e32a8686a03f094c2a94f9181f23e44092501d85f6094c30d501b86560d9a80cc5310df53ebe22282d102c53e9e38183da9f4b06040804fa1804203b27c5c5f11ef71b9c186433986720cdc2cd4f6784a6183c1814f018c4a3c023c4c6950d4d1e1632386048f0700dc02747818efe1df639a847c8ef7030407e47778bba146a3bac0591f49073e02581ce8edb17a47d74765813e3e9a0f5c05d03d5124e2f4849281ef05b407b4761846e3e823acc5ed1ef51d3e02181c68e9b17a47c5474b8bd23d9a212c5eb084910862f58420883b17ac20e412380b6048a037c05900dd07b602e81ec824b016c092412780b6049a1b3c04d06cd01ae02c806a86ff017c1bf4365809a0d920edc04b03b5076602581d881f7012407d40f9809203e2036c05900d901c602c8070850f168c14342858b460a12144c5a305110ff62d083fc87f716841fd43f98b420fe2141c5a305050e0602f83808c0b17a430242a78bda0a9a211c5eb0845107e2f5841e855f17b415742ad8bda0ab2155c5ed05550aa62f682a88b9f16742e743f78b420fda303c5e90c0d131e2cf84c68987167c26144c58b3e13123a4c76d0ec11cfe3b687488e371db438d46f98eda1be2364c76d0d911cde3b6873e8df71df43bd46ad8efa1ab233ec77d0cf918de3b286368d2b1d9434a46638eca198a32ac7750ca918ce3ba86328dd31dd437d46e78dd21b9a36bc6e90dad1b0e37486c28d671ba435946858dd21a1239ac7370e691c9639b87248e3b1cdc38e47138e6e1c4a341c7370d051d1e3ac874a8e831d643a0463b8f1218ea396c7890e8d1b6e36d874e8e571b6c396470b8db61c2a378c6db0de11a5e39586968d1b1d3434646ed8eee1bb2349c7770d2517c63c285f08eff1e0c2f8477b8ef617c23b1c7810be11d763bf85f08b0b1d8c2c2463b8eba1612008c63b002118e631c80108c6f18dc00846338c6600420ebc04b03ad3e4e05e80491f25)) (q (ReplayFast.packedGroup 6 0x13d627c858f09e9343e6878dcb029a3492687c14f0292343a8c5c5ab0c0946261c58526a2f301fc1d34415822e1052812c2cd06013cbe3b486bb05053afe0de8535098d3ace2df8f2e9d630b348bc4e5d87ca3dca72dc27120491df6878889505051d6e2b4877d0eb5395e7588e5b1cae135c72e4eb19d7e3ac426c8eb29d7f136c26f8ebea30f460c7ae51858a7218128c1c77d0f1d4606171874b22ff0c2c8bec6e70f2145ee16990f8a2f310fc0998162a2ef1aec14251759e7e1cca8b9c2c9064945c621f85fea2df374c7b5516d894e13da8b5cdc3217145a61f28f7322cf11f438b872e9e870f948b28f431e75459606c8f74a0e717ec83946ff8462073a355c17b022203f233bc43f02d108f60cf823d03b1194601d805285471bbc37f41eb87960dc20d8c549095e13c2005c42d1da500160d881de80070a8c10280050246000c0058650800b19dc7ca86ab0c9e07ac002806aa2c30b347714651845e194207dc173017a03ea8acc3430b35452e0438335008a009a077c15901dd3e460b980bd0292041c7c85147815601428a1c3df0931245e169816520de030c76948cba286245c46580d91351245e06a80db122d450e47b896101ae2cda887c7690e7a130a0a9c71f02a5435e16485fea0f7170c30d50458b5a1722810c62f1e353c9e2ba857722b9374622184989b8714c42858d918692433a6c4c4a9206e3c9c2934d8787160e926c2c4a903e214a2460c2d300fe089a42dc2e3061920ee0338065208920162d1885a8397072c15282cf00ce018403290370a5a1ff411382290a56127c2988255037214dc2b584c50e6e1d520e5c1cb09fa361441d88c11b0e201241dcd851076361e2818800907720ec4024d859b0a1704402806700ca361a6c2c06700ca36146c3c509206e1ff26c2c1cb09fa23044024d838b82230631685e091633cfc141489d888e12023f1c59d21150a9615287e29077024c048806700ca163c2e085bf0f8920a606b8f74854b0a94407c441101d0a96152883b10521f7c13b85ed113a1684458853300ce0194296849f095e3b742dd88c09afb0b5c30e48b180ce018c1f183e70d1222c2433c867074135ee2228d2385a2347631690209a0712842cf8edc99f70f548ab48678126021c1f0483b9076024c043806700c2452a41dc1cb0bfa18b4048808710750a06140859a90bf443c23f483b84d20ca240dcecf0c0d203e0338065206e018400f801319f516162c2871307ed202e22283a28f8b154c29747b188de1882152c2a50b3a17b43d885b10b9a1da429986fa8f6b14dc30347b18b3a219c37d87690b9a16bc42f42a58396203c40d82a50f62018400d801300c6202c07680db0f2b364c6c3814b19cd0c7621d87c4854b16c4168831c8397370c3ca880503961f8c152880f0f6a20ea67dc355074920ee13b85b110361ec440580db105f0a14410c6c30ee617323dac80f0b620b4440d831d8b9a1da4387806100c605940af843f01a21e6c41042a58fbe33ec048801d03be0c5c18e82a522b241e441742a58f5a451c152431d99f6024400e81df062e0c74167806100ca018c2d382290bfe06e43da815f054a1eb23dac0d1228e16c421f85cd0ed21aec3878fbd10761e6c42242a58f6a348c15182a499f70b3c0308065044d228e26288958e821afa438c27101aa0a12429c271050920be030806302bd072e0e587e28f4f0b448a141cb8f4e072c42944938b3a0b9424941cb81220804043826903951f6e86b85f0854b01840318cfb1a45072e3ca8805003a0804033801300ca0a9441781cb1a050a960338065054a40dc3ed85ed0402167443887691d921f7a438c6bb0df60a0c6c441cba06e072a42dcf0f1f79214e3d691470f6920fe3b486bb1f7920be0308063040e080c68447db8fb606f43fe47c580ce018c23084368f6b01946c287b5029605346c847b59b0a01840328ce3029234723d3c0930122023c031907a8f2b0a5c6e887948f47374c3cdc3e707f11e5614b87950f4e214c417885b04e60a1436087131eea217a3cac7950f6a1e6c06d87a28f6b035c06a883a8f2b1e543da80d90f891e9e3d3801b052e004c0738dc300ca018c3d18871107609dc14286b90d8a22542de80f31af60a4a3d3c7ad0fc6006c14b801301ce024400e81df1b8645843d3827700ca018c41f82850d7245946bd80f3051a228c0908d829af735f41518d7a907f018c422883f024203cc6bd516584ee1b147d982a90242228c8b1c5bd1ea91e9e13b80630f361e9c14281210d7235ec6c18fb3051a0aa28b0c06700c610f421c83e304ee45743ed515f8d821c4c1fc515d87f2456e1428dd38d861c526e8c0610036004c03180eb02bd340e030806500c6340c6e882051ba545661688db780c201941144d05802600740e34cfb9a0a0a346bd8db7029e33ea6e1c08f0036040a272c4e50b35341603080631b86360c0a78d04a2af1d8c3208568a2ab0b3c030801300ca007478e9073a0e608a23abc7570ec5454e3b1874109853616030806500c6341c6e2814f1b09453e1138091010e09aa896c013003a07322b6c7630c8215b27a3c5ed0df53626299880a9a4701840318d231b1136562d8914e9a4744b46ca814d1a4537267a3878c9b1336246e4514da29a0a4a8a8c6c32265453e14985cd229b19143b9486780ce019429a8866a297) (ReplayFast.packedGroup 6 0x17f4221813f05894bce0de89d69eff11147bf52f18b421bea951d2a30b914bbe06c83f8a5cb1b0c97252ed86920fda975c26f04d94ba61f3913aa5cf115c62a52e58aee0a0a971c0d924c54ad60c792b491fb035c47e52e18b0e162427852df85e2481296ed15b07f93f1e00b8fc6a5b7114c30252d982720be421a85910c3d4b5e1f2915ea16b09c42dd863a89a7134c26683532169492e39a871d0e2616d41f2845324954b561f292d3a2be214a89dc5a122754b462d092d10efd3cbe7978ec8a5870b3409992c2a5a31c4c8b252cfa2b64592966c5bf0c354b2e29b927aa59306f4907c2710505456621f82cd241d0d061a09158a33f467c2f852c785923472132c0b504c94b160998164a58710d4960c58b0bfd435686a85f0a57f0f8c1fd52bd81b6498a95dc18f1f154ae61718f8aa56f095411152639e4e498a95ac2e324b94ace0dc828282770fc409d8434a563164c79252af8d821b0c38985f10af60fea956c5a321153da62298f68a557114c42f4f7b9ef61e42902d2050c3d310e5ca82e318853c4678884c49e5f09c479752a980fa089a953c0db21594a967a98f74a53f1aec94f52a38ed21c8476152a187760f8294fcf6b050a09c45b745078a0e29ea7bccf790b9d4a76302855708f94a6e04b8302a53314c4280529788a6314294ac2cf1a394a4e2ce859f16b54a4616c9236a51f1894911528d85c648da945c5af21154a26125928782fa0c0285cc72121714a1608e908ca4b314c492c50a3a146173a941c0211da54a0606c8284a4ff169431585fea4fb03448bd527b8b6e0b8c30350a3888a1da438790a2a4f31c9493bc78f0c0949d6314861aa4e717b4938c5a3229149be16e8fc31e9240ba3a1c7130e8549b67b58f791f850d0e1a18335099548ce281918524661e32822c503208949ae7ad8606a4d30d1426552678a72140c3a6526582f6032409f52638b9a49863b486bb0e1e486a92fcf2f0b9d497635e8852a44b0bc4912525b8a1215aa92cc5091f89372e37d875d0ed23cfc6e585c8a4a314442539250a4af128427f853122a5469628891a4a4ab434c1fd52538ea615a28c2c5b3230949462e084f0a49f3cfc144524d889a114c61848d181b60364468524781b6491a925c3f7080a0dcc23e4f4d87ce41fc7a683f698af115c62b50cfa19e1da2924c0470399491e0c7885321fa0c4291cc3e52471491600c81cca487161c2ff50b187ca42c2912c6292449490684681b31f791e1e3c385cca47f036c7ba523d86923caa91dc36909f5470606d818f23823dd291cc0db216316bc8584d259a4a3b228ccc27101b646647645237a13e3b2291ac353038a1342919c76b1f8548c62ce85a1167544a629c9128a45f3cfc429522d83720a22915c5e90df61da47e1522981b6489e1fe8dd3051148962918620a44716fc30f5221818603b290fc2e50eb248767ec8606a4370fe42c18284a12317b484847db8b42036c3ed52198bd216ac8454fc59f8a173a90bc4531f1148562d585b11609443e64a847b199d1df627f877c922f110c48b40038466000a87dc5b721f541b604f906c8a03140488751af814a46ba81fc09f207d01be015806e9b0f10f46c35213814601b283ac02920e910961f48424a42310fc90851e1875247828ddc17f2375474605691d0a35300a48d45179888a45e2355c0c90d5543c627f90f0a31f0b8c3a540f7809203da792c2c91e49002e0bf800aa28f18948c74035806a451a7a8c6251ea13b6e1248edaa42304cc21b520f826610d42cc82c4a41b016c02e908ca4170f34126809aa4133d0414252078bd217ac45952058b260afa901c1bd0429190e3218ecca4031dac2e451ff8d5e3cfc35985a3050615f42f851fd85e218728fdc021002a07328fcc1a703c547de29884c2a3eb080c12f51f3879a061430c8472a36f189c30f4dcf808603b2694d1b71a52373a8f8c0b5092947a628591e89493140c52451ef816209aa8f6cb2d182e036c4cf51eb948e47a62878a7ca3cf13fc2858509185d002e067800aa3cb044480b51e38966009a7c4c5ab1f1218128f0c32d0701477e27481eaa3bb033c2188ed2a20705f488151db896a0e2429351d9924e24ec0de8928a3af07dc11144e38a72181c3c686c90e7e0a442c084e2a3ab0b448e9c6290645474610d91cf80820202027c03b009d473602a8053011a00641b4510f8b5a128488785c8a39709c476e51c9888a05a28e3c6490dd20dfa8d7c14f235d4716198837ea3870f9c1fb51c18e1e1cc424151bf8c0a3b442e6503f805240fa37fc19f0dfd46f631f85ce8c7b18f40ec51bb885e04fa7cdc16d014a3e6a247c48f07c1065604f8194a373169c81051b7829e052468a51b5843609a28d9c31109061cd437246978d2e07028d8c177080603e28d7c20b00d546b612d8310a35714c42f850cb87ca16bc2e490cb0ed142be21e83a2892316bc202871d215d123e2478490a353053c04f806ca34f03843318672a07f053c81f4491892217fa037c20b00dd469625384caa347190c2e751a18a720b8c894519f8d860a228cec18f0905466e2e491999ef20a120e7c1a3039d465e29a81bd0512225426351958f0e3f0a8c9c4410939464625484cca31f16fc2ef518da2a2214a898d13109c120864108f6a9b9715dc1424d258ed21aec4294765894e133227cc05b0ec9))) (q (q (ReplayFast.packedGroup 6 0xb749358fbca50709cca204e5f84060c2a5f1c5eb0bda2f8a717c06300ca0b12715c5f702d1353694181fe9a873b4c0b2433580ce0cd2697c1850581081e6978e5f1a9a081c7174d2f9a5e080c1058d429a5f34bc1028e2aa8830b74154540d82625032a1fc475086d50be12082470a514ebe25484cd285e4d2e02384ca9c1f4d2c7075213805a484a0d5c59703564eba064c17b019203f2a1ec17d1da541f6010907c866b0cd4013522b8b3a48aaa1dc0b701f11af635e8282a463168c9185439849e0782863c5b7218d50de5f482d9177150d616e830ca29b04b421a4bc58b5645348544b7196e22f12a16ca1714560b6451e4feda85a3fb4502543394b6470c5385431811602241804e959d2a3a4aa17c4a90a5a3f9c266508b8b3a3174845542d85c60b9450c53ad84a20782926c5ab275946fe2d591be978b2f141728b7e98674934619542b85ba3d747ec82aa9d2b3a543018e7ea8530fdc8e183e5189d509e506844d141d509603f880aa43b0b7490e82aaa123168c848542385ba0b8c5b44c3b85ba0a9a619cc3308ae30ea075c04501d550865dd82e516e92dc617182dd16e1507e5ce8bd71d8a2feaa0ec43f025a10e2a0dc6c90f195066221927e818f0314063859aa82f11141d25415887e10caa09c83f1f853d6e7ad927aa8230b74894540f813601cc48b540d87e210d2a05c2d91cb5502625481f70a5a019c169807f088a48d41c482290386009c0978164a80f18542cd5405888e4812825c2ed2095500e2219020a8031424171874ca7ff110c24e53fd826610e29fdce6f1d22157c74d53f98116022418153f78a162cc29fac3e514b94fce1228302a7e316bc2e553ef85c60c2a9f6c3e707ca2ff29f5c1bd13b54e569ca87789f7f16d47df860491470fa445151138b6a115c1f491130c09436e315840b21b5191e171864722514fa616682f902560b029f3c40b05314be61f392f8a6770bdc99d82bea5170f7c1ee809aa3c7167494544b18962478a9f2c13305813efe7df8406a7c7160c20f47878b561e1a9bdc44726f54f862d785b1173d4f7e13885b70e914f7635686dea6db167c29a936c9fab3f541ed536b8a124daa9b6c1bd26d94f6e3748648a7b3111c29b8622a7af167c92c53d58b3e422a451c5bd11454f4e6e983faa5bf4e5435c48a381e64b7c20f481b9146451a3a8c81b0ea14f4616b93cf8b6a0fa422b91131eb94f3603d91c8a7971cdc878528184e24a029e4c1bd13d14bfe0de92fea78f09c42de8748a1df43bc7ae53c58df61b7c8d653c38b6a16dc5514f5b9eb6483a57dc5b50b6e2bea927c1bd249e08529e0c1bd1d7e08543598744a77f096c76393bd8dc60c2a98ec25b22321bec16b8753263a3d428b5c3d522d5494e28589d89b87370c929466d8d7619b29ddc6251ea20f3491153b9821a058a96fd2df080d4ede1e2846e91470a0c27e88a2a76b03649bb53b3889211fa9d8c743098d456e06c915aa44f036491353af8996011c0e353ad8b9a3b4430346e38c821b8a841c5af21054eae29b844725994ea604c824d0f614e9e1e6846e8f6318a43d853a384b64e8a9d2c5c30c394e8e2b68eef274314dc16b8f50a73f096c517539da5be3b0a840d0810eaa15a29cdc10708fd48662ce9218a733096c519441da17210729cbc25b0ead15b612d856ca72b3d2c20f50bba1763caa9c9cf6123854e462ef938f852e103a9c6c45323094e2e223938985ae4a3a79dc3e908923cea9c3c25b0ad54e1612d8caca707008401283f2a59f03649675335804a4cd29c0c9e104b628d2997c08d08e94116997911520894dfe1e7937d888e11f29bdc5370c354de606c879aa6ef09c47ab53758c661bac1a753738372133a9b8c4470c3d447e223861a9e633cc42e64edf9dbe447a9b7c57522754db684986c3050615f42bb908aa28b0f9c8a2536b84b618fa9b4c5330b954d9e2d885ad17314d962db860689c716dc271536384e216c4148536188da3a5a9afc063269d4d7675a8e2308f63aea99ac02107e64cd29add349057d4d662298f4298bb16ac62e53579fc6112485c5355878a0f1c96653538b6216bc57d5351a6a22d442248b46a6a3114c2268b3e9f8b16747e2534f85820b0c0329348a69b018c03282c2a69711ec73c534984fa09fc01353478b6216bc5bb4f578b463d5a958d2b1266d4d161788322a6870f5476350938ee6424a9a0c3a5267f02bc1f0533d84b60c2a99dc24d0c394ce6290859aa66f18a4178861ea66b169c13e84ad0b354cce22490b91d85179628885e4a663114c8c1918aa2ff45fc303522d81a248b2997c5390a0615a227bc4f709e60f2c1b4532d8b4e4582995d27b05c645fa994c1ad038d4c9e08e8422a49f493c357515fa2be0a1a992c1bd260f4c1c89b53238a1e48aa974c5eb25d14c8637d931f8dbe0c4298ec5370ad54c6e068811d02c53e062298f80a633082c14452df8e361c8a966c6252599489616492250c524b7a98bc25b037a396a98ac18d02a14a5e2269296a6270b8c3045311837a2782987c1bd13cd316622b844d18b14c360de89de98bb16b42d78c5c8b9716742e5530b8b2e0afa904c27101aa48240aa53099e1a13d2983c57724bd4c1605286fea607168c86a530185c63bba97fcf3f241d18fe31f85c8a5fb3cc47e152fb85c6396a97cc3e918714bde29a86faa5eb) (ReplayFast.packedGroup 6 0x234448e514d887e4532a99c445073d3e6605b8f98aa6300f4076552f808a03b29f3c8d511be036c461424383ce090c1144f218b4a0a6c65d4365801a0d924d5c5df27ce17824b3cf2102fa0afa466c8cd135603644b148fd82fe10a40a048d191a223f44b3552d835607220c8c1912a592db616e82e316d90646a978191031a24baa97ca35031624e2a96c8e511b6063c461543f88e650fc04d552b823252a2a94c0cd02791e0e059878298032e745eb82d917f52f765ee8ba505b23002979c9ef25e628daa93c27322ed43ae60e91ed1ee93fbe16880e89f2743ac8e14123817a1934324864f0cd219c43468f931fde048aa92c0b12a47046402a552180ce019403182c3058e17f42cc8438aa3f036c7ab4f4984b61b326c7cec91e923b12694cd291b1d1ff6a8387fcaa3b110c808485b90b6463aa1fc093011e019c031943ea98b018400d801300c6059407650d39eea16848694f4f9e9e108a45ec5312a0e22f288cc5332231411e049809100ce0194823852a9a1f343ca6250d583724352400d5071001546e048808f054a0beaa8cc2e50ed9545e37e83808f8b024c048806700ca1f12a8ac14b032d544e03280632a1d5446032806305960b0aa87c2c9058513c62e184af09e1200641d880109fe1ff2a70c4a729c1543601183ef295b1a24a568432932726548948992aa170b2c10d8245058a05f404d54f185a653c2a84c26128ca4a2c1c18f08aa0f01940339036a4b714c492d550584a614a2480c3c7203d23ce479890101b62312a81c3850a4d540606d892aa9ff14242818b58a9fb16342fd801d00ca004c0308e2f20e60a920d2c19f034a0a0aa7dc5b122a2483a813c047204e0d52988d31114e553e62c08282a9ef169c2d2851ca9eb053c8ec41a98b4e00e40e681a9039217ec01a9015044d53ce0908b0aa9e3519419253258a6a4c9232ec65d098553be0cf94ed8462076284fc0db134526b62d8909e92cb26b406c8964a9d7036c49c4ffb8bf217ec7fd46738bf2162c049867308dd53a62578528a9cf12bc2a38528a56f0b64762830b03d24adaa72c2d929c717b477754e1849213ea6bec30b0a6e35f2a6fc1f31e4113c62a384f0a9bb17ac3ae54db8a8e4b32a6cc38b2421535e1e683c520e134be0bf8d2ea9ab170c2a384f295832b148948ac0833311ec0cc54d3804a007400b82cd26b5412696690491ea1462e226918aa9a310ec221813e85470cb41bf82a3069d3d161f28f44a99b0b9413b82a69b8f07dc16182bf0b2e03348dd852c9a4353346e38d20a99f1a6c325806ea99b053c690465f82de029c32f54cb877a0dba366cec505b21b32a64c62928b6187a42dd17d10b55316a628ceca06b40d42a954c79de200640284d8f99e6363c0a58d9aa98b365c0a58d8a9a4334840a48d0a9b8f05346e3530fa98629f427f8a80a22b29f498789fe8adf44542b754c38a12140c53d532980724ca2a60c0bd01f152fe1688164a25f44bc0ff54bd82fa0aec83354bb835e13ac0f054b9883204faa5bd12f1e6d52d62e3851ca96714cc2988acea96316bc5c254af84ee0aa2a56c17f0279060e0c18100a957017402d8d068de3041c67346538de2194aa54c0b300a9529e01c84cb039952961699418a94702cc1f0803507760e92a50c62b0939414e2538511099909260d7824903bd3f360588fcc81ff040407f808920a5527e1238ff3091918de1dc83af08f90a56024804b05290fae334863707d650eaa4ec43b08c210d222ac53d08aa1812a4dc25103c945de06c9176a93314c489bc59f226e15cc2b88f10a27f44fc7ae50f1871e10ca7d6d1291f5a43c2a4bc047066942ce398878b216611f2a4acf4f083d4e2637d885f0dbe111c9c4830ca927137c26c8e8c9b9316dc6e4874aa9230b34160858d22c1523e1d8833106c9523605c816b024906de0ff81b70a4d522e25485289b870f542988dc28def1c3c37b5489a5ae3daa9b8c2d726e1521e16d830aa90b12bc84b54838b6a372430450b78b320b02844c5930b2204cc85b82cd2111520629481e9211951fe099947d859a0b02a3dc38b0d1151e60908fe2a8ef036c4295475a44a10ca417c271105d51ce13982a8a8e30f94202546f8a6e46faa36c6cf054d445688a85c8a8d717b4139863aa28345042e4546984ee0b64148508f8596423aa33d09703ee4c2a8d7c029235d4c660839318a68b18a49a2541780fe505a9fec43f27f950363178dd0a3af0b2c8eb406f814201ba874c62b21d141d604f9074a4471894911531f887e50325f1c5e917c54a4e2d19292a397168c8e54f9980923e6298cc16d2875083e98c85ef041a083c98f53198df61d7436f8f3f26320c4297bc59f25ed44d62cf9134a8cb098c130809aa8b3189c21d9458a2b74594139915aa44716fc30d8253244515462e185510c39518e06d8f6aa8c316bc852545f88ce126284fd09f0b910c3e12d830e905f0354417545d87ce035c1fc8f531ef9516e17a82f3013551662308498a68b0b249a25457831e11faa2ac44d0e95514ea178268a8a3018403383a48ce7018c033843881f719cc33480faa6bf0b34047809106064d7a6a1c0891a85000e0508002a89f0b74584544d85a241baa25c447092d5126853817d02c9511e25681c3099951160b4816501863f3aa1bd437181d510e013812f269d51062298780a4d7)) (q (ReplayFast.packedGroup 6 0x1104a9250438756410a7e3c0b11f8d523625794d48ce7023c339535f8292523200fc01f26bd450e2209142a9570164a55414582f6051295cc5e9257116162d08584a8870b34a2150938b3a424a2b6c5330ad94abe2d092aea477170491d53df8b464f7a9e3c5a3278d4f0629a93c0a40714d4901524f8a6a493a9d4c2f327514bd621d92f4a6bf004c9af52d988d64b62961c43f2585141e2868506a28718bc8a14fd39e1a3f4c1d1553b8b3a168c5a74d21885e34827b6c0431ed9545604f9514a98305cca60478382261e0a18dc17d22190c5618a831b0bfd093e2c785972a75079612781e4a19f433c2e7559584b214ec2b551b3831e46ca8c3c453230d564e0ad90aeab1f1b24148537b88a6563a9bac6fb07aa1cc48ab937b08f910b62cc8591266e10b479244a5894212949ba55918a72455a954c2bd25524d22a8cc4532a31402e2e0925122da402c3b2558f831e216a8bec5b505ba3f6c8be8f5ca1e718bc22182d121e633e2ac6c44120214e560909394a22f445c2e4531b87ce1e6c98d841e9df3168477c558b8ab20c2aac4c5330eb9561e2d385feab0b035c85855839f9250d293bc5b507ca101438e9276ab031184966557f81b60ff2abecf59093955ee0de877caaf30f041f055778a622642abac46b2aea10dc219817d0b22188a297c52f2aeb17d4aad452f886e10cc83385910b2a4cdc31191010a5d55ceab8809b08d65322ab8c4690a9a49d2ab7c59f0b42305aab6c52d0a4e55ae12685528d4b0174352555f808a0d52aacc0f30cd9555e17885471ea13d8e2d090aa90bf052442f46539ec60a42323c5b10b950d362f48646805b00b41a6865300d953e62d187630be21d0436194f8aaa714d40de873d0d7653e6a7c84c48f6b127c2b987b50a51553667495498b2a51eaaa3c83f2151550e16e8608a3e70f942d79140a04b094c0c2861923e6409430c818504a60f3423b8133060940960b294bf204947ce21f844323e5339e2548ce92ad2361c01f821f19cd44c6275949a8e5b16e438b872d22614f8e367872127c60aa281ec13d028605fc2194919a0ba0da247cc021004a134c1aa48cd919a246406b80db11f1246648c80d516710106020903caa8318bc86b553f8b86187a80ed01d0c3d3f761d98fdc807b059401e8162a17b1d742bc84c29efb42f47be553d818604fa336c0d5021219b4429553ba0ba0db25bbd42316ed453629683970451118e231914caa4b161c8105523804a07fc12691daa22300b404f814b22220492a5dc2bb00154ef60fb82cb04514eb62d18eeea3eb062c7c551dfa77a15aa892c25b061e1b8c2b550578ae23f1277cc0d721553b7e76f89a701aa2cd276fc0d701b2257a631cc5308a6318a715c5fd064534860bf93b699f318bc1688322839f08dc0e74cf781b645bc1fe4cf58a6e522a679c2d3025e0b1410f815e99e31b0c29985f099df038c8bd4ced830a11d2675c1f70a5933a61c5852c99cf02040578f3499cb02bc0404ce38bd633862d08ede99bf0b441924cdd8bea38aa66dc0a720ad20062a983c70a59040610d81008eef01841668776843702b410d91248eef01eca2146f1870a41c2335c43f1a410d9e2448efe835f559c81083e0820306bc26a877702020d9c6724101aabe0404aa441af820233dc33586f119da040467b81af19c2136c1b38ce50ace557a1b3c6f119da550c67c810119ee200466e8ce71f76091caa68cf1013633bca9183ab06ea0f341988cf506ce11ec77c41afaa8633e40808cf71002339c12893ad0eee026c1e08cf1035e159caa9477782025502378c10119ee550c67c955919ca1bc4059953a8de3550c67c955919ca0f2c0808cf710023374673809b045a0944126825319c2338c67481a30de213540ec869d0d6e47d47cf8cde8de3550c67c955919ca040467b94cb2a750406aa18cf9020233b48ef80192a790406a928ce52976555c678952319ba040466d816d00920eac679953f020a1bc43288ceb06e61fa432c86f52ad6406c3bb8ce0aa7f551ca9f88dcaa8f555caa38cf0aa87549467295572a8555361e382472a99406e1d58373203555ae1d580550ca2014c0458ceb002e0dcc19581e109aa0d9aab4c4a909a1559e22083e0a25705c48954fbb816a3eeaab2c3bf091211baab1c6190cb5558604683688203339c080555faaae33c2aaec6130b354ce630a9338aab7186c2c78526aab30f2c67382472a9a004c77d477789aa136c3bb8cf69f77091c7dd5523814e3372821c3732085339e67980892a46339aaabcce72a5633caaaac4af0a4613caaa9c26919c955460c08102aa9f0ea4196837eaa8333dc335c08d0112022c04380b32a9a5504678400f801a003c07c866b03b15536058809a84330864133554b82de08cc32a433b86763bc2aa4c56719ed5496679952519cd52ee116822f046208d46718ce1297633e2aa3c37319d600eca9eccf32a7a014a0d7c1af034e551c1678228aa8f06bc0d38fcd044955161b4808d00a1550e2af8cf0aa83159c6724fc79f8e01420e7c05d039d54fe679953d8232339aa9dc56719e10406080810f19cd54e6862947289cb139c2724d2185a601cc0b447959a421e52a9bc2dd143954d65db8c0d05b22f9aa1bd43716fa0b945e1543785c60b745b74b7196e250da5e0cec9176d2dee5bd82e51781259e1658966923b) (ReplayFast.packedGroup 6 0x58224d1c43b08c216542c784330a3e442230bcc2319ea189c230907b05364c3c2898cbc8a5f256c0de899e820719d42cd40e784fe039a060cc230536581c17c8cf50ae217bc65b80c12126173436187690e1e14bc6388cb9081a10eca2c813b0206322430b840319623c3477883ef0865185e5c28b27133251dc608452fac0e15f42bd8eb101a20a141fc8b24818332dc67a960718e2185c0609159242210342919108818332e460f960705f233d44d180c11912100c6588f0d0a5e151c89340c18182441463f8c8d0292324a638cc7119ea581c30890818c324202b07c55d0615427e84f8c1aabff308c516461799ea164430b90beaa7f096c4ec538f8a8e5212958c267195144262309108a10310f41c5852b056217fa65fc2f70a9e1872371d1ad0dc64e1a611cc23197e118467a4cbf997e33d62f58a42997f581c3148cbf0b4a331621e90d6997f32fc6628a4a99a307a467a4cc5ac0e0bc416486290ae217243b78641064a0954b0382f10c5217bc2b585370c3a163c8c44cbfac0e0bc465f86290b86151c30e4cbfac0e32fc27e9147271e4d1265fd607059218a49878ca78b4e322e21e85fe9847581c17886292a7e329c611960d1915308e94785eb184a140c6114ca7ac0e0bc494785eb21020f3c645960d281a304c612899b2bfe036c5944c8bac0e0bc4314928f0c4254fc89392b1220a0b2490281e7081a334465f8ca7198a322c201828d17094206b0382f10c52188429b9081266e1644912843d0865420694785710bde17ac8408c24ac1b4cdc2c8843b28e941ee2a3907aac1710f41c590bf086e3b9c1f8813cac131184ae856078bda286a7b7cf6f0905524e0979492ac0b145c8a34ee18bd63b82b01c2bb0281580690581f719d614ac2cb89671f7557fe2b8857b228157f631782d1065157ee223853724e94b4e06d92d2abf3113498d4ead8bd6172a3a1c74323ed049605e841902493a9613892ce9cab3ab472a84db1d49397e16c8e5f1d894f5629893d4ab4b09c4ad255f785a601fc11553a58c4e4e92321c6431e5557d62e085e2abe746242ca90be894b128c25255f1894213fc26155ef83fa0b12af6c1f721860b0c2c68597030a17fc7b39096a4af167c92b55eb8b360af489755e982424d5aaf3c5ad0b62284aaf1c5270a5a0934897535185ae474a988cfa5251d4abe78690c0a4ab4abc142857d0b064952256c4ad034e133273ec445074d272698889f8936726ec4d9845713912d262ad85671cf92d069a88b411691351e21d83f2815347a465d40a1814235440548d46814302840518e6caa8b551400b95e2abcb1dcc7e151e9a3d214248f551e9a3d2292aaf1c1df01320da2abfc2fb24ea0c12ab0c3332ac10a1eabf80db050d344602c805f1a210ea623d83a8abc30b2c15f46ed8cce1bb41a74ba58b5e2e925fbc3e917ed5766aec846eabbf166caeec3f107de009aaedce9b0abe39baaecc4770c4e1872803c1a7007209240ef82512916401aaebc9e704b628eaaeac0390399570682c80992b81574e2549495a92a55b2ae8c627092d373e6e7952f09a1573e67583c7212d54a601f81cc97d301dc9de41ed8bd217b45f441a3834608dc0f652e7896e07d4294520b859607dc113512b80ca482a1d4c3a9014e44ac7d34b5782fa0ae4a944b3b8112025c1f0491b9676246c4c54b4196ae115c5a04c6da5ce31b29bfcf3526fe42fa41fc83f0b91573617895cb85920afa768cec91da249eaae4c5e92605571e0de8804ab8b4f24500549381c6057a74ece9d2926393273cceb70aba39e2ae1c43b08be10daae0c0b507c134fe02e80591a7d56fe31482f119bd56f60fb948a9ef73dec89451cf8746473c1cf472f9e561bdc1bc472d8e5a1cbc23e55bb879e5162adcc38b20e156de48c84faab6b146c8c846538ca60c32ad9c51b20a156c62988d02a8bb0634a2e55af8bd617b458655ad8b3e14c47a355ab963625640908b06ab5305fc0a055a78da21c443cd41b390a606cc9fb4dc38a16370aad2c5b12335372e2ce8dcaa947111ca2b4fc98a8e41c27c8cf592945365616c82771d9248dc6ca87690ee6041c0b880b726321b3c37386691d8a52bc185868b00ba08bc0a48f91014a3e6c2258196935f199498c430184a60c0217fc5fd0bee0ef417f491d861a3f247e148d191a224744d780d51679568e0f494e8ab434f848cd54958a9641c296fc12125be3daa8b7c12107ce5254a57500395e625a406d8b669dbf2c544c580db17ad38864be80db17392cee48d900292cb14c43c44003829a000a48dce21132a0b944b548f59dbe245406d88f491f745bc3cd48cf919e259406b80d51675233e48d88cf01b623eaacfcb070eb22bd2acec18f0bda0b647c5559b8bda3f129fbc2d9295d3a0e28493f69c430b7416c897c9c27035477c85831ead38367098e0d0aba3882709c5670ab6384a734ce7f1cd2157c741527181b649c2accc5a10b4627caac1c34919ed5546a5483a6aa6b560c854525d831e036c92e522fa45e19faa1ac5250b3508ee11d82391c75374e0a49434850f374c1435437a86e54d2065c0cb2aa1565e1728608aa2b0b943a54ba58b6216ac5d2550d82d654529c3c533270d4b6e2da92da870f0e1ca864dc78596371a9efc5e927bd4ea604a93a8800705d4001424f8b12093aa92c0b52af1439e31790e6a9ab)))) (q (q (q (ReplayFast.packedGroup 6 0x3bac50d81b32ade52cc4888acd0b4a3bac55d80c12b8e2c5a566c90f055255bc50d86250b4a3baca5981b3122215ae0608acf088e15ac4f895c724a515ae06086fb0e621d4c48982d71ea214dc9cb856b159a0c2423f49138182244a567c0c1251e0b5c489d11913b1244631285a51dd652cc0608bf1159e4e8c3bf83cf0e2630745c48f2a921f0aa40d98a1b121e55bc29885bf08c246dc16b843d2c12102c0608913170a244446e80c10a620f9489d84bf100a3be44ad4b858c4a16940608eeb170a0f9431285a51dd614c4060913b097e20140608b1722322a2a488cbed122247d44cc4b8597da446456449138a62560406085372b76455a487c5bf08c246dc16b843d2c12102c31285a501822fc460e8913121e0f9477c899f1dd62b3c12d830b0dbe549c5964981852e26024cdd067086d0aa650d81b32ade0304154899b183614c45c28b8f088e11846158c1f07ca1bec89d8731068a11f41e78f34971f2e3c13b86291836030460f83e50b7a56c483d8c2e97930f3c5c4c3451e692e165f9853101821de47d98b8f16cb4fdc762811d03d25532584c30b03d209544604acb81823f124cdc2a901824f5a4cbd13b0aea1f8a154cc2d182e06cc59692bd133e0aa4a5982d300fe0e2c7e48c1d261e0f94851490f8c4e118421e94b30716268c85f843719d2164477694bd236d0aa661680c1055123fe21e85bf08c2488c947914305ea532494593552b8650348334835888a01d46a143a985a601fca0b816706fa4c9a154d1e3183906ceab780c121e216fc0d982a918262f1c60b85310752243c86d8c11182a0fa422493951af6265a1d4cb250a62304c06083a92b8e2b1a1d4c6250b4a03041678eeb2b1a265c60a80d5031a3df2154c1b321e255bc06082a92966286c4cd83a918422ca4ae38aca875352cc2df90db161235ec1f383a904ee23fc1f3883496130f9c0608c1d184e11249ca90ab19c2267c068811d1f5d266e50d898191ba27c48ad8a4091ff03044cc899d089216f47708d0306fa3f2449e43a9906a25b2154c1b321e218942d280c1059e3bacac683a9055214c447f8b2924e2266a47fc6250b4a3bac29882cf2b1a55bc1f388ff052e20d429880c112b626744cc91d308920b5c3bc875d1dc225b47d993c706fa40bc24f81e90a5923fe31285a51dd614c41f389812ade23fa4c0c0c112b6231c06c8f628553308459691ed133e309c139812128ba569c48982a9052e4d4241ac0c1106a4e545c48449170923fe1f380c11df220d447f43a98b4a189477580c1179226042988b092a3e09c45b241b3947e43c41d48a1b0366290c29880c125d212fc40289f083671694312956f184206cc77580c117e22b3c5c584c585b244621d4d0f12ade286c1d4908118422fbc5948acb037a14c406093970ec614dc262508187ce4204a59912501822aec58b81bd29f14496a5989d901824c72840d4b301822fc45678b2d21024e5c3bc837d0a6e3ecc7a882d7242240ba1d4c5a50c4a030477583a918422ca44cd853124e120d60908779272a3ecc89243a98b4a189477581b32ade4974090853107ce03043b18779272a19047a58fb3088e41fc966928f0a6e0b5c8ab856b28e60aac1178b17106a0ea47c5525d8b4a3bac49841b397e247b4596899f024206cc5c5521183d214aa8a0c2d9257544969c594aea1e347a452590f1197f14c406086470a6252c465f50f1979230b487894b3165a09cc5c58b2d0b62466c068917b23d943c665f85af183913160b087410a623b0426281e9093e14a2849c07f045142069cb93ab1dc140c616783289d6315349664cf58a62172a65fc0c10b9532e68a08c2c996f0b2caf64c2983ee4c2c6754c23a85e3f923e0c7c1057651ea3e0c38b19d214ac2579030818303042f48a4c8a5f42fca6c85950c2d0ace1e68474818303042df86250b4a33d4b03852f0f82541c2548c8b0566339a3e0c2cd22e114be3e08cf508c2111c0608c232c0e17bc6148cb71ea2371c2a3852f17d62c944cb8c17182a2b1c60c945709fe06f489a87308a5f030465b8f510a8e14dc3e096071852371c67a846b08d211842df8625197e308c2be857b1d6232e429789a09d632c5c5958b2d12b62a2c597818f09fe1b8a65bc7c119ea030431285a52102581a614d60701822fa631285a522c11f0667a80c1251e581c31292c30f8212a430bc43d0716185a3e0c0c1251e57fc16b960719ea189496194db196e1f0460c8c29171a268492e8b2e8f8328fc65b80c1251e581c17c92cd0a9a33d431292c30b7e32fc2be857b0a5e32e4060928f2bfe0b5c96685370c4a169467a96070bde2cac596818f09fe449421e90a1151514beb03857d0f82256c4cf852f01361df44a481b917d132de67a838b196d32e606d915c996f581c67a80c10c4a4b0c94789a30876185e21b94bd19d114be2be895b133e14bc3be40c18c2e0304653c5c30c17151c860948b1e1a5382060c61719ea030465b860d0c1617f46534cb799ea185c649c4a92311182e67a80c10c2e541c25485a72c0e183430985ff2b660ace674835303fa0accaef40c18c2e12a467a918919ea185cb0395b30182541c25485a71926182c85f8ce906a616640fe95de992733d430f8c898b2242fa30bc617081a33d46448c8d895e151c8c44c89a61e144c66a4c7fabba43c40134c718876) (ReplayFast.packedGroup 6 0x46daa02d179066a5092746d325154104d61af8e8c8037006c09a531daa424c725c7c627171d4ffe2d1946a964f0bc459348f9803a23e20ccc0a70331134e68884d2a7cb18bc9ff52a982fa580a87ec5312be130a61658c28870f10f41c34d11895643f21f5c05b1a2102fe05f83eaa17b167c85e513f8bd244fa15ac2b5255126ae31589aa82eb0184a85412382ea048a991c59d2645402e288900a99e709fc679482f8b6220ba47cc01711f14eae052954a99b705c466d50b58b4642d20ccc171033120162f68804a6b74d349ad421b8b22086a6bec7730dce1dbc320825b1afa4e1a88ec25b1fb52fde17c82f722392fd65fb8bf49cf32e942e54b49969239e29d3c443289a030ca5f43a9868a0ea29d1d1e314154e7e16681689f4b3e94191539587d2115c9ca538ba73e276a9a8c5b114154d3e5a18f75166d4d061df83c12afd4b7613892dca6632e5c58092bd12ed4cbe2d785b117414a5e2ae924c98db05f47b34c63a52e31b25d9c5b10b5a2eca0f7cfbd241e2dba09cc13903de10dc2cc8d2e83df04e421c41358596008c00a935b269e07bc09a809a921703644854c5798c6113462b5327ab56567a98ec2cd26924f92986cfed28594b7606d92dca61709c4a8f49a18a0626825c6c50317192e462e38b90a5d312b40e352c3a8da1e2a938c5ab0c0d49761718a4ca4b3169cac65253942e3cbc50052118af60fda8fbc0db25ad47d642990c7020e4a32258c4b109e5475608b8322a2db44644e8515f85a6561a8a0c5af0b5a2d12892c465013540ee0f5903b0c3543f61a884caa1e700fc02181688667129c8b6833309ed3ce6221862f1e7143c6aee8432a1d7140c4fe4a498a0628e218cc50f14910c4e1898318850f0a1c1fb4bd78bda2f5a143c3e707ca2cfc2c183e707ca0a1c4d8430182fa0c020d5c59703561332859c0db1ec531b66368c60836f06dc29550ab823600dc77a50a3a9d6294a33bc2d10ced427e98689f6a12702249975081a19a1e2a837c2232a52089a020c39f00820e8a286c50d14fd419e2d5844d1e613ebe0c2809a9efb17b497b4ef99f7a43f47ed445f88be0e342194e83879a53c22b0c4530b3a15826e8c5eb23c536fe95e8a548ac342cc2b086fa9a8717a479945618ac215549984cf987ca036c8af4ce18a8e4c3a65fc2cb28cd2e468f48b9099730c5c8eb4b9183662e443b48a470b3a030480c4c2f8ac615549954c2da8961db20c1c1831b7d30ae1c78526984f0b4c610c07f088a059260fc0f3290530763178cde982f14c43234c158a6248aa0e7c2e504ee16ac7688ec925221da43b3877321f605c436786c50dce0ee4a6682911fb602940e74c118f4e43cc87343a9888a0ea25c8c5c91f8616c45c84bf384b64fba1e1c5490a96026a0d8c54903620f0c83844fb89f641c25f8c931140e27c45f7c8dd171629025f6c59f22a52e3e233849682a7054c2114b8b831a55625c2c49f23ed13c62a391db06d213c2596d12b0c392cae0959464964f546ca2d4af7a87a3b4c23391b6959b0a7467c4ac99da652fa55dc46508ce256e179940e92270b4c84942a98192058a10dc5950b3256da107cdd1013602bc83741b3855206cc107821b268a0a5c20795572c090aa60d9820f05e2086c9478f510592151cb0284851a39086e51f81b3041e244c10d956f01820aa46168c1f166214c41f2909f21550aa648981b3041e086c4ad82a8882b0bc43149337274e187210dc2f1059218a48b091d50b1a0c94ae5821b0a3a47a48e4841519a5267e1f28ef8933310b4a3a49139496244c4add1e9197d231e87388c708ce4012489c1b3041e243c17882c90c5230b460e8c2107ca16bc19285cd23d21da465c870f0e4203448f6944d0886086ca02931a921f1184b0648c78886243a107ca3f145a2aecab780c1041e14c43ae8f3f126227c406d8853140d083e55d820f036655bc0608c27133e2cb48f6818f118e19fc3ae8157296601a49058255248e2e2a463c7111eea30722b5c18f2359083e55d856b0c4a16940d9956f159a110485085310182083c205914709fa244c16b8f510a6e4e5c4ec420f818214c43bf87130d06231c46e80c10316035c0ab8f75164e083c56448c78182231c4cc92d112b52b3631285a503662cb48f68acd29662b3e22090a0959b55bc060875d1e7e214c5c54abb8ad62fa40d9499d8c4a45824c6c75d1e7e244693e885291ff19d484b456baade15ac47f85311221260623090be9223292c2d780c1255a3a0c2e548ff818223fa487c627093923fe92c8c1e8ad730b460e856b0b5e2cb40609263255a03448bd94b28e6f036ca4444fb9e1a13ea2b5cc2d055330748f690b0836728fc0d982a90ad623fc487843d252a16fcab780c12966244475984fd13021d7439b87112ae226344ce83451e563afc593499d871610f49a08f34931b2524545923f1591260615481b3087a15ac94a94b3121e55bc060875d0e2243aa488c2a90ad6260450d490f855235ec2b548ff863a23fa2b5c911143655bc060856b17e2263429885f10d86518c58b456b957614c44878a1b055255bc2b58a1b055255bc060890f157614c42f886c312222674566899928c62c9a566d56f01821894298877f0e263dd456680db24b92b36060895b22822bda4cecb2b28c6267255dc91114362cb48f694891839244615486250b4a)) (q (ReplayFast.packedGroup 6 0x5fc291928b18820e7c8e88324a7af3054b3593251ef22ec4b0193d69ef32aac56e8f7912a559ae60a8cf5176256bc9eb56698c8e255267ad215162a17b467a5667a64a2aaab32ca8515e614d4acd51358b3e1bec89a95af037a580a5c4cb892179598e29b9070acc314dca42565f871633ac61485950a5d59760fb908f2b9e441c825565b979a51dc4c150198b3e4062249cfc30ed21b3c24994cd0a6e07a4294454b83ee52142a58302acb3114c4d856578bd217ac53856238ed21dcc35d86cf0dce374aa71c59d0dbe1b84b1186fa96ab0b5ca71456b92c62a542b58b54ab874e3cae14c3b83d230eaa3ad4fb04e2500486393ef05c6463c796853d02ee4c144d651538b3a51d42b9857122a559566be8a8eaba717a43ae522ba45628029e4d22b279244daa8cd2631411372e6e585710afa466aa2fc62728bd39ee25a8e7a8ac316d42b0465d8b3e197263fc5b52a3102fe02480be918f1e9c46347c1a6de31fa297c7c10a5d461e04c95d292cb08244b251118b6a461a47ac14711e90ad603182b482eb05ac88840ad815a05d29a8d3510fc54f9616893e523aa51323d8c2d10c52337c30e8ff11fee161ca8e87b0aca717b44f6565185e25932b27c53129f159360fb8dc72409592e13882731405592617882c90c520c929d2c5472749591e2f693d6ac8b285c4a08f7914b5118e3d3844308be118ab21c5b117392cae0fb8c292a1e32fc1e38b2aac8314dc65f563f8a1229fa75fc50913c5225644a8ebeac7b27a453f9325140158ee1298324a6df018c0338436a3e30b448b8465b8cb647c2878c33521e13ad675a849ca42316746e787690b9215c49b74dcf8e1e4842063c0c71b9d2b2622193a7159158e62f585ed16d558de2e3952884ef09dc1565635962a2c4c8d08b06a4c3036c79392610b9158ce9a985caac63036c6e553d381b64f4ca3b562f8bd63f12b16c5ed14553de67bc9476ac57111c7b956158bda260aa94d5292c2a146a4cdc38b231210f4675956d079a025c4cd555d859607dc8a646898716462467481f5004e577434490bf019a5572b14c03520d60892b13c5fd0455589611b8788953f05fc04d4a8b8a66276a4a4c949153e51dc5455399a732277ab11c5712401473e1c591892ada39fc1e091ceac4346442e3851aac3f0d7c6585211a4221bea615c3c31855587627e91909f5319447d4561b8a8e522aaa8d5072c213ea62fe90172aa1075e0eb8fa9034558661e083bf0c414896690922489f712bc27d5617870a026ab0ac4a90b86151c27d41eba1b207ac295561383f6026ab08c54f0a9a026a2a8c62905e61542b06c1e906fa40da93ac5c30a8e49d47e456098c52170c2a38fc920f618741e282f508dd49d693a8f1cac0b58144d283e9134d4d462d79350ac0f14cc29889e2a7eb0f9c9fa460d871610f4a3d84370b2a18348c4560587ce0f944d841e383c654a425656038bd617b45585275884e49d2affc2f5027957d627e9050a7534ea489044c38a16130aae1c6270a8e53a483d93a503e2570aa07d40f29194e5e04583e0988b14cc9cb4c41a5163c221a0c341074930e661c8c4128f231129e5d3cb0eb957c61a984d0abdb17ac2f68bbeab8f14b4293854f2241570e23382faab7707fc79b80950132153caec8622ab6f148c30e550b828205f40bf861e97cb19d45f280269857542c03286751856009aad5c3cd2ad90a8e1ea82a2a81f3b6ca734ab58a6214cc55a4bb188c2268c4c08617281d05460c58150957f14cc2988abe96f716c47564b6d97622db45bd55a786a2009a95bc6fb0be21b7c36b92b6ab1f111c29b95f288c7118c04d4303857e0c0cac0c2bf02fa0b12577c5330a622bbaabfc9b506be272a5eec4b717b9548e849899a85ff0bfc1b748f18a6614c447854238bfa0e9c1d28b3b01663e72950d2a107492f7633a8bdd00ca542a94dc0992535394626c84d71ca1302625a8be5aa4639ea5d8cbe518120b645d84e7f811602342a94bdd8cea14840488e7e96ef2ddc5ee4bbd8b6e181cac7878c96ef2ddc172942317791e162f48784aa6f14cc56e4bad8bd217ac5d64c0198025086a9b9420aa4314b4a908526aae3143c7e24f118b3e3c427f0c4eb0a512f862f585ed17c13cce2f585ed17bd31a67f08c689e2b14e47994e7f896a542c78a85529cf70e242964e078a3a47a47034e67871240da433c06100ce219a703c4171d3136d66de8e7f051a391a001ce7b1c0e399c7548db5000635d2ab7c02306a9552eaa58a44a1770d2485d55599e1a449c860554b88a62932a94c2492262522aa93c62d2be93a3ea9384d909b63a3aa93ce4309ae393a400c8010a51548612681feaa1714a429580670ce953c630a85c49d7b579c2e544ed89da246275ac3bf092d2d265a48ebd1cf6157c75a54eba072449c96653b1941203cc527516b8a22360a831c1211be11d061a493b12479130e2d087630e820d24261857f2275370e6e195fb22d53ffe19483231ffe09148315283887e561a6e9d2831ba63daaa70c977257a2e5aa5ec16f0d0d52ce7de8b6aa9632e942e454758b9242f63b4876b0e7a42f28a7c06500c2453aa36c5ed0c8d51ae01a822aa8cf1e6c8e183a981a20ea2a2ec1b929f550b601a906b04554fde1f490b4a7db0b649fb814913592fd69f68bf4a84b405c816816896334bc458c540f8b22) (ReplayFast.packedGroup 6 0x111416885c7097217fc22a8ee7088e15bc32382d70ad5191e2c682d11a5e3074a3f8ff708ed15be3178ee505a211142ff87a71ffe0c1414e8c1d1fe23fdca17851d1ff64754669452f85ae14bc8ca8add26362baa2b5d1950a5e2cf498d8b50860b0614182824b2a09115605f862f1dca1114168940d22860f3c1ee856f0ad2095429b8c1d0a52149c18d839302c9098622a8261118d1516012924488ab1e9c8738c1d18e256fc55d43d99f861d9c76785ab08aa48cc29c904524ce05e488b83d905ce1ad2249d2f728851176110944485c35844a8142df824245120dfcd3b09be359a0d1cea309be394a08fd4e70492523205fc509017e047c0d181bf05be16c42e494fb037201f42b585312b4a036c992933b0c8d0b7e2d885c9264a53ec3b4876f03721cf4320807d0a620b7c756894c85bf0e2c29e8fc9068a43f44a841bf85be068c08f80bf133214c40df82e12b4a16c42e487690d9e4fb429880db0c8e17ac5e642e18b622664af685ca837f14c42d885c90ee21cd43b486cf2b4a036c5d882e127da454c1a28f35037e2f3a170d5ad17750b7e08f85b1017e14c416f90cf0b950b7e5d885b10b921dbc3208647171217b41e789850ad214dc96c8f308347047c2d889990b9202fc0d184930ad614c42d885c90ee61b9c3b387170ede19043b486010b3e44dc37d81b90bd615ec03e8b1b10862104547936b270e3b1c8d682df05c20ebc053818f0cbe1c2c39586db07b611742a28f73167d15ae3b786410a6242f429ec38b087a3cd46c39451079e02bc2b485372be655d429584692c25124e0d1811f0b6226642e487730dce1dbc32080bf12b214c4249895f0bd659a2249cbb10716597c7e489430ad63b1c5e492988347266408f80bf034616c429884932b5e172a249c5b10b921dc439a8769176214c48a995ad068a2c3c5838f35037f063c1e784828347047c4ab853128d9047e0d19325017e047c0df8531260e06e4249807d154a17acb188e8c80fb0b2c0fb93bd00fa01dc73d806126924d6cac08bf72c220e142954493a64a372c06d965f154106fe4a28531271e597c4bc89730b5a3ab208fc493017e068c0df85311b96036c8018b950bda04842e59091023e4d9a249c0bf07163f24af385c90ed2068c29895ad2006372a0dfd64712d1068e4cc80bf15ea14c4acd8af303462a149c7965f22823ab457e41a384b6068c57e85eb2c65068e4aa8bb115fe063ca718310823f07a4a7340bf933202fc08f81a3264a06fca7d81b9015a3de20dfc11f0bd2305a056c2cb03ee475c9de8e7b00c201f49a4935b253602b20d1c5b10b921dac2cf8c15164614c40d18a992cbe53745a841a38b921dbc32087690e7a4e1c67a8ec70a6e10f41c583cf231225f41cf411f817e047c9928c15155614c4b2f8bad1cf1047e90a8b050b9217a4298876925e22be205fc99912a60804543853d0b6256942e487690d9e25fc05f93ed182a3b7a05fc5b10b921da435d94770ece1b14ad294fb037606fc2cf8bbb17f61b3c90685ed0d7621c413885b105ca124ca66875926c60a4c24f81a3023e1d7c05f86a692ff26642d885c90ee61b9c3b386c51d9e1da4367820112364d8c4bf898b16ca3b143b091291989262e4c587bb158125fe2d885c90ece3b3c4ca897f1632264a29eca8712a6080429e8769296114f6a5886bb153a1dcc373853d155a588ca318b9c955b2dcc29885e925e22d9a4bec345170914f636786bb153a266448d896912fa1edc186830b232a1d348178fbd014a09640b8853d03761a9254ec99917022d8c4b5926d01b62dd2543c999242a17243b487670ed61b3c7678a87153a2ab45f1859f0a621d72556c38b16ca2c54a0096632c692a765918b072b3e4c9c249811d2a912a1e90a85c90ed256b457949539332415c2e487690ece1dcc35d86cf1d9e1b143738a87264a3ff454e95a5155a254c9f68c151571254e4a987af15834684a3a4aad958a2ab45608b19895e124a54ecaab128a2a746e98a9a950f266482b85c90ee61b9c3b484b9223a2a1c2989134950f1b3c58c8b65150e2fcc58a4b1996462afc2f48b18a23b2bd45828af3223a2a129ebd27b2b1e463a993d32716454dfe25090b4860707dc181534da8ee263a99dc5eb15a94bde0fe935aa5b3111caf950578b5616c4b33921499eb17243b4932525ee17ac5a849998a122662662c97d138616c42988eac9333266466282cf19ea18a4b28853120ae14c467a859f0b921da496c86fb0bd617b486792bd17994b6667290bd868a42f2867c5eb2c294086220880f204216342c4965c99eb3054b224cc593320b3c66286292ca233142989153068a3394ad78fc499cb18a4167843d0716322c6c391550b0e162403b852d03e255ca662cc1519ea14c4b2f962f16a126664cc9325097214c498391d9257a276a4ccd3d7182a331454c8a8d0a62433c6728345133258bc5474cc5982a4f5c29a8ce526fe14d48a98fc5068a17ac4fb899985920bc49a68629087a4b644cc8f351b0e331423480af0b1a161c99d809aa6ff14d425c8b3d22a60d245c84ce5a2a659941a285b10b92172c3b885ed2b5e1cd4587838b1e6a361c9bf8ce50b2a005ca9053d7982a4f5c16496032cd63de4178934d23a159ae9929603a7ae30544078a0123a318bc16484410bfe161c2c682f11e4a573499d93370c3a))) (q (q (ReplayFast.packedGroup 6 0xf042a94bad8bea44e25c4ce43076e392a5c2c5af0b912e068538fdf044d178628885e096eb096c4f14b739c1a387c713855f1c212d96469825b11b5134e6888cef09a52d7e237861a96a30f548b44b41889a5962269d447004e07142694b2b889a3d843cd45578bd24fc490b855725f92c8e21e9294963316943128eea962b33542e54b0f8ef2311438b8537223e3972586d2c30c0d2c1e1a28aff837255a257ac53313cd10ae215846e95d712a44004acd887a0e2ca564ac5868a4142560c53326452aee29b8c92928714cc2d08c450efe14dc38e8942957311345594ab788a62ace23e90ed23092ab62578edb1fc127364e68b5d01b63122555c5a10b462cda19ac3350745087e10f83a4953b0e3c280845e8e9309cc2da85e902420fa488994790a6e1c8c39387490dae127ca4041579e82055a54cc3451b0d2a5606d8a5888bb11741154a918bd215fa543c743227515fe89d857f17d92a162da8a62933317a4b16477b8a6e56e23bbc77711a50aa63bd82a8932b0b743a849938b6a115c3c243898712505a4c5c59f0a6221024c2c4ff16bd1d463a89386898714c4261497f8bd22f5a4bec3d5222125662f4944092af420496d49538bd25642420c5b90a7221023a0c1bd0e81250e96683e52c55231e7868fd307491d0e2bc857b01824bb428587429083114c3c248118bea38aa3e2d0bf231233a4a3d909302fe44aa3d8d0bf071614023bbc1bd11a91cae2cf8faa8d6b0e140db46a7a79248aa350c1f508bd19de05983a683e707cca6944f1836213c2306c5e91e2915be1aa955f279915ae08684b90b8e1474284829b197a15ba297cf090a4e14b403a912a8a0356ac29344b58712009a239c07f05a6111448995f722f605940f881f520b2030c135880b22960e9a159c473059a1b6c2ca82b288e71114166847325821b6a239c1330c19117e21f931f0f810436284810c88ab164422f43d9825e038c0b14317888a05f40c28165072e10da182c385078254ca105c6a10645043605f810d04160a96222915505a218a49218f1d0b1a0c147728eed00fe45eca5f80c3062e0a941924317a87a462430c90be860b18a417893e9266e3a0c30e420b817e043410582f505e2546c18285c705a218a4194829d1dca0c5c8e4807505c22c9a18bc11306510c1625c810d041618a405f844505a2171c18b85ff0a3a32ea075c0eb1b0d082e0868629017e0b44192820b00ea18a47729452841702fc16885c7021a18a4191829d07be0c9422291c9297e5314071820a854b490c30f861d02fe091c8028ed3085e0e8a105c6290bfe19d4921858d285e187c30e8ff1201a0e8c1c585232b9a3b4a0cacb2b2415043605f810d0b8e0c1425c917b0a02147408981151d31043615284b903920c1405f84450b8e04342ca8589095e12d436d83130a2a0b5c71b963d13924654226909e821b043441d87c4821b02fc1688305054a0acc297810d05a21114177812b07b24ee42368186821b02fc168852f07be0c1415282b30972072418381470b8e11cc2b5845500ea4724a4986770a6e1ad412a810d063e0b5c3a6963c821b041408681170a3a37047118e391d7635d40bb802b0416065233bd1db0cee14a22b5c0bf054a14bc16883df0ad6022c03a8e7f1002524c8ed867783fa009a2b5c3050b9e1d9c05f82d1054a0acc3538537097258f47c48c33284e595c62b8b4127ea4dfa297c5c7060a12e4280c29d1c0d11561e186a687b33fc4177831e854b0a9405f844505a20f6477284b7095e11541ef8be501c6058c098856a87bf03949e643d987b20a9460484b9060a02fc16883df231214dc2a485010a5e111c7c4963c8a0301d433b955f1b0d0f661828c5d0b921da436780bf088a0b4418384b907be0e2c8c48ce92ada0f340f483c1086e3cd408e83450a024c9484683d8896b0b442cb8e2f096e12d43bb94430e5601148e4472b896e12d42cb84452b961ddc29283a48db70e2c9fe46b58b9e1dbc320925a8d4f14a429381fb2c2d11ce2398fb92a050ace222838b2312536409c82b287b32acc4088a9b156a204c55c83d9156d15be2988fc48a5f0e2c8c48647078655b222ac4af017e15ac2ca838b28f65074098845500f619d21efc0bf088a167c2e787690e1e1c8429793250a623d1c1ef452f8b9e1da4390870f017e11142978f7d0add14be587852f1629191e222838b025a10da2b7ca9115322a34afc8a8e8ad714c45f1908a8a5f2c2cafc8b0c8a0314c42808a951efa2c4a22ac44519ba52fc06180eb1b0e3b4a1efcab115662ae4afc8aae860b02fc222830507be01fca6a94bf08aa05fc297902115910f7e05f84b90f4e18bc22282d10bfe3b9c2c3898108aa1194233856b011601d41ef8f7f289a3104022838906a915ae59396110f6111563d3940d22860f74a644305817e171c18284548a5f111403f94bf02fe1e9ca84842f118230741258c40860b111403f862f1dca52fc9d3917b1dda1e9c810852f02fe0c147699509183914be31782d1217e439ca1e91d51599115622a85cf0ed2554c390870f017e18bc22282d10b8e12e42ff8ee70ad615bc223852f0c8d15be3178ee505a211142ff87a7281a450c87383dd0a3a412c65d8c1d053a045c7f8942f1ff515ae31782d109723ffc2b7829d0232439a22ad2150b921dbc32087690e421c3c29880bf0c5e) (ReplayFast.packedGroup 6 0x393c27680cb16ae558c6dc81251bad13b6058820500de3932102c06b01663dfa035c0071c161a8c03780b31c8e027405880ab007638f469980591c9240cc721804d07561bf47d38fab1b46057c014820500d6192427686551c7e08d48128e4e9f5704548164fa79c1600ec0558d330dfa01bc4984e4d9c7a382c71f831f1fe91bf60a3814b029e375c9108da28d4705bc0b68e3f019636e2102c0070b2e164c2cc808b1942080410295eb1c75001e0038e488acf54f46eb4007816238f40598e47000e390c2af86a31c9d13b616b830927560c7c43e40079fa6001c0598e47194202342b384ed2071001e0598e471c96001c23d8e0a8acf159c72640079c96001c72180ab1a66382c02c804d0166391c1d6806f013a1bf466d8fa68dfb3eac0598e47075a01bc0588e3d046608bc71f8e3b1f721c1c38286f50dfa148c7228331291e3f741c084031bae10646dc82bb02893f262918e4e800f392c0038fc91c8a02c471e8235045e393c2918e3a8e171c2c1ed4fc98166391c1d68fb90e0a1bf43258fc91fa702c471e4fc98166391c119822f1c7e38ec0558d331f9255847204fc9a3c2484c20c841b028e4aa46eb4fb980de02cc723809d07b5001e0038c5d815634ca003ce0b00b202cc7238e4b075a31743748cdb000e3c341bf8e4498bb01bc0598e47013a3e9a037ce490166391c046806f18ba39341bb8fb898bb01bc62e8fab9f56393a7dccfd11c813eae0598e470162157c71e406f8166391c04e8e43016202ac02683ab1c7a34cc705805900de192c3518e4f046a195c0b5816d0d57375c3558db88d4702c471e804d0166391c1d58e0b015634cc03786490dd2192c35191c51c891a8e0588e3d1c1602ac6998059013a148c71d822f0d46195c714816d1f6e3e4e0888db88d471a8c0d0406f80de46a47148da3022a3eda7c3c64b235112b625690089efb167c8714f798c4a16fc966904f0c39321e64385fe9ec30e2c8c487b10a0255b42c584370782564c2ff4f419f0a41f41f9447f88fe464278ac5bb05c614e48bf447f871611fa771c5a71dc53c260b38eed83d24a1275dc13303ee3aea610c58923110ab67b586b91f6609cc169891303d20ab408e8c209dcf0b645844edf8a6e06da673c13107e251ea350c2d30456088c03c86a08f8301ec1a983a4827704ec67384a919d207f41a987c09daf17042ef4cd5926627cc06a88de89a7443489595d88713111403f82d30952541c26984a9246a541c169917b1842030c1c489132ad207d4ad34389aa0e13241c48cd489a7133426994449d97518c35c8f4b1f6641fcb06908c9d7732dc8ac4ea38b464eb42f882550d8645ec91695f6961345ec0688f6b0d721aec7d986df161240ba55dcabb0c0d3a36226812127c53a0e2d092549cf30b3c84781f7197e30a46e38e7b0b260b0c88383c72992123415a4e6783ee2baa0abc0d510e206340ab4e538b4e3ce241dcf9328a91d2621e858b0b2a3c7436d455b8bd24c0220eca73083a24ec53084530ab61e3c39a847d07aa291a2add2db271a14dc53d9071290a28944fd85a30e920e2c535441d94e6298422985b5107629f472992db271a14dc53d907106fa0e2c53583e9083a156c9514e5394fa29843c6876b1d9920ee5398a6114aa2c6453f844505a6347451b883b0e1a3b3c96d86092a8614dc16b8cbf144920ee93e8f74878720ec1e14e3993b64b3c4694c71a4ba281a5dcc5bb0b662ee24bdcc7112f50ea65a58b4307ce3b343b4870f0e423dd41d48f2a930314cc5498981054a25824c0c5331526189c1678ed713022d2c8108b1108823c74a6a85c7028e0484a8581b30a1e14746474e379da215649f740a98a3a02a25adc45323064b6a4c2c98516b538ae20c846c874702d41d14e27a1324272711c2d10b4e18a47714e1f8a6642ca2f2c5c10bc938462f892e50b95152e2549235059607dc84b8ceb1cce4d6c9a489012cba152a2f0c5c10bc13836254955d2ad10a462db829128361d2a703c4a70a22170427b8f8d013209441b492509ba70bc41648dd29b831aec3878dc09ba75024b264dc1850a160c9774d75837258726b3c5a31e8d09b688c826d042113eea74824909f534ee95792509a5f4fe48264b7596ea28da67ac6e70d861b5c6e94cefa89e2c5a66ac1c50386009a631c45322f90ec6026805f0762196262dc19f299e53b261dc5f704ce3f5c7fc8228986756eca73499b9866318c62d47b58a624f2a376c2cb0c520bc40ca964c8db710f44cd91ce8b03430c2cb8cea8a5f160461d87b488e30b3421f838b0db6536409c858b0b2a11c4297447fa06e461c89040f787ca16cc22992db12ae3efc3c5878d0f1e1c3c38d87351eea101423f803101ee0d84376496788a60f9496d8fbf0f161e3c387873527363dd21cfcf0d29963e1c1cf43038596169cb2f84a92b7a07dc91a8e7b26b64d2412990c312ce0c0c7659406998b18bc65ec5a71da931c606d8b9a98d3168c8cf4c5d89d2449a62bd2bd147d1bcea3b8a3e876f547c51f42b98572442a1b2c6650de6100c1db8365236106b69c181ac9867318c6344c17a0ba40ea604c1f104512fee22b927697ef277412d8a3097e7151c27d4be581323fca5f1d4a929412f5e00a956e9557167c555449d816612725e7c2451ea107960f2949b1ea12f2681c91270c352eee1e092cc8aa7)) (q (ReplayFast.packedGroup 6 0x10f4645838b0e9210e42c48eed0a59065e2e396070a622cdc5a190f712c2190c2e491f313020d143b88b5319ca1cd45a5908302924eca0bdcb5d139a3492075c5312c0e1074b0382cf01d6171c29884410c5e47ac28e85ff19760464669417997a2036c4c3414b87ce519a075c53102962cdc0bc8533152603a403f83a901d2339c07541798a62052c59b88f702f22584ac28b4282f314c40a5853322f62a4a0bac92525c6312209ed547215206e43b486cf0279052e298817501a2052c46541759a4a54620a5d17b0a6214cc47892e315ad04f622282d300fe3c2448941258ac615643a682590a6616c413889ad231a172401787690ede1d9c3c486bb0d9e1d1c36282a726c60a4c14a81a5016e070434886650d324c640ec81230c6622fc412807d10ed048e1b084a309c103b6a7f898481cf14e44bc40df80f2089a065c44124fd032682980c58a22344470340b982421d62055c43f1d75028e171917e813b096c4f74071814602ac04e949900e1028e97980a304b602ac298809d00e24a4c4ee80b91ba2427a05ccecd0ede19043b4825b0a62454c1a285310d4e3d1c29e89d481572dd4051c09d00e2099c14d8ca92c0e3f1204ec07105363afc133850916ea32a42848a11010314cc88d407184ce575c0e49115053638b2037c57d103501ae230910904a646da026d64b0509008e31491fc803716b45dc400d9cb2136c757400791a6446446d40019c16003472480ab02e219c46d1806b0102008c0008d33235240fc326864b089219a402693191c8636e41de817b013900060408e49000e02ac0b8801b1c8a19c46d180011c86028c1d8866900dd000604080011c91008e0408e49003639147ac8e41065a19c46d180ab076601c469980011c86545c026400180360004650802280e30cb48d493db0701008e778833d0032008c1de839d091e17dc0ad8070809b001c00d8e4501560ecc0b8805f009a028c32b4081803639147ac8e41065a02ac3388da31bae106c9af86790e023f72038d03d21420202037d1e500de032a003c00100e2001ca638e42800f001c055407180e236e405c8e3d1c92044483240b9800208cc11782351c7e38ec72780650d6101c6064807081573924055800d801a01c2055ce4b00020d9a006c6711b46053c00640a3813e01c601a8d32805b3c6498c401b803634cc70586711b46053c00680c51c91006e03886711b46382c00d8dd7029205ac05c805b014602ac1c98e47005a3904033806b0002327c65180df045a026c0c28e3f047e3f2411d40df86e60eac195804d014e00c432a86590c6a198437586f501be0d3c80d81bb0f69006e05183991c92328400d815b0bfe122c690401b8156000403380a302fe026c21791bb2b520054040801b05ee11da051c3931c8e00b472083730756382c05386711b4601ac72580a302e211ec0cb83db02921c1c6eb86f500de410a055c3931c8e00b472083730756382c05386711b4601ac1e283831c96028c0b8847b032e0f6c0a381490e06375c1b292651b71028e038802d1c821a2c37a8e4b2086001e055800680e33c34721402d8ce2368c1cb8d33072200b40064069817205248d386a8805b053c705400d9c92003472386711b4601ac3288e0b022236e40168e43075601a4722807102da40fa038c0671c8e028c23c847b1c960f146908dd7009219c46d1802900d6000403684f9024608b47d78e3e80d30eac05180290662471c036402d801a382c32881111b7205b472386711b4601ac8198e4b08f640fa006ce471c82484c32486e9001a0dcc038400d9c8e3904909864d0cc601ac3388da3005201a46518e49001a0fd401680df01ce390c78683a081cf484c32686ef0dea192402c804d0656410c80d834f0c6616e40dd84ff0a6209d4395402d8ce2368c05b80b90d550036909864d0cc6028c014802d001a0382064c6711b464c647c38666818b0df41c88393018a3904699864d0c9e192c02c809f0cd21a340738dd706760322073c6711b460f3c03580b92a1a05d499994c11b720444a5440c9819205fc217956481974c646dc40c99c8601343388da300d600047258b8902e201bc32b943b045a36e40bd8f9c818b19c46d18393235234ca037c40300de02ae2018f931c910276088904080e3390c786954f1c8901be0648db880d70414003c055000331740358e4b1c1605c40598e4708f60eb4037809d00b20f6c38287030e12192c34680070332065c0368105000200ac66d8e291e4638f412b8070800f02ac6d18e0b000e02240a3814b0acd02ae0598e4700d6392c705847b075a01bc04e8029029e3f540364007883202ac0658dd7000e34cc0a58e0a800f001c20c80cb1bae02ac0a38e0b0292368c0629530819731747e980070156051c0668089027a2d5c71f806b1c9605e40598e47013a382c23d80ed0612053c0cd8da3020a00dc07340ab9c1602ac69980b31c8e01ac72583ad000e01bc04e847b02e2049471f80cb1b72081472084ed08b61ca433493191b4619c67d58e4889db01ac725808d08063f4472142059faa484a092c06b1c9602cc72380ed03320c247e940ed80d6392c0598e4708f60eb4037809d0e161a3a035c2051c16001c0558d3300d6052c0a78dd71b46033401b80ec80d701ac72080b31c8e02ac69980b11c7a08140038e0b0d46484c32486710abe) (q (ReplayFast.packedGroup 6 0x4332113c4a3148a28fc52089f108b6286c13985a3076e123c1138a4d2a9616d42628a2d05ba318c88885650ed913162da83e50c5a0b4414b832306520b5c89f849f016241ac7cf84d0844f0edc1138e231459089e1db8445060e123c31289f108b6286c2d183b722be2764113853329ca281a251c45b143627c42d183b7091e03043158443094629342df81b322be276427c90db140e131451644f9876e123c2518a4d036618ac221915f13b214cc4f8845b1436168c06088dd229227c406c8a3e894727c425188dd08b6286c52084aba2b628fa251c3b7091e43a4503844728320b441698a2d044e460222dc3b7091e0b34a0c84f9148a116c50384ab094628b2255c3b7091e1694255445b89f2116c46e83b7059a123c16b8c71145a0eae14b83aa89f3123c2d2899d076d116e1db82cd091e50644f88a0704e229041db848f0b4a291422d8a4d183e31c451684ab8c5a458222dca4508b6281c52089f1091e4a3c2238f43147d116e5208a0701e627c413882d722c6520c3648a4d0dc20bc422d44a3949a27c42d187eb0fd2030488c89d9094614c42a58a468947168c37d8f8b275a0d34363878b0326115222dcf6514590ede2518a4d076e28b449880c1140e31c44f88271147e51dca8f86b90d763b3c36f958b24f50ede24789f1076e28fc22d840b148223747528a0688b729042518a4d148a24c44f88a3f01b603042da954b21a63dd4386870f1d9e1cc494e43b7891e12ac14b90dd0b22164c2d28f070b1e3bf44f88a0704e2116c49880c109f2276429983b689f30b3ca1684d08957123c50389f104e218b449880c111ba21c479f8bf1148a12ac4ec82cf147e547c2988cbd148d12ae4f885a30955128e29789f1126213e49a284a289f314bc4f8893109f22914247829717de281a297ca3f13e2281c13884f9148a24c451680c1248e547c2b291c1148113e64f88931140e1bcc0d985a3126201ac521845b01823cfcac489d900fa28fc1498a1a88b724c44f881b9147e281c138845a89e30b7429744eda71e3f9cb0d44e18b3a3842247c48f149627c4270838918ae24c2270c9f11496167406089d90a66138427e91e9140e43548c844e18a662b2c52544ab81825622251ca1b14821cdc51f448b8b624bec17181b90915123e52384b90366293452591e91829122eb0e863e88c7168c3ae8e831e7e0d149b9828888c3436c4d5445d84fa41ba22dccf914811156138927b231e572479683b902e21bfa227d50707e9112e9308a52885f04847a790c88837598493d414b8e1e1c840a544078a8e539c9c781f11ef10fd61c4830287bb14dcade43c58b7614e41e241b184ce39da0bdc5c1036205ea1edc5c10a220ccc26743c585c61d421d9c5eb2b110ec628183af8b921da43b786ad0c820eb67608cd1270d05e62a385c3004605e2057cf35015e361a1d5c62d06450e1e1c386888753168c4c643a18b460e76299877e87330e6429a81bd04b6085c2d18f0f0512053c9e24399837a14d48ff43758b4e3c7218ec25b1479089ea9f8a2c841f405c02a86510ced06fe967857d25a106ee06d8a52822f0dd46cb406b88c201ac3238bb080d70c74035945901665842077c1bf1af101ae230806b1346189c88486210b225274880852880d72ec4a2c84610c4e01ac60e91b70c42091c05a81ba80d701ac0778b2708c2450a077c3dd28b101ae21d84610c4e243c1ce80ef074210cc18e82cf0bfe161c03591092ae6148c1319459015e089a077c46104c20c74a06839d025a0e6417982cf0c4e243c1d4820f28ca57f408b80ef053a189c21d85a508b90ea621d845526810e862c883f12bfe187a1cec627087652742c58f1a8733189c60e961928c90e0eb0888fe87034e7479d436bac963d5a1b2cf610db50b7e16f844d21710d867039052869f144476b433f8bd61bea19ed42f201d0cee80182888663036c7414317a696133216dc2db1f0a3bca17bc97b16050b6e779836b05b5093e12784d085b70cfc26842a78956134214ac21d1fcd0a4e0908eca84eb0bbc8b942579d1e3a7211fc9eb13a606f4508423bab8a29fa119c77711cd08be2ff858d057d08b61a983510b4e0b348b082b302664d2498e86271e7a0b1494d83172219086e1648f8e841b16d422983e50bd2168495590d312b21dfc3c2876d02de029c38e83af047e3e642034205837233e20ecc0d701aa2be20ddc59108c5066e0909457031e4214225844f061a0c4416d820d0ee905e631485a70a8e154483d85c302f1065e1a295f482f7129c2658fd1201505e6b0d94d71db6086c89741258b3e14d477040eb81d6581c2988b01172e2e8491c90b124fa25da075c19701d616c429885cd0ed21dcc35d86e7033638dc0bd89fb0b6217343b986e72c0e14c46928f2f037201f40bc82d9024a0c2a0cdc531163a2fe4a3b9576833330bc48e4197ac0e14c403f85b10b9a1da4387872103322cdc0a58196833316c42e687690d7624420cbcb4316962a6479540eb8b62581c29882cf01d6111403f81690b9a03443b48d250e1e4d3a075c53101d605ec2d885310b8e065c3149607059e17346928f2f0ed206e4367807d02f206640cd844129aa4044a8591eb0a3a47b464784f1192e2f240a4957f198d066e29885b10b9a1da43908d250336036c49d419b935230d452994791879066631482cf191a) (ReplayFast.packedGroup 6 0x9140589105184e09a207bc5390ce2262c07b44ab8ce22e0a23fc449138511c632c8a0e88ab134428b4413848e2f3a1cec5ed07390f6e299937485bf0d2491342a19f7a288a0a4caa7021a2aa2020c3db08a616d402082a10b8205242cf853105be1e120a4c3db00820a842e08149148e0f545ad82df8a6e13ea150c4130292114c15087310f163e04a8a845518ca291c62383d505bd11563ff859f0a6214f41068c3e8543104c0a485e90e424064a3c8c6480830f6c2d28149028e0a843008479087a0e2c22a86db0b2a165c2c790bf21263bfc0204455871610f42d284af0b1a17043e2859900820f8459d952287b7104c0a483f50c0211e454084af07b610f41c595b90f8a14dc2c585910b3201041e78b5a87b70fd422984550e621e2ca8a8bb50b3e14c429e83db184911561fa85e90e424064a3c8c66882705244c58671148d05260a482e507ea114c23c841307aa19c45ad847d0a6e1cc4390947908aa324c69d8baa88ab1c8435d8c93169e518c61c441382920b941fa84530b6a104c3c5938d0c0a14dc2548c930a5243040f48f0d170e0484a3c87270dae42345989251165d104e0a482dd07ea1aec39094790826359ca31853317d6304c60d8b23158d104e390947902920fd41508601082633ba0a4c3f508a616d430086090f161e3c35d86cf1d1a1cd4a2b911121de0f540a48b1708270a845988b290c5a10f45918364829351cc0a48f6a87eb114c2f485610aad0f6e1ea847c875304bc73d91610cea4d6c636852886cb12a423f851106c90e7e2d883999e7e1dac9078d750b91031625385110aa2031426783db11f2077a14fc54b0caa0fd2119c2e526c9064666a80d701b224a209ac5e90df61e2c36f875d0d920b8c2ad830d04ba1152003c13511ce0a7c1cf88db11aa04d4473859f0b4a001c47284410c56064447685e90466428446c82dd1612230c67a91aa8467064447685e9000e239431585a511aa04d4473859f11a608cc29a88050eba236479f916127ce0a220c8c00711ca18ac2d288d5026a239c0c884711185064600388e500d6238c22085bf0c56169446a81912142236425588de8323001c472806b11c617ac1cf88db11aa04d40c888e6800f104c00341918732234a003c39f08f2001c0c888ed11b604d4473859f0a624ae446b4007826a239c29888ed0bd20e7c46d88d5026a239c2cf875d0ec63cfc0b0861711b20b3400383a911ad001e46d88d5026a239c2cf88d30466001c76092eb0505185e2f488d505ba201475182328827169446a813511ce18942098471a2c22c6446c88d30466185a209c8d5026a239c461841311b217b4139853111aa547c46f4413873e11e40c888d5026a239c20984710bd615f4471965f191a234cabd88e888e30e7c46d813511ce167c9c44413826a14c4473439f91aa0e7c461841311d618b423888ed0b7e198446982cf1646238c46f84ab2ca22362330c8d5026a239c20988eb08e223b433088d911ae09c4abd955711d1198646a813511ce06f430bc535100911c62f4839f118604d447388df11ae14c43334413873e04d405f88e6873f04d44738d7b053f15ac47541cf8a16089a0bdc44322bd04d630b817b11d6169c113813500d6189c47185eb0882073c850839e839f05ec0e7829f11d6238446a85af11b2208420980d127ce45ec3304135826a073e30b88d502f623ac113850f1ca6230c93088de826b23b40bd88eb044e143c470829f039e23a428d95590269073e470817b11d6089c23887730dce235c26a88db1da2073c9f7853711b252145b2439f876e234a0bdc17b019223a20bdc61702f623b403588e3044e110426a839f11be2384282835f0b4e56342f585bf0c56235433b88db1286234ca5290a127ce23ec46c467791c60b4486b8fef11864f9c46c950b0242362a0bdc6170882089c47085b50bd218ac2d388df0b420f940bd84fd0a2223a41cf835f0a72235434488d30a6642cc4c988c311c64cb48f886768d13185ca5280e927ce36cc2ee8daa8cef236c4ca88d882f7185c315817b11c2089c30b84410c0223a41af853909520d945fd88e28ccf4c2c46a4617881e237c2d0866711c2185c33b838911a619e4474868911da18942df914717d2388c11384fd11b2236c2f68b0e8d1319dc47288df0b42210233cc4a70b82144482991a506660c5c97446179186237c47086670cf223a411388df0cce239425486168cf3414c8d281b9068a48a446a461787aa45a43388447089223b4947861711c519de299838911a519c61ea8ab68ccf199c47688eb11be239411390a90ee2492c470466791aa23ac46f92bd11860e24711829f082219861338b651cdd1966502818f1255195e3d188528cab18a46e941238b72048a06fc2d301bd193e22287c0895b44c425640ff822203fa1ecc2cd07b1131604b84c48c9701ac57b44718a1e2e12159c47105650ae60be82b88b1b152437845678b42373a29ec5eb272914be9b790f089f318bc9f242138a66084a262c099268112ee2578bdc8957036c1f3812125be4dc4a9c44a38c56123e20594a1092e3bd485580151e2d116e06a9314876f14ccab8422793e2290422d8a1b044e12ac46e4227894629144f8845b143609cc52085a3076e123c51f82270366291c526954b088a12ec6918a2c897716d41f282dd2a861db489f878b0976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2354414883c81af016c02c909d02aa035c46a4157a4064bfc357410182ae06044018101064210143d0840500be224c1c08858885b103c0734405880a235402f883d070220b2202c05f00b641fc39386d70e461c44856862d0b4a4de406d920d0f3a45843c94321864222821d5d0c524190c8608087a51086225c8b287150d864a04430410180b6016414b83ab10862284446889707ca04049a28875241a1b4436a87110d064bb484e88af1c461f22080c0e7112e223445082970c5a169402c805d116611b4229924b0daa1e3c906860910ea0b5c1649161064247543e480db020236921d5c2970c5a169402d8059054a1c9c34286d7080a483421683ab112642748b087c687570a5c31682a50e4e1b5c906842d268a0b2402d83ab113e43849e743ab88920fa414b862d054a1c9c36b920d085a4d1416486850e461c6c388805b00be01647a6909d068a116c3ff8f7311224f441d5445b8b4a469422d91610f7d116e97691610f99101615287230e361c4441e883710720fa422492ed1cba1014424442d854a1c8c38d871110de21cc43683e708924bb472e8877080b17843ff42a580b6017c83f8ec3112506060ab88b7115a22941f4805b00be108c4fc87270dae4834511818110c616fc9a29337052e111c45187a8830322e443188a50b6e016c02f83e908ae109439187110e3610144478a5306be3cac91e87ff068a469445a415782ae200c0c0843d258d060631685a5030221ec2f482a510de20c402d80590fb647c43dd42a58a662c8c40941818fb248347d985ed0c5a016c02e90911efa10f459183650a662092077c7ff00b2017407782a51a6234d429184d71a7903be3ff818100b201746a2852301dd0a9602c84d909b635a42918d3e8303017c02c90291a6d055e02d80590cb2055c426818110f2483436a8683054a1f3c84e889a854b21340c08879241a1b4c0b0805900ba10b445d9203054a209a216c2d10c524a0a0c0c62905920bc421688a903021f3c09993fd211256dc1614181909a016c02c889b01b64a9484e41578fb216fc02d805f0c2e055c32d845b01d2214499b92c7030210a42138d8c88b7185c3d5865b00b6016490686d50d06427422d87a08cb71eac02d8059020a198432d41578f56016c02c81570cc21e5c32dc667241a21bc06d909d1ea6196a333c05b00b21b54341909d0fdd19862df805b00be4d1499b92c7052e10a421380e90f42036c6c6465b852e4d144378f7510e5196602d8059116e27e430b87cb14a6036c84e92a51149185e2d2862923e116060fb8c290b0231b429546058b8e01c22c5cec50ec251a22b0c2d3087e1a84879845e8aaf114c2d586ca8aa315a49ec847c894b1114a9983a700f6129229ec5331525133e21e8f1c816b02d495044b59fd208aa255c0272692537a252c067096911fe7ab82731451107614e91d2865331f42ff42ed9366114c23f42698882083a10dc08b1fd507662f593f681cf35ec0738297000e09a4074819103b2086c4958929127224cc0798f4326b2360422393111281086e0ec826901ce0a5c0038d7b032203a417683230436283a191cb8b1d4a294a176c007043627e213ac5b90b7a284a134cd7b01ce0a5c074893513ea001c52781d904d2297a0ecc44103b109a606c821b831a366a105c895259107660738297041d060e2f4951e830323cc0ec896f01b22552078cff104e9039e316818120d6039ca938f0103062eb418f92c71f6a3e3c1f093fa81cf06040738c1101e203a46d740f18c5a128c2fe80f0830318b478195270302145a0ddc41d14fd060e18f8329203e0b247da418183024054ab441818c5a3c042f1858f09a23e7c18f821b065103de1ea822681cf039ca9389fd0302039c068862d2a4e133c07b81830882123a07bcf012a4e039c0688181099e06ec23c80f68377273c06d8c4a830706ec4e340f781ee18b42f1858f0b22549c78084530f624d820c0c0e72a4e35ec46640f781ce549c61b80d12a4e039c5a280db01b226dc267892081cf03dc0738a4e81e341ac19440e781ee3c0452d862d01ce0c8c07380f701a206040a38cd501e20bb431685e30b26046c194910501621e548da82c481e33c0431690f50235039e07380f701a206040a389f304e233542fe82c9143a0b9408d84a301e2520c52941818302060c07b8932830703dc0688c11099e294c22988df2762060a0c0c0f71e02296a07bc18101b2036c07b80d11e0223b42678940830303dc7808a0081ef03dc0c08c111252035c00384410945060607b80d101b60364608862d0bc6163c78080070f5a046c25185fd087620445d6865b030209141058fa12b9e09a207bc0f713ea036406d80f7126a0344252418383063a5a07bc3e501a214e407b89f912ce114c46a8fbf01e2046a07bc0e701a218b42f185a901b6034c06e80d901ee1296267800681ef09c449c853907ca17a42d08453271a19c44ab8fbf0f1601243af87bf0949039e29e89eb0aa212ac50480db12e2039c07b897481cf14f425589eb1412036c4b883e501b22314a9380e701a2046c07884a308763efc22b89728957154429e8c110aae2e4c2558a528aaf304406884cf0aa227ac29e80d9120603dc482455193d60344a938b9901b603644bc84cf121114f67808b051c423c040688b05099e242c5ce44cf85a218b41d583290236) (ReplayFast.packedGroup 6 0x148c02c8d7308f634aa006c0090016011429285231db616940ad815d072617fc61180b508f63adc2eb85d11d7255543ff90d9001902d65b985d71c49020e04185230106002402d80590a4a02d468b8e0907263804611855f1bd902d60418009016a0394120826481cb03941c9805b00b2346c68c855d1a11039602d80590726345402d80590bba342a05ac0830a4a002402d8059016a344c7028c231bd61574701805b1bfe17746f840b581061494004800b008a11ec07280b5111611348c4888281cb20ac8c4844d103d02d602c805d0201020e02d805d295637941c98de300160024022805b00ba11ec6e2404580b6016402e88851172288c41183812191002e004805b00ba002c0228083259a147c2918de51b8a52ac02d805d0726308c6f18ddb08f6221412d8822810701140058009010602d47a8805d00b63774a55851f184637146ed8309102a21ac067c8330a66424205ac00b00120114041861900ba016c6f3852900b6017425784b70ffe43646ef84df28723752041d3550b7e16942918f51030a10aca5b404580163484947922302fa0bea005c6250012169400580450106002402d805f00ba378412581b700be016c02e8de10012020c79b81b51db637642a38def1bf61ffc31285bf0b4a016c02f8c170bba37dc26d8dfc81070024005805b00be01747a880831bc237d42908c231b9a37a418487e48107002400586250b4a01160ad815d0bfd002e2df85a500be016402e8d4107d601149478f5100161484af140458c4a16fc02c805f00ba35041f585a51e6e52dc0da94bb1ad6536c60b91031ac233fc20187f08013169402f805900ba01fc0728045016a03bc6a083eb00124a3c966943d0572033c99c4009825201fc07783eb00b2017c02e8d41008a00246ac94310635002602f80ef00b201fc0048d6f01ca011405a812d1ad5002603f805900be03bc02283eb0602356409480e5028a33fc05a8d6b040219842018d611fa2357c0418009234a266a041c05900be0174ab58d408013016402f805d1a82002404184d509de13a469b8d6d051a12fc0ed8d2d0d3a448c35b8d4904be349a094c0e5008a01fc07780b51d62016402f809907d6051467f8d6b250e356409483cb02ce3582094c05f00b235ac0968d6e81df0114072807f01de52ac4608fd70251059e201866082533b4c061917a81df02d402280e500fe016429192cd01de170417e87ff21b2079c09484d9028a0782077c0b5008a039429192cd0b4a03bc853812922164774a1a4129816a4b3402280e500fe016c02c8d171a3604b468640ef816a011429192cd00fe0b4c02d8059088a51240948d171a36059c686860301a203ba094c2d323b64b9c03f805702524724013804308e50786098866100b204b46b484031a0104c602c8d5d1aae33f420188a511561134450412d8c06198445c8449116502d6072807f00b6016402e80b502fe06141f58d070a463d4423640b581ca011403f93b71e1616941f58ed32216002c010859b08de016402f8099079a0f24257812d0ffd0116022812b184d01166138be9008a0aec9f988c0808b07cc097807f0b4a458405a9179280a011466e40b5826211141c880b5241504c602b9601101504b624d81e11a6d039603f82d3087e4b1407240ef90f60eac42740e585a61694072862522e1039621f807f05a60594098843f00fe015c1e1808d212603bc2ca941501ca149415440ef8786424c046808b0b4a10fc098807f05a6015c0969415071e039415481f50a46009c3358043008a1584ab4843121b2090c28b80ee88631704002923a85530b4c1148fcf02d10396a0a838f087e0b4c2d2816901ca117c25a81f525ce123432d8228825b0b4c03f812d170210fc02b805f00b201742c88599086235046ac8d6b03ea5774330866709760aa2333c5a500be016467f840312323582330c88111560b7443943c380ae01fc21f83c305a6198425dc0e502d10f0e098812d05a612ec3338027096a07d4973942f07862002333c131097604b40128c2b15391986098843f00fe0b4c0b48fcf04563024135465b8b823db232cd0c303ee09fc16182f90705185e906884e8c1321ac90688328bbf12ec6754181a94a060226ccd391aee137c6b2418181ae060222dc6031056096c44541818fb2116c0c0941885ff016402e8212830318ac02c805d059a0604874844709b21824437886d05fe17041a785df10ee13f41a493c08c1343a4223862b00b2017490686d10da61c6c0b092030c122204444887d10fe39741a787fe8c13016402e840489b3016c02f805d102a206440e8813101a48342de86d528561c94415907f00d6207a26bc80d0b6e50aa0c0c2cd0886060217fc2cd10da21cc02d80590ffe0bfc1af8d6302b637e222dc4430816506416681818fde06044198809106217b42d0805900ba0d9610985331db10606315845b01b242b41d58875102601ac1b2818088b7016402e879f0f321e74202d20d07031b4c190c1610425060602c805d01b2493c1d588768203084c9ee91ac81af040406b880282ab110494a40d781ce102c02d805901ae20e43d081810f86482442c40d78fb2039c20580d702aa06043c9415581ce102c06b81550e2a1b0c94087b903030b44a0c415581b242b42d2862f1eea22848f887c681af035c33f8f3f0e22055406d921a82ab)) (q (ReplayFast.packedGroup 6 0x1a02005c12900b601643f7909d0fb10026006800b0012035c02d805f00b2011442188330f6627e441c83e7031e054a022c045001a002c06b80b5112e294c43f82a50e3e421a05ac05b00b24274953867f10c23cfca3b40458b46002c004805b00be1f243e185eb20fe1c8c3928f3f02621dfa006c05b00be003433f867b1e7e3d2c022800b00121f24421889701b6214c430400d8016002402d8059016a00343e48843213a225a05ac00901ae016c02c87bd019e20ca006c0090f56016c02f800d008b41fc21183e9112500363f787270dae003440185a500b6016402e909d105a3b1441882cb2b190036005800900b6017c02c800d11661f4444f907f0e4e1a140a2400d808a02d4006800b14a622b402d805f00b241fc3938685213a27e205ac00d0016035c02d805f00b202d444180cb20fe1c9c342909d1065032e06b887e816b003407780e5112603bc072805f00ba0f9c21780b5019503be401862b0016225c220800b1006169485088751086036c1d540e580b6017c21287250f1e115c1f4805d085e463c9e7911305ae14dc65f88508197032c40140b5859621ca006c0b50e4a003205ac00b001202d43e4400d801201143e588030daa003416580ca816b016c02f84250f8d0116005800901ae01143de87d10f9202d43dc404581ae002c02d805f00b20114459888b031e054c1f488aa808b002c02d805f008a421c33d8f4b0842210c44b80db256a2182022c00b01ae016c02f80591066220c21087270d0a033a005c0450016213c00588030012035c03587b3106627e4843818f0d061b9484d812c8017035c02d805902520564005887f213a036c917400b825203bc401800b0c4a056407285a500b6017c843818f0cfe1a0c79f86e528ee0c3416b928f10de428421484271b9903be005806b02b204a402d805902b61b0434180ee82b701aca3b8a5280170564094804501ae222c0ad800b1171056e843867f1e7e51dc44f4159808a056406b888b0252002c45c90870cfe227c38880db1eea22aa005c0e5008a21ec165800b1005056603588630252035c42a8859210e036c33f87111eea2172094c0090f55039600485ed01ca1ecc2d1920d0dae1f0c09485f082631ee490787c703721c441f293c71e56127c25e834509a21f32094d20d0da21c44004805b00ba49043e381b91e560d1426095690f990396072805b00b204c403589f90252294a098c04500b6016444f81310daa1a0c0a2d09d109d04c6022861681cb0114072880300b60174843867b1f66483415582d7109e04b684386850e720406a51928e81cb002406b805b00b203943de40458012035c08080450f7a597c4358041110104a6713920c8237167c8d541019006169400480d700b6016402287bd110a18ac21d90a110d60396419920d0daa1a0c067d09d10fd0116b2f800901ae01143dd8873106216d406782e301c9033e2f4805b00b221bc3ed909d0a6219ec43b8ecf15750116067804481df427452940cf80121eac02d805d21921b5c3c886d50d06016484e93d710b1011602d805d21921b5c3c894110ffe20f42da877b2439003600480d700b601743dd90c90f79002e21d927e8013200c06b818100162fa43fb80090fca01143f9920700b2017400680b51056213c2d18364801b016c02f8869101a003441640b585c6016c02f84211f825152022c2b3001500361d087250841002e006800b0012017c02c805d05fa011405a881310f621441718e631ab2096c73982411fc902d6004800b008a016c02c805d016a20ac43482d9070252ba05ac0090016011402d805d21921b5c3c880b510c6550c42e40b580b6017486486d70f221b4c0b082ff10464c4c40e404580b621ac445888510aa1d6436b87912b2e2202006c05b001a111c02280b510d621543ac8fd92a2902d6004800d088e011405a80ef0fc102d602d805d09ae204a041c05d0d5a084a022c0090016020a006c00b0012020c02e800d008a002c05a886b05fa21441718e64816b0024005804500ba02d402d81010b6a50ac06741019102002c0048045016a03be16e8100816b016c02e88151026135c41540458016002407780b5008a208c229881c808b002400580ef016a0114511845310e501160058009008a002400580ef016a1134080838b1105040602d805d05561b4c0b08059042502d602d805900ba222c41580b510f503be00580090cc2201c229804481cb215416e8850816b0e04155408380b20174445882b10f61014427400d810600242918edb001a02d407293090ffe436472b40e582b616940ae85ff0a4614942eb85d90202405a05ac0090a46003405a80591aee35c42af82671a9d02d6292852301060eec0048b3b016a0f82006c0090106002c00680e501de2cec1dd85a523ba046c2e09397225d046e29292890a4646240a2812d21b204c2077c0e5001a002404182670012002c022928900b203bc23d855f1a3d03be02c8d4b08b6356a072c00d0a4a00242918083001616940ad815d072617fc0228c2301ca03ba080c159023646240a240ef81de175c5b940ef9c3a157c70740e58a4a148c6118edb08f603942eb85db0ba2555478682570ffd03965a485d91d2100360068082816b022c8c48d4c801b0164004800b008a148c0068c7918ee02d41e780e508a620742b6888081cb222c2b6882a816b) (ReplayFast.packedGroup 6 0x4cbc1d185cd0ed21aec1df823f23b251dc52a43bf9f7a3cbc5b743a3a65e2c442f6825781d61f8a120c3bb087e0b44235846900d618a4120838b0bfe153c12b86730136337c03a83a2877718a40968c890c3e0bd4b05412d85e218a4164812d0c3a14dc1b285c7021a4cbcb24825501d6338488b43ab8b8e10321b2c3650b8e323428d43818b862fca1b2c4a906ca33a425483171fce46421b2c5a7099d07fe0ff80211599068e0d18e5485db0bb44d98b411371066eb1c86bb02621c3c33e859d0df6066c4b48b6724c22bca0cdcfbd15f2255457e819b23850d8e5098a3914c6289c0dc8201241e1ae47d986c50b7a162a13bd27b231e0ee417182710dce1b0c322830b061a483c79680a502e209da0d1ce5103450d761668492864314442e089aa863b12a484b8d851ef10c6e7ab85831ec50c162df93911d650c0e18b8fe6860314cc54d42ff8a6214f217dc0d905510bbe22091b885733edc32884d0855f13842b8857d1f6104d667d8a52818f169c0634009801204d2155c0090c710836004820c8553002434342a580124c12150c0090cbd0a36004863484ef002437f426580123e6a12fc0090c6502160048084802300240084257879a18646764253863a27a2125c55307820e44a4a424388ca134a120cc21191508be29a94f883e705f40bf928e8363079c535820514e2189411381f308160d3ca758a5d045e4e64536835f036108be50689f714e218940bd893704262942116cfbb209108565a68bab137e30fc109d1f728ed07ce1028a710b7e26ac28888e314ba089c4fb81f3141908164fb8a710b7e436c471820503ce29aa102ca71018a28341138a5d03e709c42de80f314a20f948bb871908120d7c53641e794a2078611383490a62142c3a1857e83b7079c5198a5103b6001c4fb8227213e0b7a0edc22714e216fc6e185310a16076c86d81e10e822b8a0f3ca3314a229c411385bf1b86055453441e194e216fc1138dc321b6313a0edca710b7e089c59a8b1b1b86436c4fc406f8bde01ba0e8cea522b62daa0dbcc3d137a036cad04185a41e52ca0adc1b90b921da435d8fbd1306056c5e6405d85e25444178805d271e39e20c0cfbd29f62daa0b3caa5129a569406d8ad482bb0b2cb26415b81b60a249f0915082b30814ab440a7801214cc12d93431d8e46b4aca91bd014e0f44a5e415781b237020a9c373044d051625a95d48277407c1298e671f6904e628d84cc82630a844fc412d8c52161c6454129952a27fa077c1b92c41039696b828881af2854067c5031425032e1df8a9e816b0bbc0959490815b0bc43108fbb2c91020e2db921e80bb0bc416886290dda07dc9028cbf00e60b0c0bf961080b7168c2f6827327fe161476e86b909823ef202cc4af19d1015e2d085f0801b0d741b18a4080171714b0894f1030d002600687690012016c3ee85b10b9213f428187ff095e0164b0e831709da201c00587dd001a016402b805b0f1649ec29b95bd0fa9016602b800900161f7400687690b62172428187ff0a12016c3c58825271e521496588be80af00243ee800d0ed216c42e4850900ae002400587dd00b2017410986af073e1f6202dc0830fc200343b486c70012002c02d85b128d217240e884fd100e523428187fe80b700343b4800900b6032c2e4405b905a017402d924103720024b0e850910c9020e00687690012020c7e1805b00ba002c00485ab243a003436f855d1fb5020e00687690012002c4288fc30f1649ec36f855d27dd017e03e80ac80af3b344534045870a0c14293400d8d9e015c041800d016a21bc067829f1131003604187210012016c02f907f001a01142b588ae808b597c36780090ad60112067c56b00110036041838900ae0a7c00640838fde020c404805f00b61c8483f881f0d9e19f402c920d213a204c15987ae81070164041800b8012002c2d880cb8b5e2172005c0090016173205ad20d10710116424920d10ed002e3b486cf001600240868045016a032c32a8389001b1b3c02d805d001a20b413b8830819718a416780571092483443b82f10dda07dcb26950f02ba08ba05ac769008a002408687671d9e1b3c02b80b510ca22fc2d880d710ee07dc06780cb05ae01fc0ca40cb8c0e44a406540d780b6017415740cf8f9a1da433e805b00b2212484e8898819714dca7487fe816b01143b38ecf00ae02d429b80cb105a213c119829f1061032e02283890ed2003402b829e801b1b3c906867d00b6016400640b5895201143b486cf01961da4367920d0cfa016c02c8389016a427484b886e8197016c02e882d109e56f41578830816b56f43dd404580b61da439086cf0cfa017c02c804510122064906909d20fe204c3d782b3103d01163ec8533001204343b486cf0d5a016402e920d042a06e402280b5071610f43fd87e12c42169c16482b3027216340bc954108ea04ea05ac009115e12a4b0e84d1112e0d14908404580121da42ce833e801b1eec84e886e801720cc42a800900ae016c02f805900ba003440a800b0a6622241cf867f0d5e1b4439182150c1206e4ab4887f213a41fc3de822d1105003642a800900ae00344448389073e1b441818608801b002442a85b100b6017c05f85090b921da436787210c1202ac441842307d22202005c05900ba055a004c00901ae1f92004c0090faa016402e800b0642))) (q (q (ReplayFast.packedGroup 6 0x37ca0bdc0032b860c6204bc0032b8658840dc80970d861dcc50985c70b5a035c2e44097aa0e3ef4144829f200501a652494fb1409017604b8b1a80b7016c02e85bf13fd01762d490a500ba016c03585c30b7e16a4387806901df48c407680eb0ad617245a5876b29b901a62d485bf0b86000c02e862700d2016c03595b50372030c0bd851b158a0a1a061c0c3163e2c6c54485030bd64da2061c1b9012e17ac3f1853313a1025e5a683b1151d016e034805d0c4e01ac2e185bf0b52161c02d8097018603bc8b08185037256d20e2d4691cbe58946c74185838657d4281834514c6518435d870f238606120e1cf2f2c723af441f830081df0174035806900b6000c04b80c30b8616a40538f2f1a4a17340dc80db0ed255a4b02870f21c9029e97185cd24c61dbc3b980db0c821b9c4a2896b12f21edc28180a712d9030e02e8097101e016c03486270b8616a40bd829f2c420c640dc94fb0186498a04bc58700ba016c313806b0b5203bc7758097017e3ccc07592ac81df161c02e805b000601a4313806b0b5215ac0778c5115c22e845ff85eb04e2070c4da80eb2a3d070e8b08bd9255a3cbc1048d8e81df161c02e806b0c4e01a402d856b257a03bc2f58f3322c226f2077c05b01d6478a034c5bf00d22962072c2cd2a3901a6072800300d228bc2e185a902fe17243b4876f0d5a1904077812c82f30304ac48ac682872e541d98aa0827317243b4876f0d5a1904096c12d075a2a32096d4fb055e14cc55040e580ba01a42e185bf0b5208040728003012e078cb10829b000206e409685c90ed21aec92c821d0a3639840eb920f13e504b6b1090eb0a060d8a034c5bf00d22962078c4431dd101a62b58a5480bb170c2d480f100ba15ac09c8a53145e17343b487670ee21aec39086c50e2e1cd40a18179172e311c61a8853241e00bc0968c3d08923cec9d98fe303b20fa4248806909ba51a20bcc0f100ba04e42d48a2f14a6170c096817902ff140c2878c1882f317343b887350ede190407b8f3109063b1c0c7817908922b541c489a682f326941c48ad2828727cc09cc0f1025a15ac2df92310b8616a42e6876b027203aca6e8c650a0603c42df85a9081a3bdc58a41398b52170c078805d0b9a1dbc32087690e1e04e40968143068a470c7958b3f18a6089c5fe92bd0a064d0c4d8838915bd05261e982a2827303c409685c30b5217343b4870f28520d140a1856b18d6140c09c41438b7e170cad941398ad62ebc0758b7b18c1025e2c78593012d04b62c785912312184c85f410f8bd61124671885f21a503c62df805b13fd025e8478615212d016e072805b0b7e025c50a80f114ca4b5406d893f1c460a6caeb92b081e3163c91a83890b7e161ca83829f070e2f8204bc0e500b616fc2e192312b6a06e4087838901e2025c5d140f18b7e09c4078410f942a483c3618af50be103c65328cf9127d03962df8a5880b7016c2df8a7c812f2e6c17b80e480b716fc50a82710b7e170c54084a10b52299452c83e52af61df402d89e7037201f45144003812e000c1ba844100bb01740dc80f080bb03c4803810f00ba13f4a46831880bb01742e787690d763ef47978a02821f401c08784fd291a43aa087c5c7025a025c0018375038a27e408784c9073601442068f1f26b9043e04b80030952070c2e39529294d03c604b812d2c125882061c83f2005017602e8002815b4af45b34003815a025ca838e2323a2000c096862901e21052056c097015a05e4b1040b58b6216b49b3914124c225e2056c0970952000c2d3812d001741f40d68f410501000e04b85c30b1e171c001851b0995000e04b80030c52002c1a984411fce40dca4583910c261262005c5c3012e163c2e38138800702b404b85c30b1e169c2e386292c42571c00185ff072a030a001c0970b86588483e800b025a02b49d4948b2aa20c6430a80b5028617f41d5874f1f4602c405983a70992000a061d52920a1002e04b812d015a170cb1093a929163fc404486130c2a02d483e81432a0e171c18f800b021e0a7205ace23012d02b604b85930b8e3c949129529275d025e314814905a211149218149015a11141688089011e025ca64817f02c603440868629016a0bd4061812d1e664cbc2e682ff0fc5030e6138eeb02fe161c30f40ad815a0524168812d0c5211142ff8ee50b0e53f41308f8300ea4724061841510690986314961105c22d7a0d7c61f079a1872056c14905a204b431487a7067206bc056940d08ca5194b24895b064902b60a487a70672098424481af025a18a4056807f122d06be22187a70c52022404b82f519be517c1208587035d0ce60a487a7025a0d0419c82f305e24a2c564940d00ea449219cc5c702920d0419c844305a218a4921861c868318a417a8ff119bd0ce631482d106721e9c945940d08ca186404d841d00ea13e217fc769253e0bfa0a4c62902920b3cb28812d021a3ccc08f8bb304ad0ce6123963a829304b408f810d176616742e6876b02922d2c17f94dc8293047c0868bb3036617343b58507067204b408685c70b3a2ea41d9814886730434a7d8dbf23b1098e19c8340848351941318240823f52d408f424188ce5322096c365021a04b41dd932f04820b3c23584690c5210f41d19155248651942e687690d760efc0dc8223045601dca2d8b2c84830d94120812d021a) (ReplayFast.packedGroup 6 0x3f5c7f88241091904b62d385a5025a146498780b1006a4054028801906da331c0308cd32a5632ea096d4f70b12161c27992e10162014400c9544823f169c2d291e880c3089c2fc85a7199a0dcc6618bd711f200ec19a40138026019400e806120e644f2077d11518f503962da82e51ea9035e7ad855925f5033e37d85f10f1609da062d047053d02ee2cf85f10d861bec3c586c70b6612848e5927b10a60b8c863918f1f16156c05d85430a82041c2008264818744649d08c448183504467a8790815b468413b40098b460d340044069818218b418284fd0b7e294c2d280c3155606cc06283db00d202b456b8eeb1351031652980c3036618b418284fd0b7e01a459b40c393e602b47118932818316fc14b93450c5a17b40608bcb018603145e4961f17a5030e52980c107aa16fc14b93450bda2c2c2f58bcd0afa17bc316830509fa16945e880c3155e06f445887330eaa0e2c2a8856905e63b7a061d2750a2d02b611385bf0c5a0c1427e8297268a294c2d183d507b6293c50e89db164657a452840698b3e14c49ba405d80d202b452a8069015a030c02e92bd1275030e03489fb015b017405f409793f2112c4e240698006030c02e80cf2c4206e40568069012e035c87580e481af09cc18c925e80d301a44f740ad93da3cbc0568968812f030cb1081b90b8e025c797827301ae497a04bc4a9246a000c04b805d0186033c0f185c70536000402596210372541c2d389f921d6173c3b487710ee61cd437380ef070e066a077d291031e24a2067c0cf03fa016c2548ce92669033e00184a900b6541c2d380c3019e40dcb1b9191062e132c1a181b9068a113c9a495e70b36577c1f185cd0ed21c3c07783f702fe04e2067c0c303ee033a072d14113de0ebc4e840cf8952171cb10851b0605030e02d860b023d02be13e95ee8117111416690f280f711140978063059a0ea40fe82bd04c6009a03cc063025e19d416685a709a20ea41a881fd0576510a02ec05d00f2000c2e3807100f6000c2e3952900e101eea8384a90b4e0b348c8831703563f9c1d482c480f30b3400185c7281207dc9c7807304521454a618f21229e15148fd8039075212aa039c2cd00c201cc03c8659025e04ac1c1405d8006025c2b5808b00ba016c1c58c8d19ce2ecc2e687710e6a030c2238469015e033c293852b0b2a165c2c48065020601ec1f090ae819f11a4235854f013644ac031954c815f15ac1c585c700ea02bc8578345079e11f49878a5321963152061c43f00b64dbc85f95f30c8e0fbc80e96110bee15bc057408b80ba171c254838907163234ae395b480bb01741c4805d0ad60b4c04587691d9217345808a091e4e034487c408b80ba15ac04580c302962ea2061c6bb1222052c5a5408b8d7615ac5cb8911166d01762e3800300e2017427e961d281e06e428189fd1e5e033a02ec5cf00ba1da438786bb0952025c5298a23026217b40dc84d1068a470c11383b715c501762e787670d8a1dbc32087690d5a1dac001859d00ba28bc096808b29ba030c2998aa1151a16c4ad28d8f28d200bc11b89648117089c9a18ad480bb173c3b4870f0d7612a4001808b01ca089c02e84d1068a190c90883f707fa15d429986cb154a2ac46ca8abc80bb000c0dc91210302586c8a0805c81cb1da438791c3068a55a402d85a70952002a045c05b0a9e022c0728149291607e4add41498006153c045860501cb4b9c0f88d8522f24924489408b8132022c04b83e081872abc9a18bc6816b153435a40a788fa052482d40978006025c05380b50c4e110c77495c322be171c2898f20816b189c22180032b86457ca6140a7812e01ac001805b01864f84113814d0b921da40bc80b5014e03940c28ae50a6236420c2c00300d64f842e4862726da35f460140a78c4e01ac05340b5800601ac061814d27c2172431380b482f3189c0358b791afa2a92072c06b01ca000c9f085c90ed21aec0c084b90ee61b9c3b386c50d9e569406e81791562071455e417980d6189c6be8a32818706142f580c315161f8a061c1850bd61f8c0bc8533018613f42878503281e2b42061c0eb0b4e0614001817900d6016c2e487690e1e470c1a29569037206b461981c3018506160bc80030b3a16bc2d893472bce2a8c5b493a50a66096c5aa41798bd605e49ea85af0b624d4c9b68aa282f3025c072932f04ad03962d380e4814f595458d4097812e02fc9978b910a1e03ac7568178812f189c65e8003012e0b540c280a702f10616a7382b1274905e604b862700d6000c02d93e1044e143c2e487690d7605e40c28d7d151e49844a6418596f24d3458d417980d6089c28780970c4e000c05ac05b145e35f456a40a7812e167405380b5164a05e45c19367073102d62f583e7016a57d428189a1171a0d149e98b2e816b02d42e485cb0ed214cc35d8948814f029cb10417b8d2e0042053c50f016a000c04b81b9014e04e451740a78372143c05a85c90ed21aec001809700d6030c90780a6829b143c11340ef945e2fd41fb4097812e000c2e395c3029a4c3c05f8bb300d6171c07780bf00d62ecc13881b70bd603ac2e5414d812e02fc998409780b612a4063817b030a025c0a68954830b05ec00195c32c4206e402d84a9018e53ec494814d8006570c31385c705365884a8385a700d6110414f82210a36542c6aa8db1029a)) (q (ReplayFast.packedGroup 6 0x3c52072ca0d14e2168c18380bd001603944ef93990a6653945f48a2081cb02f45388b19001502fe282822680c30b74030926e817b02f453780bf141a28cc2d889f7073e1e34072848b234249ec13b855d2265039602e8a70817f29bc2b58a6a817b29bc08689f7017a29ac2998a6f000629c42ce95d3073e283205eca6b13be0e240054069a4fa0ab2005c0bf14de283405e806913ee002c004406983620532005c0e5001614c42998ae48017053403480e501f6102c315800b069e4e642998aa5157a2b9c78a81b081f702fc2998ae881cb02fc0a680e50c5629ba072c14d0292002c51980e5017e29ba072c0e50a6229aa072c14d00d2102c1a789f714da288449b80c1036101a6034800681ab0d2411340bf801628cc05f89f700ba29c49f080d505c6310c95e897281ab033c2e4961d015206e49078a0c819f17a42ce87690ece1dcc37d8ecf0dce562c93840bd801628ca034c22701aa033c082800b11ea01a458d8b4f166a062c9f0805d2b0a173453887690ee254d4946867d0cde05440848173017a03ec0934069819e29bc06a882f00d10356067895f138204b493189a6819f24dc06789f7029a18ac5288a6b05be560c84f81491441033e08280e913ee035406787f514a23214709853313be0a7c07240cf8016033c49b818b1465033e08280e913ee04b46c985dd295247346ce81171b3102ee05d80ce829b053400581551636263c5df8a2f01b652245fe415593ee05345348937031e089c1ea84830e621aec510946314a105365348a0d126e002c0a68b1b145e036c96a8bfc829b05340f38937141a063c4fb81550d7651dc61e8937141a089c0a689f7031e055435d920f03720f540058e0d273246ca0aac6df0e620c3416b82e314e2089c94783d51139053649b800b029a2c6c60292bd145d05360a68a0d14de54ec53482e30bd2063c0cc92ba829b29c402e8a6e8293004c567412d81aa03644d340e5800e29744fb81d114a1002e0058a6f13ee039416780bf000629c40a685ab2a0e0a7c0ad8fc30ed21b3c35d84a92ad20a7c8a681e9025a5334b2d412d92e649845ca40e5800629c42d585e9044e143c072936902cd03965608a8e817f02fc535406992e64af45ca400b81ce002c2058227040a17a4034812d01ca29440a48ea50986248a0a4c4c3175104b607382270016102c10280690bd22e7c618891f276a14cc0aa8ade81cb004c07382270016102c1028069025a269c5ca891504e221c435c86c501ca2f3409cc4412a8104b6009800b040a089c1f280e7081601a42f4862d05de110486b81d11192387c47740698bd2257c46a8b35167e130c4cf8b4b0a660bbc547400b8026089c3168307085a0a5c096806912be211459a8b3f07aa04e45a5916b169a0d7c3388b510a0a1cbc5388447068a12a475895590b7e4d1426880c72992542c00580771a1d04e685d81da80d3089c216812d03ce01a41ea81390bd2052462889bd249625f45ad804107420b5c29b8bdf197e2b920a4c139044e10b409681e700d20a5c8b58a5d249619c436089bf28ee2eaa09cca5d085a0a5c5389345044e04b40f380690c5a04e42f089bd0e6e2f7a09cca71042a10b4316830509fa089c09683d503ce01a41af872f068a145c2168297268a089c09681e700d204e44b9873716d504e61388159126d01a614b8c3d186245ac61f80690ce229c2098c4c3044d04b64fc89bb174e294c1098c4e823f02fc0518991163a466451740a381460174b1f811f00ba569405f80a31399047e05f89fa814704b405182e3252d028e2d893ef2302028c29b80bf088e1b7c2ce8c2f023d04b617180bf0b6216742e4874d232a1da43b986e70616111c29b8559023f0cfcaf98a6a81df0a14054c6b90d763b3c36f960f0c0d025e77c855d24d501862d5874d24da504c31f853f005e080c3c4403b8a0600ec3b09363177a1b242ae8f76807740bc36686d70aba1e449384037849253a2009c5a70b4a004ca7b91e919a5004e01b803b0b4e169403094f725c2025c987803b00263364657855f1999025e059836680c300ec2c48f0d0a4d00de04b80b32026004c2fc85a70bf6015401a8051045600dc077811900c2327463a80a9192903be00985fb045617e42d385f319360ca46398c91015305a4a7a4097812e17e42f985a50932103204bc03b0026335c655855f1991018608c811e8077004c2fd81a928d6018404b8119193a00ec2d385a52229025e01d8061002617e42d385fb0b4a3edc80b94250456233c04b80ee807700ec223805d0a6e169c11380a9237e1432054c0a90076111c02e80610a6e004c2d385a51f1204b408c8cab19a6146401a81a909aa13ac63a8c9d18b63292096c5f90bf6509446840a980c217e42d385fb0be6169411380a90226143c28e8c86815317e4107403b80c217e42fd803b015204b408c9424825b17e42fd9425023f044c64140a9807617e42fd80d1006a05a204bc11301d100ee08f805d00c217e42d38227015204b46678cc9012e443c6608a5313f200ec5eb83552a5e0094641852f01b60bb2096c5a50232105a04bc5a71992443c1bb8a530692025a08fc0610bf217cc24c952b092d02a6059957880c3169c2d280a88027047c7e385890b0e004ca7b84f700323bea009c12d0026169c2c385a5224e14646638035202a01847dd83c12a4a) (ReplayFast.packedGroup 6 0x99c02e80ef2716122c52d40ef84e2060c4f4892705c6036c077418384e2096c299848b1952547c4a04181814627bc50289d7125e09c4299805d145e060c51e40a38146051e4f78a05044e0164287945c814700ec2e3829b04ce028c4e9853304b632a49d140a38146274404e85330b3a02b602e855b1401028e13381470b3a0e7c02e80a313d2094c2998ca90eb9028e1cf878d0dc209c4171848b231e49ec077933d061a09749c58259077205c43e982fa807715ac2e389fb14e6284403882710ad628dc05185b104020b4c078862714fe02b417194c3015200ec2578283144a06e40fb8223067a08a20bfc2d1088a045a0bcc433001505d612c948682b73b3c278413f8b623b1436686d10aba4802077c5ab01de466a056cfc30ece3b3c0568772827304bc0fb85df19d614ac06f84af293d01ce03993bc80d7022c0ad404f809e102c134404f9e0201ac0b98ef50f0602cc01a801502ea04fc0af8139171e013a09cc4871776559a027c04f01ce04e403585bf0c56574475a84d3124e099c103413f80d616fc0f994d10c964e7c09f4175828e34a40f9813e8227044c8164139809e16fc83e8f85202604e46a394a082d306449f3404f809e05a43159013232505a6027840b1f6d013e02780b102d105ce315919282d3013c209816901ce09aa0b4c04f02d2121475885fd1b6e104c2df94c91fae026a0b4c413029a09aa027c0352c4e16fc112816902e6574420592cd0a46013c1d2417380d6119c1214169806a589c315849d081600d4b13820e82cf01ac00540138026098a03dc01300f503c600980f082b7004c1d4415980263ba2081c0130205055e009927482ab004ca8e415180260c4a0a6c0131e39052e00983148287004caa0413980264ca209ac0131dd504b60099160824f004c850411f8026435a002c0130009045e00985fe81a7004c2cd40cfa7d6295205cd50722590216ade89ec80f3231c1de933e80b302e400580bd2ad20d1402c83892c3a167406780d30ed6021403c8aa10a66574a03cc085017a58741139569068a02e400580cf01a61d9c76787690d9e1aec02c80791f96294a03cc4a92be255a42228e53145e49ec8c78537088e522c86081e907220e5c24c94cd19ba17dc068816510a601e45854085817a5874ab483450172002c06780590712021402e953722362e72069c05d1f86590c2e440cfa346470a05cc0bd00ba2e94b0e85c9017a12a4674805907120acc8c4853703d25874ab48345010a089c3b486cf0172033c7298a5300ba167409a83b707aa54dc5ad8ad2819f0174600874d283d02e63b4870f017a12a402e919119d20e2c02c8389056654840da80b907c64394ab440b98026462427287b0810b01742f585ef0ae2002c2e482b30ed2159c4bf4059817a5874ab4834500ba01642f485ef0ae217243b4856714b5016611380bd0172004ca8384a9232257c402e956906a24d2402c800b0a9658741a285cf0ed21d9c3b887730e1e1c8476787350dce0edc8e18fc515422b740428e3714a604e4517405980261b6c02c918903fa577427240b9817a587402e9569068a167406785cf0ed21dac367870f01a6002c8e181430b624da405c8adc81a758742e787690e1e1b3c254805d2ad20d1436d8059231207a412681ff07c62e949b483f715422b74a668aae8173252c05c8aae819f02f411384a900ba541c8c895f12ad20d4408b8345019e07a4b1440cfac3a173c3b4870f0016470c367805d01a6294c1778a2f1802033ca0f40d38b9e1da438787710e6a1d9c767872101a5045e00986db00b246240fa84e7004e5774aef80cd28f5043621e800a810b01745508a8d102e021456e40d38016470c02e94330fda27cc5048085810a3492008c63d002102f62b580ab817a089c08b80ab023e4cc2055c10500ba049c517888716fa2c746068271021a34943b4876701a6037435d870f0d8a02aca1b93630f0e49345e281a5088e05dc09640ab821a1da460685e90b3a02ac55f86fa825b14dc09691c308ae0d1c155412dabe6002a093c147020a0174093884716022d741718ec9246e1e1c92687670ee605c41dc8ecf0dce4fbc052823505524c4c5a141278c0a01741698127286e04343b487670ee61aec3678ecf0dce07bc18581b904aa088c0f4902f16de02b45f3412780ba04343b487670ee63b3c0558b97015a3122055c0ab0296002a08bc05d017a045c5ae80bd022e2c0405e8117163a017408682e3019d045e02e810d0ece1b143b486bb022e04b40938b9723ea28ba096c10d0ee61d9c7678907015a2432093c05d021a055c3b4411780ba05d2042c44d21f61134a2a918b20ce434417482e70c6e0f5c15080850e023e543548421083e0fb41bf410da1522f02075c0131e7102f605e8127021a045c00182271a4a27340759322824f043408b94e10179045e08b80bd0b8e47a40868a110026000c08681271f861da4367844505a253ecad280d102c604743ac812d0c5e17fa096ca551f861da4390870f0bd211149a889c9156a57e4159800a824f2edc11d94fa822f0394086800303750426009940281cb004c31782cf1da902f608689fa806f12b401b400b81ca28cc05e8d7b001503964fb81e701c903ee29880bb8bd2168c05d40e5941a039453582e30bd2168c05e800b0012446406b81b920a60e241838ae72732)))) (q (q (q (ReplayFast.packedGroup 6 0xb1416185972a09004e1668013026608ac0578117004600cc033803d00c100ce1158133059a095c12a8611216d008e11a824104a9004e02d80730026075c0f3812d0046183c308948b218207f487f80de8047388c16684a900464fa416082bf03f607f4019804509a2026c045807500f5008e13e802300670d441a99442804709f413f8e23059a12a426884a500460af40354023859a055425480451e7a0f82009c5eb002601cc011803303e6000c250930f03e100ce03980230249004e040964900e60b340aa806506fa07442f5802324621d8c37d87790c821b7c00982c105ae01c42f581f32182149c001849f01e203b408480ab26fe00cc09e40ed832e03b40d940138bd648c4166877f0e4a01cc09581fd27d238bc032837d03a2016c08e90ff083e111c311861f2c2217d403a807b074a004c327856e825701941be82cd0a5601c415f408180e6099c9f482cd00b6055431482f101024cda092c51b0355019603281d10bd60b34918877f0e4a108c08e82c3058a165c29480718c1e04b2032c07303a248c402d8ee1088e4cdc03280711f0a0212038c07300e1019691881d1059a3b8422385eb0efe1c94211811d00b6019409282b72692187c2fa803c824b48c403981d1059a055477084470bd61dfc3928423023a037c02d93370df61b7c3b186410ef2008c0f993e905820b5c0968f672182149c001849f01e204240d890b50365042600181f3021202ac85a813c8213479c187847b1d8d03c60cc89f901db06f411140df80b60b340fd80650a46188c17c83851e7a026a011c0730046329c038406186ba009c3088060806717ac0f985bb04b6070c001929301da340c92b8223024a4c84622827b04f20cb401983b50326062429d828c810306bc830407381025024166805d00e502060a58109184e04ac0978139010203c400f93f31ece037a09cd08f0296309c099811d02120aa4391878d027232fc1be853720fe0604517927b03590aa679f80bd04de4acc153c07f277906560fb82c281bf037c47f414b83ee01fc222812d118218c40a5819484af04cc115825685470f941fd42a183c6062c0ec911884bf097c324429d81d60a7414f8129825206d214fc40b01cd0a760758168820f36f40838e16831b063433641c5a7f24a6c1f04185942613fc50840a990a60b8c0544183838a060c2248184848704341268256846f153412182372ab50506314814d021a23f402d814105ea187a113c37b044d0a6e1bc8226850f0d64113428386b6089a140c357044d09de1a3822684d30d2c113426386be089a130c41908ed096620c83f2828310640a0400b886a002a12bc4370015095621c800a849b0e2c0054243871a002a120c38f001504de09b800a846f11a400541338266002a11ac3ef001508ce1f8800a845710fc00540cb8876002a05ac0990169018e03180ca845314c4548404980920aaa111c59f0f6908862d08992832b544c0ca421d813252520abc1572c110856a83829e842717b481140238a8e170c011420f81b63da2104ca3114ce081e1718a0a840b38542ee8e18840738e44ee41f183e23c420ffc2cb08b9000e0018a7c8253000c09441f9800611fa0f9c003150107c6001911483db000c57a41e780062bba0f1c00303d9076e00195d683b3000c5b841d7800622f20e8c00325f107160018c588387000c42541b780062f6a0dac003127d06ce0018b208363000c5bf41ad80062e6a0d4c00314ed06960018a828337000c56d419980062bb20cbc003158506460018af08317000c60741858006317a0c1c00318dd06060018c4c828f000c5ea4145800626220a1c003145104fe0018a64827b000c54b40ef8006279a05ec00313fd02b60018a3a8157000c50a40a38006296204bc0d924e502161a882a681030aec9444061a63e002a02ec035202a051202cd20f1f7a0cea01dd20f1f7a2a6a01bc4410285000e02e800300b206e49294003806e00ecb2f80bd007600dc001800b089a51bcade403b8006486429983f513b900de2b580370076289402e8a5514fe4af493192191276034409e96068077089c01b803b000601848548771010224cc9258934810300dc01d8061044e4af40018557149d018602e8061128100ee02e89990712000c02e82270a1e0edc2e789db13d21dc492589dc806f15ac4fd8037125201744f9899907122744299803a806f27b401b89f480773f140cb8996806f000c02e80411401000e0428037000600ec4cc809713d602044e840978006592c11380590a1e06e414194fb0d86579450b4085806e0394042803b006e000c2b5859d13f229cc5078939144629e41cf878d14a608ccae980db0aaa5692042c0370ad604241c48a72807700ec01b856b01ca29cc3fc829e807700dc2b5803b01560b24662403b806e000c2b5859d13f229cc4f08a0f14f216c42f483992b1100de0a380a300760e2401d8037125224ac1cf878d00ba02b44a04037814600ec2e3829b00ba00dc5008061a57a296a01bc56b0b5600dc4f58085140601846ba8096810b15ac3fe829e806f0804171926701de27f401b80010ec23b4429b813f010903be1cf848b0f1a49ec2ac8008815b0024245855924f5028e0c080a3007612a42e3829b04ce02b44f589d31256096c2998ca91412036c6e584fd08c502b62ce80ef13a2027429980ac81df) (ReplayFast.packedGroup 6 0x17b40518533014e019c0568003009e4d1405a80b307c102b6001808f0b7e01c401e8ad3015712a406d80c71b59019e001809f01ee4d1431682cf0396474c17a9031045a023c9a2807100ce050483140a780063acc27e809f011e03dc2f680a30a6645ac9a2862d2bd2029c05582cf0396474c818823705ea5192055c03d0e6e2b62053c003013e023c07b8eb309fa00f42f680a30a6609cc053803d13b633e45838072814f027c04780f72bd2019a047d34500e2023c05e80a703c2261a053c003014e023c05e809f009e01c42f681e1015614cc4a7806702ae02b44e540bd80e224ca047c0711266000c75984fd013e029c07b80bd0bda028c299916b00e200f4064895100ce11240478b0727250326001809f014e03dc9a280ad00e60d140868d1d2ad209346c440bda68a01c449640ab8006027c75984fd01ee028e00185bf007a168c05140a780e224d204fc003009e4d14511803d00e2294c49c80db28c61b0438983f907ca297a038cd7b000500f60018d7b00790106001862d026900f6001809f007a01c45558041009e055c0534041800600f404f80410cf227ea020c03d013e01c45a18b5d01ca27e407b804122222d6c16b964080e30324001403d800600f405580bd019a0bbc94a89f9021a03745a3807114c5037607b80ad26ae258c5b0812116b60f7458940cd817a00f404f8b4316b22d7404980e513f102f600180e7009e103c14b934513f200f403380ab01ee02f44b18a632bd22c4a05ec003009e27e403389f5015b03dc22485b904c6459ca3840ab800600f404f80e712ba2ccc59b8b3905de4a544fc840f021a03dc049829726ae2cf49a294f2807b27cc055803d015a2742057c7810ab21cb201ec003009e00f2056c5a10006039c027840f052e4d144fc80ad088e11f439a839d13d902b60018eb309fa4d142df862d0c3614dc299965322ad029e00180e7009e103c14b8eb309fa4d144fc85bf15262c4429980f7014d02ae2d08a0113fa27d44e885330bd20f944208f63053a27e2049c453012501065a1896100822c4204fc0030b3e027c46a8297053e27e40e780f70a62078459980ab1d66360c59e8ab7167102ae0018b3301ee039c2e98959167a4d1458580a78bda028e8ab95fb0f01027e0e7809f01aa27ca04fc00301ce04142078003009e27cc1148a00812f073c4fd409381ee2aca048c13328f9022e086929480eb000c2e0851106664692038c0f71571016e49d8a3714e6284453f92b513f5006e36b815a802702547b84003817a028c09f80750352024400186290026168c045801b023e043408781b4803701c4009801b00b502461f280130116024485981b480eb024c001829d00e2022c03a8167028e06dc2f590d2812706942f48003053a022c9bb80aa80e3004c2f6808b04e601c2009c003002618a40bf40138026027c0d28003053a168c04580a30352050c04b8093027d027e0f1808b03f100ce2d185f10d863ef498180328007027c00181b4813f02f4051808b00db036c18d80db00d715ec2be915c80cb0934296405781aa01aa019c16f0ec605846348211042e037411c809f00da0bac36c86488007004c05e808b000600cc0c08a2f001206b2022c24d048609542ca85008067022c05e8143000600cc05581d9008a168c00482a1032101162d181b1031616dc05380651a8500ce00181d9028617b405e85a3011600cc0d8818b0b6e015c6a186d70a6e14e481795a303e500ce00181d902862c2405e4003828602f40458045145e06b416c8ee70336096c7a4931703d2000ca458537006501160568143015e0f9c05e808b0156168c2f685f10d861de47d986fb0dbe0b649818ec510a605d488c802f03d21e24a738044815f02f42d1808b028617b42f886c30ef23ecc05582d904264c0c76288531dde3e2c9af83270341029e2db85ed0ef2350c7d985372b46533204dc24d095e41c4296853703d22c32049cc7f041902462f481a48103036c151405ba912050a011c4a9246a04341268023218214b404080270466033409b817901a644ac02d9092811f14c447d8fbd01ba1ae43608f4b0e261cd405391c28117075c298800303da085405e8389028606d403d80a280e73cac37b8072810f0934ab64085944601ee03d8293021902061a8821f010901de22084a9246a093410e90c10a5a07d40118077207a08d40134077888208cc09b8179188201dc895407b895248d4a3182930d7209347d9852d03d207d4846811d0047008c12a8233004d01d62208627023d01ce13180bf053501c60948f5680d7073c2bf4067821a053201ec0f713f100ce8ef8d751cb5006e0a280db028d004e01e853300ce03ac222801b002600cc051811d0306338a033c0ad007a14cc055807303b6028c2d0855b00260692032c53903e5018612d826c808b4dfc0f9403d80e603ba019c13300c1006e00982cd015e0184019803d0b1a07cc00d8065058205442c68013208e38ac0c185c5008a0f642088e96808b19d40138103066e0112032c58d03e617ac0398013208e09bc2cb9349008a0d141a8930f0006079c25081d10cb900ce00980611c560b340b1816500ea004c82380330136412c085818680c3004c115806100ce021c04780910126007c12b80eb287d0186166822b015e008c0308233007a009a030c22b049a0952019c2cd03f6)) (q (ReplayFast.packedGroup 6 0xdbc7438001009600540888115006a01746de8dad1aa2028470b8e6d016e00a40b68231010a0124140828704c902167488033022236f470b816d022a36b401a8d510052053c015803900d201d40008015033a071c100907720da074c0458a6280930a341418048806301a4000804b005600cc74890270a8a0724742836904023a1c1958111022a00d401c8dbd1b5a354470b81cd016e00c483a819d04bd01a6001802b00663a440d3840b03be3e5c04a809904a23d4423a808480bb00dc02e82668057000c01590530126027c4fa8a4f2ad238341a28a1f19ee01a449a409f800600ac82980331d22102c0458a5314ea098c0398e87068a093a045c0370126022c4fe8a3914ae47041c4893c8127000c01b80331d22102c1338e6d17ee4e0404589e504b628e2045c00304c6024c74394eb001500ae0018e3300663a44205802b1392022c4fa8a61037a2772045ccb3196a022c22396070f01022e0018cb3196a3a4c229800b0b7e1894759861b09fa14dcb039156805738cc0198e91196a0054100805d1cda00d46a882250056044408a8dbd1b5a385c05b814f20ee46bc32682490cc619a434a869d0002038498c819f29de0a2c14783e52b62070202ec05d1aa200dc00180331d22102c80784130026091412380859d2a002a02ec201006e3a440198111022a47bc7e68dbd1b5a385c1228db520ed014e02e81c88067001c00ac105205a014c02a8dad002a022407e81068017296c5338a010016036c96a8a168017299c01b8941010a0f94019808b0bd62664099809f196e430c2cc800a813f00dc0e4823b04a6099c64c408b94fe14c406a913a806700dc1f28941010a28f450085a3071227a412982670a6606fc003808b227617c488c83450dce0c4457f8032811717ac4cc8ca9195a0b340999094810b02142228940810b00dc045808514f2280451e818f14ce3d7c91f408b94ce021453c8449021902165008a1714b6021400180371402168c50b862b147a04b45158ee713d2094c2998037142e28f4a728a2a810b250406d94770d821c4c7ba8a6680e308540424041800653ac13182051c3500f65278041007a00dc5178a5326f62822033c00304e2063c90786bd0d820b5c39a8100807b00dc001804114a6296c517818f01ee00f47b7938b14120b5c16c928f1b8e2872020c003009e296c4f98a090082000c01b8a2f0c5629541908a571e2a03049c581491439010601b8a2f01f6282201ec0f7236500de001862d006e00f41688ee2807b027c0388067007a28244998323149d00de0018037052e022c0b4807114aa14c401e862d025a010450e80a31009022e0018071006e29542988a09052e001c0338a53007a18b49398a1d27620634096893280cf000c14e804f00e200f431680e500ce32f4164897f01160daa033c0e500cd028e067803c80cf072414e8071007a276c52a81bd00cd01c601e80710146036404f40a38afa15ec8ae803c813f000c01b8297000d01c60018037052e00f403880d9000d01c60388533013e274c0018037052e00f432b810d1f52347204fc0030a6200f494a809f0cae043204fc037007a043447d879b0e2a1b0c142828904de06e404f8b6f1972423a04fc003006e039c2ee9190811714cc0018037052e00f4101827113a501c618d803c80cf073c00180e7006e17740898da0806f01c4033816900ce01c4074803700331944a54805500a636a46d6808d0032054c1b88daa80cf000c01b806700e200f42d1829f013e297c531893514ce293c06d80bf01ee254c59585330116277204fc03700ce028c05580a3006e019c038803d014e3dd491f809f12822adc49e40a7814602b42de803700ce01c401e870d0e2a1c5c3619477128224f4229826328e1028e00180ad053e00f405180a6815b000c14f8a0f141600dc0338071007a282450b8a13125609d422982631e8a48fa055ca570126296a053d2d514a500de033803d0b4600dc29880a701ee078452d8959149d029e00180370a62019c05180a7133202b40018071007a029c05180371b0613f403380bd01aa02d405540bd814600dc05e80e514a502f6001807101d245ac01e81c927d6367a05ac03d01aa33dc1148a2a814f00dc0338071007a029c4a08a5b142e035496e40a78006028c01b85310bd2029c056c29f14be434c52940a7800617a405180370a62360c27e8071007a001c05380d51c2602ae8cb892701ca24e2053c003000e01c407482c9014618b47d293b11afd00de001916b007a29540538a73053e2984003915b006e2892053c003007a01c48b5893b14aa036c0338a7f0bd211e40dd8a612c0e434a051c29d00e2428c01e409f853a00f407b90a2811f000c2df84c52775019e0018067011e4d147598517155a0e02047c09f014603dc04740a38006013c94a839b10ce02d2047c00300ce00f4047809f1d6613f403880e7196a028c2988a5501b602aa033c09f268a03dc03380a7039602d40479345007a02b406d8a1c816b000c16791d305ea18b41169030815b000c03880e7015736b408a80e8814f000c033809f01ee00f40478eb309fa4d142df8071014e32d4051853301562aba053c00300ce027c07b916b007a023c75984fd268a16fc03882db014e028c50e8a2701b612a40638a1f04c63202053c067268a14cc4ea40678006027c07b8eb309fa) (ReplayFast.packedGroup 6 0x46444958009014614c40dd91d8810b022404780fd00b7036c02d808525aa043a02dc0db00b64ad4505408f805602242f49191026227ea046c0f11d510226000800a80ff001c2a2800122f601fc1ef907906ba029c25a4079ab3245b40184011833e0042035c06b0635000609e8001000d01d6001808f07c1019622b8a6280c714e429b8a13022213ea027c5391425012697382cb03ee32fc053906e8003046400040418242000201ec113000100d606b8000805300f44a5402584560562010cd11035100662b186fa802b096c4e84013a186423c0fb91fb02fa4bd2003c0a90001001649582e301f9000600080ff0025000600280190002001c52989f9141e03743fc801514e614c40e780bb01aa29e4105818b13c1005625380e5036a0e24688803500ea0c5c83e81dd004d001600c81110002001c07b8445002a086c014813f00f2001427a854920690016088824903be00140108025096609640324035836a3e3403a4029800200640038013017a04b4072959901ee005410d81352c0e0074027804901a200d47ac80408033004c00c80070002045401a8cdd02be00a405880b3025a06444058d21028239fc00a80f702e639a2014d069006a00a404c8041a8464722014c3e11cf9006600380188003024c0038001010a297c4fa8935141603dca3b917523390006049800707ca00044fc8a0f25a624e2000c007037e03dc00a818116760004005905f08a62d6c4ac85591ce1000601480f70126047c0bf800101b227f48e0893c800300a408f817f01420004025800702ce04fc27e80f7002a060404981bf04c601cc0208e6b1b7632c413b8269035605b411880a5015e03d40e984510519016e0c7820e80ab54044f540298126015402780db126a00a449d405581260124027c9f513f600a61f280288093012450892d514c1012606a85311d0500662078012800f004c0948007002604a402480e90032013c6bf811702fe000c02a805b0116018c6d480d51421018e0018117204e367c11f81490311016e079808505c6002a02ac04f002604a402480e90006369c0a68054809f004c094804902d100660098129009205a40098129009203a400c4049802604a4a5480350ca239f2022c2070109004e0098049008a121c02d8182808b013c06f804500c639bc044826313ca096c06c4089809e06ca031c04f0092037c02294cb00c606cc735406380920114a658e8b038a074202dc049090e0682024c0490025014e8348152809f01140a78035009e004c08b8137019e145c2c782b9033a032cb138f9f2026022404682610929013e027901520d6033c092858f08a9011608880cf022e004e0098111019e17d402280532bb63e4400a405380260444067804f831a02c480a8035032d011602280b102b50116009812f09d6000408880cf0bee061c26a8e6f006a014c6a98c5b1c69004e0a7804f1d2e424c00981cb01da4fec0a79093002638ac031810d0089013e0a7804f14c6002c2298a74809f073402791271d11013e05f8e99039a053c0aa8e6f2262000402d81d109ba06b40ec81d7009e06bc4808e8083b30ffc22989f9141e03749ef878d234106b60d984530359016e0a7800b039a053c0aa8e6f04c606cc02d81d7021a049a0ebc14f01e205bc74041d1829e002a0e6ce9b029e14e400541c5888e115c06581c48397004c86f41b18006288c4f080dd0bda030a00ec101141228740d894e4802f009400e801706b9054e7508ea702a63a7a0e2c117092d070e010801d002e19d40fe8528837f16842d1802a80b7113452f4037806e016a0dec0370389013e01b82088007013c00140c38186000a0dbc037063a000a037c06f000506d68298002836700dc5fb41b1806e4e2a0d7c0370b0106b601b9380835700dc23841a986c2000a0d2c461000506862518002833b123c001419b800600dc203409d806e02720cccbe90005065e01b8c3a832700dc5ba4191806e40aa0c6c03717c9062e58c8002831300dc98641878bca000a0c1cbe30005060601b95c082ff1784001405f806e017a0bcc03708e505d601b929a82e700dc5b6416f806e2dda0b3d4eb0005059601b8fec82c700dc48d4161806e50da0adc0372001055e01b92f282ab00dca4f4151a94a000a0a7cf010005007e01b801e829b00dc9fc414b806e50820a3d419000505169668002828746940014141a51e000a09fceb3000504f68a3800282733d4400141378bce000a097cf05000504ae01b82d48253102c00141259e06000a090c5d90005047e3128002822f18ac00141138baa000a088c5c10005043e01b8a04821700dc4b54109806e28da083c0370fcd040e01b8856820300dc51740fd806e24ba07dc037128d03c601b82fc81df00dc60340ed806e09aa075c037163d039e01b8c0a81cb144400140e1806e2df206fc03704cd037601b8a3481b300dc51c40d78bba000a067c5e30005033601b8a88819300dc4eb40bd8bae000a05ac03716c502b601b8a18815700dc5e140a9806e0a62053c0371a5d028e06b95c881430794001409f8b6e02a2049c03d1265022e01e896e80bb00cc02e911113e9021601b8a3080d300dc10c405d93f200dc00180150532102c024c173000500ce4f582e3006300dc4f7402b807a2572014c0d50a622a1a00ac02b002a02347cf401580663a44034803100ea))) (q (q (ReplayFast.packedGroup 6 0x6640564027806217bc00d8028803f004c08380310202001400f85ef004314c4014810900f60854056401f820201b4018401380060014000803509fa004c00f89f9241e1afc320818b1272008401180270ad215e429b806f036e29ca011c7f914a614c40388a728043000c00f89f90026001401085310aca29cc10a940b144500860018a5300da27e200fc013000a0004020818b003e24a40c7802101ee4672010c7390dce0c3416b82d902ba27b200fc013000a0004138920f0d7e1b04320873501ee007c0c7937d0316000427e8141028a14dc2b48531127612a410a92350322014200fc041007a1af49b88480803317ac012401380020104002959901be004c00189e113a2019c4938019241e1ae47d9812d13aa201476296070aca07a4254852d06fa093499989dc80332744a05812d13a9004e01a84fd00310016000803509fa001406f80132b32043c4e98019a70a030a009c00b0bd2001400084fd002604044ed85332b3227cc37d85f1045e1d4c35983ad14a9004e0058005000216842f484fd021e27ac4e98013188a039402740058032001200dc13501f9006600080350bd215e42f6800b13d6280c03782151421001600289ea802f03547894005800213f4002800b14121f7c009818b042a24ac03d8a02800b000427e80050027593c5084005871200040728601021e284c49580c1018a280a000c0890bd200140dc801b002e00040138531002600845084013811217a400281b9003600040138531002e028c01081088003005c01180130036022400281b90bd2001c000801f014600a401085452cc20062014c5a3019233c4907401f80460b3400d85a3011200140dc85e9021e007c4e985332a5a018200fc023059a000400f8017000a008403f4019837216dc051810100320372013c0930b4617c463486c3241e015200bc023000a000401380c50952414483e93af2a5a0c5ca4b8fe703862bac48083c7012a005c16394b9010d009e0118005000207248fd81f70092055490581ff007e578448085de80330b2c00c8133023a113493c91448047006c2d18089000a06e42f480230be22014361920f1405008e01480130036022400281b90a62008c0f780370d72009c2db827101463b3c07780ab28aa026a011c02b0712008a01bc531005600a4011801b01c22c245b7402b8052006c0448005037217a40e4907d1a0a00ac299803b0d72009c7678111094e0c5c0e381a7096214dc9e186068057168c2f888050d86483c01d9119016900a60b28088804702240b280890bd2006c2d180050372016436185f10a661b043898027022200ac0e48023005254b4253814301b6034c1a292be805700140dc801b00b2009c04485e90026168c36185f102361ae4767800101e200ac30385370aaa156473a806929d100ae2bb85b7011600ac070810b016a040c03d402b83561af2013c6b91d9e0224894800101e2009c5428606804f1ae47678089225217a400d85a30d8617c435d86df0236001429b85550ab239d418580692916039a009c01b011200140dc80070002069408885a9004e00dc22180cb002600ac02c86b91d9e3d748948064802700dc0138007034a164c0028001018a004a01bc027000e045c00d8089000a06e40008151024e06942d481290056045c02c86b91d9e512c7ae402b834a163c2f4814b02de054402c81630d821b0c389811b010249a40b04027800a00ac0138117039204ac65e4027800e00140d281c90b1e110c0948117004d00ae0158005000e07240d2811100723f9c0008175203e522a015c005000e06947c280391fce07242c78129022e4d6c2fe8027aafa132a011c0fb0146251200dc037000e006c4fc81a5022200140dc8089004627ec7d689fc804700c4003801b13f204a404481a5022227cc4f58afb0002001401185370c0e1e4437380b9061627d400a81c502a2031449489ed22de01da011d051008e47e408b948b218207a414a8fe703ee0df486c9587028e03c40d180cb01d6258c58983e7085d006e00d9051068a001405c8027288e00dc23c80890712008c015883b13d5009e01b80890bd201e200dc089004e00140dc85e9012e27ec298805702363df4788810100362c2a013c0050a8a072423c808900020b2c07b805d037a06040ca82b5211d00667948019008600fc0af4019803e009c0718cf2800b00140e79191010a016c0448045000a17a4555818514f644a478a80190f15021602d8089008a00142f48765155644640448a1113f629544f1809f01b605e449d405ba3220422022c089008a073c0024045a322023201bc033011100160028007006e06942c78111011227cc4f5803113fa46843c584cd0e7a27ec06a90fc800b001c01b81a50b26044404485e92322016c16b8165008a021429c808d0a62023c1f28221012242cc002408f82020b8c504408d82120b8c508408594260b8c06c405b800e00dc09481170002016c0a4808c80b7001c01b84412322168c0d285a90252045c0449607185900de01b808900b6037c04291910bd2023c1718078811f055c066809d1c61021604291912c0d02162d1805b0112574c0048f3f241e46440ab405b811217a48c8803701be08fc71881930a6253e44f5403782f2016c0008089141e24e452989f901b617a49bb8531232200da02dc093011e0004044805b010a) (ReplayFast.packedGroup 5 0x448ab80f7031624e200ac3890125004e00281b900020104009809314120b4c00a807d256e287200ac0190125004e00281b900020104036801300fa0042009c00100da010409a8057127500462f585ed004a24b2006c007000a06e40008041020200340088107020214c4084801b00f601f4056401180da006a006c00301ba0404acc800109fa032429980f700d6036c07e800d001f455c3c08537088e0512006c5ed00550026020803d09fa04e430f8537088e1d6a003d599000a0004020800b0bd2001c080810f04e216dc00481570192039429980d92a3e03f4306932d02c90026005810f04e204042f480050372000400481090a62547c00f4009821e039406c80091c1a0592004c5390b6e0404303878b0d7651dc1c480fc800f002c00380050002010427e80091412003400780111422039450985b30a7244a43a8878b13a61aec062813500aa0132008ca09001617a4acc84fd0a62018c6a1857301aa2fb2007c00b0bd256640dc84fd02ca0c240078063142214c43ab400f801617a427e80e5142614e47068c4513a500360008005000e002400581b909fa003450985391ef61b8c0b2805f13a500360008005000e0024504800b0bd256640dc80e5142208fc29880d5066224ac7c582a702c9002600585e9020a566427e82710b6e0b8c004830d10b63dec32986df0dc21b7402586bb0d921be47678853218e49ec0178177016e14fc008800f0802100c31d832f044d002617182710bd2041427e9119001214c40068013002a2ef4796855920a9005629882e3033e00542ac823d06161a6c36f86930d7607040178852802b05c417185b70c0e4cac3c5878d054a53bc35d86c908b21a7c429802d218d004e171853909c644a4025819f0f161e3435d86c90e7e214c863802f016e07040bd8691024626ba006c53105c609c48c0874b052237242ac878b0f1a012c0cf816d0d761cfc429802f016e07040bd86910cca1a6407c812329d90016002801300160084051800d000a004c0058021000213f400a89fb01ca27f41e280c513a100564f9800d000a004c005802105c6000427e85311f5a27f406a84c70e761d1476786e708360054185400d8026002c2f4800109fa27cc006801713f500364f687d72b320014009800b00420b8c2f48001008200f427e80e513fa14e41e284e322523dec78a808313a2074c0ea878b04ba04740b586cf0df63b142b281e90d4a017425481351cf640dc0f5800d018e24a41c98d0e804300c408381010026002c2f4800504e2009c010951e804f004c00585e9000a00a400fc0010082006a009c00500020104009801f01fa009c01888050057)) (q (ReplayFast.packedGroup 3 0x32b40614007800e00240078001001a066c28b400d800200140dc800700060034004800f002a039429887fd0316004400b8013125601ec03e8a02802f008c49c401390a61b0439a80f725aa467449a4011800606e406d8939127a03dcab4834500e624d2007c533000600140dc80012c0e276c4f080e52ad203dc4f2834500e62772004c00d000e5664002800100225664009803509fa005c0cc81b101ee00240c88075001d005e00181b9002e24e419883452ad2272200bc4fd01ee002403582d701b64efc49340138126066400e400f9996003a008c013000200140dc8003002a010427e807d2ad206dc1a285370662) (q (ReplayFast.packedGroup 2 0x567403e89ec801b000400389f309fa00344fd80d50451003630080070012274400281b90066003400080e5006a39fc893813b095255a41258052801b001c00080e513fa14e400489d10c0200cc01a8eab018a03c2004c0070062566400082010a66027406f80090016156c4f54009813a00c4acc803509fa) (ReplayFast.packedGroup 1 0x281b90002001c4f9800913a20034005800313f2003c4fd80e501ee27f4008807313e900461a29568801f27ac00189f900625664298818b1252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28945 : (runProg 6 (evenMask 217) (s28945,get4 s28945 0) p28945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h68 h80 h84 h90 h91 h100 h102 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4172 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1076,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1076,Z1076⟩,⟨Z2202,(R Z5624 u107 107),Z2202,Z2202⟩,⟨Z3211,Z7389,Z3211,Z3211⟩⟩,⟨⟨Z294,(R Z4435 u107 107),Z294,Z294⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5185 u20 20) u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6143,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3455,(R (R Z7737 u28 28) u44 44),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z544 u67 67) u91 91) u107 107),(R (R Z4803 u91 91) u106 106),(R (R (R Z544 u67 67) u91 91) u107 107),(R (R (R Z544 u67 67) u91 91) u107 107)⟩,⟨Z1603,(R (R Z5321 u90 90) u91 91),Z1603,Z1603⟩,⟨Z2668,Z6916,Z2668,Z2668⟩,Z3670⟩,⟨⟨(R u71 Z748 71),(R Z4967 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1897 u53 53),(R Z5442 u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2946 57),(R Z7049 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4224,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R (R Z5107 u20 20) u84 84),Z1119,Z1119⟩,⟨(R Z2319 u46 46),(R Z5681 u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3261 u125 125),(R Z7482 u80 80),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4591 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,(R (R Z5212 u91 91) u106 106),Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6410 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7778 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z609,(R Z4871 u107 107),Z609,Z609⟩,⟨Z1654,(R Z5350 u90 90),Z1654,Z1654⟩,⟨(R u117 Z2758 117),(R (R Z6936 u28 28) u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3735⟩,⟨⟨(R u1 Z817 1),(R Z4997 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5475 u91 91) u107 107),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7093,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4281 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5766 u106 106),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3335,(R Z7589 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),Z4704,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),Z5242,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2579,(R Z6614 u44 44),Z2579,Z2579⟩,Z3569⟩,⟨⟨Z649,(R (R Z4920 u20 20) u84 84),Z649,Z649⟩,⟨(R u65 Z1703 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2842,Z6976,Z2842,Z2842⟩,Z3780⟩,⟨⟨(R Z887 u20 20),Z5034,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2013 71),Z5514,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z7288 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4339 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1210,Z1210⟩,⟨Z2430,Z5817,Z2430,Z2430⟩,⟨Z3412,(R Z7650 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z462,(R (R (R Z4759 u20 20) u84 84) u107 107),Z462,Z462⟩,⟨Z1559,(R Z5279 u107 107),Z1559,Z1559⟩,⟨Z2634,Z6888,Z2634,Z2634⟩,Z3616⟩,⟨⟨(R Z700 u80 80),(R Z4946 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1779,(R Z5411 u90 90),Z1779,Z1779⟩,⟨(R u56 Z2890 56),Z7016,(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3837⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5066 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5564,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3119,Z7337,Z3119,Z3119⟩,(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4191 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1083,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1083,Z1083⟩,⟨(R Z2213 u44 44),Z5637,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3234 u64 64),Z7396,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4447,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5195 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2485,(R Z6195 u28 28),Z2485,Z2485⟩,⟨Z3470,(R (R Z7750 u28 28) u44 44),Z3470,Z3470⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4808 u91 91),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1614,(R (R Z5328 u90 90) u100 100),Z1614,Z1614⟩,⟨(R u56 Z2677 56),Z6921,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3692⟩,⟨⟨Z768,Z4977,Z768,Z768⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5447 u91 91) u100 100),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2951 121),Z7059,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1127 u118 118),(R (R Z5113 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2325,(R Z5688 u100 100),Z2325,Z2325⟩,⟨(R u126 Z3294 126),(R Z7491 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4615 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1470 u30 30),(R Z5220 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6495 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3522,(R Z7792 u44 44),Z3522,Z3522⟩⟩,⟨⟨Z626,(R (R (R Z4905 u20 20) u84 84) u90 90),Z626,Z626⟩,⟨(R Z1658 u80 80),(R (R Z5355 u90 90) u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6942 u44 44) u80 80),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3753⟩,⟨⟨(R u65 Z843 65),(R Z5015 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z5482 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R Z7129 u28 28),Z3018,Z3018⟩,Z4023⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2402,(R Z5778 u106 106),Z2402,Z2402⟩,⟨Z3372,(R (R Z7593 u28 28) u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),Z4743,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),(R (R Z5249 u100 100) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2602,(R Z6674 u44 44),Z2602,Z2602⟩,Z3575⟩,⟨⟨Z653,(R Z4925 u100 100),Z653,Z653⟩,⟨Z1726,(R Z5390 u90 90),Z1726,Z1726⟩,⟨(R u117 Z2863 117),Z6986,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3787⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5041,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z5526 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7298 u80 80),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,Z4091⟩⟩,⟨⟨⟨Z247,(R Z4367 u91 91),Z247,Z247⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5165 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2441,Z5827,Z2441,Z2441⟩,⟨Z3425,(R Z7688 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4763 u20 20) u84 84),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1572,Z5290,Z1572,Z1572⟩,⟨Z2645,Z6892,Z2645,Z2645⟩,Z3620⟩,⟨⟨(R Z704 u80 80),(R Z4952 u91 91),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R Z5422 u91 91) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7021,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3859⟩,⟨⟨Z1023,(R (R Z5072 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5586,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7347,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R (R Z4143 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4197,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2291 u106 106) u107 107),(R (R (R Z5663 u100 100) u106 106) u107 107),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3247,(R Z7442 u80 80),Z3247,Z3247⟩⟩,⟨⟨(R u71 Z325 71),(R Z4511 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z5201 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2497,(R (R Z6310 u28 28) u80 80),Z2497,Z2497⟩,⟨Z3488,(R (R Z7759 u28 28) u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4840 u100 100) u107 107),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5334 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2694,Z6926,Z2694,Z2694⟩,Z3710⟩,⟨⟨Z777,Z4985,Z777,Z777⟩,⟨(R u102 Z1951 102),(R (R Z5453 u91 91) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2956 121),(R Z7070 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4259 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,(R (R Z5753 u106 106) u107 107),Z2339,Z2339⟩,⟨(R Z3315 u120 120),Z7520,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4644,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1475,Z5227,Z1475,Z1475⟩,⟨(R u121 Z2547 121),(R Z6543 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,Z7830,Z3531,Z3531⟩⟩,⟨⟨Z632,(R (R (R Z4909 u20 20) u84 84) u100 100),Z632,Z632⟩,⟨(R u1 Z1672 1),(R (R Z5361 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6959,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3759⟩,⟨⟨(R u65 Z851 65),(R Z5021 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),(R Z5493 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R Z7135 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4056⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R Z4315 u91 91),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2406,(R Z5790 u107 107),Z2406,Z2406⟩,⟨Z3378,Z7598,Z3378,Z3378⟩⟩,⟨⟨Z440,Z4750,Z440,Z440⟩,⟨(R u126 Z1542 126),(R Z5253 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2611 u118 118),(R Z6691 u44 44),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3593⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4932,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u102 Z1744 102),(R Z5396 u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2869,(R Z6996 u28 28),Z2869,Z2869⟩,Z3826⟩,⟨⟨Z917,(R (R (R Z5057 u20 20) u84 84) u90 90),Z917,Z917⟩,⟨(R u56 Z2036 56),(R Z5545 u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3103,Z7308,Z3103,Z3103⟩,Z4119⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4384 u106 106),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u57 Z1239 57),(R (R Z5171 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2450 u107 107),(R Z5915 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3441,(R Z7694 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z493,Z4778,Z493,Z493⟩,⟨Z1583,Z5312,Z1583,Z1583⟩,⟨Z2660,Z6896,Z2660,Z2660⟩,Z3641⟩,⟨⟨(R u7 Z714 7),(R (R Z4957 u91 91) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5429 u91 91),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u57 Z2938 57),Z7028,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3863⟩,⟨⟨(R u117 Z1053 117),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2128 121),(R Z5592 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7357 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4215 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R (R Z5102 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2295,(R (R Z5667 u100 100) u106 106),Z2295,Z2295⟩,⟨Z3257,(R (R Z7470 u44 44) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z332 71),(R Z4567 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5207 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2504 u80 80),Z6359,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3498,(R (R Z7764 u28 28) u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z592 68),(R Z4863 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1639,(R (R Z5342 u90 90) u106 106),Z1639,Z1639⟩,⟨(R (R Z2716 u84 84) u100 100),Z6930,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3718⟩,⟨⟨Z782,(R (R Z4993 u100 100) u107 107),Z782,Z782⟩,⟨(R u102 Z1959 102),(R (R Z5468 u91 91) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2963 121),(R Z7077 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z3983⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4275 u90 90) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1143 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2346 u125 125),(R (R Z5759 u106 106) u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3323,(R Z7562 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z392 1),Z4671,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨Z2560,(R Z6559 u28 28),Z2560,Z2560⟩,⟨Z3563,Z7848,Z3563,Z3563⟩⟩,⟨⟨Z641,(R (R Z4914 u20 20) u84 84),Z641,Z641⟩,⟨(R u65 Z1695 65),(R (R Z5377 u90 90) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2830 56),Z6968,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3764⟩,⟨⟨Z864,(R Z5028 u107 107),Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z5508 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z7217 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4331 u91 91) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2418,(R Z5800 u107 107),Z2418,Z2418⟩,⟨Z3385,Z7626,Z3385,Z3385⟩⟩,⟨⟨Z456,(R (R Z4754 u20 20) u84 84),Z456,Z456⟩,⟨Z1554,(R Z5272 u106 106),Z1554,Z1554⟩,⟨Z2620,Z6710,Z2620,Z2620⟩,Z3606⟩,⟨⟨Z683,(R Z4939 u90 90),Z683,Z683⟩,⟨Z1767,(R Z5403 u90 90),Z1767,Z1767⟩,⟨(R u56 Z2882 56),Z7003,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3830⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u56 Z2050 56),(R Z5553 u107 107),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3115,Z7326,Z3115,Z3115⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z290,Z4415,Z290,Z290⟩,⟨(R u57 Z1250 57),(R (R Z5177 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2454,Z6099,Z2454,Z2454⟩,⟨Z3449,(R Z7723 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z515,(R Z4794 u90 90),Z515,Z515⟩,⟨Z1595,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1595,Z1595⟩,⟨Z2664,Z6900,Z2664,Z2664⟩,Z3654⟩,⟨⟨(R u7 Z725 7),(R Z4961 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1839 u44 44),(R Z5435 u91 91),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z2942 57),Z7036,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3873⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5611 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3205 126),(R Z7379 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4183 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1077,Z1077⟩,⟨Z2207,Z5626,Z2207,Z2207⟩,⟨Z3231,Z7390,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z309 7),Z4439,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5192 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6154 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3456,(R Z7740 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z4804 u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1604 u91 91),(R (R Z5325 u90 90) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u56 Z2671 56),Z6918,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3689⟩,⟨⟨(R u71 Z749 71),Z4971,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1899 102),(R (R (R Z5444 u91 91) u100 100) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2947 57),Z7055,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u118 118),(R (R Z5108 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2320 u46 46),(R Z5682 u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3263 u125 125),(R (R Z7484 u44 44) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4592 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,(R (R Z5213 u91 91) u107 107),Z1461,Z1461⟩,⟨(R u57 Z2521 57),(R Z6411 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3517,Z7780,Z3517,Z3517⟩⟩,⟨⟨Z620,Z4877,Z620,Z620⟩,⟨(R Z1655 u80 80),(R Z5351 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u117 Z2761 117),(R Z6937 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3737⟩,⟨⟨(R u1 Z823 1),(R Z5000 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z5479 u91 91) u107 107),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4283 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2390 126),(R Z5767 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3337,(R Z7590 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4733 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),Z5245,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2581,Z6622,Z2581,Z2581⟩,Z3570⟩,⟨⟨Z650,(R Z4921 u90 90),Z650,Z650⟩,⟨(R u65 Z1704 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2843,(R Z6978 u44 44),Z2843,Z2843⟩,Z3782⟩,⟨⟨Z897,Z5035,Z897,Z897⟩,⟨(R u71 Z2016 71),Z5515,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),(R Z7294 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4343 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1222,Z1222⟩,⟨Z2431,Z5818,Z2431,Z2431⟩,⟨Z3415,Z7654,Z3415,Z3415⟩⟩,⟨⟨Z467,(R (R Z4760 u20 20) u84 84),Z467,Z467⟩,⟨Z1560,Z5285,Z1560,Z1560⟩,⟨Z2635,Z6889,Z2635,Z2635⟩,Z3617⟩,⟨⟨(R Z701 u80 80),(R Z4947 u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1782,(R Z5418 u91 91),Z1782,Z1782⟩,⟨(R u56 Z2891 56),(R Z7018 u44 44),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3840⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5067 u20 20) u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2083,Z5565,Z2083,Z2083⟩,⟨Z3120,Z7338,Z3120,Z3120⟩,(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4192 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1088,Z1088⟩,⟨Z2287,Z5638,Z2287,Z2287⟩,⟨Z3242,(R (R Z7413 u28 28) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R u71 Z321 71),Z4467,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1355,(R (R Z5196 u90 90) u100 100),Z1355,Z1355⟩,⟨Z2486,(R Z6219 u44 44),Z2486,Z2486⟩,⟨Z3471,(R Z7751 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z574 68),(R Z4812 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5330 u90 90) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2678 56),(R Z6922 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3696⟩,⟨⟨Z770,Z4978,Z770,Z770⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5448 u91 91) u100 100),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2952 121),Z7061,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4251,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u118 118),(R (R Z5114 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2332,(R Z5691 u100 100),Z2332,Z2332⟩,⟨(R u126 Z3302 126),(R Z7508 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4619 u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1471 u30 30),(R Z5221 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2541 121),(R Z6518 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,(R Z7793 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z628,(R (R (R Z4906 u20 20) u84 84) u91 91),Z628,Z628⟩,⟨(R u1 Z1663 1),(R (R Z5356 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6945 u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3756⟩,⟨⟨(R u65 Z845 65),(R Z5016 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z5483 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),(R Z7130 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4305 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2403,(R Z5782 u106 106),Z2403,Z2403⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),Z4745,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),(R Z5250 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2607 u118 118),(R Z6675 u44 44),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3579⟩,⟨⟨Z654,(R Z4927 u106 106),Z654,Z654⟩,⟨Z1727,(R Z5391 u90 90),Z1727,Z1727⟩,⟨(R u117 Z2864 117),Z6987,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3789⟩,⟨⟨(R Z913 u84 84),Z5042,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z5542 u106 106) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7300 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4095⟩⟩,⟨⟨⟨Z268,Z4371,Z268,Z268⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5166 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2443,Z5838,Z2443,Z2443⟩,⟨Z3427,(R Z7690 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4766 u20 20) u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1579,Z5291,Z1579,Z1579⟩,⟨Z2646,Z6893,Z2646,Z2646⟩,Z3632⟩,⟨⟨(R u7 Z707 7),(R Z4953 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5423 u91 91),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7024,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3860⟩,⟨⟨Z1044,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1044,Z1044⟩,⟨(R u57 Z2097 57),(R (R Z5588 u100 100) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7348,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4199,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R Z5664 u100 100) u106 106),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3254,(R Z7443 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4555 u106 106) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R Z5202 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2501,(R (R Z6311 u28 28) u80 80),Z2501,Z2501⟩,⟨Z3489,(R Z7760 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z586 68),(R Z4843 u100 100),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1633,(R Z5335 u90 90),Z1633,Z1633⟩,⟨(R (R Z2713 u100 100) u120 120),Z6927,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3713⟩,⟨⟨Z778,Z4986,Z778,Z778⟩,⟨(R u102 Z1954 102),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2957 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3975⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4263 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R (R Z5119 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2342 u125 125),(R (R Z5754 u106 106) u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3317,(R Z7526 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4647,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1478,Z5228,Z1478,Z1478⟩,⟨(R u121 Z2548 121),(R Z6549 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,Z7831,Z3534,Z3534⟩⟩,⟨⟨Z635,(R (R (R Z4911 u20 20) u84 84) u106 106),Z635,Z635⟩,⟨(R u65 Z1689 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6961 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3760⟩,⟨⟨(R u65 Z853 65),(R Z5022 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),(R Z5494 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),(R Z7154 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R Z4316 u91 91),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨(R u71 Z1175 71),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2407,(R Z5791 u107 107),Z2407,Z2407⟩,⟨Z3380,Z7603,Z3380,Z3380⟩⟩,⟨⟨Z450,(R (R Z4751 u20 20) u84 84),Z450,Z450⟩,⟨(R u126 Z1546 126),(R (R Z5268 u106 106) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2612 u118 118),(R Z6694 u44 44),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3594⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4936,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u102 Z1757 102),(R Z5397 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2876 u120 120),(R (R Z6997 u28 28) u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3827⟩,⟨⟨Z932,(R (R (R Z5058 u20 20) u84 84) u91 91),Z932,Z932⟩,⟨(R u56 Z2038 56),(R Z5546 u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3105,Z7309,Z3105,Z3105⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨Z287,(R Z4387 u107 107),Z287,Z287⟩,⟨(R u57 Z1242 57),(R (R Z5172 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2451,(R Z6062 u28 28),Z2451,Z2451⟩,⟨Z3445,Z7699,Z3445,Z3445⟩⟩,⟨⟨Z503,(R (R Z4784 u90 90) u91 91),Z503,Z503⟩,⟨Z1588,(R (R Z5313 u90 90) u91 91),Z1588,Z1588⟩,⟨Z2661,(R Z6897 u44 44),Z2661,Z2661⟩,Z3642⟩,⟨⟨(R u7 Z716 7),(R Z4958 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,(R Z5430 u91 91),Z1819,Z1819⟩,⟨(R u57 Z2939 57),Z7030,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3864⟩,⟨⟨Z1054,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1054,Z1054⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5596 u100 100),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3200 126),(R Z7360 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4159 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4216 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1105,Z1105⟩,⟨Z2310,(R (R Z5670 u100 100) u106 106),Z2310,Z2310⟩,⟨(R Z3258 u125 125),(R Z7472 u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4583 u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5208 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2505 u80 80),(R Z6362 u28 28),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3500,(R (R Z7765 u28 28) u44 44),Z3500,Z3500⟩⟩,⟨⟨(R Z595 u80 80),(R Z4866 u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1641,(R Z5344 u90 90),Z1641,Z1641⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6931,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3719⟩,⟨⟨Z783,(R Z4994 u100 100),Z783,Z783⟩,⟨(R u102 Z1961 102),(R (R Z5471 u91 91) u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7078 u44 44) u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4276 u90 90) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1146 7),(R (R Z5125 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2377 126),(R Z5761 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z396 1),Z4687,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1487,(R Z5235 u100 100),Z1487,Z1487⟩,⟨Z2566,(R Z6562 u28 28),Z2566,Z2566⟩,⟨Z3564,(R Z7849 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z644,(R (R Z4915 u20 20) u84 84),Z644,Z644⟩,⟨(R u65 Z1698 65),(R (R Z5380 u90 90) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2832 56),Z6969,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3775⟩,⟨⟨Z873,Z5029,Z873,Z873⟩,⟨(R u71 Z2007 71),(R Z5511 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R Z7250 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4332 u91 91) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2423,(R Z5806 u107 107),Z2423,Z2423⟩,⟨Z3386,Z7630,Z3386,Z3386⟩⟩,⟨⟨Z459,(R (R Z4755 u20 20) u84 84),Z459,Z459⟩,⟨Z1555,(R Z5275 u106 106),Z1555,Z1555⟩,⟨Z2623,Z6884,Z2623,Z2623⟩,Z3613⟩,⟨⟨Z686,(R (R Z4940 u90 90) u100 100),Z686,Z686⟩,⟨Z1770,(R Z5406 u90 90),Z1770,Z1770⟩,⟨(R u56 Z2884 56),Z7004,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3831⟩,⟨⟨Z943,(R (R (R Z5063 u20 20) u84 84) u106 106),Z943,Z943⟩,⟨(R Z2052 u38 38),(R Z5557 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3116,Z7332,Z3116,Z3116⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4419,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u57 Z1251 57),(R (R Z5178 u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2463,Z6114,Z2463,Z2463⟩,⟨Z3451,(R Z7728 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z519,(R Z4797 u90 90),Z519,Z519⟩,⟨(R Z1600 u91 91),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2665,Z6901,Z2665,Z2665⟩,Z3661⟩,⟨⟨(R u71 Z742 71),(R Z4964 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5436 u91 91),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u57 Z2943 57),Z7037,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3874⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2161 u46 46),(R Z5616 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3206 126),(R Z7384 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4184 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1079,Z1079⟩,⟨(R Z2210 u44 44),Z5630,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3232 u64 64),Z7391,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4443,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5193 u90 90) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2481,(R Z6155 u44 44),Z2481,Z2481⟩,⟨Z3458,(R Z7743 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z546,(R Z4806 u91 91),Z546,Z546⟩,⟨(R Z1605 u91 91),(R (R Z5326 u90 90) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u56 Z2672 56),Z6919,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3690⟩,⟨⟨(R u71 Z751 71),Z4972,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z2948 57),Z7056,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1125 u118 118),(R (R Z5109 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2321,(R Z5685 u100 100),Z2321,Z2321⟩,⟨(R u126 Z3291 126),(R (R Z7485 u44 44) u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4595 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1464,(R Z5214 u91 91),Z1464,Z1464⟩,⟨(R u57 Z2522 57),(R Z6434 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3519,Z7781,Z3519,Z3519⟩⟩,⟨⟨Z621,Z4893,Z621,Z621⟩,⟨(R Z1656 u80 80),(R (R (R Z5353 u90 90) u100 100) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u117 Z2764 117),(R Z6939 u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3739⟩,⟨⟨(R u1 Z825 1),(R (R Z5012 u106 106) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5480 u91 91) u107 107),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7115,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4019⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4284 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z5772 u106 106),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z421 65),(R Z4736 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),Z5246,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2582,(R Z6639 u44 44),Z2582,Z2582⟩,Z3572⟩,⟨⟨Z651,(R Z4922 u91 91),Z651,Z651⟩,⟨Z1712,(R (R Z5385 u90 90) u107 107),Z1712,Z1712⟩,⟨(R Z2851 u53 53),Z6980,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3783⟩,⟨⟨Z909,Z5036,Z909,Z909⟩,⟨(R u71 Z2018 71),Z5519,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7295 u80 80),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4347 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2435,Z5823,Z2435,Z2435⟩,⟨Z3422,Z7657,Z3422,Z3422⟩⟩,⟨⟨Z477,(R (R Z4761 u20 20) u84 84),Z477,Z477⟩,⟨Z1566,Z5286,Z1566,Z1566⟩,⟨Z2640,Z6890,Z2640,Z2640⟩,Z3618⟩,⟨⟨(R Z702 u80 80),(R Z4950 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1787,(R (R Z5419 u91 91) u100 100),Z1787,Z1787⟩,⟨(R u56 Z2894 56),Z7019,(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3854⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5068 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u57 Z2086 57),Z5571,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3121,Z7340,Z3121,Z3121⟩,(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4195 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1092,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1092,Z1092⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z5642,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3245,(R Z7439 u80 80),Z3245,Z3245⟩⟩,⟨⟨(R u71 Z322 71),(R Z4483 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R (R Z5198 u90 90) u106 106),Z1358,Z1358⟩,⟨Z2488,(R Z6255 u28 28),Z2488,Z2488⟩,⟨Z3472,(R Z7752 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z575,Z4832,Z575,Z575⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5332 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2680,Z6923,Z2680,Z2680⟩,Z3707⟩,⟨⟨Z771,(R Z4979 u100 100),Z771,Z771⟩,⟨(R u117 Z1911 117),(R (R Z5449 u91 91) u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2953 121),Z7062,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4255 u90 90) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1129,Z1129⟩,⟨Z2334,(R Z5696 u100 100),Z2334,Z2334⟩,⟨(R u126 Z3303 126),(R Z7512 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4623,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1472 u30 30),Z5222,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2542 121),(R Z6519 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,Z7796,Z3528,Z3528⟩⟩,⟨⟨Z629,(R (R Z4907 u20 20) u84 84),Z629,Z629⟩,⟨(R u1 Z1666 1),(R (R Z5357 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6953,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3757⟩,⟨⟨(R u65 Z847 65),(R Z5019 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R Z5487 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z7132 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2404,(R Z5788 u106 106),Z2404,Z2404⟩,⟨Z3375,(R Z7595 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),Z4746,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1536 126),(R Z5251 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2608 u118 118),Z6682,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3589⟩,⟨⟨Z657,Z4929,Z657,Z657⟩,⟨(R Z1734 u38 38),(R Z5392 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2865 117),(R Z6988 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3823⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5046,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5543 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7301 u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4099⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4375 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5167 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2448 u107 107),Z5842,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3433,(R Z7692 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4767 u20 20) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1581,Z5296,Z1581,Z1581⟩,⟨Z2647,Z6894,Z2647,Z2647⟩,Z3633⟩,⟨⟨(R u7 Z710 7),(R (R Z4954 u91 91) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5424 u91 91),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7025,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3861⟩,⟨⟨(R Z1046 u53 53),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2100 57),(R (R Z5589 u100 100) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7350,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R (R Z4149 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5100 u20 20) u84 84) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z5665 u100 100) u106 106),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3255,(R (R Z7446 u28 28) u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4556 u106 106) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5203 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2502 u80 80),(R (R Z6334 u44 44) u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3491,(R Z7762 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z587 68),(R Z4860 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1634,(R Z5339 u90 90),Z1634,Z1634⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6928 u44 44),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3715⟩,⟨⟨Z779,Z4990,Z779,Z779⟩,⟨(R u102 Z1955 102),(R (R Z5465 u91 91) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2961 121),(R Z7073 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z3976⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4265 u90 90) u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1139 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2344 u125 125),(R (R Z5755 u106 106) u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3319,(R (R Z7527 u28 28) u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),Z4651,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1479,Z5229,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6551 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3545,(R Z7844 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z637,(R (R (R Z4912 u20 20) u84 84) u107 107),Z637,Z637⟩,⟨(R u65 Z1692 65),(R (R Z5374 u90 90) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),Z6964,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3762⟩,⟨⟨(R u65 Z854 65),(R Z5023 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z5497 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R Z7168 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R Z4319 u91 91),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨Z1182,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1182,Z1182⟩,⟨Z2409,(R Z5796 u107 107),Z2409,Z2409⟩,⟨Z3382,Z7604,Z3382,Z3382⟩⟩,⟨⟨Z452,(R (R (R Z4752 u20 20) u84 84) u90 90),Z452,Z452⟩,⟨(R Z1547 u90 90),(R Z5269 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2613,(R Z6695 u44 44),Z2613,Z2613⟩,Z3595⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4937 u90 90) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5398 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u56 Z2879 56),(R Z6999 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3828⟩,⟨⟨Z935,(R (R Z5059 u20 20) u84 84),Z935,Z935⟩,⟨(R u56 Z2047 56),(R Z5549 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3106,Z7320,Z3106,Z3106⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4391,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u57 Z1244 57),(R (R Z5173 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2452 u107 107),(R Z6086 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3446,Z7703,Z3446,Z3446⟩⟩,⟨⟨Z509,(R Z4791 u90 90),Z509,Z509⟩,⟨Z1589,(R (R Z5314 u90 90) u91 91),Z1589,Z1589⟩,⟨Z2662,Z6898,Z2662,Z2662⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R Z4959 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R (R Z5433 u91 91) u106 106),Z1824,Z1824⟩,⟨(R u57 Z2940 57),(R Z7032 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3866⟩,⟨⟨(R u117 Z1056 117),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2145,(R (R Z5608 u106 106) u107 107),Z2145,Z2145⟩,⟨(R u126 Z3202 126),Z7364,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4219 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1107,Z1107⟩,⟨(R Z2316 u46 46),(R (R Z5674 u100 100) u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3259 u125 125),(R (R Z7479 u44 44) u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z334,(R Z4584 u106 106),Z334,Z334⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5209 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2506 u80 80),(R Z6386 u44 44),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3501,(R Z7768 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z599,(R Z4867 u106 106),Z599,Z599⟩,⟨Z1650,(R Z5346 u90 90),Z1650,Z1650⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6934 u80 80),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3722⟩,⟨⟨Z811,(R Z4995 u100 100),Z811,Z811⟩,⟨(R u102 Z1965 102),(R (R Z5472 u91 91) u106 106),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7080 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z3995⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4279 u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5126 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z5762 u106 106),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,Z5239,Z1490,Z1490⟩,⟨Z2567,(R Z6563 u28 28),Z2567,Z2567⟩,⟨Z3566,(R Z7851 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z646,(R (R Z4916 u20 20) u84 84),Z646,Z646⟩,⟨(R u65 Z1700 65),(R (R Z5381 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2833 56),Z6970,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3776⟩,⟨⟨Z882,Z5030,Z882,Z882⟩,⟨(R u71 Z2010 71),(R Z5512 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),(R Z7252 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4335 u91 91) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1202 56),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2425,(R Z5810 u107 107),Z2425,Z2425⟩,⟨Z3388,Z7631,Z3388,Z3388⟩⟩,⟨⟨Z460,(R (R (R Z4756 u20 20) u84 84) u100 100),Z460,Z460⟩,⟨Z1557,(R Z5276 u106 106),Z1557,Z1557⟩,⟨Z2629,(R Z6886 u80 80),Z2629,Z2629⟩,Z3614⟩,⟨⟨Z687,(R (R Z4942 u90 90) u106 106),Z687,Z687⟩,⟨Z1771,(R Z5407 u90 90),Z1771,Z1771⟩,⟨(R u56 Z2885 56),Z7006,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3833⟩,⟨⟨Z956,(R (R (R Z5064 u20 20) u84 84) u107 107),Z956,Z956⟩,⟨(R u102 Z2058 102),(R Z5558 u107 107),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3117,Z7334,Z3117,Z3117⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z4423 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u121 Z1279 121),(R (R Z5181 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6130 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3452,(R Z7729 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z4798 u90 90),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R Z1601 u91 91),(R (R Z5319 u90 90) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2666,Z6908,Z2666,Z2666⟩,Z3663⟩,⟨⟨(R u71 Z745 71),(R Z4965 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z5437 u91 91),Z1871,Z1871⟩,⟨(R u57 Z2944 57),Z7041,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3875⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5617 u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3209 126),Z7386,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4187 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1082,(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),Z1082,Z1082⟩,⟨(R Z2212 u44 44),Z5632,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3233 u64 64),(R Z7393 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4445,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),(R Z5194 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2482,Z6162,Z2482,Z2482⟩,⟨Z3469,(R Z7749 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z547,(R Z4807 u91 91),Z547,Z547⟩,⟨Z1606,(R Z5327 u90 90),Z1606,Z1606⟩,⟨Z2674,Z6920,Z2674,Z2674⟩,Z3691⟩,⟨⟨(R Z754 u80 80),Z4973,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u102 Z1902 102),(R (R Z5446 u91 91) u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2949 121),(R Z7058 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3880⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4247,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1126 u118 118),(R (R Z5110 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2323,(R Z5687 u100 100),Z2323,Z2323⟩,⟨(R u126 Z3293 126),(R Z7488 u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4599 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1469 u30 30),(R Z5216 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2535 121),(R Z6435 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,(R Z7787 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z625,(R (R Z4904 u20 20) u84 84),Z625,Z625⟩,⟨(R Z1657 u80 80),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6940 u80 80),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z5013 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5481 u91 91),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4289 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2401,(R Z5774 u106 106),Z2401,Z2401⟩,⟨Z3341,(R Z7592 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R Z4739 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1499 u125 125),(R (R Z5248 u100 100) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2586,Z6646,Z2586,Z2586⟩,Z3574⟩,⟨⟨Z652,Z4924,Z652,Z652⟩,⟨Z1714,(R (R Z5389 u90 90) u107 107),Z1714,Z1714⟩,⟨(R u117 Z2862 117),(R Z6982 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3784⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5037,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z5522 u100 100) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R (R Z7297 u28 28) u80 80),Z3071,Z3071⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4348 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2437,Z5826,Z2437,Z2437⟩,⟨Z3424,(R Z7683 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4762 u20 20) u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1571,Z5287,Z1571,Z1571⟩,⟨Z2644,(R Z6891 u28 28),Z2644,Z2644⟩,Z3619⟩,⟨⟨Z703,(R Z4951 u90 90),Z703,Z703⟩,⟨Z1788,(R (R Z5421 u91 91) u106 106),Z1788,Z1788⟩,⟨(R u56 Z2897 56),Z7020,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3858⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z5071 u20 20) u84 84),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u57 Z2089 57),Z5576,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3123,Z7342,Z3123,Z3123⟩,(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4196 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1095,Z1095⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),Z5652,(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3246,(R (R Z7440 u44 44) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z324 71),(R Z4487 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1361,(R Z5200 u90 90),Z1361,Z1361⟩,⟨Z2491,Z6286,Z2491,Z2491⟩,⟨Z3475,(R Z7753 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4839 u100 100) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5333 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 Z2683 56),Z6925,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3708⟩,⟨⟨Z774,Z4983,Z774,Z774⟩,⟨(R u117 Z1914 117),(R (R Z5452 u91 91) u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2955 121),(R Z7064 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4256 u90 90) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R Z5700 u100 100),Z2336,Z2336⟩,⟨(R u126 Z3306 126),(R Z7518 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4627,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1473,(R Z5225 u106 106),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6526,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,Z7826,Z3530,Z3530⟩⟩,⟨⟨Z631,(R (R Z4908 u20 20) u84 84),Z631,Z631⟩,⟨(R u1 Z1669 1),(R (R Z5358 u90 90) u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6955 u44 44),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3758⟩,⟨⟨(R u65 Z849 65),(R Z5020 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),(R Z5488 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),(R (R Z7133 u28 28) u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4055⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R Z4311 u90 90),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2405,(R Z5789 u107 107),Z2405,Z2405⟩,⟨Z3376,(R Z7596 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),Z4749,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5252 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2610,(R Z6690 u44 44),Z2610,Z2610⟩,Z3591⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨(R Z1735 u38 38),(R Z5395 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2866 117),Z6989,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3825⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5050,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2030,(R Z5544 u106 106),Z2030,Z2030⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z7303 u44 44) u80 80),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,Z4115⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4383 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1235,(R (R Z5170 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2449 u107 107),Z5852,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3437,(R (R Z7693 u28 28) u44 44),Z3437,Z3437⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4776,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1582,Z5301,Z1582,Z1582⟩,⟨Z2658,Z6895,Z2658,Z2658⟩,Z3635⟩,⟨⟨(R u7 Z713 7),(R (R Z4956 u91 91) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z5425 u91 91),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7026,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3862⟩,⟨⟨Z1051,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1051,Z1051⟩,⟨(R u121 Z2126 121),(R Z5590 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),(R Z7356 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4213 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5101 u20 20) u84 84) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z5666 u100 100) u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3256,(R (R Z7448 u28 28) u80 80),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z331 71),(R Z4559 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1439,(R Z5206 u90 90),Z1439,Z1439⟩,⟨(R Z2503 u80 80),(R Z6342 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3495,(R (R Z7763 u28 28) u44 44),Z3495,Z3495⟩⟩,⟨⟨Z588,(R Z4862 u106 106),Z588,Z588⟩,⟨Z1637,(R (R Z5340 u90 90) u100 100),Z1637,Z1637⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6929,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3716⟩,⟨⟨Z780,(R (R Z4992 u100 100) u106 106),Z780,Z780⟩,⟨(R u102 Z1957 102),(R (R Z5467 u91 91) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2962 121),(R Z7075 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z3979 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4267 u90 90) u100 100),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1141 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2345 u125 125),(R (R Z5756 u106 106) u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3321,(R Z7529 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),Z4667,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,Z5230,Z1484,Z1484⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6555 u28 28) u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,(R Z7845 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z638,(R (R Z4913 u20 20) u84 84),Z638,Z638⟩,⟨(R u65 Z1694 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z6965,Z2825,Z2825⟩,Z3763⟩,⟨⟨(R u65 Z856 65),(R Z5024 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),(R Z5498 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),(R Z7173 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4061 u91 91)⟩⟩,⟨⟨⟨Z194,(R Z4320 u91 91),Z194,Z194⟩,⟨Z1184,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1184,Z1184⟩,⟨Z2413,(R Z5797 u107 107),Z2413,Z2413⟩,⟨Z3384,Z7615,Z3384,Z3384⟩⟩,⟨⟨Z453,(R (R (R Z4753 u20 20) u84 84) u91 91),Z453,Z453⟩,⟨Z1553,(R Z5271 u106 106),Z1553,Z1553⟩,⟨Z2619,(R Z6698 u44 44),Z2619,Z2619⟩,Z3596⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4938 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1766,(R Z5402 u90 90),Z1766,Z1766⟩,⟨(R u56 Z2881 56),Z7002,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3829⟩,⟨⟨(R Z938 u20 20),(R (R Z5060 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2048,(R Z5550 u106 106),Z2048,Z2048⟩,⟨Z3114,(R Z7322 u28 28),Z3114,Z3114⟩,(R (R (R Z4125 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4399,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u57 Z1248 57),(R (R Z5176 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2453 u107 107),Z6097,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3447,(R Z7714 u44 44),Z3447,Z3447⟩⟩,⟨⟨Z514,(R Z4793 u90 90),Z514,Z514⟩,⟨Z1594,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1594,Z1594⟩,⟨Z2663,Z6899,Z2663,Z2663⟩,Z3653⟩,⟨⟨(R u7 Z723 7),(R Z4960 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,(R (R Z5434 u91 91) u107 107),Z1830,Z1830⟩,⟨(R u57 Z2941 57),Z7035,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3868⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5609 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3203 126),Z7377,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4223,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1108,Z1108⟩,⟨(R Z2318 u46 46),(R (R Z5678 u100 100) u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3260 u125 125),(R Z7481 u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4587 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5210 u91 91) u100 100),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2507,(R Z6409 u28 28),Z2507,Z2507⟩,⟨Z3503,(R Z7772 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z602,(R Z4868 u107 107),Z602,Z602⟩,⟨(R Z1653 u80 80),(R Z5347 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u117 Z2757 117),(R Z6935 u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3733⟩,⟨⟨(R u1 Z814 1),(R Z4996 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z5473 u91 91) u107 107),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4280 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2384 126),(R Z5763 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z402 1),Z4691,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1495 u125 125),Z5241,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2576,(R Z6587 u44 44),Z2576,Z2576⟩,⟨Z3568,Z7852,Z3568,Z3568⟩⟩,⟨⟨Z647,(R (R Z4919 u20 20) u84 84),Z647,Z647⟩,⟨(R u65 Z1701 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2834 56),Z6975,(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3778⟩,⟨⟨Z884,Z5031,Z884,Z884⟩,⟨(R u71 Z2012 71),Z5513,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3045 121),(R (R Z7253 u28 28) u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4336 u91 91) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2429,(R Z5816 u107 107),Z2429,Z2429⟩,⟨Z3390,(R Z7639 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z461,(R (R (R Z4758 u20 20) u84 84) u106 106),Z461,Z461⟩,⟨Z1558,(R Z5277 u107 107),Z1558,Z1558⟩,⟨Z2632,Z6887,Z2632,Z2632⟩,Z3615⟩,⟨⟨(R Z699 u80 80),(R Z4944 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1773,(R Z5410 u90 90),Z1773,Z1773⟩,⟨(R u56 Z2888 56),Z7010,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3835⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5065 u20 20) u84 84),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z2071 102),Z5560,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3118,Z7336,Z3118,Z3118⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z4431 u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u121 Z1280 121),(R (R Z5182 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6131 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3454,(R Z7736 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R (R Z4801 u91 91) u100 100),(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z543 u67 67) u91 91) u107 107)⟩,⟨(R Z1602 u91 91),(R (R Z5320 u90 90) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u56 Z2667 56),Z6911,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3665⟩,⟨⟨(R u71 Z746 71),Z4966,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5441 u91 91),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2945 57),(R Z7043 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3876⟩,⟨⟨Z1070,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1070,Z1070⟩,⟨Z2200,(R Z5619 u107 107),Z2200,Z2200⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7388 u44 44),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28945 ok28945)
