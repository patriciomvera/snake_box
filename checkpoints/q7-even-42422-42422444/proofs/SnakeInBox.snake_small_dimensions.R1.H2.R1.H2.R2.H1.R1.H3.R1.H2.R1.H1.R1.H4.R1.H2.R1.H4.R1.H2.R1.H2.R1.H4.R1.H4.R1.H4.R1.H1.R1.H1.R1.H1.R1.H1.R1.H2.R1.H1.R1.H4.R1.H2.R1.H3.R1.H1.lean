import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s23830 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130514566271811592) (lf 155653) (lf 155653)) (node (lf 103915460010125) (lf 6272631657866327261206) (lf 103915460010125) (lf 103915460010125)) (lf 1008921229322191048) (lf 3293449)) (node (node (lf 647215) (lf 1130493676758532122) (lf 647215) (lf 647215)) (lf 34088820293658) (lf 15101305041) (lf 3277145)) (node (node (lf 10268893333) (lf 138001998348358) (lf 10268893333) (lf 10268893333)) (lf 125907840344261) (lf 136904835915977) (lf 139649520484396)) (node (node (lf 12953297041) (lf 7453151213295266594824) (lf 12953297041) (lf 12953297041)) (lf 120410416455883) (lf 16712130791) (lf 119859653066816))) (node (node (node (lf 1409359877) (lf 134702523580428) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 1044936278955327514) (lf 7449468967) (lf 7449468967)) (lf 991305) (lf 3277079)) (node (node (lf 9731940489) (lf 134702523777060) (lf 9731940489) (lf 9731940489)) (lf 35738356244511) (lf 57181383442500) (lf 102264782405656)) (node (node (lf 10404369013426501156891) (lf 1103509464806129726) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 113263121064130) (lf 909415) (lf 125357748158536)) (node (node (lf 2886000675) (lf 7674737322161552801800) (lf 2886000675) (lf 2886000675)) (lf 121510062301387) (lf 2105595) (lf 8412697192288196706376))) (node (node (node (lf 13221666949) (lf 1103473178103300116) (lf 13221666949) (lf 13221666949)) (node (lf 1466515) (lf 936856486981271620) (lf 1466515) (lf 1466515)) (lf 9224362949183415074970) (lf 3326247)) (node (node (lf 10403111059) (lf 134702523793446) (lf 10403111059) (lf 10403111059)) (lf 9371810785588751483038) (lf 65428391780423) (lf 126454038577176)) (node (node (lf 10537361557) (lf 1130525565549002822) (lf 10537361557) (lf 10537361557)) (lf 5436416069) (lf 909393) (lf 125359358771296)) (node (node (lf 125905692565637) (lf 8559955859918876213260) (lf 125905692565637) (lf 125905692565637)) (lf 6376005711) (lf 69826975096895) (lf 126458870415456))) (node (node (node (lf 9887652997286160605188) (lf 1103512760522489876) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16577257623) (lf 8560181067388035842110) (lf 16577257623) (lf 16577257623)) (lf 123710025195727) (lf 3195205)) (node (node (lf 85771907383428) (lf 1130507971483648042) (lf 85771907383428) (lf 85771907383428)) (lf 13624729795) (lf 9076870068535266394310) (lf 8043681221830785957916)) (node (node (lf 1564831) (lf 1130534362313244752) (lf 1564831) (lf 1564831)) (lf 128107132035269) (lf 2023651) (lf 123156845821996)) (node (node (lf 3959808043) (lf 6272631656766815633428) (lf 3959808043) (lf 3959808043)) (lf 16040714439) (lf 17249067233) (lf 1103464381204840456)))) (node (node (node (node (lf 548883) (lf 1130525561388253192) (lf 548883) (lf 548883)) (node (lf 1062952877763674252) (lf 1071957876451164182) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1008921229322158224) (lf 3244301)) (node (node (lf 1695889) (lf 1130507970409906202) (lf 1695889) (lf 1695889)) (lf 9224227824150620029098) (lf 827491) (lf 3318163)) (node (node (lf 12416393367) (lf 138002669437008) (lf 12416393367) (lf 12416393367)) (lf 1026932878649893058) (lf 128108541542600) (lf 123157785346106)) (node (node (lf 15101075609) (lf 7231799291609604079624) (lf 15101075609) (lf 15101075609)) (lf 113263389532354) (lf 2023655) (lf 8486484164185122619456))) (node (node (node (lf 2483134469) (lf 1130512367516958732) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 828755801064947750) (lf 16040452267) (lf 16040452267)) (lf 1549304248956157976) (lf 3195163)) (node (node (lf 14026940553) (lf 1103490771363348516) (lf 14026940553) (lf 14026940553)) (lf 96114251527134608856825886) (lf 128108474179749) (lf 119856968712216)) (node (node (lf 102814874558611) (lf 1130514570298343492) (lf 102814874558611) (lf 102814874558611)) (lf 126457663250626) (lf 8523735143) (lf 125358016593996)) (node (node (lf 15235063971) (lf 5534689831825006821388) (lf 15235063971) (lf 15235063971)) (lf 114912724033677) (lf 2105589) (lf 9150611991234194735176))) (node (node (node (lf 9740205143287027277828) (lf 138001058529300) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 409620) (lf 999907981276201030) (lf 409620) (lf 409620)) (lf 15101305037) (lf 3309867)) (node (node (lf 14161240211) (lf 1130511269750145062) (lf 14161240211) (lf 14161240211)) (lf 12953575609) (lf 131407277777123) (lf 9371981900930087698456)) (node (node (lf 10537312397) (lf 1130534361642156102) (lf 10537312397) (lf 10537312397)) (lf 4899512329) (lf 974931) (lf 136354877866086)) (node (node (lf 125355399856260) (lf 7231799293808627335180) (lf 125355399856260) (lf 125355399856260)) (lf 7449731147) (lf 69826907979838) (lf 136354743648356))) (node (node (node (lf 9887797121271134789636) (lf 1130496975025029142) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1107986675349635222) (lf 8560226106682844512324) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 140202699612319) (lf 3227975)) (node (node (lf 1252017190694215698) (lf 1130512369530224682) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 15235375299) (lf 9076870068535266164902) (lf 126454307012636)) (node (node (lf 14966579355) (lf 1130534363923857512) (lf 14966579355) (lf 14966579355)) (lf 1044949476249747652) (lf 2056403) (lf 8486484153190006341676)) (node (node (lf 102815948431523) (lf 1044936278552674324) (lf 102815948431523) (lf 102815948431523)) (lf 44535523156041) (lf 17248821441) (lf 1103472077786349576)))) (node (node (node (node (lf 1335429) (lf 1103463281961631756) (lf 1335429) (lf 1335429)) (node (lf 385067) (lf 8560181045397803286550) (lf 385067) (lf 385067)) (lf 14698569923) (lf 3211535)) (node (node (lf 113261375897744) (lf 1130517866014703642) (lf 113261375897744) (lf 113261375897744)) (lf 9224227823600260169882) (lf 15504023779) (lf 3252619)) (node (node (lf 828746454143238280) (lf 138004682702958) (lf 828746454143238280) (lf 828746454143238280)) (lf 1026932878649892996) (lf 6644391979) (lf 112163071557696)) (node (node (lf 1008911880251736216) (lf 882806691161735176) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 1679437) (lf 1153058410315284712) (lf 112163608428616))) (node (node (node (lf 9463472261) (lf 1130517865075179532) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 909828290939273254) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 51683154083914) (lf 3326235)) (node (node (lf 1812111379) (lf 1130517866685792292) (lf 1812111379) (lf 1812111379)) (lf 140200686117051) (lf 9003056068993060733092) (lf 102264782405656)) (node (node (lf 837756402579759250) (lf 1103509465208782916) (lf 837756402579759250) (lf 837756402579759250)) (lf 57729259987013) (lf 139654017630414) (lf 1785946)) (node (node (lf 12013887651) (lf 6272559594774731063308) (lf 12013887651) (lf 12013887651)) (lf 8117504253868195217548) (lf 2007277) (lf 125358016593996))) (node (node (node (lf 110511187435657) (lf 1130512368053829652) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416606375) (lf 1071967774337515594) (lf 12416606375) (lf 12416606375)) (lf 53332690034767) (lf 3309873)) (node (node (lf 204821) (lf 1130514568285077542) (lf 204821) (lf 204821)) (lf 1597507) (lf 135805324288199) (lf 1277980)) (node (node (lf 2080595991) (lf 1103509465611436106) (lf 2080595991) (lf 2080595991)) (lf 57729796874249) (lf 679987) (lf 8043618180232095678508)) (node (node (lf 1324114368627269666) (lf 828753600296828940) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14027448523) (lf 141304358887647) (lf 139654620758136))) (node (node (node (lf 774704907479523460) (lf 1130512368188047382) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16711688377) (lf 8560289158177139441734) (lf 16711688377) (lf 16711688377)) (lf 9371954918371161129118) (lf 3162443)) (node (node (lf 10268893331) (lf 1130525563669954602) (lf 10268893331) (lf 10268893331)) (lf 5167980613) (lf 66527500755045) (lf 109962706092076)) (node (node (lf 10671595673) (lf 7231754255613330292744) (lf 10671595673) (lf 10671595673)) (lf 1044949476249747592) (lf 1728691) (lf 9371864826031473524794)) (node (node (lf 102266125508770) (lf 7674728321559367811092) (lf 102266125508770) (lf 102266125508770)) (lf 101553310987325458780586000) (lf 3195139) (lf 1130496974085505032)))) (node (node (node (node (lf 1597603) (lf 1103472078054785036) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 8560289131788860375062) (lf 3154468903) (lf 3154468903)) (lf 5503483924) (lf 3326223)) (node (node (lf 5435957261) (lf 1103473179177041956) (lf 5435957261) (lf 5435957261)) (lf 12953559213) (lf 15504007331) (lf 8412417942723020161048)) (node (node (lf 50031738740763) (lf 1130514569895690302) (lf 50031738740763) (lf 50031738740763)) (lf 1468229558448218178) (lf 15906676941) (lf 139650862661696)) (node (node (lf 1335331) (lf 7305793433487435923464) (lf 1335331) (lf 1335331)) (lf 44535388872717) (lf 1153058410180968632) (lf 125357748158536))) (node (node (node (lf 10000375941) (lf 1130534357749841932) (lf 10000375941) (lf 10000375941)) (node (lf 483379) (lf 1071957877524906022) (lf 483379) (lf 483379)) (lf 122610245001371) (lf 3211559)) (node (node (lf 10134659219) (lf 1103512761596231716) (lf 10134659219) (lf 10134659219)) (lf 17114325179) (lf 61029942616135) (lf 9371846792941266337816)) (node (node (lf 981886983952621714) (lf 1130514570432561222) (lf 981886983952621714) (lf 981886983952621714)) (lf 44535120453641) (lf 1144045712428351662) (lf 2031736)) (node (node (lf 6778298403) (lf 7305577262904345001996) (lf 6778298403) (lf 6778298403)) (lf 8707854109071898083468) (lf 1941693) (lf 123159932829786))) (node (node (node (lf 109961364447364) (lf 1103503964429336596) (lf 109961364447364) (lf 109961364447364)) (node (lf 12416508055) (lf 1044957171689521246) (lf 12416508055) (lf 12416508055)) (lf 12913153249393756454942) (lf 3277119)) (node (node (lf 702645114753925252) (lf 1103509463195516966) (lf 702645114753925252) (lf 702645114753925252)) (lf 13356277955) (lf 127008828350631) (lf 6862963500321660567580)) (node (node (lf 6375596055) (lf 1130525566220091472) (lf 6375596055) (lf 6375596055)) (lf 110514274869385) (lf 2007267) (lf 109962706092076)) (node (node (lf 15503581351) (lf 7453160227091591118868) (lf 15503581351) (lf 15503581351)) (lf 13893198023) (lf 9445881521099734106302) (lf 1103458883646619656))) (node (node (node (lf 253969) (lf 1130525562327777302) (lf 253969) (lf 253969)) (lf 1531963) (lf 6510338129) (lf 3211601)) (node (node (lf 13745439023113) (lf 1130534359763107882) (lf 13745439023113) (lf 13745439023113)) (lf 97926681079912863791333380) (lf 8121032777) (lf 123156845821996)) (node (node (lf 15101075615) (lf 6051198663690790535176) (lf 15101075615) (lf 15101075615)) (lf 6107553867) (lf 8523817079) (lf 9371981919621785370682)) (node (node (lf 3020251149) (lf 7674755343157132083220) (lf 3020251149) (lf 3020251149)) (lf 123709085556937) (lf 3178761) (lf 1130507969201946632))))) (node (node (node (node (node (lf 286725) (lf 1103496267042521096) (lf 286725) (lf 286725)) (node (lf 846771849111306380) (lf 828753600967917590) (lf 846771849111306380) (lf 846771849111306380)) (lf 8265082710607389065360) (lf 3326217)) (node (node (lf 1216014783430770704) (lf 1130494776270176282) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 105015911276715) (lf 17248821457) (lf 3162463)) (node (node (lf 84122774184073) (lf 134703731900490) (lf 84122774184073) (lf 84122774184073)) (lf 112713432342661) (lf 136904835899593) (lf 109963645616186)) (node (node (lf 15100780689) (lf 7674512142180183867400) (lf 15100780689) (lf 15100780689)) (lf 120410282221763) (lf 2040055) (lf 123158187999296))) (node (node (node (lf 2483101701) (lf 138001058463756) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 8560181047596826542106) (lf 7449600047) (lf 7449600047)) (lf 598041) (lf 3293463)) (node (node (lf 1187981) (lf 138001058660388) (lf 1187981) (lf 1187981)) (lf 69823350956091) (lf 57181383442468) (lf 105563317338136)) (node (node (lf 10404369013426501148690) (lf 1130531062570352702) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1035941177416278210) (lf 1040495) (lf 136352864600136)) (node (node (lf 11208532131) (lf 8560181037701221892104) (lf 11208532131) (lf 11208532131)) (lf 130306155323595) (lf 2056429) (lf 9150566955237920948296))) (node (node (node (lf 13221798021) (lf 1130494775867523092) (lf 13221798021) (lf 13221798021)) (node (lf 12550824099) (lf 1044942878038360132) (lf 12550824099) (lf 12550824099)) (lf 15101305051) (lf 3162411)) (node (node (lf 12013723795) (lf 138001058676774) (lf 12013723795) (lf 12013723795)) (lf 1581121) (lf 65428391780391) (lf 136349643374616)) (node (node (lf 10537361549) (lf 1103509465343000646) (lf 10537361549) (lf 10537361549)) (lf 57729796874309) (lf 860241) (lf 126459138850916)) (node (node (lf 94569074278532) (lf 8781316788803793485836) (lf 94569074278532) (lf 94569074278532)) (lf 7449747535) (lf 69826438225983) (lf 136354475212896))) (node (node (node (lf 9887797112474236461060) (lf 1130534358286712852) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 855785096216887446) (lf 8560199081786545356862) (lf 855785096216887446) (lf 855785096216887446)) (lf 140202833862875) (lf 3227973)) (node (node (lf 85772108734596) (lf 1103489672254357546) (lf 85772108734596) (lf 85772108734596)) (lf 14161600707) (lf 9076870068535266394278) (lf 8412616103305648078876)) (node (node (lf 1826975) (lf 1103509466953613406) (lf 1826975) (lf 1826975)) (lf 114912455598217) (lf 2023635) (lf 125355869110316)) (node (node (lf 3959775267) (lf 828753600833699860) (lf 3959775267) (lf 3959775267)) (lf 16040845519) (lf 17249067201) (lf 1130485978969063432)))) (node (node (node (node (lf 548899) (lf 1103509461182251016) (lf 548899) (lf 548899)) (node (lf 8707709974640019669132) (lf 8560145016600784257046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1008921229187940496) (lf 3260685)) (node (node (lf 1433759) (lf 1130511268944838682) (lf 1433759) (lf 1433759)) (lf 9224227824150620029082) (lf 6778806339) (lf 3342687)) (node (node (lf 10268876937) (lf 138003608961118) (lf 10268876937) (lf 10268876937)) (lf 918844288368394372) (lf 136355080093896) (lf 125356808634426)) (node (node (lf 15101075601) (lf 7453178234893030866952) (lf 15101075601) (lf 15101075601)) (lf 119860593524939) (lf 2039929) (lf 9371927879724791709760))) (node (node (node (lf 4630618117) (lf 1103492968776024076) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 855785095410728998) (lf 12819226791) (lf 12819226791)) (lf 1794139) (lf 3244315)) (node (node (lf 1712273) (lf 1103492970386636836) (lf 1712273) (lf 1712273)) (lf 11732696719620923834398) (lf 130307497435301) (lf 136349643374616)) (node (node (lf 120407060603027) (lf 1103496271069052996) (lf 120407060603027) (lf 120407060603027)) (lf 1646665) (lf 7449927727) (lf 126457528238156)) (node (node (lf 11476983971) (lf 5682263784414951669772) (lf 11476983971) (lf 11476983971)) (lf 121509793800333) (lf 2105581) (lf 9150620998433449492552))) (node (node (node (lf 1188989885118226436) (lf 1130507970007253012) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3355738132) (lf 1044943977549987910) (lf 3355738132) (lf 3355738132)) (lf 15101304989) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 1103490771497566246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17248559295) (lf 128108608643271) (lf 94568469331996)) (node (node (lf 12684861581) (lf 1103496271471706186) (lf 12684861581) (lf 12684861581)) (lf 57729259970569) (lf 974899) (lf 139653412798566)) (node (node (lf 1026915284114751620) (lf 7453160222693544607756) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6375989319) (lf 69826371108926) (lf 139653278580836))) (node (node (node (lf 112710479126669) (lf 138001058545686) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287171734) (lf 8781587035567761784900) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1144037465621479630) (lf 3260743)) (node (node (lf 152833727062034) (lf 1130514568553513002) (lf 152833727062034) (lf 152833727062034)) (lf 8338874188302428700867) (lf 9076870067985174806694) (lf 9371981903129110954012)) (node (node (lf 12819095703) (lf 5460866824533992112136) (lf 12819095703) (lf 12819095703)) (lf 936859236700815496) (lf 2056371) (lf 9371927868729675431980)) (node (node (lf 102816082649251) (lf 7674701299961603538964) (lf 102816082649251) (lf 102816082649251)) (lf 5436448841) (lf 1157564758855778496) (lf 1130493675550572552)))) (node (node (node (node (lf 1597573) (lf 1130484879725854732) (lf 1597573) (lf 1597573)) (node (lf 385063) (lf 7674755344256643710998) (lf 385063) (lf 385063)) (lf 14698569875) (lf 3244303)) (node (node (lf 1187857) (lf 1130525562596212762) (lf 1187857) (lf 1187857)) (lf 12953559227) (lf 15369789635) (lf 3187075)) (node (node (lf 1269787) (lf 1130511271360757822) (lf 1269787) (lf 1269787)) (lf 1630279) (lf 7382777930) (lf 1572928)) (node (node (lf 1008911880251736208) (lf 891813890416492552) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 44535388921925) (lf 9445854497302812360888) (lf 8265060189303468556360))) (node (node (node (lf 10000343173) (lf 1130525561656688652) (lf 10000343173) (lf 10000343173)) (node (lf 532525) (lf 936849888703545382) (lf 532525) (lf 532525)) (lf 51683154083866) (lf 3195173)) (node (node (lf 1812127763) (lf 1103503965503078436) (lf 1812127763) (lf 1812127763)) (lf 17114341567) (lf 9003074083391570215076) (lf 105563317338136)) (node (node (lf 981871590655615122) (lf 1103512763743715396) (lf 981871590655615122) (lf 981871590655615122)) (lf 40136939708425) (lf 139654017630382) (lf 1835104)) (node (node (lf 15235113123) (lf 828743704692031500) (lf 15235113123) (lf 15235113123)) (lf 8707800064226900869260) (lf 2007261) (lf 136353133035596))) (node (node (node (lf 83572548509828) (lf 1130514567077117972) (lf 83572548509828) (lf 83572548509828)) (node (lf 12416606359) (lf 999913478834339920) (lf 12416606359) (lf 12416606359)) (lf 69825498701915) (lf 3162431)) (node (node (lf 237589) (lf 1103496269055787046) (lf 237589) (lf 237589)) (lf 4765294659) (lf 128108608413863) (lf 125354795368476)) (node (node (lf 4228112411) (lf 1130531063375659082) (lf 4228112411) (lf 4228112411)) (lf 7047028745) (lf 64877763379250) (lf 9371783753541599313964)) (node (node (lf 161635054706722) (lf 936849886958714892) (lf 161635054706722) (lf 161635054706722)) (lf 14027448519) (lf 141304358756543) (lf 9371981937213971415130))) (node (node (node (lf 918820095555379332) (lf 1130514567211335702) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622809) (lf 8781695123058330501190) (lf 16711622809) (lf 16711622809)) (lf 1144037465621381278) (lf 3195211)) (node (node (lf 10671562903) (lf 1103509463463952426) (lf 10671562903) (lf 10671562903)) (lf 6778593349) (lf 8121032807) (lf 112161729380396)) (node (node (lf 12953313437) (lf 7453115184498247565320) (lf 12953313437) (lf 12953313437)) (lf 1044949476249731208) (lf 9224480056518695862450) (lf 119859250413626)) (node (node (lf 102266259726498) (lf 7674737328758622568468) (lf 102266259726498) (lf 102266259726498)) (lf 114912858317001) (lf 3252619) (lf 134702523547656)))) (node (node (node (node (lf 106663500726404) (lf 1130493675819008012) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228243499) (lf 8781695096670051434518) (lf 4228243499) (lf 4228243499)) (lf 794697) (lf 3162391)) (node (node (lf 139273) (lf 1130494776941264932) (lf 139273) (lf 139273)) (lf 12953559197) (lf 1035953273856082082) (lf 8486204919017992585240)) (node (node (lf 50031738707987) (lf 1103496270666399806) (lf 50031738707987) (lf 50031738707987)) (lf 1468229558850879559) (lf 15906676909) (lf 112163608428616)) (node (node (lf 2617548835) (lf 7453367386077380771848) (lf 2617548835) (lf 2617548835)) (lf 43985633099844) (lf 2089211) (lf 126457259802696))) (node (node (node (lf 11074117765) (lf 1103464382010146836) (lf 11074117765) (lf 11074117765)) (node (lf 417811) (lf 8560181056392919564330) (lf 417811) (lf 417811)) (lf 9224371956933029675210) (lf 3227943)) (node (node (lf 10403094675) (lf 1130534359360454692) (lf 10403094675) (lf 10403094675)) (lf 140200551866543) (lf 61029942616103) (lf 112160387203096)) (node (node (lf 1286173) (lf 1103496271203270726) (lf 1286173) (lf 1286173)) (lf 7047028807) (lf 1144045712428351662) (lf 2080894)) (node (node (lf 6778363941) (lf 7453151215494289850380) (lf 6778363941) (lf 6778363941)) (lf 1695823) (lf 1810621) (lf 136354072559706))) (node (node (node (lf 109961364504713) (lf 1130525562193559572) (lf 109961364504713) (lf 109961364504713)) (node (lf 16577405095) (lf 1071978769453793374) (lf 16577405095) (lf 16577405095)) (lf 105785658228184424664121374) (lf 3309887)) (node (node (lf 702645114753925252) (lf 1103512761730449446) (lf 702645114753925252) (lf 702645114753925252)) (lf 13624713411) (lf 135805726941383) (lf 7527046286976412385308)) (node (node (lf 6375858207) (lf 1103509466014089296) (lf 6375858207) (lf 6375858207)) (lf 128107132035271) (lf 2007251) (lf 8412616112101741101100)) (node (node (lf 126455515504802) (lf 7674521155976508391444) (lf 126455515504802) (lf 126455515504802)) (lf 14966972619) (lf 9445881521099733975230) (lf 1130480481410842632))) (node (node (node (lf 647185) (lf 1103509462121775126) (lf 647185) (lf 647185)) (lf 34638576115739) (lf 123710025212113) (lf 3244369)) (node (node (lf 1677910037) (lf 138001461477438) (lf 1677910037) (lf 1677910037)) (lf 112713432342723) (lf 13282196222757368004680) (lf 125355869110316)) (node (node (lf 10537345169) (lf 6124985639985762959368) (lf 10537345169) (lf 10537345169)) (lf 6107521091) (lf 8121147495) (lf 7527172407557188288576)) (node (node (lf 24741897609229) (lf 8560226080294565445652) (lf 24741897609229) (lf 24741897609229)) (lf 114912724066449) (lf 3211529) (lf 1103489669972656136))))) (node (node (node (node (node (lf 548869) (lf 1130517864806744072) (lf 548869) (lf 548869)) (node (lf 1062952877763674276) (lf 8560054944608236683286) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 941365585509941392) (lf 3178765)) (node (node (lf 1302673) (lf 1130496975293464602) (lf 1302673) (lf 1302673)) (lf 105015911276699) (lf 1153045214564942032) (lf 3244383)) (node (node (lf 101715094462613) (lf 138002266783818) (lf 101715094462613) (lf 101715094462613)) (lf 125907571875973) (lf 1117020816129425608) (lf 1523770)) (node (node (lf 15101075613) (lf 6272568599774962565128) (lf 15101075613) (lf 15101075613)) (lf 120410416439491) (lf 17114783975) (lf 136352327729216))) (node (node (node (lf 4630585349) (lf 1130507969470382092) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 828753601907441700) (lf 11745452199) (lf 11745452199)) (lf 991257) (lf 3326231)) (node (node (lf 14026940557) (lf 1130507971080994852) (lf 14026940557) (lf 14026940557)) (lf 69823350956063) (lf 55531914428452) (lf 109961363914776)) (node (node (lf 102815008792731) (lf 1130534361105285182) (lf 102815008792731) (lf 102815008792731)) (lf 126457260597442) (lf 909391) (lf 1671244)) (node (node (lf 11476967587) (lf 7674755336560062316552) (lf 11476967587) (lf 11476967587)) (lf 114912724082829) (lf 2056413) (lf 8412724213885960978504))) (node (node (node (lf 1122313) (lf 1130496974890811412) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 1071964475802632260) (lf 12550824083) (lf 12550824083)) (lf 14832853197) (lf 3195179)) (node (node (lf 14161207443) (lf 1130507971215212582) (lf 14161207443) (lf 14161207443)) (lf 532542) (lf 61029808136231) (lf 139648178307096)) (node (node (lf 86322065875085) (lf 1130531063107223622) (lf 86322065875085) (lf 86322065875085)) (lf 44535120437257) (lf 7382827088) (lf 136354743648356)) (node (node (lf 125355869642914) (lf 6051207673089068548108) (lf 125355869642914) (lf 125355869642914)) (lf 5302214727) (lf 69826908110942) (lf 139653010145376))) (node (node (node (lf 9887797121270329483268) (lf 1130488178931875862) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1107989974287270054) (lf 7674737355146901635140) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 140202833862863) (lf 3162439)) (node (node (lf 1237015) (lf 1130511270018580522) (lf 1237015) (lf 1237015)) (lf 15235342531) (lf 8781695141208057757862) (lf 112160655638556)) (node (node (lf 10671579287) (lf 1130534363252768862) (lf 10671579287) (lf 10671579287)) (lf 128106595131529) (lf 2023603) (lf 136350985551916)) (node (node (lf 10994520702001000833058) (lf 891813891221798932) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8781650092566125297862) (lf 17249018081) (lf 1103466580228128776)))) (node (node (node (node (lf 1161964990027153412) (lf 1103512759717183496) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1062952877763625100) (lf 7453367393773962166294) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1728595) (lf 3326221)) (node (node (lf 1695903) (lf 1130512368456482842) (lf 1695903) (lf 1695903)) (lf 9224227824150619963546) (lf 843875) (lf 3309929)) (node (node (lf 12416393365) (lf 134705745166440) (lf 12416393365) (lf 12416393365)) (lf 1026930679425286276) (lf 136355080077512) (lf 126456320278586)) (node (node (lf 864778000343957648) (lf 6272631650169745866760) (lf 864778000343957648) (lf 864778000343957648)) (lf 119860459299010) (lf 8121139304) (lf 9371954901322555981888))) (node (node (node (lf 2483200005) (lf 1130514566540247052) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 882806693175001126) (lf 16040452263) (lf 16040452263)) (lf 52232909840411) (lf 3277083)) (node (node (lf 1204243) (lf 1130514568150859812) (lf 1204243) (lf 1204243)) (lf 11732696719070832476190) (lf 9003074085041039229124) (lf 94568200896536)) (node (node (lf 120409073885339) (lf 1130517868833275972) (lf 120409073885339) (lf 120409073885339)) (lf 44535120453701) (lf 140203773452495) (lf 136353133035596)) (node (node (lf 12013854883) (lf 6051198665889813790732) (lf 12013854883) (lf 12013854883)) (lf 130305886822541) (lf 2105565) (lf 9371981927318366765128))) (node (node (node (lf 1188989885655097348) (lf 1103489670777962516) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 294932) (lf 1071965575314260038) (lf 294932) (lf 294932)) (lf 14832738461) (lf 3211569)) (node (node (lf 1220629) (lf 1130512369261789222) (lf 1220629) (lf 1220629)) (lf 12953559225) (lf 131407277777095) (lf 102265050841116)) (node (node (lf 8117414155484147122316) (lf 1130517869235929162) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7047094345) (lf 811091) (lf 7379535393577343860780)) (node (node (lf 125355869642884) (lf 7674521151578461880332) (lf 125355869642884) (lf 125355869642884)) (lf 7449731143) (lf 141304358953183) (lf 136354877866086))) (node (node (node (lf 112710479093893) (lf 1130507970141470742) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989973884518550) (lf 8560199086184591867974) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1008928926708908190) (lf 3293511)) (node (node (lf 152834129723415) (lf 1130517867088445482) (lf 152834129723415) (lf 152834129723415)) (lf 1613893) (lf 1908841) (lf 102266124582956)) (node (node (lf 14966579351) (lf 6051162634893771505672) (lf 14966579351) (lf 14966579351)) (lf 8560226109437932765320) (lf 1859795) (lf 9371954890327439704108)) (node (node (lf 95669055742114) (lf 8781505944386189901844) (lf 95669055742114) (lf 95669055742114)) (lf 6510223437) (lf 3162371) (lf 1103473177297993736)))) (node (node (node (node (lf 1335443) (lf 1130485979237498892) (lf 1335443) (lf 1335443)) (node (lf 516143) (lf 8560199059796312801302) (lf 516143) (lf 516143)) (lf 119860928987282) (lf 3260687)) (node (node (lf 1140957193) (lf 1103509462390210586) (lf 1140957193) (lf 1140957193)) (lf 12685107373) (lf 15369789603) (lf 3219847)) (node (node (lf 50031738724379) (lf 1103490773108179006) (lf 50031738724379) (lf 50031738724379)) (lf 1468216364308684866) (lf 7382777898) (lf 123158187999296)) (node (node (lf 1008911880251703440) (lf 936849886690279432) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 44535388921869) (lf 1153058410315284664) (lf 119860189937736))) (node (node (node (lf 11074084997) (lf 1103509461450686476) (lf 11074084997) (lf 11074084997)) (node (lf 1369129474180087824) (lf 999900283486847014) (lf 1369129474180087824) (lf 1369129474180087824)) (lf 50033282596890) (lf 3227941)) (node (node (lf 3422773267) (lf 1130525563267301412) (lf 3422773267) (lf 3422773267)) (lf 140200686117039) (lf 9003074085041038983332) (lf 109961363914776)) (node (node (lf 981886983952629915) (lf 1130534361507938372) (lf 981886983952629915) (lf 981886983952629915)) (lf 5436416071) (lf 131407076245678) (lf 1867876)) (node (node (lf 1351717) (lf 7010429357724455305228) (lf 1351717) (lf 1351717)) (lf 8707854109071898132620) (lf 2007229) (lf 139651667968076))) (node (node (node (lf 900803498022609028) (lf 1103496267847827476) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819308711) (lf 1044949475108126800) (lf 12819308711) (lf 12819308711)) (lf 69825364451407) (lf 3211583)) (node (node (lf 86321931657363) (lf 1130517866820010022) (lf 86321931657363) (lf 86321931657363)) (lf 5033730115) (lf 131407143526599) (lf 126454307012636)) (node (node (lf 6375596059) (lf 1103512764146368586) (lf 6375596059) (lf 6375596059)) (lf 114912455614661) (lf 2023669) (lf 7379562415175108132908)) (node (node (lf 161635054764071) (lf 6051207677487115059220) (lf 161635054764071) (lf 161635054764071)) (lf 14966989007) (lf 140203773386943) (lf 9371981940512506298464))) (node (node (node (lf 918828891648401540) (lf 1103496267982045206) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 136902151184537) (lf 8560226109981379395658) (lf 136902151184537) (lf 136902151184537)) (lf 1144036915530023070) (lf 3342667)) (node (node (lf 86871620378770) (lf 1130531061228175402) (lf 86871620378770) (lf 86871620378770)) (lf 6778626117) (lf 8121032805) (lf 1409068)) (node (node (lf 15100797085) (lf 7674476113383164837896) (lf 15100797085) (lf 15100797085)) (lf 1663051) (lf 2040053) (lf 8486484160886587736122)) (node (node (lf 1417261) (lf 8560181044298291658772) (lf 1417261) (lf 1417261)) (lf 123709085573325) (lf 3318163) (lf 138001058430984)))) (node (node (node (node (lf 1089541) (lf 1130494775330652172) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 828753601236353050) (lf 7449468971) (lf 7449468971)) (lf 991329) (lf 3211543)) (node (node (lf 5435957257) (lf 1103475378200330276) (lf 5435957257) (lf 5435957257)) (lf 12684992669) (lf 1876069) (lf 9150287705672744402968)) (node (node (lf 10404224882845128286226) (lf 1130517868430622782) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1468229558850871362) (lf 15906480301) (lf 1638472)) (node (node (lf 2885984291) (lf 7674728314962298044424) (lf 2885984291) (lf 2885984291)) (lf 43985633099788) (lf 2056411) (lf 136352864600136))) (node (node (node (lf 13221601413) (lf 1130485979774369812) (lf 13221601413) (lf 13221601413)) (node (lf 1532083) (lf 8560199070791429079082) (lf 1532083) (lf 1532083)) (lf 9224371956933029675162) (lf 3260711)) (node (node (lf 12013707411) (lf 1103475378334548006) (lf 12013707411) (lf 12013707411)) (lf 17114325167) (lf 57731273252903) (lf 119856968712216)) (node (node (lf 15944730714125) (lf 1130517868967493702) (lf 15944730714125) (lf 15944730714125)) (lf 4899528713) (lf 7449944145) (lf 126458467762266)) (node (node (lf 10773348923200854310916) (lf 7674512144379207122956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5436465227) (lf 9445858999802391134396) (lf 139652607492186))) (node (node (node (lf 1155085) (lf 1103509461987557396) (lf 1155085) (lf 1155085)) (node (lf 12013854871) (lf 1071984267011932264) (lf 12013854871) (lf 12013854871)) (lf 12913288357932668928030) (lf 3350935)) (node (node (lf 85772108734610) (lf 1130534359494672422) (lf 85772108734610) (lf 85772108734610)) (lf 14161584323) (lf 135805726941351) (lf 9150359765465805717532)) (node (node (lf 1302683) (lf 1130531063778312272) (lf 1302683) (lf 1302683)) (lf 114912455614601) (lf 2007219) (lf 8043699245025388494892)) (node (node (lf 1400875) (lf 8559964871516177481748) (lf 1400875) (lf 1400875)) (lf 16040714443) (lf 9408965512754617893054) (lf 1103463281693196296))) (node (node (node (lf 385055) (lf 1130531059885998102) (lf 385055) (lf 385055)) (lf 34638576050203) (lf 15101321425) (lf 3342673)) (node (node (lf 1677910025) (lf 134703329247300) (lf 1677910025) (lf 1677910025)) (lf 125907571876035) (lf 136904835916005) (lf 126455380754476)) (node (node (lf 12953297049) (lf 6272559592575707807752) (lf 12953297049) (lf 12953297049)) (lf 12175256455500821782594) (lf 8523800679) (lf 109964048269376)) (node (node (lf 3020201997) (lf 8781587009179482718228) (lf 3020201997) (lf 3020201997)) (lf 123709085556881) (lf 3227913) (lf 1103490769484300296))))) (node (node (node (node (node (lf 286739) (lf 1103503963624030216) (lf 286739) (lf 286739)) (node (lf 1062944631225090188) (lf 936849887629803542) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1008921229322190992) (lf 3195149)) (node (node (lf 1433745) (lf 138001058578458) (lf 1433745) (lf 1433745)) (lf 105015911211163) (lf 6913040483) (lf 3277151)) (node (node (lf 10268893321) (lf 134704134553680) (lf 10268893321) (lf 10268893321)) (lf 125907840311429) (lf 136355080093924) (lf 119859250413626)) (node (node (lf 15100747921) (lf 7010438362724686807048) (lf 15100747921) (lf 15100747921)) (lf 981897982156300482) (lf 2089207) (lf 8265123235300205346880))) (node (node (node (lf 1409392645) (lf 1103490769752735756) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 936849888569327652) (lf 12819226795) (lf 12819226795)) (lf 8120770585) (lf 3162395)) (node (node (lf 1187977) (lf 1103489671851704356) (lf 1187977) (lf 1187977)) (lf 11732417495893935505438) (lf 125909316706469) (lf 1245208)) (node (node (lf 120407194837147) (lf 1103490773510832196) (lf 120407194837147) (lf 120407194837147)) (lf 126457663258823) (lf 8523735143) (lf 123158993305676)) (node (node (lf 12013838499) (lf 8560226073697495678984) (lf 12013838499) (lf 12013838499)) (lf 112713566560397) (lf 2056381) (lf 8486529204579442917448))) (node (node (node (lf 1188963496839159812) (lf 134702523645972) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 409636) (lf 936857586492899398) (lf 409636) (lf 409636)) (lf 14832853149) (lf 3244331)) (node (node (lf 12013756563) (lf 1103489671985922086) (lf 12013756563) (lf 12013756563)) (lf 12953575613) (lf 4353927054535982596166) (lf 8486511163792654336024)) (node (node (lf 103914386186389) (lf 1103512763877933126) (lf 103914386186389) (lf 103914386186389)) (lf 7047028805) (lf 974947) (lf 139653278580836)) (node (node (lf 1026915284114751620) (lf 6272568601973985820684) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6375989323) (lf 69826908110910) (lf 126459138850916))) (node (node (node (lf 9887797121271134814221) (lf 1130494776001740822) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1107989974287270038) (lf 8781541999571487998020) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 140202833862815) (lf 3211591)) (node (node (lf 1252017190694215698) (lf 1103490771766001706) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 14161633475) (lf 9076843046387410583718) (lf 119857237147676)) (node (node (lf 12819095707) (lf 1103512766159634536) (lf 12819095707) (lf 12819095707)) (lf 128107132035209) (lf 2056419) (lf 8265123224305089069100)) (node (node (lf 102816082665643) (lf 936849887495585812) (lf 102816082665643) (lf 102816082665643)) (lf 1712209) (lf 17249018049) (lf 1130488177992351752)))) (node (node (node (node (lf 1204357) (lf 1130534357481406472) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 7674728322658879438870) (lf 1433647) (lf 1433647)) (lf 745555) (lf 3162383)) (node (node (lf 1695919) (lf 1130514567479771162) (lf 1695919) (lf 1695919)) (lf 9224218816401005428890) (lf 811075) (lf 3285391)) (node (node (lf 12416393353) (lf 134706147819630) (lf 12416393353) (lf 12416393353)) (lf 1026932878448541828) (lf 7449698347) (lf 139650460008506)) (node (node (lf 1008893188419813520) (lf 828753600028393480) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 119860593516738) (lf 141303956185273) (lf 9372062987713613070400))) (node (node (node (lf 4630814725) (lf 1103496267310956556) (lf 4630814725) (lf 4630814725)) (node (lf 16040583343) (lf 891813892429758502) (lf 16040583343) (lf 16040583343)) (lf 50033349713947) (lf 3293467)) (node (node (lf 1543675923) (lf 1103496268921569316) (lf 1543675923) (lf 1543675923)) (lf 12953575611) (lf 9003074085041039229092) (lf 8264916047727113371672)) (node (node (lf 120409073868947) (lf 1130525565414785092) (lf 120409073868947) (lf 120409073868947)) (lf 4899528773) (lf 140203773452463) (lf 139651667968076)) (node (node (lf 15235080355) (lf 6124985642184786214924) (lf 15235080355) (lf 15235080355)) (lf 8707854109071898132676) (lf 2105533) (lf 123158993305676))) (node (node (node (lf 1188989885655154697) (lf 1103490770289606676) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12819308723) (lf 936859785516154954) (lf 12819308723) (lf 12819308723)) (lf 1826911) (lf 3244337)) (node (node (lf 1946329107) (lf 1103492970520854566) (lf 1946329107) (lf 1946329107)) (lf 1153027620231151800) (lf 131407277777063) (lf 109961632350236)) (node (node (lf 1302559) (lf 1130525565817438282) (lf 1302559) (lf 1302559)) (lf 5436416009) (lf 811059) (lf 7527109346167288709164)) (node (node (lf 161631296610338) (lf 8559964867118130970636) (lf 161631296610338) (lf 161631296610338)) (lf 7449862223) (lf 141304358953151) (lf 139653412798566))) (node (node (node (lf 112711552966797) (lf 1130511268676403222) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953526425) (lf 8560226107782356140102) (lf 12953526425) (lf 12953526425)) (lf 1144037465621479582) (lf 3342663)) (node (node (lf 152834129715218) (lf 1103503965905731626) (lf 152834129715218) (lf 152834129715218)) (lf 55530505150531) (lf 7047274597) (lf 105564659515436)) (node (node (lf 14966841503) (lf 6272523563778688778248) (lf 14966841503) (lf 14966841503)) (lf 1044945627757707400) (lf 1859763) (lf 109963645616186)) (node (node (lf 102266259734699) (lf 7453367392674450538516) (lf 102266259734699) (lf 102266259734699)) (lf 6510223433) (lf 3187075) (lf 1130494775062216712)))) (node (node (node (node (lf 1597587) (lf 1130488178260787212) (lf 1597587) (lf 1597587)) (node (lf 909359) (lf 8560226081394077073430) (lf 909359) (lf 909359)) (lf 565269) (lf 3293455)) (node (node (lf 139277) (lf 1130534358689366042) (lf 139277) (lf 139277)) (lf 12685107357) (lf 15504007363) (lf 85772107743256)) (node (node (lf 50029859659795) (lf 1130512370872401982) (lf 50029859659795) (lf 50029859659795)) (lf 12027736546106405347394) (lf 6577274922) (lf 125357211287616)) (node (node (lf 1008911880117485712) (lf 1071957875511640072) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 42336231399437) (lf 1121531563521933496) (lf 123158724870216))) (node (node (node (lf 13221568645) (lf 1103512759985618956) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 1044936279760633894) (lf 1466419) (lf 1466419)) (lf 122610245066955) (lf 3162407)) (node (node (lf 5570256915) (lf 1103509463061299236) (lf 5570256915) (lf 5570256915)) (lf 140200686117023) (lf 1892455) (lf 8043681219631762702360)) (node (node (lf 981886983818403986) (lf 1103492972668338246) (lf 981886983818403986) (lf 981886983818403986)) (lf 57729796874311) (lf 139654017433774) (lf 1884262)) (node (node (lf 3020202019) (lf 7231790286609372577804) (lf 3020202019) (lf 3020202019)) (lf 8707854107422429315212) (lf 1941725) (lf 9150593979034708475980))) (node (node (node (lf 109960827576452) (lf 1130517865612050452) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819308695) (lf 1071971072872398928) (lf 12819308695) (lf 12819308695)) (lf 12913288357932669026382) (lf 3244351)) (node (node (lf 86321931657349) (lf 1130525563401519142) (lf 86321931657349) (lf 86321931657349)) (lf 5033746499) (lf 131407143526567) (lf 136349911810076)) (node (node (lf 4228112407) (lf 1130534361910591562) (lf 4228112407) (lf 4228112407)) (lf 128106595147973) (lf 2056437) (lf 7527172396562072010796)) (node (node (lf 15503515811) (lf 7010438369321756573716) (lf 15503515811) (lf 15503515811)) (lf 16040730831) (lf 9445881521099734106334) (lf 9372063005305799114848))) (node (node (node (lf 918828892453732493) (lf 1130517865746268182) (lf 918828892453732493) (lf 918828892453732493)) (lf 136352328261784) (lf 1843297) (lf 3178833)) (node (node (lf 1253401) (lf 1103512761998884906) (lf 1253401) (lf 1253401)) (lf 5167947781) (lf 7047258185) (lf 119858310889516)) (node (node (lf 15100797081) (lf 5682263782215928414216) (lf 15100797081) (lf 15100797081)) (lf 6107537483) (lf 2007269) (lf 9371927876426256826426)) (node (node (lf 3020251173) (lf 8781541973183208931348) (lf 3020251173) (lf 3020251173)) (lf 123709085573321) (lf 3350935) (lf 1103486371437723656)))) (node (node (node (node (lf 872488965) (lf 1130496974353940492) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 936849887898239002) (lf 4228243495) (lf 4228243495)) (lf 794649) (lf 3227927)) (node (node (lf 663569) (lf 1130496975964553252) (lf 663569) (lf 663569)) (lf 1564735) (lf 57731139018789) (lf 94568200896536)) (node (node (lf 10404368998033204142098) (lf 1130525565012131902) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 127007486189767) (lf 1957999) (lf 123158724870216)) (node (node (lf 3422855203) (lf 8560172030501967134728) (lf 3422855203) (lf 3422855203)) (lf 114912724082885) (lf 2056379) (lf 139651399532616))) (node (node (node (lf 11074183301) (lf 1103472078591655956) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 891820490707484740) (lf 1466531) (lf 1466531)) (lf 9224371956933029609626) (lf 3309863)) (node (node (lf 14161191059) (lf 1130496976098770982) (lf 14161191059) (lf 14161191059)) (lf 17114325151) (lf 61029808365607) (lf 123155503644696)) (node (node (lf 1946320908) (lf 1103503967784779846) (lf 1946320908) (lf 1946320908)) (lf 57729259986953) (lf 909417) (lf 139652607492186)) (node (node (lf 125905692565667) (lf 8191020978444014092300) (lf 125905692565667) (lf 125905692565667)) (lf 5436465223) (lf 2089087) (lf 125359358771296))) (node (node (node (lf 42334217805837) (lf 1130531059751780372) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819161239) (lf 8781532989073698357310) (lf 12819161239) (lf 12819161239)) (lf 12913288357382577569822) (lf 3178821)) (node (node (lf 83572884127876) (lf 138001058709546) (lf 83572884127876) (lf 83572884127876)) (lf 15235326147) (lf 131407143297191) (lf 109961632350236)) (node (node (lf 1302679) (lf 1103512764549021776) (lf 1302679) (lf 1302679)) (lf 128106595147913) (lf 2056439) (lf 119858310889516)) (node (node (lf 3959791659) (lf 8559982885914686996500) (lf 3959791659) (lf 3959791659)) (lf 14966972615) (lf 17249067257) (lf 1130484879457419272))) (node (node (node (lf 647199) (lf 1130534358420930582) (lf 647199) (lf 647199)) (lf 34088820293674) (lf 17248821471) (lf 3178841)) (node (node (lf 1677893641) (lf 134703463465030) (lf 1677893641) (lf 1677893641)) (lf 125907840311491) (lf 128108608659657) (lf 136350985551916)) (node (node (lf 15100780697) (lf 7010429355525432049672) (lf 15100780697) (lf 15100780697)) (lf 113813212455107) (lf 17114800375) (lf 8412616123096857378880)) (node (node (lf 95119232770189) (lf 8559982887014198624278) (lf 95119232770189) (lf 95119232770189)) (lf 123709085524113) (lf 3260681) (lf 1103492968507588616))))))
set_option maxRecDepth 524288 in
private def p23830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc5614b858042011a5c1c56b0abe2c641344b8191a2131449c4b7f8d2a181a5bec59d1106223c2628acd11192dee052803b00e12cee59d863a96f30f7c5b04b778c1e1a4c3024b75806201c25a2c5a70b4a00c4019814c961b0f4458645f787920f3449c45f58cde020c2fb86188bdf18dc31f85ef0bea17e43368b448be717cc5b9c61301052dc62a088ec96df020c30786130bde17cc2fc8669168b2d140254b6d81060c5c3098b6b8d2219a25b4c1ff03dd2d9e12b890a96cb06840e84b0d8b3a2c325b1c2d706392d862ce859b08e92d7e00a81f296bb089c0f9464d959a2502175c2eb16562c0412a864d11bd2d6e2ce859b07860f3c4768a8d11e12d6605680b3162e2212411c88d159a223a326c64b05d60954595822b0b3e166c0b082c104be19344114b57808e000407348a3806a2a82326c86b03f2087432681510166025c10e88a301220eec5aac0830c262d4e2f9861f01dd228e055854112111936161888715ca2c6c00780150276070c45180970052018411a86070d2a19325a8c3d101210bae0b082ea969f2ce40414b438d22187a59dc6910c252ce630a862101cd0bae11580a305d600ec59c864b0b3e166c16080910586097c59e8b3b03ea2d0a5a6c541100919462fa8650968716742cd8b4316922a345a581510a8221da5a5c54111212d265a3889302b221925a3c15102aa21e25a2c005062d2d0e1dd81a30ace157c5a1809f01362d143f888ed15420f4c27081da968b027c2ce8b45159a0f4c287894c968b026c0d185670abe076c2708b4516820f442878800968b2cdc02b4b43842e2bda5a0c09f0136201259dc1a30076070a175c22b1672192c2d385a30b3e166c2b58569040a2cec0b082c10586095412f80a301222cf457880cb1682237c4358887043a05441dd85690ace2bdc04f809b12121fd401883d107a601d400d83a905d52d065a088a295e305245784b4183ee237a30dc6930c352cfe023808315eb2bd42fc462d8d1e18b259dc5a70b4608ac59c82050c9609540eb8b3b11be077e2cf859b03be1c3c294870c9677166c38085290df92ce62cf81ab03e52cce1618ac8963b184c58ac5f30c762bf2325c64b162a169c2d18205044e2c644884b1184262c1658e80828c9705843254ae9962218da325cb0501ee2ccc59e8897162a07fc47c82110c9617bc30d863715fa237412f887f15d22cbe0a880e68c972c1407b8b33162a2ce4407809b03fe23e410881f50b3e166c2b5855f0bf2192c0238b3b046a00841618863058204341158268960b2ccc58a8b39101e026c0ff88f904222cbc2cf859b160a0b040c6822b029223744318afd004218dc2f785f9008e244407c825710fd2cf60a18b1a967703dc08080470042218a59ccb3300762a944884b3789fe0722564c2351592073a59ac6930c6d2cce5958b1496631a543144b2b8b4e168c2cf8209041a089c5954b2f962a169c2d1859f010e028c1048b2d841a2cae0d281f2965316742cd8acd074e0e944a4893512c20b4c1968b2312ca2c9e1ed8474964b1a4c3324b23877e0554590c0830c2617cc3348314963f1a543084b15962a244258ecb0b0c2d2c6e2cf859d02692c5658a8b198b3e166c0b082c905812c5e0b38ae4962b021c58088f90dea07dc45d81f9107200ec038808b04ae21fc01d81c3002a2b940a48897016605444318aa5101e03e4010809b1627039c023861b16231a4c2fc4b0f87220df2580c59f16012c361d2838a95d302b40598ae89617073c584c5f50c7d2c1e087803100a52c161648910960718fc04185f50c2d2be62cf859d15f12c0611381ee839b2a344b241c5838a00440e64aff80fa2bf60d081ce95f711d44b24af9818204e257bc2350106192c57ac6930c1d2bce2ce809f046a192c2f7860f01060ef41df8aec95e300e40384aef8b3a0f2c1e38aed92922b344ab4aeb85b20c92547c037151d2ba6572889695cf15f42e34ae58b3e167409c4ae387be11d2570c5790b192b7e1ef8484835f06b40d7857295bb01ac1dc4adb8af2172256cc08f08e5179e2c185750bce09c42ca4ad78b3615fc2ec4ad58b3e0a2c146824303d92b4e00a801709350a6e14d85bc881708940f644018802022420541a7834e06941474ad185160a3c0d28acf844e07b254ac2e115292b361ec82e1071d2b2e4d189a706762682564c6370d26192a147c59f051d194e3498652958f166c2f18ac5853216f24d1c34d066a268a561c0a702160152560c66b0c431a3c3104abf86462af626584d10ae506a60d381a90ae52aee1ec832095730f6c1c74ab78b2216041944ab5814e057c083818c95670f8c0484ab188920ed2557c3d5155b058c2364aab8b02165a554c01701c12a9e053815f020e063a552c0a7021e014a341c6930d052a8e08080b901b5065e22483b88323065c042819095430d9c02b45998aea166254fc5750afe165254ec47d07aa102254dc08b03252a661b28056952f0fc433286930ced2a561ec83868907120c24085bc952720042168808950f0b6c5434a9187a60d54237c2d9064511ae237808d08d52a0e1e98a82951f02a41b18056951b058c545c47d07aa11c2544c0a906c60152543c39f07a20e1a542c3d306ba0c82541c35d08112a06226829d0b7929fe22685bc94fb0ddc2184a7b86ee10d253cc3f707fe024253bc0c90265) (q (ReplayFast.packedGroup 6 0x307c5918c3298d7318c634cc51085a24641178b191209319e4ac83bd18ce2c444784c6792b20ef45ce4bb78b36167c13e88f117d608a462c81f311ae253c0cc81a5043e22d40118bb7178a25625dbc59b013a0ef441e8083096e184429d869507c217c45db894098cb0f7429b4c6387ba2eba630c22f0a6d317e051809098bb246412b890498a310b408c859b0b3e09f46288c3117d608a40f9819918b224e462a83d30a6d316e052820c98b3167c11481f30032315e2ce83dd071d31562cd8939129a23441f0809d0782087c29d8c53896e20f2628c27d085a045408c88150b3a0f2c62783e701560f5c62588eb18720e2c04a801f01220e44031820f16ed313e1e5842d102a16942ce85a3188a0f741c5838f05a20b6c1dc821501462c8c048822911d931162cf88eb129a2fac114809d18893136107853698970f5c624c59b188f08a429b4b23813a0ce45914c4583e60ce446881a5043e22b4621c083004631063098c3f8bfa012a3dec59d0b36238447888f90b861ef261ec833161a256261dc839161a258260fc91f123a20942168c1e987323c440f88ed085a2c3447548158136205261bc87111d2245c059827d0245186630c8082986b21e42168872985f303c6174aed8b3a2bb2619c59d122e247c566842d123130c65d0842d11e130be470821d124930b61c8838a985721e442d8833016604f408e4bc39786225a614c82d0a1e20e2607c21b181d308e30986910cd20b4400c833318160c5a609c25512152f6e2fe867a96a7166c6094aef84fa00241bd812290df086c4374815811a022c2cd8537102921b619f8b6e902b20545f582eb183a05740a7808d0b3a21b45a9889717fa057c0b1887f12ca02cc57780830c22184c34a86910c5219a4091842d12ae2b341c7894905a20b6c18a833312692d4e0ae881505d62fac60e886d029e02342ce8b530a1e308c04186130d2219a45ed8c29111e2b341c7888d17bb0b4416d8bdd06292f6e61185c30a52058c046859d129e2b341c7894105a20b6c5ed4c238b3a0f3c6114c2984fa053c613c0830c2a1a3c32c82ac96b707dc3a94b53829e22145ad815f010621a430980b316a530962e1842d08bd308e1e681630c9921b60b18889123e057c43680b3029e30345aa45f78bee25241e289569843183c0414c1f961a246260ec211042a238260cc885182f068441e48238b3a0f1c1e58822981b16741e383cb12322b3448b4c05980a088411188c4980b237410f8924902b057c40a464d8c9a253a5edcc0d125d2c0e2ce859b11c223ac2e1842d0fa521be2e1886b84fa0ab240acc1f1832053c045859f10ce21e460e8c05102a21a40f98019182e21fc110886b013620f2435c08d096e13141948870907b2c0c0e8481598320234045859b17b630644338219183e21e460288150a1e21ca40acc1d02ba21940a7808d0b3a2b341c78871002e004c16882db098a21bc0128333062e199c33486950d2217c4309800d010602c404a883d102a21ac086814901b5307e2b5855f02de05b41364c1d8116167c0cc81a103e621a260dc08b0a6d3066072808b0ad6157c5c1826c854f09f41534c17811a022c5d74c15896e14ea609c4df0a7504de00f8021103a04dc4214c11804a0d2c0244bb58b3a2ed2607c22311f130361998316981712dc0ed4b1396ae1a2431f81cf000e000c5894b578c02188c5ab4c09879e2bba59dcb3b03a9301e3478658980b16741e383cb10e62b344384c03968618aa58fc00d01062c7c2f84c018c2e0794324c6890c912ff65fe889697ff05b407a4bfd84fa23e2331c6910cc52fee0d282088cdf19743374bf98d1218ba5bbcb7701052fde01d81ff034a070a5f9c09517e52fd607c884897e701840248bf18bfa18225f7c1c310352fb62d385a304192fae2cf8bde8c1b19f432e860c97d30f4c5f3c2d906412f9601f80de97c70d6c1934be1806a2a925efc1ab044a07ca5eec333111511ae23b846a95eb0ce40418af500912f6e29b887e962f058458b8b3d002a003c59581c297b3185c0414bd791122be44364bd590d62be44434bd3847209225e8c56b0abe09b25e7cb65179b12dc2984bcb8b3e07c40f7801501162b9257cc16515f104de2ce859f026d2f262ce859f003e0084412884b026f02ec0a2813695e3028c5784bc78b3608bc5e2c3d70a6d2f0e442850f111d2f06053810700a52a4e54987e6977f166c1f18536977b0f5c0484bbb8422084c45f4b5991e22d645dcc15901dd2ede16b800c976b0f2c1e38b8e976702845ba4bb1845e2ebe2cd8536975b02ec58b4bab8346070a5d4c59b011a14da5d3c10f0592029c0c6489f8472091a321c6930c85206e44f881b103d2e960508052974715044a64ba18b3a23ac56688e8962306845884b9f8a461d2a5cec2270b3e07cc0cc8b10973716741c58b890722007c0314b9995fa075426288e8972f1a4431d4b9590d221143f88b9181f2039a5c5c09b012e1f6a44fc1fd03f2227a2fec6910bf92c1e12b82eb160e192c2ce859b10ce2e2c0ac88d7151a2e52583c093160d2e2e17588671716192c5c8821716a92e562a088d49727143c4684b918b3a0f241e68b8f91a22b344664b078136025c3f78b0710392e2e05680b317152e3604f808297172c5c4414b898b3a2b341c58829074a24f25c3c47511e1206e0fb881a9587) (ReplayFast.packedGroup 6 0x19c2f98beb05d623822f9c07700ce197c08b8c0902aa16742f986eb011e083c113838f1866231416d84c50136317448946eb8be601dc033865f022e026c10b859d0b3e07cc00c838d07220e3c1e881ef03ea157c566856709d630240aa80830c1e1a4c3028b3b10520e9c29186ea8cbf192c49245f380ce01dc604815511f222fc4708221013617cc30f8b5910d2095c46f4067822e01dc60481550b4e16742d18953011e083c1c5838f0722006400982d105b6019c5f58c3111ca2c8c0128333013630e4041805d0c1e082434986050cbe019417c881b093a071a033c1170b3a254c047838f0032083c2cf8b1903e2026c0fa80770abe167408b8acd0ace13ac1c782db071630240aa859b0b3e020c30786930bf2308c2e186eb07ce2c343bc80830c1e1a4c302859d07160e4408a8067173620745f1c4c50c8d1bae2d2859b0b46167c1dc806f17c6166c3754c23929224d4012833300952c6608b859d12a6023c1c782d1041e01dc61888f916462c6404a8c3892a7045c03b8c0902aa167404d895317d630c4607808318d22a1c1e888e518460e3a634cbeb184f23b4594c54111f1254e03b829f180a157c2ce8117159a159c2758c0902aa166c2cf80830c1e1a4c30289530b862c640f781f300320e3c1c683d116522f8e08a87798a421de259dc01f00c92ca61c881f50106183c34986050abe159c275859b00ce20a403786eb8a421baa414c831103a20a419c84c516dd2c662e180771812055414f8c050106184c34886690c1e1a4c302855f0b3a045c566856709d6166c2cf8c31117e13143bc8115163223b461c83d1003e30b40314b1986720c6a4a9c8150b3a167c47c81ef03e607d400c81a5071a22ec1c88b290046019441c4117885a01dc6048155022e254c4758b19123208ac04d8c62963310b44a988eb022e083c03b89571812055413e85c30136309a4a9c0771812055408b820f085a026c5f588d112ae023c58c8647096e12ec5c08be312a5191e59d8082822f01dc2168957022e23ac10e8c0902aa191c04d80828c8f01dc2168957022e23ac10e86130d2218ec323891915fa0bac46846478c2a1a3c32c8646822f026c08b4c6396222342323c64712ad315657e88d0963301dc216886f9746255a323c15510dd045e03b842d12ae30240aa859f17d607cc468819904422c1203bc59d163201dc08b8acd07ba31641c7894111e20b6c4978025066631544ac8b0d10660254631820f045a235c0fc81a103ca012c2fe864698ab02741df8baf041e08bc48f81531881045e03b894f022e3154107822d045e08a446b891f11e2026c0d0815306f20f5c633c59b176d3156636811696cf026c1e2886c822f01dc4a7859b12b202741de8117011e083c116822f0452235c48f88f10342054c5db41178b36045c29b4771877a0b5c2f6c339062d045e03b894f12b20f844a082d706721dc448f811711e217b4496cb67168d22d657e88c90bdd17b62cd833900ee253c16b83bd125a253c1de809d0cd21a4430982110105045e2cf8959013a2fac0f988d70332069445a8023009617e434985ed001a045c633477180ee0f844a0833905ae0ef404e859b02a61dc4478821b0106184c3488669125b0c5c464c4b70a651dc62cf8beb03e6235c0d2821f188622d203bc59d0b3605542168077011e083c116822f04521dc449688e1186624641c5839f071e026c1688bcd119124b63b883e700ee08a4116820f011e10b40aa8b190b3a31a4566838b073e0e3c1688c550136166c29884b7119224b446648c9879617cc334863b062e0ccc5b288c898ab10b40aa8c391742239404a801f07963152634c229045a083c04788eb11a2026c4964c4f81360f2c25e886c925b06842cd8531096e074441e863b08aa1a44323865703ca08cc154477180ee08bc107808f085a16743b88c33123224741c782d116451dc603b822d041e023c21681550b3a166c3b88c4f159a0e3c16882db179a24b262ac33318833104041492d82aa315449e892d01360f2c62ec33316dd31560aa809d07822c8c60b88cc989f166c4a688d1013a0f0461ac1a1176f2f3441e477180ee08a42168155189d01de2cd8bc50b3614dc03b8771085a05541dd83dd18ba253461a809d016608445aa4771885a05542cd853707760f7448c894d11d602745f58b9d11a101de2cd8bc50b3631945db821b18aa10b40aa8b190b3630d44a680b3013a0f04041860f0c22184c34986950d2219dc31486450cd2047429b894d0782027404483e112720ce43b8807703c931562cd8bc518a9316e2d385a30b3e07bc0f98091034a316a62acb190b362edc10d8c650b3614dc216894d013a05541e080830c261a4433486110d2a1914314860f0d2619dc2fc881501120f8449c83390ee2079403b811d015a0004628c049181703dc07a47718332002c0d083171816234203bc13b0b4a168c0fa877100e201dc01e83ae8ee325341e085a50b36168c2cf83b5105a017c3b8845307e12ede2168155176e3164627cc4f17412ede2cf894d11d60f045f581f3188a066462a4b198232046c6288b19045e2edc48f4b19976e247c58c890a98a3045408c8c5118d20f9c635820f045e08a460f88e1181a025400f81f916ee0182636c3d7175d31a662885a50b3a168c63483dd07160e3c16882db07720174635820f045e))) (q (ReplayFast.packedGroup 6 0xf741c68beb011e166c62688e0871b19941c6877982a62d4a1c6c6650ef20e340ee8339116a309e2a088dc916b020c30886950c52183c34985f900ce044c618804b098a000432f8bfd02451de660282170c950e362d185a7011e167c1f38665184e07bc0f981a5041a006418980830c1e1a4c2fc838d07ca15043bc438d862616741c683a70a82308a332c08f067220542cd859f07c6199403e815518ba235c16082c3188622d44784c43811e167c0f981ef033207d456446658cca07745dd8665011e0f7404186130d2218ec62a8ba38106184c34886690b362e8a332c59f011e166c62183dd067231d40f981a518fe084c468889b0046012c2fc86930cca2e8a63fc08f0b3e0ce440a859b05820b0c63a81ef03ea2bda63ac59b117e084c63a4c7b84fa1c1a621c3dd011e0ce42cf8c7f18f607cc0d28c81118a22941098c429903166c626c215189931fe1ee808f0b3631f61088c4d989a020a63dc08f0b36238445f821518eb23246184c7396f230f2599cb3318e231cc63a8c7918ee240263cc91d07a6245a63bc59d0b36167c13e85c30eed31d6638896107a62522639c8ed07a623a2638c3d707c224f2637c3e307ae256205ac27d016931ae23a8c5c920316744a088f112ca2b344804c6988ea130e4b288f109862406287894e8b830f844804511862a002416b80ef10e502d63bb80830a22170430886950c5202d40914c5d82a6055448f4c4d919217b630986910cd2184434a86290ee217b45cf8918988b086457e4c3d8b3a166c546893c816f1ddc09185110b8202d605b80b50aa530ee3338c398d2a19ca619c59d07820ef43264c318106183c34985f90096000c41e4c2d8b8611e422d445f8b86117a60fc8c50cbe304e26285230fa52e8e4648770973f054c033800905ae048c13e827a88d72ec432f406780ce16742cd881508d611d25c0c59d0b362e025cdc59b18992e06546891c96e316741c7446b88d6019c1f1865f16e215045994b7188d6019c1f1865f07be0f542b3855f0b362dc448e82eb11aa13ac2628b9e96e3019c1f1846b16a7150432f4b3387aa0f7c49e446b81361674033859b102a2c9c2354b23868a0fc2235c067102a16742cd846b077611d2414c22d16a511ae4148067102a16742cd846b1666143c5914b3388d6019c40a859d0b362ccc23a4b618b362d82599c3df07c62522235c067102a16742cd8475105211ac287806707aa2e8a235c0670b362ccc235895716d30f8c5b0c22d0a6d2cce414821b02a6020c30986910c7611ac4688b6516231234289446b9052086c0a980830c1e1a4c33b806716220ddc2354b11902a16742cd8475125b0f541f1896088d716742cd833908d60fc2414c067125a20a2497c59d0b360dd45d083bf151a23b2496c59d0b362054593482980ce205403b892d1052019c4978beb160e0f545b84b07902a2d82497c82900ce24bc5888b0696472b8c49c4b0780ce054c5838b19902a16742cd8ae311992c1e1118083102a16742cd8b070b3e07cc0cc86130d2218ec11181ce9623088c0a980830c261a4431d8313162223445c081d49623020c40a859d0b360b5c4a98a8b160f023c23a4a8b8c221a542f8860f0d2617e42cf81f3002200540cc81a51136008c0068047016203dc06f884292a720542ce859b0b3e131423a808f03e6066441e492f8446054c04186130d2219a440a859d0b3623ac45f892f15c623a2497c8150b3a166c2628771151623b2414c06700ee2054414892d96f217da414c8f917d60a7c6028153102a16742cd80830c1e1a4c2fc877915c625223bcc33d102a16742cd859f0096007c0118475107222ec0478b688dd70f141df88eb189625322f9c59f119a23a411481f30332074203bc59d0b36205403b427b91d6312c62241178b3a166c03bc3e308e9019e2ce807700ce045c566894104f61bac261891f125a25942f9821d079a0684262883c89871bac0a984c28dd7025404e8c3c8987259410e859d159a25041e680830c1e1a4c302854112b22c341e8870f106509ee03b806712ca167408b8acd12820f344788beb11ae0884262809b0986247c0a9827b0b3a2b345b7894084f71674566894106660ce44978a8712b1045e04d807700ce25944a78117123e130c13d45f39826235a261c8150b36167c5f582271602235c0f982c103ea088425fc1991665045e03b806712ca045c5f5827b8a1e23c208bc06711ae01dc4b283c902a6088c04186150d1e196421781170a460ab208bc153044609ec32384c3097e154a033c077022e019c37585f30ef2025404e82eb183d1de60338077022e1bac2f9865f043a30240aa859d0106183c349860505d6150448e8829183d1c3e0fc87788be7055413e809b0be6170c2cd859f0e1d17ce604821b0106184c34886690c1e1a4c33b86050b3a2b342cd859f1292254c2f9870e92a7167461d8961105307e41e88779985a2cea375c09b00ce01dc375859d022e2b3460481550ef230240aa865f043a020c30986910c7620a4492c4c516c920a64628b0711851de658888cc8dd701dc2af859d022e2b342b384eb00ce05542cd859f04fa1bac2e187788dd71bac04a809d18751bae46e81a1043616745668c090106183c30886930d2a17e432281e5184607e416d8839074e0e322f9c3390b3a114c18a83f105a20e441c6406780ee) (q (ReplayFast.packedGroup 6 0x1de413d8beb183a020c30886950c8a18a403388150b3a166c13e81230242001c058813b03ca07d40fc81f70cca130c2f98c7718d117ce4318839117600fc2f944c38b3e1674033827d0b361ddc04483d507a2130c61485c300e2218c01f88ba8ccb166c2cf859d0eee148c4b045c186b6134c19345118a2209ec1c68067102a2fac2ce859b08ea1ef2288c27b17d602d447688e1071a23e43bc8c1d01061854347868700ce0f5422f84c2871b02d43bc827b17d6307404186110d2a1914314859b045a0e34288891d07ae14ec41484b7099e245c43689228a2308b405a806704fa048c0908007016204ec0f281f503f207dc6368857106222c45b0803f011201c21c6c22d17d6166c47683d70a7620a425b84cf11d221b447a427b816a1de42ce827b180a020c30886130d2a1a4431486450c7614441c685c1122e197c566850f1231170603380b503ba2ccc602877904fa048c00381e503f22e2457e8b9311b90e3628880b50ef209ec60280830c1e1a4c2fc8067102a16741c6891d122e31e446288e1159a316c48c80870b822a4448980251135170604186110d2a19cc2b3855f096e138c41e835b0fa50e3628880b50ef209ec60280830c2a1a3c3438067102a170446e88cd117e2c6446a83d311ae316c2e1838d08b5170628880b50ef209ec6028775103a1704323808f096e1484041860f0d2617e44a486651137012c1958326903b144413d80b500ce20541188b33015602423bac9610bdb148432345c18b3e1702288c0b50ef209ec60280830c261a4431d86110d2a1914314860f0d2617e403383130a2217b43ba827d118a249432f47758abe159c27580670b3a166c2cf8777024604843ba8007016204ec29481e510c6308c0fa81f9008220e42f9c0a500e117b62af827b0ace0c4c27580670b3a166c60f8067016a09ec2888779180a020c30a868f0d0e17b446e88bf0be62c1c22f88d68be7023c1e88a8b05ae23422f6c067016a09ec2888779180a020c30986910c7620542f6881d18b6021c2af8567062613ac033859d0b36304c03380b50a220c4c04186110d2a19cc30786930bf216745838c2312ca2a1c627895712d20b5c1b085f2903b0c4c5cc88f88bdb019c05a827b0a22157c2b3831309d61de4602859f011e0f541e885ed0b8317040f945ed91f2130c2628b028a23157c2b3831309d616742cd88d51826258213dc0b50ef2166c13d8c710a2208442f6881d186a231240ec0830c221a543228629016a31c4033827d02460484003813b03ca07d40fc81f718ce20722f6c0b50ef21444108827b18e2166c61a88d48a2302d43bc827b18e2144462488e08a2317b405a877904f631c410a8c49174222fc288832b0106184434a8673016a31c4033859b0a6e14c40438c530fa710140058b0e8ef3054c5c08c5c84f709ec3bc821100ce020c30886950c5219143e988c504fa048c0908007027607940fa81f903ee207640e8b7b11351f4e30986910c760f5c2cd8bce8ef302d4033859d0b3e31ec48e427b80ce16742cd85ed07ae312c5cd88e102a6020c288861106560ccc34a88e50c5219cc5438b9f0a6e09ec04385f386fa0e4420245ed816a167c46a88ed123a087c11481f302a617060cc8b04871b11dc043859d0b360f4c2b3855f081214841ad84e30fa502d605a83bf07860ef4619807715d902d605a87790a8202d42e08beb185e019c1c68b5302a6020c30886950ce618a430786930bf2044c2f645c18be620542ce859b18d6150405a8c050106183c34985f9071a17042f988dd0cca012c195834517ce24d2332c003160917ce05a85f317d630bc5a981530106185434786870c221a5433986290c1e1a4c2fc8beb016a0e3403381130b820f7c4808c2d0bd917ce05a838d0b820f7c62e80b5180a2d4c05a808f0b3e17cc0f98199160a309a2f9c0830c221a5433986290c1e1a4c2fc80b5071a019c08985410bdb2bb447c8bfd15de19941f5837c8b8315044a440b5871a02d42f68b6104aa17022f6cbb107c60f844668941042605545ce8083163a23a205ac38d00ce16742cd859f0bda2fac5b08c1d07c60f741f08c5d1272250448b80b511d117b61c688150b3a166c2f68c6b071a17b42cd85f3118a31241098c3511c117ce1c682150106184434a86730c52183c34985f90bda019c2ce859b0a6217cc13e86650246002400383eb18a60df45c745f38b360e342f68531096e14dc11480830c261a4431d85f30a2213341a888f48bdb166c04783e307c231744668917043e020c30986910c7623244668b650be50e362f6838d0ef31504325438d871a20542ce859b18d617b43bc8beb11691de62f68c0516b21de40414b59980a0ce430786130d261a442fc863b0a8223745a3c04b1653000c0e745ed871a166c630838d16c220542ce859b18d60ce42f682110106183c30886130d261a5434885f90c5218ec332827d15fa23122f6c5ed042a084c46245ed871a0ce42cd80830a2231641148c150bd914462cd88bf179a30c21c6c5110ef20e345f5851105d622d661783390106183c30886930d2a17e43148b290cca09f45a9466580ce048c000804a8a230e341f1851118ba097c5a3451187ba0f8c1c68beb0672199412f88b504220ce404186130d2219a430f8510916b23ac43482d716b2189433783148ccb0f74047859b18fa) (ReplayFast.packedGroup 6 0x7341dd8bb10089073602281cd08d6089c117864b0106183c34985f90fa6143c631446b95f22e0c02241cd808a0a7c033888f110607341dd83c908d50736033804501062e743098b151109011603388150b3a167c022888917ae2be409c809b002a005c05680bb039a24641c7808f07760f741e883db03e630bc32f891f02b217ca0e6c067008a2f5c444859d0b3e205409c80bb109603e4056809b039a23145f588e1183a143c32f85f7169e056448f864d87c62d822fbc3bb078a20a448b41cd80ce01145eb88890b3a167c40a81390176212c07c8b1b0276026c5e48b850bf61a5430381cd02b2247c5c08b3d104a17b61ca8062839b01140338bd7111216742cf8815027202ec42580f901362e142fc86930c1e084c2cd808307760f1c0e6404580ce20542ce859b008a17b45f58c1d0c6e17dc2ce8acd06ea019c40a859f0c9a2bb44468139002e0e3c1e88541127919362ce88150b3e19cc32681390136005c05680bb071e0eec1e886eb0be7020c30986910c3e15042f988768dd721fc4318961004203e457a464d80ce225c04d83cd0106184c34886690c9a2f745b8467380ce205457c889701360f34041860f0d2617e43268b71002e0b6c445802506663142326c067112e0f445a5463787ba2d822f6c59d008a019c40a859b0bda17de59384c28bdb08542ce8045159a019c40a859f0bda2234466809b15f204e405d88508bdb01142b5855f0eea085409b837500ce225c4418b7d079a026c60c85ed16e20b6c4458333186117b60338897079a0dd45be864d110504de2ce8acd00ce20542cd83dd18b22dc400b82db15ca222c4468883110a0094199809b009617e43498637179d011609b85ed17d61de457c86eb026e17b45f587790b3a167c40a8139017602b404d8af9181e166c022887310a603e459c80830776302423a894e808b04dc2f68beb0ef216742cf8815027202ec056809b15f2303c2cd804501060eec1e383c915f501165f58673008a184c348861f0bee143c5ca45f78c1e1a4c2fc881d10c517b609b8c050bee1c1c0338815112e223c4468883079217b45bc84c28bdb026c2f645f7826e1ddc5f5877915f2026c3758c0f0ef216742cf8815027202ec0568af9062617dc38780830c261a4430f86730f7a143c5c888628f7b2e4442246738ce621fa387c8730e1e214a3bbc137180a1c1c189855f0ace13ac2fb80670b3a166c44b877911061ddc2618a8d16951dde26280670136166c4a988930b861d2a326c0670b3e023c0f98199107a074426185ef06721dda09bc64d16c2193444d864d102a16742cd8475026d1bb637786ed05461c0209bc64d10da2be440a809b0b3a167c09c80bb042a1ef409b88671086235c07c8bb5167d1ef632687bd10da2be440a809b0b3a167c09c80bb175e08a400b821511aa2144194885b117d214643888b510a1216e0d084b718a62d941e3863f10f2216c34480f916ad235642288b510d121b610a8067102a16742cd888308ea019c62488850342026c2cd84c31126208c5db47bd8c9a2d8432687bd15f2226c04d859d0b3e205409c80bb042a2ebc114886d11a222fe4398853116b03e4589489b80ce20542ce859b08ea130a436c3c5042a16742cf8815027202ec0568af90106183c30986930d2217e430f863b0fa62bf44338b9110851f4e2ce859f102a04e405d8af9108a207443447bd8c9a019c4478b61102a16742cd847500ce220c5d78229110a06841e282150136166c2618bb68c9b019c40a859d0b3e023c1dd83d707c60f8432684c30f7a2be409c8015015a02ec0f98c1d0fa621c438788508fa7167c2ce88150f7a04e405d8af900ce0f8c26183d70c9a0eec10a80830c1e1a4c2fc886d0fa621cc40e885290db193443b8857103b03e45c247d38776085403383e309860f5c326808f17451ef603383e309860f5c32683e10776023c4478891111a08545d1477980ce2f0a3bbc08f00ce20542ce859f07aa24b41ed8891129a04e4287801503e623b23bacaf904d91c3e07c8b4e8e0f2be45e846eb82ae21fc43986738a1e21a2332c8f9098a22fa326c067102a025404e8831167a22422f9cb9110ad14460568b5486f7019c4428af910d216742cf8815027202ec42280f900420f741f085f30a220dec19c8049062a185e59285f88a23019c40a859d0b3e223428888e88be7019c40a859d0b3e223c475851196be04e2261c15702b621e457c889280cf026c0334121845e2ef203bcb310ccd019e0338077098601dc09083bb176101de09083bb102a16742cd8077181a073623a891e80ef01dc13e859f00ce167438340b583f21d4203bc121016a205403b8c090a2207341e683c918e6167432641cd8b3a166c0e645118242302405a859d12c225641e683c9187a2b344a6407782420e342888ba1078e01dc478451187961bac49788f0871b0eec624412180ce04841c684c38c9616742cd85230e7d09ee476822704f50e362cd8121045e02d41c6821109862f1446a825f10ee02cc0a88b5489870e34108859b024208bc05a8afd0c7e1a2430b808302aa31bc29b438d816a04841178bc704f720542cd859f05820b0c4768beb160207cc46a81f50332084c56441218a220e3405a877904f62fac60e80830c1e1a4c302859d0242247432f850f12322c341e8870f10490486288838d016a)))) (q (q (ReplayFast.packedGroup 6 0x7bc47d437b806e2a220f7c0450ff22f8409b88a50b4e16742d188e1040a07dc37b40b7845214ea05ac03500ad02062ce859b016e020454680b510dd077e54681ee816b02dc04080b50ad6157c132859d0b362a340b1837b03de029c0ef437b842a054c46e8961077a027c04186110d2a18a4322837b1222011409b880e86f7011440780a702a623e45fe81a103ca07d40fc883916ea2bc409d863710c50aae2178552816b054c10a85a10b4e0b3c05a859d0b362a340f78be1021e0f24161815300ce15044188231116107be0228b4c816b0b0c2ce859b151a058c022880f12c2029c5f083bd013e22ec22a8af7107207d40fb8b7511f206140f78470810302dc02280811002255c4a785c3016a04dc48240b5808a20041558be11209020605a80b7008a11ac040837b1012242c09bc0a70b3e043c5f0813700a50dee1e4821502a615ac2af842d0b86183c136815f02120734022837b014606340ca813b029211dc3ef845b016217de345811f0cba18c21bdc3e91716021c04181950c2a11dc347868708b502062b5855f0c1e0dec04045f3808a1fc45498c77101111ae10a8153008a15ac2af880f11ba2594216860f021e2f8413688bb02be2ad40cd813b039e18fc344862f023e02b407a40b5816e08540a980450b4e168416182cf016a20044a78be1181222b4118866510590aae45685a70b36168c2cf88eb040a09f45ad40b58b42169c16780b7016a11ac16182ab0cca011454988090b8616742cd873e85570f2410a81530b4e168c2cf83e9010e0aac0878be1041a07c40088052855701144048b8b0b86020c30a868f0cb20aaa235c2c3042a054c022880f12ca043c5f08c0908aa019c41c4455917608c604b81fd15ed04de008803117da07c205ac5a10b4e0b3c040856b0abe0dea040c0b708aa0f2405a80a3016e08c4048850f008a1fc404083d30be502d605b821502a6011405a881f0fe2020404b85f307a604dc0414455808a169c2ce85a30b3e203c47c8bfd12ca2f842168205117607dc3a841ef8b3e023c49681ef03ea2bca1f4c5a70b46167c59681ee871b09f4322850f03ca07e441c40b7871a02dc1148ba8871b168c2d380b70452167c0f781f3034a08340518011042a054c1c6809107ae17dc11480450b361fbc5a088c90c8d02de2cd80b7011a306a05bc21502a6011405b880111a223ac0d0827d06f200c4552890486f323ac02288010b4e16942ce859b0b46167c104882d03f2025c3a881e50ea6191434a8611010611544a78a8d129a0ed41df874f12720fa41cc874d06b224a205bc59d0b3611ac546864d016a187c2ce859b151a08540a980450fde202405b86950c722bf205ac27d042a054c2d3859d0b46167c10480b50c2607e404b8751085a0de446b80830342300205ac0450b3a167c54980b50fb519362ce859b151a08540a980450fe223c41e3842d0c1e1934332c0311549193602287f1021e16742cd8a8d11e202ac40f80970106185434786870c9a063c23b84588c9b2d14552464b8c2a020a235c46b022e17ce30f85f28c6f02c408e461f806217de307810f174917ce2d385a50b3a168c2cf8209076a17cc13e86130bee25640fc842d0ea1184e2d385a3041216742cf8833085a1d4440d8be10c1f15ac2af82648bef167c1ca81f90e9d17ce2d385a3041216742b5855f103e23c4476842d072a1d7440d8035154a099225fc3bd171911ae10a8153008a1fbc40287f1013e0ef413e81a10106184434a86290c8a07940fa81f903ee1f6c3f5803b15e2028c3ef8071016204ec08e437b82be09b2040c08111e10bae1ea809084f72ddc03241df821e06345a28052839b2ad45a28bc0816f18a421680450b3a166c2cf87f904fa02da09bc59d0b3618543478687170e23ac47c83c9110a3094470408191f2159c2af88e909d61994581407d8206014a033c0311749011603e8067039a011203ec04500ce20545f5807d167a2cac37a8b17103501f6022806704be2fac0408b490c9a1de2033c045102a16742cf813700ce2be409c8017071e023c5c14067826e020403c807d008a019c40a859d0b36167c44181df110a089c16081f305860064621838e83bf019c441859d026e2b344468375010201fc03c807d008a159c2af827b0c9613ac5be81df0dfa2d9459585ef161a0ce4448427b808a166c1178c64826f011440a859d0b3e04dc09c801516ba16742cf8137102a04e40078015008a2cf45958bef0de904de040807900fa011403388150b36167c44181371602089c0f981f5097e0b0209bc067111e0204022859b0ef222141178aff0c7e14dc299868907ae0f8425b866d11221dc44464081808a020404d8137039b18dc1754137810220542ce859f026e04e400b838f011e11aa09bc0810b3a2b3402280671106223410981370c960f342628b9d1831020604d8045039a20542cd859f0456097c1608beb0b3a17cc04085f716362eb4175818102fa0244090860f0422211413d837b01f21aa2307c21110d117de0338211110917ce02281cd102a166c2cf822b058216742f98b1b02722eb4056818101220eec041804504aa184c348861f0bee2fd407345f7808a09540338bd48be701140e6825500ce221a0e6c09b102a16742cf81cd041e17cc09c801503e62eea2f9c0670426220a0e6c1cd008a17cc292864a8be7) (q (ReplayFast.packedGroup 6 0x23162f185a6903b0f1440e48bf88a610ca45dc01f00922fc459d48b5844a06ac0ed48b18a522b9a456c1b1036615ca452c5af0b521684121857303660a3a451c21117b1226e0d181da8fc70b643f1489787920b5c262831c91270584048489182c60242447c3e1064d1a260538688894b1224252488d872a0e4c4db488b81fa26a2444c0ab014626f2443c3bf0672205c18d4885803e17b2441cbf100c12206113809090ff031c09c411d82a2047460180e890f3010c00d41fb833a07ec0f248778bc2175a439c49710e316242b9486f879a12e418b486d811e02240ed801100ad0c461ec831090d3145414f81dd0511219e15780e3847a0a2206ec0e3001e0372188c2e106450c2618480130621219616d830a90c717a4242485b8ada12bc256804305ba0c2a429c44710a304b421e484b892a006a1cec3ed073921162a384a090871254249801a907b0a542de4175830605d40484839834a07b2419c4890a2d10d620784349063003c0e1482d888a1102414c03d00e520961c5838f05b6065a411c03f03911de60558778903f2dfc333481d85ae0cfc40dc317102f185c025481582c602ac175480f8aee0722404c02501360d2c0254805804a0ccc18b86170091200601880728ff3059406081308feb14741db47f1806e2a623f7c0bb02ba050409847eb813200ac1cc806489b704c409a80c908751356011804a85cb135426d857285c70b9417185728fcf0b7c18547e386ae0c8a3efc16b012119d623e81948c7f00fc33a863e8fb7007c1a283990fa701243decbf100c51dd616082970ee91de623e81928eef09f40a9811c8eeb08f4147475382de1d4a3b9c2d3062904860b581208e9b0f8c3a6475d87be0ca23a9c22f15651d461ef83268e9f0f7c190474d8baa1a5239fc0a915411c3e00c81c88e0f0f4c19046ed966a3112375c4cd06511a0625486808db318cc30c85f90cde1b6236dc34f009d1b66025800506291aa60e886410cde0c6234ac22f0a711a4e0748c03023d1a4616c83288d1f175423a468d80962ba4622468b81fe03f44ec446f87c211ba344c03500a51a1e2ea82c0840f0b4c18b4203840e16e4101468185b20d5c18642018076028c100814b00e119f62ea84728ceb005407046738c361842338c2d906190b7e16f82dd0ae519a60aa86328ccb177c54f4661814e197e085803300a509ae05c80f484c7098c2b2826a8cbb03f4308465b80262aa232cc09d1645117e1e7845e8caf0f1c5b146558aea2ada326c4ed159519162cf8ad08c7f00fc0e1463b869e268a31bc3ed073518d634886348c671a4c61046318d2619c2317c65d0d1518a632e867c8c4f1a24346461f8d1e1a1a30ac68f0d01003634a800c8c271a5433045f18d2a18ca006c5f1001918460598b2e8b830f4c2e0460f82c22e9a303c575155517ce0548a828bbb02ac54e44af8aee12ba2edc59b0bb917662cd85d88517167c14545d78b36175a2d3c59b0bb516462ba8590887b167421e443f8b3a10fa220c59d088110ee2ce843a895b15dc25644b58aee12d2258c577096112ce2bb84b28b2715d42c945978aea165a2cac5750b290a462cf8290851b167c14642898b3e0a222d2c2e11575157e05488a28aaf17842de45538a3216f2261c031178112fe4c0813d12e511ae28e83ae88b711f45574455829200e4071438d82c611ca1bcc6890cb50ab65fc863e854f087c0a9827d15fa0ab431d86910cad077e32e867480fb00cc03e40818d26189a022c081008a15ac2af8af904cd020e04b81fd00520182022c081008a16742cf815d0272003c55288010ff2057458d814102762cf457c80450b3a166c3f18b8b0fb61f7c10a8157004e077c03086070d2a184425f8083100a0f1c546880883bf01140fa81f917961fc20e6c017061d045e02287f4810302045f581cd111e2f0c08b888d078a222444380450fce029c5f588850436043c5f0805311020074018803703ee096440b888b10ca025c1cb815704f507360e688fb039a020402287f9014e2fac47089190b4e16942d1810f17c2014c4528205006600c45a2803703ee212c4128455122507362b5855f03be0a9c1bc81cd04cd0de605385a50aae157c2d0810f00b6014c5a28191031a09dc0b1859106ce1212153c1df014e116c13e808117d630740a985a70b42168c2cf82c3059e043c5f08053040a00cc0188b4506f20a9c32a8695071a214c416881b027a1b621c6c50f117606741c6437983be020405385a10b4e0b3c0878053006200cc008805b06562fac5f082c308b609f460e8153045a045c0ed84b704b22efc15386570cb61a4434486690c5e30ac23588ad033a0de2235c15315de0f1c2168317186d077e22d827d01022fac23580450b3a166c40781df0be511ae022822d0b3a167c5df8a930ee5116e0408beb11be01143f880a711d6169c2d285a3021e2f840298205006600c45a28037108a207c40d88e508ab0edc09e83970db510be00c830e8463068c0e441ef8346071a09bc085011211d208bc3e11051020604081ef022e2f0c4438045026e1f9a0f7c081111208540f78887008a1f9c2d3859b0b46167c5f081371102221410281f70dd907be44484c31126208c02287e70b4e168416182cf17c222041188665102d02060408919085e197c0f78541170110be0f7811782c6045a0f7c91f085a) (ReplayFast.packedGroup 6 0xa3c20581b309d6142a5a2c3d507020eba57dc519168a2b420f5c1eb0602228e57d88a2969b2e3c587c015082a2e1256ec2430511228e5a687c28b9f02ac56e41eb8a322c3c4518b7b089a146414b8b3d172a01b42b285cf03d60a225cac44d0a322cf45ca806d170a2e3a587c51911462dec2f5844d0a322cf4036886703d72c3c0f58b8e972b0a5c2b68571082a12cc094864491470064009849311450e2e1c583db07ba2bba5c9c3db08e52e3614b8b8d02c20a2a5c8c24305152e3e14b8243003604a456742438486091400d4b8d829a028c0ca4b8b94f61eca59ecb3d076d2e260528408914b08a42ec45cd825a2dec1c185cd114a006a5c3c2db07112e162bb859f048612542b94ae78a461712434c48d0a5221a45734b8389fa165a5abc4ad16ae12d25c0c3e106412df6045816f15a92c6e28c8b1a96f715dc28c891696f30a7c092c583047a0a5c0924b77847a0ae41454ac9847a0ae41444969853e25a255bc44715920e1428c8b44824b0a2c14481250252102c55b4aef8bbe2bba55bc26d156e09cc07a46f983761be25bac1bb0dfd2d9622987c2959f0a3c567828a96c715d42cf823d0b0615ca587cb0f03d92d7e11e82908ddf06ec3774add889a2b72587c495161d245e2cf891696b714a42be85c4848f152c123495983762562038c0a300e12d662aa855909c10abe11e8867055e160c138840b04c9212e25a84af060e212a5a2c297088a2d141c0812d159210f42b685710c8a0a2c259830700d623b25abc56f0c892d4e20d879e969b10843cb4b1d81160632035c06b163a0532577c57f0bad2b2e2eb851f0a252b2622382971595214620e87be870b2bbc5788ac90816214414b812d070a006c21e814d0362158c06f890b021a09a25a4c293047a0abc1454aef802a005c577424b9692092a5a5c3d109092d262a88418968b104c097843c90e7167c11e887296830b841ec8388967f0da401b8370907b167c41e4b3d871e0f441dc4b3b802e0e3a59cc5df15fd2cce00a801703e6023c1c74b2f802e004c06f4b2d8602254a1fdc3fb01212c9e2ba85e50b792c8e0b88090963b05ec06f42e985d20e3a47cc5e111f106ce0d981a5095d2c6e18088d6963302ac204496592ca163257cc48709de12824d2c4fd1349193620f8af88c77193431d4b1780260722588c08b03292c3e0d284b2961b13ac271850106412c1e1fc8484960705740484b01860e0ee257fc57f0b4d2bf605d80e095f7106c20e879c95f3106c35a4af782ba064a492c09d124913c62788a8a898f15f42634939813a24e2443c09d110d21ae10d886a939300a44e444318a4610c2489c15512250476059811c8fb702643ed445f82b6117a57ac01f17e52b462238ad086fb0ef41be46cb82d21b2a53fc16914fd254e22689529217057c485477982c61de2579c095167524762f1891c9303177c4c049018062240256bc5df15ad2b265648af100e921461c5838900320b9c42881f095e300440098aef83da2bb6047838895cb13140014ad1825a10fa565c12d087a15c41474ac9810e02240f6801907112b161f18abb8452024255bc23d04c92476159891c9567005400781c8955f026c0014aab8ae209a2554c03517552a8616983188bdf0f7411485348007000c2f7447187c605bc2ea8470953f17842d34a99807e038227bc4f715311eb629185210f5925862c4849109c119364b0864c8c77258431d89a692c30cf44b04a9d8e422a6627c874495270bd4179871a9107007c4414801814220020e3c1a5038d126624c801a86fb0b541c9837c86471334191440b8356102a441c0951106011a365c3db087211c2299c6cb03761b4a298c531011e14ca546c341073202641df892d16d619ec20f83f091eb063c47a818c951715ec2c646358c1218d40de4a89828601ca541cb0903a129fe21c81329147070c259464983ca19244514a5b882a15ca524c5f9166a0752507c39f080927660ac80e8939b0e7c185434b8696249a4e4c1fd00c9269624884ac8c5f11643178624898f149c263445d8c4a18bc22e49a38336073a4c6c09b042618cc5a785f90002011a10cc21916c926062bf859092df0a64106496d930225b40fb896e930307e40fe898c92eb26941cb897492d308f414549658a9609224b0c34f06a629ba4acc4890945255e24884ae89d3087c58944e589d2158427249538a3a01bc1dc481b85ae0df2001c00b0006206a4a7c0250092184e17c86130bf5207e40f8062929b146c2de480585a620124a4ca49098a296a4a0c4470b7924f624884e6927317fc3358339062a001402445ef8bde074249ac1f303da08f4497c295051524b6169832f062924a60cd822103a124961f88c3f0cf50c8e1f0832292470e9c48fc2db070d24762c385d89233085c04b8b72922f0a5c53f4913885a048a077c151016603ba488c0a3028601c2485c10101e924160ab80ee9203028402b48fb807e12ca433c29310cd1a6606980d10d3123e62c285d691eb17a456248f189121282462c58705662312476c161110110c6218854d0a25235e24888d691d7148c474c4890a2510c6229843091cb148458848e1853a1474037820891bf0bf4182801a839b003c0e648dd945228c42878a3891af13fc25648d591aa27341c989c891ab0e541cb8a0e91a311341da48cd86ee144a464c01f008d))) (q (ReplayFast.packedGroup 6 0x16243b385728edb0084024476b84d21da606285728ecf08fc120801a88070f542014761845a076a324c6490f091d7e03788d08eb315c4132475788421dba39ec04101bd05b60b682628e33112c5934715817a02fc2b946bd811202340ca46b982f62c8a359c16105811abe22687f48d5b104c21e46798af61f3a324c4250d65191621286bc8b9710441c4459384661e1228bc6c308461e721bfcab1104a0dfc55c44278eb2109c35644a5884a1ab224cc4210f29114e1d185bc886b0dc459f8052870b07f44414307890a11940ba42f386ee1eca15dc58909c50abe61c8678851b16042f282898a02164211bc2bb114a0a22066c497093101ae399841d046e033403587c8848b0844324423780d61d940dd84a5082e0932096c4250d7d044e17a82f30f25040e325861f08b101ae157806b0f0608cc3b040d78a460c1a035c2af00d501b6068824c80d701ac096806d0206148c5bc85ca80db04b406b811300d608cc036878108661524573412d851a1c0206bc06b052e15d406b410388a61d7a06bc23d0b0610d2036c4530f0101ae146806b088e04b414b82370ac615c42098acf051e01b4008840b171a09cc485826880d701ac223812d051a033414b86450ae210445678011061a040c06b8b7d08e61ae45a240d7852e04b414686450ae20a3c0ee806b019a035c20d879881af111c09680d682070a5c096828d0c8a15c456780110826111c122406b851a01ac223812d019a0a5c11b85630ae21044567828f051601b4008840b044e2e34187838516fa2054239827307be09a4081836a870b111c0968385087d08de223812d052e214c2208b7d172501b6223812d0b2501ae14682370c8a1abc14b812d0ae20a2c147844700da104c0358563019a145c44082730702165c5688501089e1f1c5ad87ca8a2f04b414b86450ae20a3c20581dd0ac610442b68447019a02345be8c47087e2c341ba8517091a1d0a35cc5630b561ade13985948d5f0a5c096828d0c8a15c4145828f046e158c223806d082601ac357888104e60e042cb859515a213b42d58b4505da23c2357c12d052e0a343228571051e07742238b7d01af10fc1ba883280db035c036814c846f08dc322c12d052e20b4429838116fa11ca2e4c22915ad164e14b8767159d0fee1f983fa8a17029c02d44358b3e2b3c1478015086912d61718328886b006420a88ac824b04943cb440d89da2602125c5031301049621186be819b03341578124846f04b4223829708690496066828d0249069e01e814c824b1724092812d052e033422381a70a1608f42c18b63159e191420980110b5609145c6810d0b2504962e48125046e0334125840c8863237c256440d852e08f42188113081a12d43b582330f1512d63c4886904661da2206c8bf0d5d092e2e685190b9208dc066824b060212d2125c24b0b06106c20f859704e61ae2125c2970a3208f432281130b9a10345808583095e12b40da82ed0496034420d86b704e6165a206c453160210cc2068b628d5f2e143da4125819a160424882970aee167c11e8b630e2a10c409487190d5e16ac2c98125082a095417184e68e3312445b1858110b616ac2c84715892214642e684ad05fe2d3237bcb930881172606685c90a0613b411b86f70e031c6411987008def148c2a283ed07de1dec11987568b93033411b86f715f60a5c096844f09fa140c11e828b053e2d4c2e4841b0afa1e6a37bc0cd09fa08dc14b823d0e2a1cf438088bf0ded1cf639e82330e311cf643488bf0e791d9e008801504891c56089850b052e08f45678b630963005400c8414846f03341468236860b0c1425844358ae2104c567801104890a3615c8124846f03341578237051a033414b84350eda1ee221ac297086308f42c18acf00322c3a183c5210fa9069e28c829716ae0c1c0d3428d819a0abc0968113086210d414646af934a0bf420a4435881e29ec3d74431819a08dc28c812d0b9a044c2918431086a0dd43b386af04661c52357c40f0b062c0425682ed083203442cb82730d5d1d9e226851909da15141f38143076910c6096828d8ece08cc3c340cd886204b45a48431052e04b40668b7708621ee4227878d0f1e148c2e5829f05191e3611987648edb113c29189690b9507ae1ed8388819b10c4096829716ee10c40f587b9089e1074066428d852e04b45be8ad915a9033606682378f1a08cc3b640cd825a111c14b8adb053e0a341458571046e11045788249019a2e323dcc12d088e2adc21f47b7889e2b2a218c1eb0f721eec14b840f08622ddc0898b8a8863103c3db87b306ee10c43e847b78f6e1f5c5b28a7c8f732e3c20e87b88f1321a43c44b8f83d610745c74b95892212c25c7c23d081e0a5c3d7837714f6044c14781dd0a2e151c2a78297159e00442c6824909da033432285b7171b05340518074970b103c53d4b7b8022006418546458a16191425748718aee124443848bf881e22fa580c49509262e3a0d3c2970a16146425684af05fe069c5c744b5895a12d424a81c291f7113428c806d160117362268519002601b41838b3c8a1715bc24a8ace848b037c5c641eb96f6113428c829703d604b457d850b0ba60a2c2b8856f048a11042e6806d060e23ec0a6450b852e07ac0968afb16fa113428c847307020f7c1f18b45105a0bfc18083070ac615b42b884130036) (q (ReplayFast.packedGroup 6 0x22fc4dc84b7029e0cec35380f3135203b431286210cde17fc18c8aa1063600144db83bf009a26f4547896a8c3f187c3354c1d82be222a602c4cf0a692eae059814f169d2c2e25c833f17560c6a354cc13136910560ab8c2e84bb09742b982df018a105232bc2d7062d0da660289b90d522c2c4e08369137a2a3c4d98be1154a195c0088c1f0ec2307260fcb950e69307629f89c2980b30145fe86a8980b270c5858c0c8d5326bc58589c1014e1aa44dc8c1d00b60d7460246a9983a2c2c4e08369137a2a3c4db82d3067612f41098689135a066c3544b0b983e2c2c4dc4c1f86be029c60f400782ae2dcc5aa8b97000e0742621cc4313511da606187689887097c4da4c3f8a7a270261ecae9009530de3a689c2986b26ec58089b884af095c4d94c338cd618840764c2f84362dca616c109136507ae03d807f077e0ef41e083c3137226ec4df89c303d62c02615c1cf15d2013a614c9b304b226ba43cc2df10f1309e2a189c09833029c444896b066a008c60d4b0b983226bc10980a70fe226dc4d9810f17c2016c4d68367033626f44e48b0b0cd9306661389c3045a133c0ed80111831309e60e80a700b60d9c6104c2586ce016a611c541138530862a089bc98370274025436989da029c18983e718360da460fc05b183b043c4d94c1b806e306655289b2982b09644d9443787b610da609c2551365303e1ac8bc8981b14fc4e04221813e088419c8ae496470e7c5914acd88722b320f5c4b702c60f7c26f84cd135e27041098c0d102a02444de80a712d60d4460789bb03d61692607c3bd186107ae05384cd03d60dca606c4cd138214bc0b183df08e611f46024c0980f2055c4d4816501ee041c027896a83d70b640f584cd13820e7c602c54313792c4e4d4888b1625261626282d3079a0c72191c357064525f64be80fb130927160fb81f91389049e223812693e322344f849f9980a27e41cb89bc980b0e641c989ba98071fec5d487fe97fb0f845fe4c018aee08c25fec8bf09be00641944bf982922fba5fac9671286131446c4bf380860c3a45dc09511752fbe01c80e0975300f42bb8ba897db03dc13b4bdd808203825d4c2db175110be2bb8011085d2f5e2ba8277108d2f565ce884e97a30f841944bcf979e12ec25e8946979f236c25c88ca979b0e945a04b9f807a2e7a2facb4f0bea2f2e00483148d37034434d46ef8dde1c5a5e4c03700ad2f1e0698248978b112c2ab4bc384362d3a540c51d1501195e4d6849f136d1106221844080ef195c03b89129097146442548eb8a3212b22abc59b0aad08ee1da837511d5033e11d80cf04912e8e4058ba312b52efe5f88af2975f0ce41a28baf12852e8e19c8942973b15d439c8b9d083a2e8a5dec4b70a0d2eee21c8aac976f02bc0754b9d973a05fc06986d08e1f010c387830c8df31be43a04bb58aee15d42864bb18c2e26925d7c93100862e7a541c66d0336084c5414bad8336074a5d5c61700992a5e1df8a9713492ea61d3830e81430dbc1b880a1174f0ea44144ba586aa0d6c498481f813226941ca881e8943121c2504ba38aee15d43e187bf082e2d5a42dc09d10b52e8601b8670973f15dc33846c7883a10943634b9d8aea1a9c2128738814302940508370973716241364b9989e61632158c2b105262e4e2f182ce886f0b9c21b838e82d70994134816b0ed603d25c8c1bb09452e3e28d84ae943305440aa8a18971b068c41145f18886112c0994075806201d2245c48905df0bd425041bd83fa002c002863916fe17c443481bd09160bbc2504b8b84521f5a10fc21f03a91d662b1875895cb0f345724613804a0b541cb8613170b02540254b7d8a6214d41f185a696f308a40f94b7587a60c9a5b2c5e3056e169a5b1c0ab09092d5e27a88f08e932d5c3a284ef0e912d6e5ba874496af13d427987428c6b00a40fe863510d1018600f806096a702cc08f4b4d87b6247a5a5c35517d12d1616b83c5062d2cfe00f804896470f445c34b11806a07240e1851b09592c3e053815f03292c3605483670812240420083d1076d05960608164960f029c0ca4b0187b20b841944aff85b607aa57dc44308c610f2230c461169610ea251c58d0a8e128a0e5c043085e072a578c3db070d129625287648bef17dc22c4ae789be0dba56dc0430f152b662f28590955f084c5574ad582ba02ac5a84ad1828a04ca565c4d30fc52ade0ac878895630f2c49649c9877e24b24d2c3c505ae0c523e9c349072e1f4a165c0c114fd0b1e16582c70b7925a604d804a9273198c17c428184720a02485c229115a24d245fc4df0ec122962248b0691070efc49c486b82a621aa357c06f0d5d21a604b89c890a7177c42946ad888e1ab224ac51b09291ade05c890a8767160c2f286b687630ecc2db83b090b70d14012804890a715fc2eb822f15fd20ce2c2852f0bb120c60698bd2905b010418547d781562ef23e8c18b056f0adc15a80908f9f00dc02c47bb81e209a2065c5630aca032a03ac0a100e91ee62b7856104cd1ed626e85728f5f16242734495892a06fc257479b817e05320d9c1b303e51e5e0438b108f2b057409c4793825603540a6478f803604a45c846ad82561ab20b2c16501e91e3600a883085e70bcc3dd478b85b6006a3c4c0af01d11e1e5b880448f0b08ac0ed42a385460b123c1c12b0035049e093843c8f03) (ReplayFast.packedGroup 6 0x30f20d7c1af03b518b619f80028c3f19f44da4619806e014a29dc35f09a621b41934207877e0cb41034511937226bc10988bf0a82270c1ee89bb066a0da44b589a50cda19bc5848603168d06ae4e183dd13760f8c4df833505ae22fc1dd81ab136208446178b20827f223409f4243842617f45cb82428647270426689c283bf26a40ab8b12826f0f3410b86a1067a04dc57289ae826f0cf412a89b504b226a444581570be9048e4e086a107ae04dc09189b10bf21bb44d7822d1809048e1b4896b07ae001c00281df0246013a0efc349067a26dc4dc84cd0fc504de0028b8a825f0b64191412381ee03d444540f38a1e26c2061c33f10dd001e00b81df1372048c4d5800707760f2c1e289bf137610e41c74007800a14444df8007026e270c1f180911112077c4dc812f135e0cd409b89c30a2226fc1b4896b155e12dc06189a901e6001c30c86d902ae1d344da413783be26e409789af0a2226fc0038369102a25ac11089bc800f04bc4d781df1372030c4d480f3026e1a8429d89c3098a001c4da82271362150410c89bd0c8219bc44b898513762a1c4db453b818626a407980ad0a7504de06189a901e602b43508137138614ee11789b502ae2d5209bc6a1024626ac28889bf087226ec09789af03be26e406189a901e6131400389b50a1e089c4d8412f825e1a8406189a9045626d40ab853a825f14444df81231356030c4d480f3015a001430c861f13860f8c0488b5502ae26d42ea813708e604bc0c582c08c3f150430f462b87b62eea30fc511137e20544de4619800a024c45f809107aa26f2288c6a1018626a407981590a2106b63a689be8247048c350861903be26e400283bb077e222404841238d42187c4e1862b135e030c4d4815103be26e407980ad002e023c1178229136a26c413e81ad0246186230fc6a103be187c4dc462b8d4218640ef89b9000a0f341df89c3137a08b43eb461f879a186606189a902a214ee05680f316a9117e2a08c3687f70a1c4d841df818626a407980ad03be0eec1ef83d3137e26f40ac88bf16a9077e00b832101860cac0ef86210bfe0da44b5888b0d42013a172cacb13810ab61ad83551116270460889b684872ca44b441df818626a400b88131022077c0a889ab018e0324194824305ca26f44e1829186b63032121c0171026204419482e51845077e06189a9015a039c0e8c369111625aa0d6cb150c55030e00b81ad1386030c1fd81df035a270c11689af03a208a462289b083a3077c0d689c3018226ac11789b5045226c413e86a10486023c07980ad002e18e45cb8b3102462dca061c1df035a270c11689af045226c40d086a1045e26d404780c11356031406180f31026204425b82e51372186415681d0835b30a400b81ad07860f344de89b904c3307460641ad8d4206b412180f303be023c00b826117c626e2130c329064212dc1958c308487077c0478087018226ac06280c301e6005c03c815502a626fc4da875306d208ac4e1896b135e090c4dc8257867a2b92121c813102214fc4e08abd0651077e0ef82571369077e06089ab018602b400a829f03be0a44316824307c60f7422f89be84870a4431681df048603044d5829f182a26bc06280c3002a204c408853b096e0b944dc82610c33054c07980ad002e09f460b812382460f14215838f137514ee0ef80c11356030c1488c07053e00540f6853b136216fc435445f9376244c13e826087f72f444dc42918186077c06089ab02a603cc60a89af0486192c1dd863d053e005429a84b707f5090e0028093117e02441eb89bc83bf03044d58c15135e00144e181df012622fc04889bd07a60f541e889b9137e26ec216824284c307b44d84243912e187c22f41df9386090c06089ab01e6054c60a89af04c218640ef8bd91612005c14889bf0d52131425d89b913822c041928c1d13760d5c4de842d06fa26da354c29f182a26bc06180c1002a0fee0f6821913610a4613080170eba26e460a89af098a03044d580f302a62f64584829f002a086449a89b084c30f341e48c34848712dc4e180c11356054c14f8c15135e030c079801503da26c428789bb182e005c00283bb07860f341c489bd13720fec38341ed83e624bc0f640f3988e090c07989c2848702b412183d707c20f8c1ee89bd137226fc4dd833504c226a45dc8ac113490986623881310220304062826104be26d44858baa8487311c1078015048607cc4d8821b0d51090e1078c47002e003c00a88131022090c14881db0d1f135c3da4291802e003c1218279188e083c0568015000a104c064838f135626ec5af84b709be26e414880770d1e26fa148c92f08160a425afc53b057224d45af4c47842626ba621c15902aa26a44d580c1187f0014616cc2d01e9223600c832916022f4419289bb111a270a617c15902b6310a446c3df137e0eec61f832b06be0d5c4b589b7111a11e40128924983b0d6c3834bab843626c245fc09d035900160d68bab117e307400289af029e026c2744bab82c226d2366c8ad03e51a8604d81ad86d225aa002cc1506d2001209fc4d303b500164d4896b183a05844da8163137e05744d5813f000a270c1e7822301362eaa09fc161136a05744d5808d011606b40d589b1052209f435086b9027e1b3260fc6250cde0c6a45fc15f135103ce11186a8800b022c0ed84cf1382))))) (q (q (q (ReplayFast.packedGroup 6 0x19d2230c44308c11bb61e2881a84af09cc12b46db812a2cfa36cc01f17091b160838b0e8d8703ec55b46b58bca22921e3c5e1078d09860a482608523050414846a9814a2e9a350c2970f1d1a6e120876a8cf3026c40e45178af219e21e4c3c90a2d18be3178788876b16945f483b48d27028c414467d81462a22030c1f900c119b61e88a0e8c9b08a441c46478ac62aaa31ec63d067a0cd4197899c8c7b18f41a48341134118f6532834f133118ce224851907f20c041d7462d80d6147448b461f893a141a2e0c5270a890dce1b9869106e11496248893d16d21382288c4490aad10ce08a843289d3147441e44ad8aee253222fc3d700091116280860687072d8c2028484837b111428c838305fe0eda067c19b005218e40de8b7f001a033c04143fb884a1b121e4c421084a1ad2092c64d0249017602e89c5138d09a61338269045606ba1e3c58508ca14b42eb422187b608821ddc99d072a266a1b4c8d514190bc654982f10e51017602e89c503fa2802191c2e306410c360438b1c860b005400c8b7b10960c32178ca9305e21c82175c0d30d350b962c285a68583205c4d242ad895a124c59e42a1817604ca148c0bb02ba04ca130c0a304b700e40394059806a016212bc5830b2d090e24884ff0609088616d838e81b3005c00980d883cb10940f2421f87b622420f5c5ab0b720b3a0f2c41f0f85077e09686c283ab08f443f412d883a04b20e8c5630ae2099a0d5c51b096502ce0598692826f0bb41ba86ae81e705bc23940938a3a1d7a003c56f0ac20992002c22f1125000e05d8ad08003000410a89b50426304c4d74001800207ac0d54001800226bc6098006800303cc0038001059226ca000c007000626a4000808706d225ac002813702a205644d589bf1112024c2fc8b3503a226e411089c30baa0b0462283fa83a3000400189a9111205644df80070a861504191845e81270004444809306d21b6c4b54137800626a41b4898d12d5001e4da8137135e000c4d481570002024c1b4896b0c6617e40d58007024626da0d5c8890001001e00189a902ae0da44b58001012618cc2fc8089000e204c40889b304a2096c0d589ad0046306462089b906a20b920d5c1a310f104de00189a9136a055c000809306d225ac27480f38006074203fc2730cc9000600089b900fe03cc1ef8c43137d03ce03f80f3137a04dc4d4815702b226d44df8753184504de09b89af0426001c00280f501ee06ac2fc8b35188a07544d88091045214844e141ab81e626f400089b906d225ac3508123009e26dc1958be680ff03cc4de807f026e26bc109836912d61a840d589b7004a0d1462041ab80fe00044dc8137135e084c35082d903562dca0d6c32b0b4906ae00089b903560c8407989bd000226e41f08c2283570da44b58137135e0cac1214123804a0d1460d40f380fe00044dc8137135e084c1b4896b0d4200141e980f30246024411489b103562dcc60b85fd096e202454889b6835703cc00089b907a60014048822f136a08a44d88137135e077c0a9832b135631145748c0881e706ac4dd89c3000226e41e98005035a07940ef888101e507960f28001137206b425b8b7483cb01fc09b89af04261a8432341df936a056c2ee89be835b270c0008291137106ae4e1800113720b84130407f800226e409b89af04260da44b586a1000a0eec00181df111626d444089b100fe26f40d581ad13862a441e489b713760094188804706b617e44e08b350976086203fc07f137e04dc4d782130d420da44b5800303be26d41e18753138506b60028001137206ac4e183c913760eec09b89af04261a841b4896b0006077c4da8881136212dc10c85a5166a17e415641ab80fe26fc09b89af04261a841b4896b0006077c3a989b480ff04dc4d782130d420da44b5800303be26d400283c1079e0f1c4de89c3137608bc5a84003800e30fa000c007000a000c03f8c2d000104fe1e8866c800704dc4d7813f137a06ac1b4896b04261a8419e80028357131425e81231385000609f89bd026e26bc109836912d61a8400289a9035612dc0d689c302460f5c19f862d079626fc23e861f043e18f459a86210bf224140008968835b0da44b58137135e084c3508256835704dc4d782130d4206ac4e184c5079a191a0d5c13f137a04dc4d7821306d225ac3508123097a0cfc5b389bb0bde26c410c8b350bf2222c027413f862604dc4d7836912d600141108511138604fc55d89b0827f04dc4d7836912d6084c1df86a10672000c25b822113860c4c288813f136a08bc0d581ad0fbe26a20d6c159035906ae09b89af03420efc10986a1160904fe09b89af03420efc10986a1160a0da44b58339026e26bc10986a1000e00140ab89a9039e2cd42fc8c0b009d04de09f822d138604dc610419d804607dc0ce804b0bf21804321865103ca08d415085250c6504de09f822d1386303409b85c1137104de1b4896b027e08b44e18137136504fe002813f137a2d444dd82eb035626e2175c13f137a00141e98090835704fc4de800503560bac4df41ab86d225ac19e83c5027e26f4350836912d606ac09189c3042e30bc5b78c41096e008c44d89ac83570da44b5800501220f5c4e184b9042e310c5b3413f984e04fc2678c22827f04fc4dc80050a82076c0d58090827f134c09f466d86c2283a325cbad0046) (q (ReplayFast.packedGroup 6 0xbd4245837711d214f41cd446d8f521e842078a7b14fa045422786e308da12ae2c288f9078e2a7c1178174892f125c17a8af916ae1eaa24bc7a10f4e148423ac48d119911b620e87a48863118c48582e788c621da172c463118907a60f4844d00de0b9416e82e70fe90b9614b86a100360a1c3cd427f8b0a0b942eb829f0a3e09fc2a78514882b00540f487948577075c15d44138ed203d21ddc3bb12e110464bc80fd13a90e1e59a83698bf225a2133c58315b1097e14e806f0a3a083212ec29d0a361c6203cc0790091069e02081a68463089c2b541ff872a2bca0f2c03300ad077e4008bb3089211aa076c90d018f031c27a8a9c818f13dc3914045808a204a03bc15918661c1a022c661008901461e6831a808b011406381b500ee0972022c1a3018e1d8401a81db010e014c07b820f0f0a0144022832b03be0d9c29d80ed13ee105c53340ed81da079452f8a6b02ae027c1df85f481db2edc076815713d90796312866f082e27244fe41df8346031c3c2805101ca08c2032c3bd072a0fc4306806481df0b4c07740cb83ca077a063c1a3006a2cdc0654051808a014406381ff034600d407881c910862c420ffc0c703fe068c3c28231808a2f84118425d8a42227c38642318f722c420ffc0c7019503be1e68b6c818f00d45e080c680eb01d423640c7818e068c3b0836717c203bc50340c7806a031a0a7c59d029d070e2f08832829f15cc071c41301c503be2a08a0881c7104400d40cb808a068c01a81c909222c42063c1a3166d02b646a8369018e272a028c03500a6021c44d80450346014426784d716210146056853b00a102b601a8053010e226c0d180ac818f0e6450940ad89fe0722028c03500a6021c44d80450346136458840458d120d9402280350346031c028878504ae1d2417e88df0ece2f8433082670a86032a03bc1a30f0a22d401a80e3038501d623a85e10bb101461b280450a86068c1b2823111be0c0403b880101aa00d4028835901de070c0ff81d900ea02b4002816102fa14b43ba40ad846200d417e8767018e16245f0826680ef09740a7803503462a3c1b2805106b203bc11882fd11be1d9c0e181d909560c041c384d7180208245f588d7015a076425b81a303da2de412a875304f2291c5278a5300ee287a12ec3650a860112073cc1f01cd053e01a81a304620d941ac80ef018e2a3c028858905fa1d9c2d785bb03860a7414c8be1029d07be20e8732829f099c3a9848502c2064a077c1a312c20722065c36500ea032a063c1a3006a072407888de80eb0cac5478045018e01d44ed835913e603bc42b80351802068c0e484a711ad03be0d1803503b61e143b0808713d627f4029815709720f3407b8c1f01d9031e34481a3006a072446f80c7094e2aa403a8359151e0cac60080f717c203bc0ed808f092e281c5238bb70c4a19bc4d28a4e81df0c0433e858911ae2cac13340eb8b261bfa03ac1a3006a03ba022ca8f01d6011403a8a1681df03044974075951e096452a4045806a068c0e481ef045a068c3b084d7096e137420a832b06b2198407580ef077e00d460082fd09560c040228beb086221c446b825d13ba28544ff8657013e199c5bf814f139e07fc03a414f804e04f42f6404589560bf40f781a30ec2135c20a835901d603bc01a8c010862237c0a7825f018a01143c0414f85fa1d8426b84b7045a0efc195887d142a281443888d70cae027c10889ff16d62dcc0a78a1902a60f8c23a85d5141507be0758035034607bc0ed808700a6072446f80f10a82286a20ac4150c5d125e16d84968c5f0b6c0d1803503de076c04781c9092f0c041c4441585b600d40d1878b18020f745b0876711920c04118438798ae0e1a077ca1104b2292a075c66106b22a3c19580351802068c07589fb14de257407d8bb70392189417e84ab060219bc4d28a750f1610c4464896115da076a075c3590656068c01a80ef116a076c3c28761010e023c02980f703920bf418088df071202b40758a73147629841e1809f02ae2f0a075c0eb077e18945a1866f134a28f4531809f082903be19584b70c5e03bc312866f092d03be0f784d70cc200d460081a301de1a2407b81c9176e217c46b89de8c5f07bc26b866106b200d460081a313ea029c5f081c9095618ba1c3c3dd070e10c443848d785fa237c06487808c5f0c0417e80fb128a162407288bf0862237c3c08a6d04ce03241de875314462864538842d08f218ba24bc3bf063507be2c48359006a258446b84e103de147424b830e925f237c0e448d791ae08c248bc035039108c601a823091af25841ac88d681c70a54071491382c61212485c5e1153e117c24249058af62e6201dc03b03910936069824c90e3006c0ed841310e123261ee8761123e104c34744ff89fe258245fc3dd071122960118924912f0ce455748938726144a448c1bb113d22360fc800091171bb461d89a4911301bc28e8b3c90f30f7448f486d8b0e118c54f486b864613aa41ec097169d206e0b48134902f2a3c5864813814e02d2408c4ff12ad1f8e0ec826c8fbf25fc07e89d68faf16ec2d783d315bd1f0e0e8822b0c8d1a0602186808f6b0254464478f96c606323b5c0a918491d7e051818c8d3b0344069869c84d315bc13444318ade0904218456b8aca15742b585710d99117e055845e8e0f0f2c18d467582c6) (ReplayFast.packedGroup 6 0x7bc096858b02fe17b20c4c23d087e0a2a032c09900c905b623980f302d904b6062858d0af6199c37440078312001c0c2812c83d72a2c363418982fa001e0c480070566031412041258ada159c1344007831204942c580070196204413781ea800f0624092858b0486001c06542438312090c062858c84832b8417e4007923a161c2f1826f16fa08b40f5800704ca0904259823f11bd070e28b858c83130a3c09288110b7216dc0c481c307f50a3e2c58189051e247408c851f0c8a114423a8674851f06240628ae1051d04962c588a30b16049216ec58916f60c2c16e82d910e62f7c5bc84ea8ceb109435d43fb818a2b841fd466781a6259232bcbbf0f69192648082028c6f16ec106428f920a0a3a317c2f50ec518963738a7d0dc91836033876b076117de2678ae688c319841b842bf857e118202fc05f0dad0b9e2cd88ad044d0ad62f182b51065070e0e182e68beb0bd4250405f8eca017c3d945ed920a11422f4c1ef0e7115e6226888888d304d40b381690b4d049e23481268a4b22344f043af85be296a172c57b0f8d03e629283ae815b15e417280f90159017602e80f912d9176e3eb83268b9716744a045a3810e022429c44a5894a08cc32445938bca165221ec6f70879109e2138353068e0d344ce457993f227c44f74427884e0d241a089a6884f267c1a78a6887df109c3b243eb87de0fac39343398672263a25ec0fd140512ee2bc84bb097a29322bcca2f097228e22b5c01306490ce65178339146512b6184863c88c7021c045818e88871d444478aee8503147447a41c38bc60f1c14089130592070a173c3c70fa22e4a14fc59d088e12b2098c9130ebd04661418587088615ac23182e7053e0f741c48119002e04c22b5c2b910d9090e2bd8579048515961fc8b2c8a5f004c1c7452d8aca2de411885d883db021c0f6452596020daa288c4a912a513fe4a9878b0125136e04a84da80c30254030435186560d4227cc0f11095125e05586748507178424b40f1892603c2118c283046113761e68b0a833b08440ce44db80561f4a245c1550bed0ab628c82ac860b0044182435186a22eba228c48b0f99103e21286b08227158c089440b88421e7a15bc5ab0b5e08120e1c18b03860242140c3f707fe0adc1408467038629e218fc61716890bf620e87c485372d04591836e851f10943644243883a1f520ecc5770a321442066c0cd09c5075e14e84ac83a32f443ae85d681e30bfc47540c581e203140f78177029d05e622585e90535031606280f189e61cda062c14f018a07bc0da817f01e1053e21286a681e309343684005800a09b2062c451092216240f785770b1613b44ab8b950b4603c40628277051e090c17e8767154a0b240bc818b08262e6c0ec8a7901220c7c1b840c581e211442768b9512ae16e42db85a309222e3c2c481ef0aee102c12182fd0f021d9c0eb814f11be1a6c06480c503b22b3c0e881610d6629e44318ae30a49102e21284f90d4903c622884ed09222e3c078826f05771c4c11986f481e311440f780f1051f13e438e40f189da255c2dc85a309222e3c5ca85890aee090c17e87810ece075c46f80f1048203243e181d108160a3c0c486b283af16240eb82bb081e08bc13244d9810e023c20344d78b16228a255cb010761125e2c3848f857e119c2d3448b884a1b02236c1d1035d10ee21d85b30ae5118615e80908077081401d820888a313d439a4177878e0ac40bb439b918a0f8c48e417782ee0e6a120c2410f750e0e2f08382887f059413644318a5e14b404843c985660f22207c58909c61ebc18f853681b702ec06d439d889a0e721f6c209035200ea1e4c26f17250eee5be85d88737061c04843839216175a183c08715350236044808d03190bde2a0899685cb0eec4ba8393073225ca162c79502990ac615e81c284eb15fc4858aee83c70a740f14271845a176a089c56d0ae221aa03fc27500fe044c13882b084eb228c03f812583120f2208dc44b04e901fe3be811b024a01fc352841f0e3d09fe14a8b76823704942ef85750226046c22484e905ed046e3cc811b0f210496092879884eb178418341258f3a13d40f0411988c62bec2e5843e82270e6c13f8703022620c436f41138736177c2cd81130e061e6408c8575150222443aa41198736166c08985df0aea2a0417b41138232044c1cd866504ea049208cc11305ca046214fc4db087d044e1cd81190226118c03f812482271c8408c839b07062bbc28f8b39053e2604276854502260fb4162877a8227044c47843838bbe0e0a206c51d158d0e7603789530d5e2b540a643838886118c21883830ac611821cdc8a3023208e62218238850316141e38b648473161c218422783e62de411385d8823304642f3823884ff09c433241198472103411c81190e0609fc14082f712b21d5217bc2330de10a063bf82330eb509fe2cd85750bbe2a0413f88310dc109fe2cd85df04fe04542078433089e2ce414f828084ff15d454086ce8473031c3b7879911e2082e11c84170491078e28e806f041507864b2858d082e211208cc71b02320e6c08dc40d091504661cd87030f420ddc20785df14f629f408a81190236113c47286e315de1e9c28f827f0956144c0f181e10f4a123c31b8451073a0bdc04b8b1e87371e4424b876f08da0bd41cd8b570f450e6e24b876f08da))) (q (ReplayFast.packedGroup 6 0x14a094c0d500b5049e148842b08720df45184117864204461ab813881ab04a4053898f010a03540938087014e263c0888117117505c61de8a3081ab03dc25e80ff01a9049e1c88127015628cc1ca8a3107322bfc5164127815628cc51a8479024d04e62a18a36824f28d405189d1014e04e40938a308273029c4c7801f015628cc1e08111124a02ac519808907220e6409c414d8d6e280a09ccb87145904de2a08a328257150451c412981462742093c98f003e02ac51983c102220e54492411783ea07f40fc8a25107228a2088c0ab146602241958341066a28b45f38a2e81e322ec43481f503f228943268a2881c70a1c51440d584d6278a049c85f10ba16f2047c489026d01560be8054811716042c8407591022b1403a401980de113414e851b0116254c46882ff0032053412f832d025204ac59988e080330064045895305fe03540c0408b811600640bf806f089a0a7404780e302160534226806f0a36097c40b8a8f065a04ac156408f803205fc226806f053a146c086814d04be0cb4049812b025215e41808b19011e06cc47040e38116038c00c844d00de0a741fd80d5029a030408840e38032022c12f809380de113414e84a9065a1e4c2bc408b803205ec0b8817f027201bc226829d0aee005c07882ff092606f435781ab16a20f442af808b03b607042f5809303ce090a049c17f0bd6005c1628101021a2ab42c382bd04e2098a045c59f058a043408b401980de113414e851b0aee022c0498019002e004c0de84ff0906167c1864093811601bc14e851b0aee024c1fa848316561e1a049c06f0a36234404588fb01260f641ee8381011e15940c1805512a615dc14e8bc50272038c12f84a9094e23841f48b3304ba07a413b87810c761eb421f40e380de146c468808b11f611340498381053a0cb400d829f03c610540a64093853a146c2bb88250b9611fc356832d0419022e09c806f089a0a742bb86bd012605cc2cd81db01160e3c13288fb037e12541fd80e302561ab4093814d0ba6065405e81ed11c1099609c84970d5a0602045c1390a36005c00982ff0b9e065404580df051505ce09c86bd01261134037829d0aee05cc2f5862d150209945b885cd002e0c3606f82c482e704e435e8093038203c40b94093812602ac2564173830204e435e8173071d07062818b19037f144412f4181865a097a0b9c1390d7a0e34356413980de113414e830d04be07040df84a90d5e254c1e8817d030205cc04888e103ce04e40a6840d002e037a206c29d089a01bc12f81c1037e0c3425486af12a60f440b988e1030202440f38139029a06142bb840d003615e405f843c827304e40de8782861b01bc28d896f11c205cc0c0806f01e20fec0c281c1092a11342bb840d0a360c3404784ad071e038c095843a895b024c357830108110c362bb83e903660b1c350408d8a2a153c124407f80fe1794242844b0766179c046830d0a6d01fe2f284850892112c4c08b390cca214c25982c90c1e01fc27e83b3011a14d203fc4ad00fd1496267822d113503b628680ec873b10e4578405d80ba0e74292451f8a0e0dca28bc5811705091e123858c8a2708cc38b42b1878e0a0c158809089f32d34543848489eb029c3f8432d838206fc00d42f9878a2dca0e7c2131345066e19686090cc62dac169820705f212dc30f40cf8336033c10981ce89af066c06781d2896b0d943e742af894a0abc1be44b3899a223a252c3bd07261962142c28510fd126630d8b2507962f2c4ec41a9896206a2229c3a108a50b8e17181d088eb0dac24283df096911ce3ef80ff01f6261a236c49709020e0a231c5830b2511462d785ad029a0574583444787ae14e221fca5d0a86295a21dc447087905ae2b1816a886728bc1e58a34846708cc37d441b8d3e08cc351440b85d212ca1fdc4950036070427c428f87c20a3a0c9c0d50325076e2268552835f076c25881ae8793034c36e413791e204dc28943b788361c721dac5830aea11b4131439d83fa00021cdc1bb0d3d03d62098ad301e905ae2b6857102d508de11e8295046e0ae41dd42fd8b4a0ed41db42dd8be60ec2159cbf10db104e659d8138853f2cbc39e8b3c84df006458b418b838a062a08cc119000e09bc3d84119800e09bc42880c515c209bc00387cb0b1a151c08c429985ea1062137c26f018a199c37241198a92161c2f081190e620ddc3db8a7c852f113c2e2428f900220a41b541b1836214b2145c29d073909a62ce843a83d70efc44b419d813606720c5c269018a062c1cd818102e607ac15a809083d703140c5818502fa03140f5418b84d20a2c0c5858d0a8e0a3a0c4c68f0311062e13488c5089e2474159828310da062c2c685490e621b442198704851f247428f839b118a0a6428a81dd04060f240b1846318bd062e433818b15890a2e1458b910de90a2e003873484d303141348ae10e5e09be17a8b5684d32b84003874684831434486412d89ea1bea003c12d0922001c0d5851b102216240628577048209bc13485bb053a135c08c875709320e0c2c6844f0a9210cc312426f825a001c28d8811018a2b842054269841a00f416e820484cb0a7414f4241825a124400381ab0a3620442c485770b3e08f414a87e7007a0832003c0070b1609042524243852e2b22120c24103de05dc0964241800e03145708700825b) (q (ReplayFast.packedGroup 6 0x3540018041145a0cbc189871d07f2197c1b5406181aa005412d89d100c228cc18980030d6e280c059847d086502ce00a8041145a0cbc001847700161dcc33586210c2a18442148a1d023202ec54c4061808228b41978015000611dc1df81e501320fc433d8b6b139101060308a33016628bc547898f067a01845198a8f131e005435489d10082002c36d85f90c36038405c80bb0356280a030c0b3145e005400580d5066a018433d85fd019628c406689d10db6036632f898e819b0e9c12d4061816628bc0668335077e0f9c0208015000611dc0058101131e027403083f113a20e4436d882d061e17fc1b886150952046421440cd866a0efc00a82db01b228c4065867b019a042c4c740cd800611dc04e806102720fc2065c33516d62692059c0cb0166263a065c0cb169628ca065c0cb13a20b64066839514620f6408b40cd80160d3c36d86030c5217ec5bf8095000611dc1f883c301e228e2065c01500161aa451980b3131e02741a780610cf617f402740b3808203541ac805680c300543548a3301aa096c0018477013a0d3c030407d946628dc1e98abe80f7005400184770016079442d8bdb0cb1005600a80cc80c30e441d3817107e100ae0308a28802b198400a8a2d0276000c0a08a1d029a002c0a8802b08fa28d4308861d16622d4c215842d150e28c2015c02b1466263c04a800b0c0a17e444286db14620cac2d283388057002c339401b842e28e200ac015012a049a00ac14d000600ac09d800b003619ac305801500c628bc1c8839714622a542158141143a0544059401b8016064a00ac9c9156228cc23e8a348007002c06a88c11186005419580cb003628b400180db027605cc1c883a513a200ac0c7898f06ce0d7403e8a37145e280c169807b00c618243028b6b168612644378611146a28e450e81470d961744229407b802a032c005832b01b604ec0b9839100060e944e8801b145a00ac0c7898f06ba28bc06a807d140601ec496866b0327050431081aa831f1b6c04a87bc82e7032c0df800281b7000c06580d501b60e9412d40db81b6049e4c7810181aa197a06dc01513a2032c00183d101b60054195800b0196000c1e880d5080e0e4445d81f50c7d036e19589d100161b6c2fd8b7f01aa2894203806b872221a2001c00300d62742001c0db146e0354001807d003600544c78a2d14620b54195800b012a0e5c45d894f03ea127424f8a25007e071c0fc8a2881b70354001807d131e28c406580150656002c1ad8a2f00d605cc4e8406b829200e455180039462032c00a832b00160354501806b06b60d9c517898f020205cc4d289d10cd6096c31083910c22222c50e842b02ba000a035ca31003628b400a832b146e01ac01c8033007e27444c78a25093e184a035ca031462032c00a832b001601ac1ae8a2f134a19ac3108611143a050400580150656032c1ae8a2f134a19ac3108611143a042c06d406b940628c400d8a2d002a0cac005898f004a040402685f90c361844035404d931e002c0264101803628b4005813b09b603360a489d08037032c00a832b00160d8c1aa898f145e064c501801b146205cc4d289d10cd61aa431081450355006e4c78a2f003606fa065c127145a01040808a031466063c51a8127145a0054195800b019628bc0668365131e0704441842b0c42184450e84391462222c0b983910379033606584610029032e00a8127145a063c51a8163008203541ab83df01220e3434886650b0a10c415a80cd0195064e020810181720402066c193019904e61ca89d081d30d9409c4009964a186c18a800901d1063e0c78a030172049c51680410203040406f418f94660f0423c801503ce263c0ed818e83cf28cc23c800b03cd063e195800b031d076e0ac800b0c361a0c3088459143a10ac148418f813a17e402741279466049c51a83c108f2002c06a81db140607a40ac8a1d02820a440ae842b031e11640858685131e17f442d41e9824e28d451981db140611e400586110c4217fc42d898f03cf042c35f41db81aa04040af807d031e076c4c741278cc21adc5018a330016263c42d85f90c3618c409381aa83cb03541c8839904b627420edc00b027605243ed89d0836707944c74015802a28b4561898f00330d2438e401581aa010400a8019145d04de19a871c80d72bf450e401b80160ea41cf89d1032a28c200cc71d067a06ca00ac0411182230c338801517ba2bac24887150b02228a00ac0410ce20b64185801900361e3400a80410ce20b641858019026e124403581f1062211bc46e4137808219c416c830b0a3223044618715095e1344192401b808219c416c830b0036076c182812f1472066424e8a25072218d44e883a9026d076e06a8681146e2f244c78353076e1c7a0e0c00b110618843088291143906fe06a83d1080d06f613089d08367015c4c741ab8c2228720cac33d02e72ec436d400b801605ca0c1c41713c5002e005866113c506061148a288017002c51980f702fb0dec0bdc4171459016e40082811765002e00580f700ce002c02d89e301ee115202dc0ff131d002e0058a2d01ee035430c8172801703dc06a800b06560d1402d898e8017002c0b9c98f01fe278c35b84bc801727441cc802b02e600d4512817b146e127c43486350c12002c49c417b81ee035402d835f151a28ba0b9c0f701aa) (ReplayFast.packedGroup 6 0xaa42df85308037058c06a8ac51452000c4f180af027600b450e8777003628ac0c28470805b04ec00189e3004f050c4e88027012e018a00dc16301aa2b14514800313c602bc005811d0eee09e4515822f0d0d0036517800714620b5c1e28a03001200c418e80370c3a30e424686ed0c460de44d2832b0036000c4f180af01aa28e446e852b098214a405a8a25005a00340cf804705562872023c0071462000c4f180af05ae00b4006819902c630e4376842b065603540238a2b02ae015403080698ef20cd451940618006278c0168b7f0276050c4e881b700d1015616182a904f21e5409a800f00a9011e1438b5c806f280c00189e300162eda018c00313c6002c3358621176d006e5018a2f000e28c400189e30016263c010803100362692018c98f067a28ba004c0090029006e335866f0c42180c03c87888013280c00d8a33072228bc06a800913a200c44c78363008e28d40ac8036808f11f420140378062263c1b1800313c6001c51883c5001603543c48b43080a24641eb8a388063001c518800b03290026501801b1466001c5188a2f078a000c4f1800b0d52050c50e8151151e263c010809b067a012400485f880370e440038a31072a0e4c4e88a2d007a1a4c33e813b143a027c0a8800313c602bc5178007146200c430e8b4316620be408f820f085a28d40b18c5f07c6006a018c1510006278c005878880570354107809107ae28e4111821d01c628aa003c02b13a2001c0188037017a28b41d3835910c900de01589d1000e00c400189e301aa00dc03d8072806f018451a8433000e000c4f18047143a02c401589d1001604ec20b8a2d074e00dc51980cb08f21c742458365085628dc43c84bb09ca1b040bf87c0800f018451a8375131e026c00340b38006278c03ec6a902f5018600189e30056274403d8aff0029011e01589d1008e28d41ed843912460052023c02b13a2050c01589d106ea011c51980610006278c400807b874e05ea030c98f013a001a023c0d5005627441d283d1008e01cc0098388808f00ac0a189d08057000c4f1800b00c2263c03e8a2f067a1b6c0238a1d027a105c015808100f628b2023c06106ea011c51a843908b60dd40308047146a10e44c7807d145e0cf41ed8a33010204ec1658aad019a280a03ec37500c2011c51a898f00fa2b3450e407d85c2000c4f1813d035a02ca030c06105c22a1403083d90006278c5198081027604f450e80c1140601f45668a3480fb02641e0807c81b703546074061945e036c516803714660cd403040db945e036c04a8a030006278c19780d900c2177451a40db8006278c1958061006e05ea06cc6c315822ac2030ca2f0006278c0058a33010204ec09e8a1d0182280c066862b146a11e403040cd8006278c005847700c228d421c8a7f002e2ae2030c0af077e056424c80e700c219fc21484f315c103060ae82cb156a2a9c06085f110c502560838128808f263c04a80079462000c4f1898f0042002c0238a33069e11e41e080490bf217fc3018b250c2a18a41f88391019a001c5168ab1168228ba066cb2508f228c400583d907ba28bc51c853d00a213042c68428800f011c5198479131e0d3c1e0800b0006278c01080490c0618a41f883910bf2186c3618a030bfe185406a891f0856057c048820f0cd2287406080cd06122dec56d8007085103364c78a33069e000c4f1800b004201242fc8683164a11e41e08111145e0c6c22c845702b622c2023c98f01aa0f44023840707a2000c4f180210016035446088c307220e941d0839f0746274451683490092063c2fc85fb027604f4329861b16fe28743618b0315ee280c10782c3058e1fe4515827901e2056c15485c31471011e00189e3131e008400580470bf2186c34186c3140605ec23b898f150e10ac227800313c6008400580d5027e19b451b8355145e10cc26e84591472056c0908a2a817f2ec40244081802a28cc00189e3004e002c05f82db019603344c7818f15ea0e440fa80d90102010c0e5830b09520dc206cc00313c6009c0058a33017e032c066898f031e0e445a040cd9466005405f80cb01d21c72065c335035a28ba05fc0151466000c4f18027001603545188395017e263c065832b1791032e00a800b0006278c0138a3314620e5405f898f01aa207c6078a2e817f0d3c0c740bd8006060a059c00313c6009c00586db031e0e4454a839d085600ac50e4081931e2894005838480fb000c4f1800b01aa02bc0ac8b4f041e2c0a015c00313c604f405885f90bf602045bf811f0006278c09e80d502aa054c51a8a2b07b623b4015403785b600dc1b189cc80f710ac5434061815e11744ec404d869e1c72020c111146500e642d8bdb09490056001817b13c5000e0a68041145a002c00180bb143a0054080898f004a013433985f8802b02fc05e801700c228bc0208a2d1182230c1958341068e01f2001c041145a0354001832b069206ca001c003143a002c06a86110c4217fc06c801500161b6c5f789d0800701045168015016628d40ac80dd0216263c0018a33078201ea001c0150fde0a4406e810b131e09e42158061145e03541e98b0301c2083c0018477001600e401f89d1144a1b6c04a85f90206190c1e781fb030228e2059c01502d229fc1508a31085603740208a2d000611dc23e810b14660abc4c7406180c2)))) (q (q (ReplayFast.packedGroup 6 0x9dc5f280770aaa157416487e3102901de0728bd5173a022c03b8858800b12dc2bb81c5007e16d42d880f7021a00140d1803b044a20545ea80770209001607280ab0ab215542ae84eb07ae0012082cb9d10b1040e2bb803f0206043402441038aea15dc01f8507096e009c1958b9d109a20ec012810184b203ec4204071804e0cac01f85770aea1ff43fd880b05a6141c25b80710fc204045ce87dc820315dc082804880e315dc55981c50b6a16c45ce83190fba19ac02488231532188407b80710c2205143f240278e3a2ed4013857707a609bc19040f58aee0b6c1cf830e807f00fc47e8063808615dc2da85b1038a09bc407830f075201c201fc1b50aee15642aa8575038a09bc3f980f5121a1434283835b065612dc47f803f000613ac55783c5120617a41fc88be807f026c2d985b50b5216c4292803f121e018c1e680ff100903ee1098a4912d103d60fa85770aea20242fd8b7f018a1d1417a824d0e5a2bcc36b806f104103ce38e8b4b01d503c6286895a81d70d4c1a4893081d3009401188a6804f009c074834b0ff903a6198833f0ff5031e2bb8575018d00fe01f8c00813b042c04e40e78aea17a2071c0c50d55036e273874881b315d436b40d58aea1d22066cb5b107d032e4ad880b0e3a2e8c23783451261032604b81fd0469030611e8188817f0fac38e40bd87c6175407940b3948212a451340b188ca01d2057c6cd096207ca006c0dd001902765ce8846812b029c04a4099865e1c7204acbc91486015c019841713d1023e038891681171f7407e883a810308e41c5407d90aa1504430407b898a135a03cc3ed040901c65fd820c80d30b9c15c85d880c7211c42485bc80c31d3c1ef875d0a02195202ec2ef0a9a0a62029c63b15d6109a024cab317c9011e34584bf1315004e00981ef029e031402381e10b1a05dc17240478026031457081e10f95004e0098047023206d40628246808f07bc06284210e3a2c6c0e185e1047211241fc86330a320c040ec8485032e0f6c100840a8027053c0bf81ee801b161c1fc832b0722178411c84770b3600342ae80130b4e175c35a8047049e08bc3a485071442295452c81af013e0f0400183f1042619a433b4013801a0fe42f0846500ba141c3328013010e093c1dd4013801a0fe4224846500ba141c332825100c2166c2ae856f08260cac1c8823908ee16fc03a804900a601e41d8846b06d607143ae8013122201c40c2824f0836018c353847300d225f44bb82a712f501e600682fb06061d9a029cb0104420daa024c0490a5e014a02ec37300ce029c30c84ab086900361fc800d00ba1ad403c85b90472052c1bf407980ba199400682cd07f216e435a806104720634051837e80bb00343a4850700ba01e44f482cd04ed01e634e82eb09e21a6202ec5b50b72166c14e8179000d0036006805c80c31784247405d88920fe42f0848508ca01742d8851f00ce029c30c819680bb0fe422485e1090a11942cd82e30a0e0dcc0538434801b11241fc85e10472166c2ba8ad90d6a0034171891308ca03d403c857305d201241b582df075a0184456805c80f3166c006851d0aea11241fc85e1122603d435a8ad905c608e42b684b1086e01241b583ad075e0324567822700bb179c024851d038a106c02e86f480e71b4c57c86d480d303f434589db13aa0ef4452406381fe03ec20b898880c315d4281849b0ae5016e2c0828880ab112c0eb40418ab6010201cc5610071012625a860c808f059c14240418ad2044a01cc559024900de1b2864880630cac1f7402d80460e1c0e7402b8bbe15fc11b40279016250c1998930803713f40454015889213a2007c523011d00362248b2680170d5c57540078012144c00384a301d5002607580090df2144c0038965084a034c1cd817f0a65002620e80ea800f03140754003800e000c05e8a2d06aa0102003c71d001228b40038349131d002600182d916962e040958a32800f000c06d80148007000c4f18009001a001c083817c800f28bc4c7833d0006278c0038a31145e002c4d2866f0c06026c3b6400d801a0024195809506710036006813b01022744519800900360274007401b800e28c451789a50cde180c006813b01022744004800313c6002c3b6800f8986263a006c009145e001c518800313c6002c0068a33001e2a9c4c783390042027405f400f801a28cc004815f145e001c51880d51182230c23b800f020e006c4e88099072a2a5c19580948037200402d83ab03bd003e0068a33000e28c451783c5131e0ce4007400d8036002446088c3001a002451780071462002c083898f032a02cc4e8401b8012001c5188a2f0006278c0058aa7131e065403e89d0801b05ac006400f800e28c400189e30016008404e8039009228b4301862907e20e441ca869313a10036001815f000e278c00580d5031a05945a485e7143a110434e86970c8a045420740098012000c4f18a03000e28c45178031134a00dc30e8c3916fe1bb4215800d146a10b450e800f0276009a007c15d02b2000c4f180af000e28c41e2800b026a036419a8a2d14661aa4015883d13a10036517800714620b5c1e28a03001200c418e80370c3a30e4376842b0c460de45bf8b31096e269406a8163001a2b14514801b00d21d34515802d143a04cc40d800f002e0a4c56e402d84360b0c25b815104fa) (q (ReplayFast.packedGroup 6 0xbc04d8009009618043138027096e17dc29f88b91266127c06284fa802f001400b800909da00fc1aa80a100be014400f802300d605245ea401f86aa22a40358021029220fa00bc01700be01440028009007e0d5403888a91032007c03540718b6216d41068577039a0cac2ba802312d217ec5bf806b104e07f4041813b17ba04641e4884e80d715dc2ba808b0cf1005e02f8051000a002401f8355002e025c195839107e60ea404d806b1152206400f82c080d7008c4b485fb16fe21a44138679096e12e429a883680bf014401f832b000a017c1c8839f075222ac038882a80bf01440028009007e0d5400b8097065613b42bb805f014a02845d4803d126e22ac187802312d20b442fc8b25018625541eb80ba80bf01440028009007e0d5400b8097065601ac00281190b6216d410685770aea017c5ad881880bf001408c857500bd01ae04d813b00d622ac41584d517e2020a035c5b30b6a02ac07a4051800a002401f8355002e025c2d985b500a21ffc5d4839f01ea01ac055cad5034d025e27685590aaa08b427080b880a30144004803f06aa025c27680ab014a028405dc175080d02ae028803f06aa1ff400287e9065600242bb85750fb201ac09d80830c122dac0458b4480d71fa43ec81fd0b6216d41068577039a15d45ee811907921f72028c03f06aa1ff416b8097000a1fa400b832b00120e441d487d910d218245b5886f168a203425b822d0a6900fe063800880631fa424f87fa804f02e40044017801213b42bb85590aaa15d406d4009806200241fb80e680130144018832b007e001400b802701560d84017800900d60da42da85b1040a2cd405d8bad117a07dc37a40bb9132086444e4009800a00c401f8051002e009c0558361005e01ac19583690b6a16c4102822b06c20cac59280bb0012238c4738ab105a623bc18b816f079a29e405e88f6817722a44538ab1102a22ca004c32b0aee15d404d821103ee012c3008651046a0b0c00440ab865622dc1b789430136008c02585f9164a2d145918950804f005c0288031065600fc002835b06aa22dc017809b009617e42fd8b3516fe2eb446c806b11e62ff401389670a1e2542035c0ab11d9009e1ad829b179a0e444348834802f014401885b30b6a16a42d884b7004e0d6c5d28b010652005c20b8092802f005c4a88b2f0cb603dc09d84db17f220d2031c8b70aee16d42ba85b1041a20d40038b5b00d6062a013c03100c60dbc25b803f0b66155407383f9085e1e1401386950e9a0e0a031c4b700c501462ba857710162ef402840978ab215542ae85750ab60f441ea83f307ee1ffc13481ef05e50146018880b06b61ff41b087fb000a1fa402887ed15060cac5504051807e09543f94031800a15dc2ba850d101622dc0798030807f00fc25b800501a6025c19580510fd222dc4548361005e229c16989690bf22c9418b83cd1172133c07d889880a3014404b880b06c21fec01f80d30ffa0cac25b80bb0fda2eb4320866f154102ee3fb85550b52133c2ec880d0176201c2e1873a817711f40734051812e0cac069803f096e008c0288943122a026c10a804b0bf22cd45d688cb099e251c0ce80bb11ce24fc112881480a3008c01f80d3012e0cac25b85590aaa01441b0892109ce2d6404d8215045a012c06a80ab0bf2258c592821f168a2542028c023007e034c04b832b096e0dbc06c809b009617e45928b35175a231c2678051126503560ad80d481b30b4c011832b096e026c02585f9164a0c6204bc0d3000a1c7406c871d000a15dc01887f70ffa085419787fb06120e7c1d483910ffe1f641e28029012e07f413d815b0bba201a018c71d0aee16d42ba85b106920cf4493830907520e44106882703fa195c07b803081b31fa419e88a881a7001406985770aea0d6c28640d3901603cc5d280e7116e008c04d832b009617ec5bf83f90b6616d42d485b1173a024c13088b70aee16d42d8820d106a07f43178868807f00fc00285a90aaa169c03189631242056c40588b70046085404d80d512862a44075853101a5035619e83cb1881034e40588b71242258c4b3809b0046085405dc15b079e3102038c2b310d100fe1ea8005007e00bc0318931101622dc04d80ab0bba205423e840706560e4402585fb16fe21a441a85b30b6a16a42d884170126052422a8307021a0b3a031c5770aea141a017c0e90ff600bc3f4403f8aee15d401f83610a0900fe002880b116e026c01185dd102a11f419584d900960e441d485fb106a2dfc434400580c60012013cbcf17e9001601f80bb00e2001427680270aee16d42d881a3038a00ec11280c501a6036435c83d306dd00fe038803f021215542ae826d000a13b42ac855501aa117c27140bb800a15dc2ba874900e200fc013832b000a02ec071810d096e1f744268841004a03ea071c57709be2e3429f886081ab02e400240bb89da0dba05cc57701a9022e25b874880e30014013803f00e21fec04584170fb9022e2bb804880e315dc024807101fe03f419585770aea213441d8025018a040427787c880e315d40714005804e0cac01f85b30b6a16a42d8800506b62e94405802500e2024c4b485f90c3604345f280b9017621ec32e889480e3009c0028417174900160138071000a0dba03bc03b03890016013832b007e15dc2ba8ab30a0e12dc08180e5000a) (ReplayFast.packedGroup 6 0x21c08d8005030e0004332803f0052080c2bf859b0bca007c0068081008e0dac01281d104a62cbc35380ad0e49011e38e85db0c7900fe002825f0a3a0ff40cb81870001001600285b70b7608142258449008e0a0c051804908ca2bbc147803e8093024444085c8808f15fc052847b153e2bbc1eb82be801b0a3438e83c7130215fc2cd863d099a132c2698ad7008208c400e400584ea119c2328c5f010e0ac42f2859b000a015413a846508ce317c04382390afe01d40f1898109da1cdc39a85f50e4900161d985e70afe1794236813080030a0c2f385e500521e3c2bf82391302001438e805b005611a42818477001a13e400081cd17fd00060fa84b505da0374353800101a21042014c5b70c6d000606e871d0a061a9c06880730002011c014806513b603f44c14005850608e42bf859b00920ae413f829500562b5c53b80048093080c195803f08ca08e42bf828300ea021c022c59b006100fe03f8aee800b00140604031800a02ba017c00500f100b60028068804f00140d44025800a11d2011c005082500860028322803f00142ab401d800a15ca006c28d0019005e17e83d3171100561bb872680230054002c00500222f845ce80130022001408780050aee16d42ba85b100ce198410680cc802300142bb8011120e005c38e801d06860cdc47e8ba111fd007600b85770aea090200bc011120e00142ba8017121a0d7c1b288ff11fa027400986ab151a019c41040178022150c4834011800a15dc2ac85550aea00441b3835d121a036c002801106ce24341b188fd008a00fc45040118aee15d4076400986821c72003c3e10dd500162ba801d001212dc00380050aee16d42d88017038a2acc0fa803b00220664011809b003e234c10981d3172e2cd432785f9046a0b0c012832b09ee03c200fc09b0b6216d42bb81c50076066400881f5156612dc2d985a90a86009c00f82c3005a012c027802101ee037c420809300fa07ac266884e805b17e43008b350ca2074c11a82111179007e013871d0aea150c2d885b50aee071401d8199002208241378ab3096e00942fc8b3503a6000c5f6801e804f15dc2ba832b0a1a0d42012c04b009e008407b80df17ad008e00e85b10b6a15dc00b81c5007606641048575001212dc003800510061fb42a1854103a6202c40686410a1a1334337832b0049007e19588d9096e007c463885b0bf22c9410388cb099a150446d401f8aee1a045d48bf31196233c037877101c219bc42086030ed9007600b8bf7000a06944078043003a15dc0e281f50012001c2ba801f10061f643fd85430a821fac1cc880b101a066c26687fc803f16c42d983b9096e15dc00f88d312560bc419580fa803f12dc2a18541003e24c4463893303d61334493401f896e048c2fc85fb164a2dfc10387eb106a20dc2668826802f15d40038009096e00142bb85b50b62007c01188030fda150c2a08bad10162034320850d002e1334337832b041a00963fe8b45040e300a011c0090aea001c00f84b7000a15dc2da85b10136008c46985430a82236446d850d002e1334195820d119613542fc8b250ee2081c4678ba9118d008e0048575003e008c25b80050aee2eb431c8b3516fe17e44b4832b09ee00c4286895b00c6048c5cf8930803f12dc00380050fd2226445781eb0a86150445488b7099a22e200bc009096e15dc2ba850d0656007c00384b70a82005c3f48899117207ac26688a8802f15dc2ba8016803f001c002880311a622bc04d864a8013001c00285770aea141c3a4880b12b623642a0896701960cac00f85ef12a200242bb81c517ee07d441a86d917e207fa00fc5750aee1d242838213013616cc2da85a90b6223cc0d080090d1a30ac01080f70092024a004c02d116d001e2bb85b50aea16c400385070e9222d4004801f116e08145ad86fd09e21bea00fc5770b6a16c40d18076801315dc0fa81c5116e07dc4794007801200140128009004e00c400f8005000e00ba018c0050aee15d4195850d1745001e2bb81c5096e001c267895b128622dc0118886800f15d42bb80070586071425b80310a8222e40118887128d00c64af893b115e085c01189690bf218045928651168a03244a58ba9105d00be2ba8577004e007c0e28009096e001401884cf0a1a00bc1958051127500c65d1836d0e3900be01784b70aee15642aa857509c214341958541128e017c49940278012001426984df12b615044b3401f8012001400f80259016200c26785411019007e0048005003e24ec4a184cf0a82251a00fc009096e00142da85b1004a133c4ad8ba30e3a0db400f820d116e2ea40118969004e2542012c4b7000a15dc2ac85550aea1384286832b006201442a08933004a017e103866f0c0625a2028c09b12be24ac10b80ef120e095412c891b02ae21d2018c5b50b62007c1068ba9006222bc4a58023063e25a2018c541117225540118969004f185c3b8401780262d6a004c4ed096e0014004853f0a86257c26f893b067e1c741b68017003f010c6004017813615dc2da85750b6222bc011881d12962ea4417820d03fa04b45ad4009800a150c4014005800a002400b801f0062009a01fc49f004f15dc39a401f801200fc00b8005005e0cac2bb85750136012c2fc8b35003e1d2425b85e907f203143a2872d05ea229c5d688c6803f00fc1958005002e))) (q (q (ReplayFast.packedGroup 5 0x8400d80950e7e00cc20b89e48033029c5e44017802e006400d802d003d006601b8b750e6e14c42908a4d0056265a00bc06300aa16b42d580670032133400b801b009a0bda00cc06300aa01c400c870f00ea006c00c85af0b5601e41d4804880f302fc200801a80ef0024522402d80ee04dc005802c80ef00240268990803301dc4c98019147d01de04c802b1321008e01186a680eb013409b899280e72f4c38440138e5206ec37940018002014c3534001809e00040094035806a144a038c517002501be01a86ee80d700d436240698d6a004a033c607002501962c7801280c716040094061806a1c5a02fc0350e21016e280801280b3140c00940578b2e004a02ac5950025014e139801280a3099c009404f883e1cca00dc01300361994222804b0a62295a025c0130cca148c39d403d8b06004a01bc6650025006e00980370b02145c2ca85ab0b5e00f4480801b00930834023c0350575006e00d81c4807b004c01b8607132a00ac52384d300060064520812f14ae145c25b80470d0219c4513803d1252274c59a85f90f6900de01b804900962652024c037009201440018053009e289a029c037064e022405a4051802614ec12b404f802624044e98665009e168c52b853f019d013e01b856b00ad00de523802b132a240400980250056265404c86651482274c5e4803514aa29042d1850914ae02cc254807b000622d401b85230e01012e00c8aeb1481012635380478092011c4ca86b701fe279a024c047132a03f450340478026242407b8463006a004c285866100ce06443cb8b070d8a11440b085990a020ed2022c4630025010e2be87368083148c290874a807f1064124854f112500ee01d81a3056d005e00b8400806b179c009403183ba0232016c04d132500ae19e871c804f0d3438e402586761c72011c4230e3900861a3871c803f014c38e401380261ce200ec59f047a007200dc901011d001e1e08244800b0a5410240018bce0aec000847d090209d2000c0050002260400d826f003e001c577401f8bca018200dc5e50036092c2214005800a00340008043130212a40e482390afe166c013400d8c7a0dac38e4005800208e42bf859b006a009c0e4824b07660162000c57f000a080c0148001070608e423380b08003029c1d9800107fe260400282030052021c04280890cca09d4006802b0afe08e4022400d8afe1794006801f0baa0954020802c803f15fc2cd8ad70992133c0118b9a801b08e411f824f03aa24d2000c089010e00140148203047215fc2cd811b030e0004006851b003e0a3438e863d004208f4018401f930215fc2cd85e5005614240d88024801b) (ReplayFast.packedGroup 4 0x184151870a8007014c001400980ca000a000c0010007011c01b801f002e14c401e80550012015c00f8059002e16b42d5804500420034227801507e6006c23c800301f2002c1f283a704761efa00ac00d008a0064006803d0012007c00b804500ae00dc580835f07a60d5c00d847901ae29444cb8a45002a0aba006c01f0096005c01080430b89002600680270052007c01e805706ce006c001c01f007a015c1af8017008a0024001802d0072191c00e802506ca0d7c23c8709041628fc0158a44805b0114035402b898a1cda014c045001200dc0b64027807a015c00f8059002e01542d785a10b56002401b8695016e1d64017400d807a015c00f80590e6a005c2768021001a1cda012c9490e6d0026004803d00aa16bc2d58057008a009401d4009807a015c02288b500b60022006c4870b8212841f382ed098e0c4c006402580b20022010c0370e75007e02280088033002400b8737008e006400d84790e65006600b803707ce136422380190976170439d4019916a226c01e82b700a9005e02d80668013005c00c84010036009c04a84f5002e0064200801b004e025409b8009147e12cc2a080768033005c4808019004a008400f40258b4a0b72010c901026e0264012801b148602a42af8409008e0f4401487f4803f005c00c8a3f0012)) (q (ReplayFast.packedGroup 3 0x14011873b0d4e016c02c800903761bf420f857d0a4e004437c4009846601ba003c00500061a9c006801500b6016400b8013001a13b406880190bea00d2002c01500021cec00186a7002e003400484ed00b601640208007001600142a5857d178e003c36a4005801a005c28e805b0002010400186a7036a034400d80310009006e00186a7083e034403980010e76004614b80688017107c3a080110015001e27680010e76000c35380d103ea00642be801b00be1ca40dc8bd30a8a171c2e2808d013e0a94003401b849215142a8803e80331d0c02e872a802f000c03686a6802b000c011400d80061a9c028804e8017) (ReplayFast.packedGroup 0 0xe003400b80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23830 : (runProg 6 (evenMask 217) (s23830,get4 s23830 0) p23830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h43 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4153 u20 20) u43 43) u84 84) u107 107)
  have u67 := (R (R (R (R Z4154 u20 20) u43 43) u84 84) u107 107)
  have u5 := (R (R (R (R Z4155 u20 20) u43 43) u84 84) u107 107)
  have u69 := (R (R (R (R Z4156 u20 20) u43 43) u84 84) u107 107)
  have u26 := (R (R (R (R (R Z5079 u20 20) u43 43) u84 84) u90 90) u107 107)
  have u42 := (R (R (R (R (R Z5148 u20 20) u43 43) u84 84) u106 106) u107 107)
  have u53 := (R (R (R (R (R Z5161 u20 20) u43 43) u84 84) u107 107) u117 117)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23830 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6008,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1119,Z7203,Z1119,Z1119⟩,(R Z2077 u120 120),Z3357⟩,⟨⟨(R u7 Z316 7),Z6240,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R u80 Z2495 80),Z3729⟩,⟨⟨(R u80 Z573 80),(R Z6544 u28 28),(R u80 Z573 80),(R u80 Z573 80)⟩,Z1750,Z2700,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u80 Z798 80),Z6742,(R u80 Z798 80),(R u80 Z798 80)⟩,Z1899,(R u121 Z3046 121),(R (R Z5617 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6062 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),(R Z7360 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u44 (R u42 Z2256 42) 44),Z3427⟩,⟨⟨(R u71 Z361 71),(R Z6362 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1556,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4754 u20 20) u84 84)⟩,⟨⟨(R Z623 u5 5),Z6594,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1813 u67 67) u107 107),(R u56 (R u53 Z2826 53) 56),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z6864,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1952,(R u126 Z3195 126),Z5681⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6118,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7743 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2346,Z3506⟩,⟨⟨(R u65 Z424 65),(R Z6410 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1603,Z2630,(R (R Z4871 u43 43) u107 107)⟩,⟨⟨(R u80 Z679 80),Z6644,(R u80 Z679 80),(R u80 Z679 80)⟩,(R u44 Z1829 44),(R u56 (R u24 Z2888 24) 56),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨Z909,Z6899,Z909,Z909⟩,(R u7 Z1986 7),Z3230,(R (R Z5797 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6166,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u91 Z1387 91),Z7780,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2429,Z3633⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6460,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u65 Z1698 65),Z2660,Z4994⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6688,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1856,(R u121 Z2955 121),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u53 Z1038 53),Z7083,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u71 Z2022 71),(R u126 Z3293 126),Z5962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6020,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u88 88),(R Z7256 u28 28),(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R Z2081 u120 120),Z3375⟩,⟨⟨(R u71 Z322 71),Z6260,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1495,(R u57 (R u53 Z2512 53) 57),Z3756⟩,⟨⟨(R u80 Z578 80),(R Z6552 u28 28),(R u80 Z578 80),(R u80 Z578 80)⟩,(R Z1759 u106 106),(R (R Z2715 u84 84) u120 120),(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R u80 Z803 80),Z6756,(R u80 Z803 80),(R u80 Z803 80)⟩,(R (R Z1920 u69 69) u117 117),(R u121 (R u91 Z3059 91) 121),Z5627⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6076,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),(R Z7568 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 (R Z2267 u43 43) 44),Z3443⟩,⟨⟨(R u71 Z367 71),Z6374,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1577,Z2602,(R (R Z4760 u20 20) u84 84)⟩,⟨⟨Z631,Z6608,Z631,Z631⟩,(R (R Z1817 u67 67) u107 107),(R u53 Z2836 53),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z6884,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1963,(R u126 Z3200 126),Z5696⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z6132 u28 28),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z7751 u28 28),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2388 126),Z3524⟩,⟨⟨(R u65 Z431 65),Z6420,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u80 Z1638 80),Z2640,Z4897⟩,⟨⟨(R u80 Z689 80),Z6652,(R u80 Z689 80),(R u80 Z689 80)⟩,(R u44 Z1833 44),(R u57 Z2940 57),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6909,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u7 Z1993 7),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5805 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z6188,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u91 Z1391 91),Z7810,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2443,Z3645⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z6468,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,(R u65 Z1704 65),Z2664,(R (R Z5024 u43 43) u107 107)⟩,⟨⟨(R u71 Z746 71),Z6712,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1865 u108 108),(R u121 Z2959 121),Z5287⟩,⟨⟨Z1054,(R Z7135 u28 28),Z1054,Z1054⟩,Z2031,(R u126 Z3306 126),Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6030,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u7 Z1132 7) 24),Z7276,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,(R u121 Z2126 121),Z3384⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6276,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1499,(R u121 Z2535 121),Z3854⟩,⟨⟨(R Z596 u108 108),(R Z6568 u28 28),(R Z596 u108 108),(R Z596 u108 108)⟩,(R Z1764 u106 106),(R u53 Z2738 53),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R u80 Z807 80),(R Z6840 u28 28),(R u80 Z807 80),(R u80 Z807 80)⟩,Z1924,(R Z3118 u108 108),(R (R Z5654 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1177 u88 88),(R Z7591 u28 28),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3449⟩,⟨⟨(R u1 Z392 1),Z6384,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1583,Z2610,(R (R Z4817 u43 43) u107 107)⟩,⟨⟨(R Z646 u69 69),Z6622,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1821,(R (R Z2872 u117 117) u120 120),(R (R (R (R Z5157 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u65 Z854 65),Z6889,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1972,(R u126 Z3204 126),(R (R Z5719 u43 43) u107 107)⟩⟩,⟨⟨⟨Z185,Z6144,Z185,Z185⟩,⟨(R u91 Z1369 91),(R Z7758 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2403,Z3550⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z6428,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1659,Z2647,(R (R (R (R Z4912 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u7 Z716 7),Z6666,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1837,(R u57 Z2947 57),Z5227⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6961 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u71 Z2007 71),Z3245,(R (R Z5816 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6208,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1427 91),Z7830,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2451,Z3661⟩,⟨⟨(R u91 Z522 91),Z6484,(R u91 Z522 91),(R u91 Z522 91)⟩,(R u42 Z1723 42),Z2668,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u80 Z785 80),Z6723,(R u80 Z785 80),(R u80 Z785 80)⟩,(R Z1869 u108 108),(R u121 Z2963 121),Z5541⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z7147,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2052,Z3319,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6046,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),Z7290,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170),Z3390⟩,⟨⟨(R u7 Z338 7),Z6350,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u126 Z1541 126),(R u121 Z2548 121),Z4745⟩,⟨⟨Z615,Z6580,Z615,Z615⟩,(R (R Z1789 u3 3) u43 43),(R u126 Z2815 126),(R (R Z5126 u20 20) u84 84)⟩,⟨⟨Z811,Z6856,Z811,Z811⟩,Z1937,(R Z3123 u108 108),(R (R Z5674 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7596 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2336,Z3500⟩,⟨⟨(R u65 Z415 65),Z6398,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u91 Z1592 91),Z2619,Z4848⟩,⟨⟨(R Z651 u69 69),Z6632,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1825,(R Z2876 u120 120),(R (R (R (R Z5163 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u26 Z873 26),Z6894,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1976,(R u126 Z3208 126),(R (R Z5789 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z6158,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u91 Z1375 91),(R Z7766 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R Z2423 u43 43),Z3610⟩,⟨⟨(R Z487 u90 90),Z6442,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u65 Z1689 65),Z2655,Z4923⟩,⟨⟨(R u7 Z723 7),Z6680,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1848,(R u121 Z2951 121),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R u91 Z961 91),Z7047,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u71 Z2016 71),Z3259,Z5954⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6224,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1447,(R u44 Z2459 44),Z3690⟩,⟨⟨Z548,Z6492,Z548,Z548⟩,Z1735,(R u56 Z2683 56),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u80 Z794 80),Z6734,(R u80 Z794 80),(R u80 Z794 80)⟩,(R u53 Z1885 53),(R u57 Z3019 57),Z5580⟩,⟨⟨(R u24 Z1079 24),Z7158,(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2067,Z3351,Z5996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6010,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1123 u88 88),(R Z7217 u28 28),(R Z1123 u88 88),(R Z1123 u88 88)⟩,Z2078,Z3359⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6244,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1484,(R u80 Z2500 80),Z3750⟩,⟨⟨Z574,(R Z6546 u28 28),Z574,Z574⟩,Z1751,Z2706,(R (R Z5103 u20 20) u84 84)⟩,⟨⟨(R u80 Z799 80),Z6743,(R u80 Z799 80),(R u80 Z799 80)⟩,Z1902,(R u121 (R u91 Z3048 91) 121),(R (R Z5618 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6064 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),Z7381,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u44 (R u42 Z2257 42) 44),Z3428⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6364 u28 28),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1557,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4755 u20 20) u84 84)⟩,⟨⟨(R Z625 u5 5),Z6596,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1814 u67 67),(R u56 (R u53 Z2827 53) 56),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z6867,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1953,(R u126 Z3197 126),Z5685⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6120,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1279 121),(R Z7746 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2377 126),Z3517⟩,⟨⟨(R u65 Z427 65),(R Z6412 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1606,Z2631,(R (R Z4874 u43 43) u107 107)⟩,⟨⟨(R u80 Z680 80),Z6646,(R u80 Z680 80),(R u80 Z680 80)⟩,Z1830,(R u56 (R u24 Z2897 24) 56),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6900,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1987 7),Z3231,(R (R Z5800 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6168,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u91 Z1388 91),Z7785,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2430,Z3635⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z6462,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u65 Z1700 65),Z2661,Z4996⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6702,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1857,(R u121 Z2956 121),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u53 Z1041 53),(R Z7097 u28 28),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u71 Z2023 71),(R u126 Z3294 126),Z5964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6022,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1127,Z7263,Z1127,Z1127⟩,(R Z2082 u120 120),Z3376⟩,⟨⟨(R u71 Z330 71),Z6264,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1496,(R u57 Z2515 57),Z3757⟩,⟨⟨(R u80 Z583 80),(R Z6560 u28 28),(R u80 Z583 80),(R u80 Z583 80)⟩,(R Z1760 u106 106),(R (R Z2717 u84 84) u120 120),(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u80 Z804 80),Z6773,(R u80 Z804 80),(R u80 Z804 80)⟩,(R (R Z1921 u69 69) u117 117),Z3071,Z5631⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6078,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R Z7588 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2295,Z3445⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6378,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R Z1578 u27 27),Z2605,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨Z632,Z6610,Z632,Z632⟩,Z1818,(R u53 Z2838 53),(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z6885,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1968,(R u126 Z3201 126),Z5700⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6136,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z7752 u28 28),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,(R u126 Z2390 126),Z3545⟩,⟨⟨Z436,Z6422,Z436,Z436⟩,(R u80 Z1642 80),Z2642,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u80 Z692 80),Z6654,(R u80 Z692 80),(R u80 Z692 80)⟩,Z1834,(R u57 Z2941 57),(R (R Z5186 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),Z6911,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u7 Z1995 7),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5806 u43 43) u107 107)⟩⟩,⟨⟨⟨Z288,(R Z6196 u28 28),Z288,Z288⟩,⟨(R u91 Z1392 91),Z7811,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2448 u107 107),Z3647⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),Z6472,(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,Z1706,Z2665,Z5050⟩,⟨⟨(R u71 Z748 71),Z6713,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1866 u108 108),(R u121 Z2960 121),Z5291⟩,⟨⟨Z1060,Z7140,Z1060,Z1060⟩,(R u56 Z2042 56),(R Z3315 u120 120),Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6032,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u7 Z1135 7) 24),Z7278,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,(R u121 Z2128 121),Z3385⟩,⟨⟨Z334,Z6284,Z334,Z334⟩,(R u126 Z1530 126),(R u121 Z2541 121),Z3866⟩,⟨⟨Z599,Z6572,Z599,Z599⟩,Z1765,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R (R (R Z5118 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u80 Z808 80),(R Z6841 u28 28),(R u80 Z808 80),(R u80 Z808 80)⟩,Z1925,Z3119,Z5656⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z7592 u28 28),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3489⟩,⟨⟨(R u1 Z398 1),Z6390,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1586 91),Z2611,(R (R Z4829 u43 43) u107 107)⟩,⟨⟨(R Z647 u69 69),Z6626,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1822,(R (R Z2873 u117 117) u120 120),(R (R (R (R Z5158 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z6891 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1973,(R u126 Z3205 126),(R (R Z5723 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6148,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u91 Z1370 91),(R Z7760 u28 28),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2404,Z3606⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z6430,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u1 Z1663 1),Z2649,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z6668,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u44 Z1838 44),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5234⟩,⟨⟨(R (R (R Z941 u3 3) u20 20) u27 27),(R Z6996 u28 28),(R (R (R Z941 u3 3) u20 20) u27 27),(R (R (R Z941 u3 3) u20 20) u27 27)⟩,(R u71 Z2010 71),Z3247,Z5831⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6212,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1430 91),Z7832,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2452 u107 107),Z3663⟩,⟨⟨(R u91 Z525 91),Z6486,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u42 Z1726 42),(R u56 Z2671 56),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u80 Z787 80),Z6725,(R u80 Z787 80),(R u80 Z787 80)⟩,(R Z1870 u108 108),(R u121 Z2964 121),(R (R Z5551 u43 43) u107 107)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z7153,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2057,Z3322,(R Z5990 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6048,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1143 7),Z7292,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u44 (R u42 Z2253 42) 44),Z3422⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z6352,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,(R u126 Z1542 126),(R Z2556 u117 117),Z4746⟩,⟨⟨Z618,Z6582,Z618,Z618⟩,(R (R Z1790 u3 3) u43 43),(R u126 Z2816 126),(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z6857,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u126 (R u121 Z3151 121) 126),(R (R Z5675 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6102,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z7671,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2342,Z3501⟩,⟨⟨(R u65 Z418 65),Z6400,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1594,Z2620,(R (R Z4850 u43 43) u107 107)⟩,⟨⟨Z652,Z6634,Z652,Z652⟩,(R u44 Z1826 44),(R Z2877 u117 117),(R (R (R (R Z5164 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u26 Z882 26),Z6895,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1977,(R u126 Z3209 126),(R (R Z5794 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z6160,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u91 Z1376 91),(R Z7767 u28 28),(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2425,Z3611⟩,⟨⟨(R Z488 u106 106),Z6446,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u65 Z1692 65),Z2656,Z4926⟩,⟨⟨(R u7 Z725 7),Z6682,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1850,(R u121 Z2952 121),Z5252⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7048,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u71 Z2018 71),Z3260,Z5956⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6226,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1459,Z2482,Z3691⟩,⟨⟨(R u44 Z550 44),(R Z6536 u28 28),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1739,(R Z2690 u20 20),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u80 Z795 80),Z6735,(R u80 Z795 80),(R u80 Z795 80)⟩,(R u53 Z1888 53),(R u57 Z3020 57),Z5587⟩,⟨⟨Z1082,Z7165,Z1082,Z1082⟩,Z2069,Z3352,Z5998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6012,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1124 u88 88),Z7236,(R Z1124 u88 88),(R Z1124 u88 88)⟩,(R Z2079 u120 120),Z3372⟩,⟨⟨(R u71 Z320 71),Z6248,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1485,(R Z2501 u108 108),Z3753⟩,⟨⟨Z575,(R Z6548 u28 28),Z575,Z575⟩,Z1754,(R Z2713 u120 120),(R (R (R (R Z5106 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u80 Z800 80),Z6752,(R u80 Z800 80),(R u80 Z800 80)⟩,Z1908,(R u121 Z3055 121),(R (R Z5623 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6068,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),(R Z7491 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u44 (R u42 Z2258 42) 44),Z3430⟩,⟨⟨(R u71 Z364 71),Z6368,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1563,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4756 u20 20) u84 84)⟩,⟨⟨Z628,Z6600,Z628,Z628⟩,(R (R Z1815 u67 67) u107 107),(R u56 (R u53 Z2828 53) 56),(R (R (R (R Z5139 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6869,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1954,(R u126 Z3198 126),Z5687⟩⟩,⟨⟨⟨Z141,Z6124,Z141,Z141⟩,⟨(R u121 Z1280 121),(R Z7747 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2382 126),Z3519⟩,⟨⟨(R u65 Z428 65),Z6416,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z2632,(R (R Z4875 u43 43) u107 107)⟩,⟨⟨Z683,Z6648,Z683,Z683⟩,Z1831,(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6903,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1990 7),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5801 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6172,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u91 Z1389 91),Z7798,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2435,Z3642⟩,⟨⟨Z493,Z6464,Z493,Z493⟩,(R u65 Z1701 65),Z2662,(R (R Z5003 u43 43) u107 107)⟩,⟨⟨(R u71 Z742 71),Z6708,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1860,(R u121 Z2957 121),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R Z1044 u5 5),(R Z7130 u28 28),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2024,(R u126 Z3302 126),Z5966⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6026,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1128 u88 88),Z7266,(R Z1128 u88 88),(R Z1128 u88 88)⟩,Z2083,Z3380⟩,⟨⟨(R u71 Z331 71),Z6268,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1497,(R u57 (R u53 Z2518 53) 57),Z3799⟩,⟨⟨(R u80 Z584 80),(R Z6562 u28 28),(R u80 Z584 80),(R u80 Z584 80)⟩,(R Z1762 u106 106),(R (R Z2718 u84 84) u120 120),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u80 Z805 80),Z6794,(R u80 Z805 80),(R u80 Z805 80)⟩,(R (R Z1922 u69 69) u117 117),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5637⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6080,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),(R Z7589 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2310,Z3446⟩,⟨⟨Z387,Z6380,Z387,Z387⟩,(R Z1579 u27 27),Z2607,(R (R Z4775 u43 43) u107 107)⟩,⟨⟨Z635,Z6612,Z635,Z635⟩,Z1819,Z2868,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z6887,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1969,(R u126 Z3202 126),Z5701⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z6138,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z7753 u28 28),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2394 126),Z3546⟩,⟨⟨Z440,Z6424,Z440,Z440⟩,(R u80 Z1644 80),Z2645,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z703,Z6656,Z703,Z703⟩,(R u44 Z1835 44),(R u57 Z2945 57),Z5223⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6912,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u7 Z1996 7),Z3243,(R (R Z5809 u43 43) u107 107)⟩⟩,⟨⟨⟨Z291,Z6200,Z291,Z291⟩,⟨(R u91 Z1393 91),Z7821,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2449 u107 107),Z3649⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),Z6476,(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,Z1712,Z2666,(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),Z6717,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1867,(R u121 Z2961 121),Z5297⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z7144,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u56 Z2044 56),Z3317,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6036,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u7 Z1137 7) 24),Z7281,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,(R (R Z2131 u106 106) u107 107),Z3386⟩,⟨⟨(R u7 Z335 7),Z6286,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u126 Z1535 126),(R u121 Z2542 121),Z3868⟩,⟨⟨Z609,Z6574,Z609,Z609⟩,(R (R Z1787 u3 3) u43 43),(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R u80 Z809 80),(R Z6843 u28 28),(R u80 Z809 80),(R u80 Z809 80)⟩,Z1928,(R Z3120 u108 108),(R (R Z5672 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6094,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z7594 u28 28),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3491⟩,⟨⟨(R u1 Z404 1),Z6392,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1588,Z2612,(R (R Z4840 u43 43) u107 107)⟩,⟨⟨(R Z649 u69 69),Z6628,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u44 Z1823 44),(R (R Z2874 u117 117) u120 120),(R (R (R (R Z5159 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨Z864,Z6892,Z864,Z864⟩,Z1974,(R u126 Z3206 126),(R (R Z5724 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6150,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u91 Z1372 91),(R Z7761 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2415,Z3608⟩,⟨⟨Z467,Z6432,Z467,Z467⟩,(R u1 Z1666 1),Z2651,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z6670,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1845,(R u121 Z2949 121),Z5235⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u27 27),Z7039,(R (R (R Z942 u3 3) u20 20) u27 27),(R (R (R Z942 u3 3) u20 20) u27 27)⟩,(R u71 Z2012 71),Z3257,Z5846⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6214,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1439,Z7835,Z1439,Z1439⟩,(R Z2453 u107 107),Z3670⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z6488,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,(R u42 Z1729 42),(R u56 Z2677 56),(R (R (R (R Z5064 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u80 Z788 80),Z6726,(R u80 Z788 80),(R u80 Z788 80)⟩,Z1871,(R u126 (R u121 Z2992 121) 126),Z5561⟩,⟨⟨Z1076,Z7156,Z1076,Z1076⟩,Z2058,Z3326,(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6052,Z35,Z35⟩,⟨(R u7 Z1145 7),(R Z7322 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u44 (R u42 Z2254 42) 44),Z3424⟩,⟨⟨(R u7 Z341 7),Z6354,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 Z1546 126),Z2560,Z4749⟩,⟨⟨(R Z620 u5 5),Z6584,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1791 u3 3) u43 43),(R u126 Z2818 126),(R (R (R (R Z5129 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u1 Z817 1),Z6858,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u126 (R u121 Z3156 121) 126),(R (R Z5678 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7676,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2344,Z3503⟩,⟨⟨(R u65 Z421 65),Z6402,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u91 Z1597 91),Z2623,(R (R Z4868 u43 43) u107 107)⟩,⟨⟨Z657,Z6636,Z657,Z657⟩,(R u44 Z1827 44),(R u56 Z2884 56),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z6896,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u7 Z1981 7),(R u126 Z3210 126),(R (R Z5795 u43 43) u107 107)⟩⟩,⟨⟨⟨Z247,Z6162,Z247,Z247⟩,⟨(R u91 Z1381 91),(R Z7768 u28 28),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2426 u43 43),Z3613⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z6448,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u65 Z1694 65),Z2657,Z4935⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6684,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1851,(R u121 Z2953 121),Z5260⟩,⟨⟨Z1023,Z7051,Z1023,Z1023⟩,(R u71 Z2019 71),Z3263,Z5958⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6228,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1461,(R u80 Z2489 80),Z3696⟩,⟨⟨(R u44 Z555 44),(R Z6538 u28 28),(R u44 Z555 44),(R u44 Z555 44)⟩,Z1741,Z2694,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u80 Z796 80),Z6736,(R u80 Z796 80),(R u80 Z796 80)⟩,(R Z1893 u5 5),(R u57 Z3029 57),(R (R Z5589 u43 43) u107 107)⟩,⟨⟨(R u24 Z1088 24),Z7166,(R u24 Z1088 24),(R u24 Z1088 24)⟩,Z2071,Z3353,Z6002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6018,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1125 u88 88),(R Z7252 u28 28),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R Z2080 u120 120),Z3373⟩,⟨⟨(R u71 Z321 71),(R Z6256 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1487,(R u57 Z2509 57),Z3754⟩,⟨⟨(R u80 Z577 80),(R Z6550 u28 28),(R u80 Z577 80),(R u80 Z577 80)⟩,Z1757,(R (R Z2714 u84 84) u120 120),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R u80 Z802 80),Z6755,(R u80 Z802 80),(R u80 Z802 80)⟩,(R Z1919 u69 69),(R u121 (R u91 Z3057 91) 121),Z5625⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6074,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),(R Z7526 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u44 Z2262 44),Z3441⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6370,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R Z1574 u27 27),Z2596,(R (R (R (R Z4759 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨Z629,Z6602,Z629,Z629⟩,(R (R Z1816 u67 67) u107 107),(R u56 Z2830 56),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z6876,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1957,(R u126 Z3199 126),Z5693⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z6130 u28 28),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z7749 u28 28),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2384 126),Z3521⟩,⟨⟨(R u65 Z430 65),Z6418,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u80 Z1635 80),(R Z2634 u179 179),Z4884⟩,⟨⟨Z684,Z6650,Z684,Z684⟩,(R u44 Z1832 44),(R u57 Z2939 57),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),Z6905,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1992 7),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5802 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6184,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u91 Z1390 91),Z7802,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2437,Z3644⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z6466,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R u65 Z1703 65),Z2663,(R (R Z5021 u43 43) u107 107)⟩,⟨⟨(R u71 Z745 71),Z6710,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1863,(R u121 Z2958 121),Z5285⟩,⟨⟨Z1051,(R Z7132 u28 28),Z1051,Z1051⟩,Z2030,(R u126 Z3303 126),Z5968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6028,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z7267,Z1129,Z1129⟩,(R u57 (R u42 Z2089 42) 57),Z3382⟩,⟨⟨(R u71 Z332 71),Z6272,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1498,(R u57 (R u53 Z2524 53) 57),Z3823⟩,⟨⟨(R u80 Z589 80),(R Z6566 u28 28),(R u80 Z589 80),(R u80 Z589 80)⟩,(R Z1763 u106 106),(R u53 Z2735 53),(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R u80 Z806 80),(R Z6808 u28 28),(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R Z1923 u69 69) u117 117),Z3115,Z5652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6082,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1175 71),(R Z7590 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2313,Z3447⟩,⟨⟨(R u1 Z389 1),Z6382,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1580 91),Z2608,Z4777⟩,⟨⟨Z644,Z6620,Z644,Z644⟩,(R u44 Z1820 44),Z2869,(R (R Z5147 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),Z6888,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1971,(R u126 Z3203 126),(R (R Z5718 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z6142,(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u91 Z1368 91),(R Z7754 u28 28),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2401,Z3547⟩,⟨⟨(R u26 Z446 26),Z6426,(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1654 u88 88),Z2646,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨Z705,Z6664,Z705,Z705⟩,(R u44 Z1836 44),(R u57 Z2946 57),Z5224⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z6915,(R (R (R Z938 u3 3) u20 20) u27 27),(R (R (R Z938 u3 3) u20 20) u27 27)⟩,(R u7 Z1997 7),Z3244,(R (R Z5810 u43 43) u107 107)⟩⟩,⟨⟨⟨Z293,Z6204,Z293,Z293⟩,⟨(R u91 Z1426 91),Z7825,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2450 u107 107),Z3651⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z6482,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,Z1718,(R u56 Z2667 56),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),Z6719,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1868 u108 108),(R u121 Z2962 121),(R (R Z5523 u43 43) u107 107)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z7146,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u56 Z2047 56),Z3318,Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u7 Z1139 7) 24),Z7285,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,(R u44 (R u42 Z2151 42) 44),Z3388⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z6292,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,(R u126 Z1536 126),(R u121 Z2547 121),(R (R Z4742 u43 43) u107 107)⟩,⟨⟨Z612,Z6576,Z612,Z612⟩,(R Z1788 u3 3),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u80 Z810 80),(R Z6847 u28 28),(R u80 Z810 80),(R u80 Z810 80)⟩,Z1931,(R Z3121 u108 108),(R (R Z5673 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6098,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R Z7595 u28 28),Z1235,Z1235⟩,Z2332,Z3498⟩,⟨⟨(R u1 Z405 1),Z6394,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1589,Z2613,Z4841⟩,⟨⟨(R Z650 u69 69),Z6630,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1824,(R (R Z2875 u117 117) u120 120),(R (R (R (R Z5160 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u26 Z869 26),Z6893,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1975,(R u126 Z3207 126),Z5736⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6152,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u91 Z1373 91),(R Z7762 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2422 u43 43),Z3609⟩,⟨⟨Z477,Z6440,Z477,Z477⟩,(R u1 Z1672 1),Z2652,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),Z6672,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1847,(R u121 Z2950 121),Z5247⟩,⟨⟨(R u91 Z958 91),Z7044,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u71 Z2013 71),Z3258,Z5852⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6216,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1446 u84 84) u90 90),Z2454,Z3689⟩,⟨⟨Z546,Z6490,Z546,Z546⟩,(R u42 Z1730 42),(R u56 Z2678 56),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u80 Z791 80),Z6732,(R u80 Z791 80),(R u80 Z791 80)⟩,(R u53 Z1879 53),(R u126 (R u121 Z2996 121) 126),Z5565⟩,⟨⟨(R u24 Z1077 24),Z7157,(R u24 Z1077 24),(R u24 Z1077 24)⟩,Z2061,Z3328,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),(R Z7357 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u44 (R u42 Z2255 42) 44),Z3425⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z6356,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,Z1553,Z2576,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R Z621 u5 5),Z6592,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1797,Z2825,(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R u1 Z819 1),Z6861,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1951,(R u126 (R u121 Z3157 121) 126),(R (R Z5679 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6114,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7741 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2345,Z3505⟩,⟨⟨(R u65 Z422 65),Z6404,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u91 Z1598 91),Z2626,(R (R Z4869 u43 43) u107 107)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z6642,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,Z1828,(R u56 (R u24 Z2885 24) 56),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨Z897,Z6898,Z897,Z897⟩,(R u7 Z1984 7),Z3211,(R (R Z5796 u43 43) u107 107)⟩⟩,⟨⟨⟨Z267,Z6164,Z267,Z267⟩,⟨(R u91 Z1384 91),Z7775,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2427 u43 43),Z3632⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z6456 u28 28),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u65 Z1695 65),Z2658,(R (R Z4993 u43 43) u107 107)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6686,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1854,(R u121 Z2954 121),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R u53 Z1032 53),Z7066,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u71 Z2021 71),(R u126 Z3291 126),Z5960⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6232,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u80 Z2490 80),Z3725⟩,⟨⟨(R u44 Z561 44),(R Z6542 u28 28),(R u44 Z561 44),(R u44 Z561 44)⟩,Z1744,Z2695,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u80 Z797 80),Z6739,(R u80 Z797 80),(R u80 Z797 80)⟩,Z1898,(R u121 Z3045 121),Z5592⟩,⟨⟨Z1108,Z7186,Z1108,Z1108⟩,Z2074,Z3355,Z6006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23830 ok23830)
