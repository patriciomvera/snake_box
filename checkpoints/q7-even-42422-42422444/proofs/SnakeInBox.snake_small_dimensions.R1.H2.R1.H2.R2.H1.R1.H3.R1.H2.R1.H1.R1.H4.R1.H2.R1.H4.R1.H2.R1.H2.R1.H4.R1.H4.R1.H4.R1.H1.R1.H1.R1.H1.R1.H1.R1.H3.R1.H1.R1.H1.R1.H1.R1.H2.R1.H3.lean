import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s32647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 999907981276201030) (lf 90117)) (node (lf 12013887651) (lf 8265042150715703230492) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 981894677043822664) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648378493627121710) (lf 7305649320498383061004) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 900799099506311300) (lf 9060401192) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 1008926169741606952) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 134702523580428) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 765693305882492948) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 675614713043927048) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 765696601867157530) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 868376) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 8486457137089800208438) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7305793433487435923464) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 8781442902787499622436) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138823) (lf 85771235328024) (lf 891820485338775620) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 11543085096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436432397) (lf 8412697198885266473044) (lf 5436432397) (lf 5436432397)) (node (lf 974931) (lf 882782499758440460) (lf 974931) (lf 974931))) (node (node (lf 1946263557) (lf 1116987274916986924) (lf 1946263557) (lf 1946263557)) (node (lf 1433647) (lf 119858310889516) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 134700107169812) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510730462) (lf 81370840432660) (lf 16510730462) (lf 16510730462))) (node (node (lf 10182981046451145187332) (lf 123154362794070) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638576115755) (lf 123158187999296) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 693629114774667272) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 7969903251635556663322) (lf 3522857) (lf 3522857))) (node (node (lf 86322065875085) (lf 1117009263874179096) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 900822185827434554) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 972852293282758664) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 999889284209819684) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 126452897726488) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 868392) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 1035951066443415638) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 6493947549655459119124) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 15301927012) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 111063023444042) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 6493992586751244533782) (lf 3260681) (lf 3260681))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685107357) (lf 125358553464916) (lf 12685107357) (lf 12685107357)) (node (lf 15101321423) (lf 738665111048454152) (lf 15101321423) (lf 15101321423)) (node (lf 3408183) (lf 108863999754272) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 1008892084880736284) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 1116994970223198266) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 7969660049559096819724) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391845) (lf 7305793449980110340134) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 1008892087766876188) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 109956934729768) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 891794094777696276) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 1008906381418037302) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 8486511174787770613804) (lf 1466419) (lf 1466419)) (node (lf 136354006204616) (lf 630578721601978376) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227925) (lf 101165136936982) (lf 3227925) (lf 3227925))) (node (node (lf 10330573015638421454856) (lf 125351036780568) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 175926223028256) (lf 126458870415456) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709958095064) (lf 828759097586614280) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522881) (lf 122052770775072) (lf 3522881) (lf 3522881))) (node (node (lf 87046200935750735069642768) (lf 125354795368476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964745) (lf 954873077937373256) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 7453178237092054122508) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506539) (lf 891809487940730928) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 111063023288394) (lf 155659)) (node (lf 10773096719422698307588) (lf 8043735265026314502172) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 110514207752328) (lf 9150593976835685220424) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 747674510937079820) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960827576452) (lf 125353654517800) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390243469) (lf 1026943867054456872) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 134699570298892) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007675) (lf 972878684514615316) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675685277862) (lf 109963645616186) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 999920078253801626) (lf 828744803935240200) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244321) (lf 882790193923620890) (lf 3244321) (lf 3244321))) (node (node (lf 8043618171440365453450) (lf 1116998268757737496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304034852) (lf 882780300735184904) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342673) (lf 101166076264484) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 1138712) (lf 972886377069412422) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 94565113888808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6241787973) (lf 8486511196778003169364) (lf 6241787973) (lf 6241787973)) (node (lf 811091) (lf 76972793921548) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 12483387450) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 11543593004) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 134702523695130) (lf 53332287348821) (lf 53332287348821)) (node (lf 16510730462) (lf 7453178242589612261398) (lf 16510730462) (lf 16510730462))) (node (node (lf 954848892909928580) (lf 136348502523990) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104751532957909018) (lf 136352327729216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853149) (lf 74770951700488) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 101166075904032) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 136347495612440) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 8486403096093294919738) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214755541699262988326) (lf 5682263784414951669772) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539291) (lf 828759099599880230) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 85770966990876) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 900822184887795752) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 1117019159478976598) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 7305604288900155785236) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 15436177510) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 900814490588217388) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769417) (lf 134703328395332) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 6272640665065582018582) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768341) (lf 10469212184) (lf 18143619768341) (lf 18143619768341)) (node (lf 864795044787617948) (lf 14630469718) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1008928926708908190) (lf 6272640657369000624136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506491) (lf 108856349278240) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 1116978477548240924) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 8265042170506912530496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498665) (lf 5682272791614206427148) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539301) (lf 972868785957175334) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 94567328481320) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 109958276907048) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916691) (lf 1117019159479009382) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 81370840039444) (lf 2023607) (lf 2023607))) (node (node (lf 5435957257) (lf 954865384912748602) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 1026915280154820652) (lf 12282388627) (lf 12282388627)) (node (lf 51133398212635) (lf 6051198663690790535176) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277079) (lf 882787995705966614) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 1035922479140667416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953551032) (lf 15301689444) (lf 12953551032) (lf 12953551032)) (node (lf 15101296856) (lf 792708308187611144) (lf 15101296856) (lf 15101296856)) (node (lf 3227975) (lf 747687703466000420) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 7379517370382741323804) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 8486457146985404858440) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 765688905285763084) (lf 1941613) (lf 1941613)) (node (lf 3342703) (lf 891809488611885104) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3441021) (lf 130854232637544) (lf 548883)) (node (lf 94569074278532) (lf 9150566931048665137180) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107521091) (lf 1035937872572366920) (lf 6107521091) (lf 6107521091)) (node (lf 16040960177) (lf 792710507210866700) (lf 16040960177) (lf 16040960177))) (node (node (lf 352267) (lf 136348502523944) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 125351439925288) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 1103466581033435156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 882786896194338836) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 1117002668079775816) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 125356808634426) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 675614716265152520) (lf 6510321755) (lf 6510321755)) (node (lf 3227941) (lf 972862187813208090) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 1026930672914726936) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704851525) (lf 9150593966940080570422) (lf 5704851525) (lf 5704851525)) (node (lf 1099008066820260004) (lf 891787499989942280) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473749) (lf 7305793448880598712356) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 116557292929048) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 12885426216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285399777292) (lf 9150621005030519259220) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2023669) (lf 6493929535256949604372) (lf 2023669) (lf 2023669))) (node (node (lf 774704907278172292) (lf 13422911560) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243495) (lf 8486322023603420708908) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 134703328296992) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 101165136347158) (lf 3260675) (lf 3260675))) (node (node (lf 116558702747780) (lf 1026943869403299936) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816351084699) (lf 123158724870216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927827197329564) (lf 74772159660040) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3457325) (lf 101166210138144) (lf 3457325) (lf 3457325))) (node (node (lf 990895282651873420) (lf 1117015860944044056) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 47834058006599) (lf 981886979388653626) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941383) (lf 6272559594774731063308) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342687) (lf 882806693175001126) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 10470121500) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 102261695397928) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8486529214475047567450) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 693635713455046676) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 16644137080) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 8412670155297269645356) (lf 106114751783085) (lf 106114751783085)) (node (lf 103971162662587912732344344) (lf 5682227753418909384712) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162383) (lf 7453232285785140805654) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233367) (lf 1035913683047514136) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576148527) (lf 868438) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 7305658325498614562824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 972885277557686304) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 100066027552796) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 9150485886046581620800) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 7453160222693544607756) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 101166479114282) (lf 3457383) (lf 3457383)))) (node (node (node (lf 22541666230281) (lf 100059182333963) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131661) (lf 1026937269984591912) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1103489669972656136) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164312) (lf 738671709728833556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731940489) (lf 1026922978950807610) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 666607515802435592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522841) (lf 891795196571336726) (lf 3522841) (lf 3522841))) (node (node (lf 102815008792731) (lf 12885426200) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 16643981418) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 101164197216264) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 6494019616045590200356) (lf 3457353) (lf 3457353))) (node (node (lf 3422904355) (lf 7379562406379015110684) (lf 3422904355) (lf 3422904355)) (node (lf 57730333810761) (lf 1008916274136924232) (lf 57730333810761) (lf 57730333810761)) (node (lf 893029) (lf 882782497342226444) (lf 893029) (lf 893029)) (node (lf 3424627) (lf 108863999754302) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 108858631045182) (lf 1138821)) (node (lf 1026915284114751620) (lf 8486529180390187106332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860593516682) (lf 1035944469373567060) (lf 119860593516682) (lf 119860593516682)) (node (lf 1949872) (lf 101164465651724) (lf 1949872) (lf 1949872))) (node (node (lf 1400971) (lf 837764098019508268) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 1103472078591655956) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 891794097059708948) (lf 1941693) (lf 1941693))) (node (node (lf 46731190542357) (lf 1008922873824018516) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513974) (lf 109964048269376) (lf 16644513974) (lf 16644513974)) (node (lf 6510321749) (lf 6125012661583527231496) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 909828290133966874) (lf 3227943) (lf 3227943))) (node (node (lf 51129505521677) (lf 116554004594712) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111478853827) (lf 9150620988537844842550) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 909801898499457032) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 891802893152731172) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 123154362794008) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 14630469672) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 1035947767908483158) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 675621313334919188) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 1138774) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 837764095804915756) (lf 11879702695) (lf 11879702695)) (node (lf 48934106505241) (lf 101166210785318) (lf 48934106505241) (lf 48934106505241)) (node (lf 3383707) (lf 82468741054486) (lf 3383707) (lf 3383707))) (node (node (lf 84023517438318590189256710) (lf 1117015861950873696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846779546229620890) (lf 136352864600136) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232909938767) (lf 6272631650169745866760) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244337) (lf 91266444738592) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 819740897712603164) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821732469624815622) (lf 8412724206189379584058) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846534) (lf 7231790286609372577804) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490145) (lf 972878685722574886) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 900805696709787676) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 1026926274868150312) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223433) (lf 1117012562409242714) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 792714901499150356) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 954863185889493046) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 1035922479141011500) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930377) (lf 7231754255613330292744) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 828755799991205910) (lf 3293455) (lf 3293455))) (node (node (lf 48929945329673) (lf 105557411561496) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732412989545260630046) (lf 126458467762266) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738600517664) (lf 747672311913824264) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375425) (lf 972888576092618784) (lf 3375425) (lf 3375425))) (node (node (lf 53328528777241) (lf 116558702215196) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852103) (lf 954868681233039424) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 828747003226963980) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359083) (lf 972870984980430890) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605864921497911300) (lf 105562444922920) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786292772) (lf 125351037157416) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974708232082422267924) (lf 1103463281961631756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775325369) (lf 7305658332095684329492) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 900825487650652224) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 12214517814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350227) (lf 666607517010395144) (lf 122610379350227) (lf 122610379350227)) (node (lf 3277083) (lf 82470352060438) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 14630469656) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 8265042165009354391606) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 891787497708175368) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 792723698531827748) (lf 3375437) (lf 3375437))) (node (node (lf 15235063971) (lf 9150449837458353291292) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485877828) (lf 1117002666804428872) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941677) (lf 972854491231813644) (lf 1941677) (lf 1941677)) (node (lf 3375481) (lf 107764488208452) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 108864000032838) (lf 155653)) (node (lf 15235113123) (lf 8486403079600620503068) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 9150566955237920948296) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648378493358686254) (lf 738667311682322444) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 900799099506311300) (lf 9328836648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1026940568519524392) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 101164466003980) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905573990584) (lf 765693307493105684) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10403094675) (lf 109960223178824) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 12214681654) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 6051207670890045292552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 792718200034033690) (lf 3522845) (lf 3522845))) (node (node (lf 6862900449933387776138) (lf 16643981336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 981884780365398070) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 7453367386077380771848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244369) (lf 101166076117028) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 9060024344) (lf 972885277557784644) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 94563771711528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241738821) (lf 981901274113589332) (lf 6241738821) (lf 6241738821)) (node (lf 974899) (lf 891789697402585100) (lf 974899) (lf 974899))) (node (node (lf 3020136461) (lf 12214919222) (lf 3020136461) (lf 3020136461)) (node (lf 3288719403) (lf 123156845821996) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 1103472078725873686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2015470) (lf 6125012669280108625942) (lf 2015470) (lf 2015470))) (node (node (lf 117108525670547) (lf 123154631229526) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 125357211287616) (lf 34638576050203) (lf 34638576050203)) (node (lf 761885) (lf 738665108095631368) (lf 761885) (lf 761885)) (node (lf 3195179) (lf 972862188887408666) (lf 3195179) (lf 3195179))) (node (node (lf 103914386186389) (lf 123151745466392) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182341) (lf 8043681238323460374586) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 999873891047030792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 1071946878650482724) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 126453166161944) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 16643981352) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1117015860944044118) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 828747003763834900) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 15301959780) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 900814489246040108) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 16443179088) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 828752501456273430) (lf 3293449) (lf 3293449))) (node (node (lf 100065692762246) (lf 136348502524010) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559213) (lf 126458065109076) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 8191093033839028895752) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 111063023042592) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 1026906483658653724) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 7822320312737077985344) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 891803991053746214) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 1026906486276390940) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 981894675969933352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 1117015860944126048) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 909808493555613716) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 1035927978913873974) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1008900881645305900) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007624) (lf 5534689829625983565832) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277077) (lf 82470351912982) (lf 3277077) (lf 3277077))) (node (node (lf 10330573015638421438472) (lf 126450682626072) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 175926222913568) (lf 15033253984) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958095064) (lf 7305703361494888349704) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 126454307012636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729259986953) (lf 8043735289215570313288) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 693631313797922828) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3162479) (lf 7305793455477668479024) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286731) (lf 3375485) (lf 12348883024) (lf 286731)) (node (lf 88255274378863047984037892) (lf 8265096193911231774748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760746303624) (lf 8486529204579442917448) (lf 118760746303624) (lf 118760746303624)) (node (lf 1958095) (lf 828755799320117260) (lf 1958095) (lf 1958095))) (node (node (lf 1138699) (lf 126452897726504) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 1035951066443415592) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 1103503963892465676) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 101165002719252) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 1035937874518523976) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 12482953274) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 990912328639266970) (lf 7231799291609604079624) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 891797393312579610) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 109956934729752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 981884781439172662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497681093) (lf 7453376393276635529224) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375445) (lf 972878685588357156) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 100064618266648) (lf 108858631127110) (lf 1335435)) (node (lf 127005875298467) (lf 1116987273641295912) (lf 127005875298467) (lf 127005875298467)) (node (lf 7315529797) (lf 9150593983432754987092) (lf 7315529797) (lf 7315529797)) (node (lf 811059) (lf 5682272796012252938260) (lf 811059) (lf 811059))) (node (node (lf 702640716170477700) (lf 12886007872) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 134701180551200) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 738672804677025814) (lf 3187075) (lf 3187075))) (node (node (lf 116558702747794) (lf 136348770959446) (lf 116558702747794) (lf 116558702747794)) (node (lf 11585104749883086422042) (lf 116561655005256) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 882780298318970888) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 891802890870751264) (lf 3326251) (lf 3326251))) (node (node (lf 846763051944411276) (lf 119853881704472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670170696942895236) (lf 9150485882748046737466) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118569510) (lf 666609712812425228) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3211615) (lf 7305703377987562766374) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 85771235426332) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 954865381221548072) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198023) (lf 136347495776342) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 7453178241490100633620) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 1106026) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 9150485875051465343020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287234073) (lf 134703328591940) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 900805692213133336) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 15033172054) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 6494001586253917896712) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 6979829792) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 94568469331996) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278150) (lf 8412616123096857378880) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755017) (lf 6124994649384040972300) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 999890383721447462) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 1105960) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 1117002666804314152) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569923) (lf 1103463281693196296) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7231862348601457147924) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 102263910219834) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 6124985639985762959368) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 7969876227838769135638) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 1116987273641295896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953551024) (lf 136354743648356) (lf 12953551024) (lf 12953551024)) (node (lf 1859683) (lf 8781442887394336833544) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7969741127546529169444) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 954873079279550536) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742821) (lf 792710503452639244) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 891809490222497840) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3473789) (lf 891820483057057854) (lf 548899)) (node (lf 125355869642914) (lf 8412724189696705167388) (lf 125355869642914) (lf 125355869642914)) (node (lf 7181393995) (lf 9150620998433449492552) (lf 7181393995) (lf 7181393995)) (node (lf 1949932) (lf 882806691430170636) (lf 1949932) (lf 1949932))) (node (node (lf 614411) (lf 136348770959400) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 126450951569448) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 693635714730115092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 882786897804951572) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 116557292945492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 126456320278586) (lf 12886417590) (lf 12886417590)) (node (lf 6241869909) (lf 8191029983444245594120) (lf 6241869909) (lf 6241869909)) (node (lf 3309861) (lf 6493992588950267789338) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 1035937872303685656) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778593349) (lf 8486529194683838267446) (lf 6778593349) (lf 6778593349)) (node (lf 1099004218327990436) (lf 8781541966586139164680) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490133) (lf 882795692287361060) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 116557561364504) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 13422362664) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124504285802430476) (lf 1117009263874359380) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2007267) (lf 828744804740546580) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 7379535393577343860780) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 134703462531104) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 82467533094934) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1237015) (lf 1237015)) (node (lf 103366643826858) (lf 125357748158536) (lf 103366643826858) (lf 103366643826858)) (node (lf 1826911) (lf 999873890375434248) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 891803990382395424) (lf 3522861) (lf 3522861))) (node (node (lf 8117414155484147122316) (lf 1035953265466703896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687899719) (lf 1008908577555529786) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 6493920523659648335884) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375457) (lf 891813892429758502) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 105558888153128) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 1026940568922259546) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 738671705165398036) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 837769595577647158) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 954857686116761644) (lf 11879702701) (lf 11879702701)) (node (lf 123709622493385) (lf 630578716770140168) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211535) (lf 747680006884605974) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346057) (lf 85769020735512) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576148511) (lf 16643981398) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332555735073) (lf 7453232278088559411208) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277119) (lf 107759119400992) (lf 3277119) (lf 3277119))) (node (node (lf 122056462254230) (lf 102265050841116) (lf 122056462254230) (lf 122056462254230)) (node (lf 48933166964805) (lf 954868679890862144) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738601) (lf 675616915288408076) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178857) (lf 7453367404769078444074) (lf 3178857) (lf 3178857)))) (node (node (node (lf 40134926082057) (lf 100064886702120) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 1035944469373550632) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1103490769484300296) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583272) (lf 6272640663966070390804) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 1035930178205564986) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 105565330604086) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357895706) (lf 7231790284410349322248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162395) (lf 909809593470238742) (lf 3162395) (lf 3162395))) (node (node (lf 120407194837147) (lf 13422362648) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 9150422830154240180278) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 972878683709308936) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 7453250307880231714852) (lf 3490121) (lf 3490121))) (node (node (lf 11208532131) (lf 7822284264148849655836) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 1026930672914841672) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 891789696731185164) (lf 7315693613) (lf 7315693613)) (node (lf 3473779) (lf 111063023042622) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 9060024331) (lf 118754235842622) (lf 1204357)) (node (lf 125355869642884) (lf 1026906484061798428) (lf 125355869642884) (lf 125355869642884)) (node (lf 119860392116362) (lf 116555346788436) (lf 119860392116362) (lf 119860392116362)) (node (lf 1933488) (lf 101164465848332) (lf 1933488) (lf 1933488))) (node (node (lf 1663115) (lf 900814492802809900) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 109962706092076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 134702523645972) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 909808493958610964) (lf 1810621) (lf 1810621))) (node (node (lf 46731190509573) (lf 1008922874092453972) (lf 46731190509573) (lf 46731190509573)) (node (lf 136352328261814) (lf 116561118134336) (lf 136352328261814) (lf 136352328261814)) (node (lf 794717) (lf 828747002958528520) (lf 794717) (lf 794717)) (node (lf 3260711) (lf 101165405175834) (lf 3260711) (lf 3260711))) (node (node (lf 10478164982626875818004) (lf 981901273039798296) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125907571876035) (lf 7822284280641524072506) (lf 125907571876035) (lf 125907571876035)) (node (lf 65428391796839) (lf 972852292208951304) (lf 65428391796839) (lf 65428391796839)) (node (lf 3424599) (lf 909817291662245924) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 123154631229464) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 15033172008) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 119853881704534) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 675621314945531924) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 14630871130) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 7822284272944942678060) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882073) (lf 134702523793446) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178761) (lf 82470351667222) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279848181766) (lf 1117015862219309152) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816283967642) (lf 14227783764) (lf 102816283967642) (lf 102816283967642)) (node (lf 105784551419033653416149022) (lf 6493992579054663139336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260721) (lf 891806189405683744) (lf 3260721) (lf 3260721))) (node (node (lf 2214846487) (lf 864776894657396764) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 8486529196882861523002) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 7305577262904345001996) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 954848892238331932) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 1035933474257109032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502259728) (lf 8486529217773582450784) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798679) (lf 101165002129428) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 100064886964278) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 1116987273641639980) (lf 11879686289) (lf 11879686289)) (node (lf 1117015867454554312) (lf 7305541231908302716936) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326223) (lf 7305676347593705472022) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233353) (lf 5771690008) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 14630600794) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600452128) (lf 828755799051681800) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408193) (lf 111057654333472) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293661) (lf 10469687324) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874311) (lf 9150593972437638709312) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757367775272) (lf 693631312589963276) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391851) (lf 909828291610361904) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605869319544422404) (lf 109960223064104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532859376786292748) (lf 126450683002920) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726246480931749908) (lf 666609718919331852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905708437720) (lf 747678908983590932) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1543675923) (lf 954868683179196480) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 119858981978166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 7969660047360073564168) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293467) (lf 972859989864153110) (lf 3293467) (lf 3293467))) (node (node (lf 102815008776339) (lf 15033171992) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 8412616117599299239990) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 909801896486092808) (lf 15504007331) (lf 15504007331)) (node (lf 3440973) (lf 7305703376888051138596) (lf 3440973) (lf 3440973))) (node (node (lf 11476983971) (lf 7822320292945868685340) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527523827993837576) (lf 8265123239698251857992) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676909) (lf 6125057699778824273932) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 107764488405060) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 1071965575314260038) (lf 286725)) (node (lf 1351717) (lf 900805694495195164) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 8486511190180933402696) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958119) (lf 828753600296828940) (lf 1958119) (lf 1958119))) (node (node (lf 109960357789828) (lf 123154362794024) (lf 109960357789828) (lf 109960357789828)) (node (lf 95119232770189) (lf 1035947767908483112) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 1103489670241091596) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007723) (lf 909828289731313684) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 109960491614280) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867210) (lf 6124994647185017716744) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178785) (lf 101165404782618) (lf 3178785) (lf 3178785))) (node (node (lf 8043492070650799079562) (lf 900822184887795736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 1035927976699150390) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280612) (lf 882780299124572168) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260753) (lf 891813892295540772) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335431) (lf 9328459800) (lf 107759119499332) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1026915279751708712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315480645) (lf 9150566961834990714964) (lf 7315480645) (lf 7315480645)) (node (lf 1007715) (lf 891789699013197836) (lf 1007715) (lf 1007715))) (node (node (lf 80999653353768227677749252) (lf 12214951990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 125355869110316) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 134702523662358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2015454) (lf 828747003898052630) (lf 2015454) (lf 2015454))) (node (node (lf 117108525670533) (lf 126453166162006) (lf 117108525670533) (lf 117108525670533)) (node (lf 32439015923739) (lf 126456722931776) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 747672307484590088) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 747687700647411744) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 125351037157400) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276696404162) (lf 8265042167208377647162) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108203214782563847118798918) (lf 1071931485487693832) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 828755801064947750) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 9060565016) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 954863182198259752) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 1035953265466703958) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 693635710636474388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 8043681230626878980140) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972287513) (lf 134704671424600) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 7453223278585886048278) (lf 3326217) (lf 3326217))) (node (node (lf 100066162565254) (lf 136348770959466) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559197) (lf 14227947604) (lf 12953559197) (lf 12953559197)) (node (lf 14967070927) (lf 738665112659066888) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 118759604551712) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 1035913683047612444) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 900825484362317888) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755045) (lf 666609717644263436) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457381) (lf 891803992664358950) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 1035913685531148316) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 1026930672914726952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 1035953265735155812) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 81369229426708) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 1035927979182309430) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 9150593961442522431532) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867454554312) (lf 5682263782215928414216) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162391) (lf 7305793441184017317910) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 11543085080) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 136354475212896) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101313244) (lf 792708306576998408) (lf 15101313244) (lf 15101313244)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919787536) (lf 10469851164) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852101) (lf 8265096218100487585864) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261412394) (lf 7969687071156861091852) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3285391) (lf 882802289357127728) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3391869) (lf 118759604682840) (lf 548875)) (node (lf 125905692565667) (lf 1008892084881113116) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760746287240) (lf 1026930673317609544) (lf 118760746287240) (lf 118760746287240)) (node (lf 1958063) (lf 765688909446594572) (lf 1958063) (lf 1958063))) (node (node (lf 106507) (lf 126453166161960) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 1117015860944044072) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330671253) (lf 76974069186572) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 81370840285204) (lf 893021) (lf 893021))) (node (node (lf 14161207443) (lf 109960491778120) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 119859250413626) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 999919527894007962) (lf 7305586267904576503816) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293473) (lf 909811792090497050) (lf 3293473) (lf 3293473))) (node (node (lf 1286173) (lf 981894675969933336) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 9150566945342316298294) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 891787498379329544) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 101166076461092) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 105562176487448) (lf 972886378143219782) (lf 1597579)) (node (lf 819750800901554310) (lf 12214255656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436383245) (lf 8486529211176512684116) (lf 5436383245) (lf 5436383245)) (node (lf 679987) (lf 6124994653782087483412) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 12886040640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 7379517379178834346028) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 16443179040) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 747680004065984534) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 1008926172627337306) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 13422477384) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 891787497707929608) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 90166933094432) (lf 3375405) (lf 3375405))) (node (node (lf 990878240020267148) (lf 1026943867054456856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276495052932) (lf 8486457139288823463994) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 6051198665889813790732) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 792724800862027814) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 774704906874748956) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929608) (lf 1026922976333217832) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966972619) (lf 8412724223781565628506) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 693635711844433940) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 1138794) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 954857684774584364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769369) (lf 5460866824533992112136) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 747680005676646422) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346069) (lf 954848888546885656) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244527) (lf 15301640278) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018385) (lf 828753600028393480) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162431) (lf 891820483057057824) (lf 3162431) (lf 3162431))) (node (node (lf 10671579287) (lf 7379472334386467536924) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 8486403099391829803072) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500754985) (lf 7231799293808627335180) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408231) (lf 792726999885283370) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122313) (lf 1138728) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 116554004594728) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 1103472077786349576) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7453223277486374420500) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 981886982677020730) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1035922479409578028) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 6493920521460625080328) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 882787997316579350) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 12214255640) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953518256) (lf 15435907174) (lf 12953518256) (lf 12953518256)) (node (lf 6913040483) (lf 891813890416492552) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 8191102056431446442020) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 9150404801462079504412) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 9150539933640156676168) (lf 48933166948361) (lf 48933166948361)) (node (lf 893035) (lf 101164465258508) (lf 893035) (lf 893035)) (node (lf 3359091) (lf 96764003221552) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 107759119401022) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 8486511165991677591580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1117002666804592712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973843120) (lf 891813890684928012) (lf 15973843120) (lf 15973843120))) (node (node (lf 1155211) (lf 11543830572) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 100067101294636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002017000365523092) (lf 134700106776596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 891794095449096212) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 116557561380948) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 12483117114) (lf 136352328261814) (lf 136352328261814)) (node (lf 761947) (lf 675614717875765256) (lf 761947) (lf 761947)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 109958276907032) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1026920777712959542) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 909801896888844296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539285) (lf 882795693897973796) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 9060401176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 14227767336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1008926169741606998) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 675621312126959636) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 14228217940) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 837764094462738476) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348761) (lf 134702523777060) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 882787994900365334) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 123154631311456) (lf 47832447000599) (lf 47832447000599)) (node (lf 103366643826842) (lf 126457259802696) (lf 103366643826842) (lf 103366643826842)) (node (lf 53332690034775) (lf 74773770272776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 91264834125856) (lf 3178801) (lf 3178801))) (node (node (lf 990895282651824268) (lf 136347495776280) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98530627489893313900199942) (lf 981886980462428218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 909828290939273254) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 837755301926486044) (lf 11074183301) (lf 11074183301)) (node (lf 32438613270563) (lf 981890277923356712) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040845519) (lf 1035947768177016922) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 747678904554356756) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 864791193073483830) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 1008900880974135340) (lf 12953460911) (lf 12953460911)) (node (lf 136904298930389) (lf 6051162634893771505672) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 7969741119849947774998) (lf 3244303) (lf 3244303))) (node (node (lf 18143619751945) (lf 1116978477548142616) (lf 18143619751945) (lf 18143619751945)) (node (lf 96111964126363120197550110) (lf 123159932829786) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 747672310303211528) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 108857020432416) (lf 3309887) (lf 3309887))) (node (node (lf 18144022470681) (lf 105563585773596) (lf 18144022470681) (lf 18144022470681)) (node (lf 57729259987013) (lf 8043735284817523802176) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 6125012663782550487052) (lf 57731139051561) (lf 57731139051561)) (node (lf 3228009) (lf 891806190077001770) (lf 3228009) (lf 3228009)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990440) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 119852807929896) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 134699302060040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583256) (lf 828753600833699860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 102263910383674) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 7305577260705321746440) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195163) (lf 7969903249436533407766) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 14227767320) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 900819986804178998) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 101164197412872) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 765702103586127908) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 8265006121918684200988) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 1035937872303800392) (lf 57729796874249) (lf 57729796874249)) (node (lf 892973) (lf 909804095509102604) (lf 892973) (lf 892973)) (node (lf 3506547) (lf 12348883006) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 100064886702087) (lf 891820483728162884) (lf 1335429)) (node (lf 1368103) (lf 9150620974244193681436) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1117009263874195540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 7305793435686459179020) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 1008900883591462956) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 134700107022356) (lf 48934106488855) (lf 48934106488855)) (node (lf 134156258083004) (lf 909808495569223700) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10182728842672787832836) (lf 116557561544788) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16644571321) (lf 12885606464) (lf 16644571321) (lf 16644571321)) (node (lf 6510321693) (lf 693629113566707720) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 101165405372442) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875817996) (lf 1008922871206674456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125908377182403) (lf 8486367067296275890234) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 999873890375827464) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178841) (lf 90166933454884) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483101701) (lf 125353386082328) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 15301640232) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 1117012562409111638) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 6125012668180596998164) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 8486367059599694495788) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 16443179070) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 6125057705276382412822) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 125353654567012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 119860995244116) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195727) (lf 828752500516749320) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 891809487940616224) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 900805692213231644) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 1026922976736215098) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 7453151215494289850380) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539297) (lf 101166210678822) (lf 3539297) (lf 3539297)))) (node (node (node (lf 73735) (lf 981870490002604060) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 105560230330408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1026943867457142880) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 81368021467156) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 981884783653765174) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 9150566939844758159404) (lf 12953460881) (lf 12953460881)) (node (lf 123159866671304) (lf 7453115184498247565320) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178773) (lf 891813891356016662) (lf 3178773) (lf 3178773))) (node (node (lf 10330573015638421454868) (lf 119852807553048) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35738356162593) (lf 136354072559706) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944727638820388896) (lf 7305676339897124077576) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440961) (lf 118753162035232) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 119857237147676) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453641) (lf 8486529200181396406336) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930564976683) (lf 7231817308207136849932) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441003) (lf 972878686393663536) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760605869320014209030) (lf 109960491499560) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532857727317475340) (lf 7114244136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400518164) (lf 134699569905676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905708437688) (lf 828755799856988180) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812111379) (lf 105562176667712) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 123157516910646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 666607518621007880) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326235) (lf 738675003700281370) (lf 3326235) (lf 3326235))) (node (node (lf 120407194820755) (lf 15301640216) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161584323) (lf 900819988146356278) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 74772159905800) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 7453277329477995986980) (lf 3457357) (lf 3457357))) (node (node (lf 12013854883) (lf 900805693153017884) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527527676485877768) (lf 8412697192288196706376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 6493992581253686394892) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 108863999836230) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 111063023091786) (lf 548869)) (node (lf 55528357437477) (lf 9150485866255372320796) (lf 55528357437477) (lf 55528357437477)) (node (lf 118760746303684) (lf 1008916274808094792) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911055) (lf 7305658327697637818380) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960827576454) (lf 123154631229480) (lf 109960827576454) (lf 109960827576454)) (node (lf 103915728511141) (lf 1117012562409111592) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237829) (lf 1103492968776024076) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007707) (lf 101165002522644) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 981894679258415176) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 105565599039546) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999920078253867162) (lf 6493929528659879837704) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211553) (lf 84666556350490) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539944263818) (lf 1035930175722176536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161633475) (lf 1116992771199778870) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 7969876220142187741192) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293521) (lf 909828290805055524) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597575) (lf 1105944) (lf 972885278631592004) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1035922479140667432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5033730061) (lf 8412724220483030745172) (lf 5033730061) (lf 5033730061)) (node (lf 1007699) (lf 7969903243938975268876) (lf 1007699) (lf 1007699))) (node (node (lf 95118293082253) (lf 12483354682) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 126455380754476) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 765696606900404250) (lf 1777753) (lf 1777753)) (node (lf 1949918) (lf 7305604289999667413014) (lf 1949918) (lf 1949918))) (node (node (lf 85771907383428) (lf 9329000534) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909034) (lf 12885770304) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853205) (lf 101164196823048) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 792723697592205344) (lf 3260715) (lf 3260715))) (node (node (lf 103914386137229) (lf 126450683002904) (lf 103914386137229) (lf 103914386137229)) (node (lf 954873085387358340) (lf 8412616119798322495546) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798886) (lf 5534689831825006821388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 765703203097755686) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 9329000472) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 1035927976698888232) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 126450951569494) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 7231817312605183361044) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 15435874315) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 8265042159511796252716) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865689) (lf 16443179112) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 738672809240461334) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 85764591550488) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 136353669906516) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 8781388844198808289288) (lf 14967070879) (lf 14967070879)) (node (lf 3473723) (lf 12348882976) (lf 3473723) (lf 3473723))) (node (node (lf 4228112407) (lf 85769020833820) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 8043681241621995257920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 8781316788803793485836) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506533) (lf 91266445082662) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1237127) (lf 85771235967004) (lf 1237127) (lf 1237127)) (node (lf 837765199746654346) (lf 1035937872303685672) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916739) (lf 1117018059967381604) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 972858889278324756) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 100064887128118) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 8486529189186280128556) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 666607513789169672) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 7453367393773962166294) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 954857684640038936) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115490054320) (lf 126459138850916) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101313240) (lf 8191147077034557440008) (lf 15101313240) (lf 15101313240)) (node (lf 3211591) (lf 7305658340891777351716) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972785569808) (lf 136349911810076) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57729796874309) (lf 8412670170690432434248) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 738667307118886924) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 882802290967740464) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 122058139566174) (lf 286739)) (node (lf 125905692565637) (lf 981870487788011548) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7305703363693911605260) (lf 16040911055) (lf 16040911055))) (node (node (lf 221195) (lf 9329000488) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 1035953265466703912) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 1103464382010146836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711434936395595868) (lf 7453367392674450538516) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 123157785346106) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 7453160220494521352200) (lf 1810525) (lf 1810525)) (node (lf 3326241) (lf 84667764310042) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 1008916274136809496) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899512387) (lf 8486511180285328752694) (lf 4899512387) (lf 4899512387)) (node (lf 1099008066820260036) (lf 7969885227341442498568) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424597) (lf 891802890870964260) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 109960223064088) (lf 118754235842640) (lf 1335443)) (node (lf 1035923583015338118) (lf 12482723880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315529741) (lf 1035944469642133588) (lf 7315529741) (lf 7315529741)) (node (lf 111830139851395718072385586) (lf 6272568606372032331796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774704907479523466) (lf 13422878792) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468971) (lf 7822239236948668891180) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 12349038624) (lf 48934106603545) (lf 48934106603545)) (node (lf 3252619) (lf 792716001010778134) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 119856096428122) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 119860189937736) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 909801896485847048) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 792724797103849504) (lf 3391789) (lf 3391789))) (node (node (lf 990895282651873428) (lf 1035951066443415576) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276696404100) (lf 954865382698156090) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143526567) (lf 6124985642184786214924) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 101166210334758) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 10470088732) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331913224) (lf 1035930175722176552) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 7969687075554907602964) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 8043735273822407524396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426767385) (lf 5534653800828964536328) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768329) (lf 1026906483658555416) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211759) (lf 15435874390) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018337) (lf 747672309095251976) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211583) (lf 107757508788256) (lf 3211583) (lf 3211583))) (node (node (lf 14966579355) (lf 9150359765465805717532) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 900825485704495168) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 7305586270103599759372) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424615) (lf 909828291207708714) (lf 3424615) (lf 3424615)))) (node (node (node (lf 40133852209157) (lf 100064618266664) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131685) (lf 1008922871206674472) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 134702523547656) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 66528440295513) (lf 738671708118220820) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5436219409) (lf 1008908580441292858) (lf 5436219409) (lf 5436219409)) (node (lf 837769598262853778) (lf 1116987273641803820) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961290) (lf 828743704423596040) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 891795194960723990) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897410068490) (lf 12482723864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115490054320) (lf 136354877866086) (lf 106115490054320) (lf 106115490054320)) (node (lf 7181475939) (lf 909828288926007304) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 747687705076613156) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 8264979100320919928860) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 981894675970048072) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 76969974956044) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 1071953475720249392) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 108857020432446) (lf 1106053)) (node (lf 125355399856260) (lf 9150593952646429409308) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263322349706) (lf 1008922871206690900) (lf 113263322349706) (lf 113263322349706)) (node (lf 15973843120) (lf 909828289194442764) (lf 15973843120) (lf 15973843120))) (node (node (lf 1269899) (lf 11543863340) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486564) (lf 102266124582956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834291348) (lf 81372115107860) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 7969885233938512265236) (lf 1941725) (lf 1941725))) (node (node (lf 46731190509587) (lf 981901276328181844) (lf 46731190509587) (lf 46731190509587)) (node (lf 136352328261814) (lf 136351925076026) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 693629111553441800) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 828755800259641370) (lf 3211559) (lf 3211559))) (node (node (lf 51129505521685) (lf 1117002666804314136) (lf 51129505521685) (lf 51129505521685)) (node (lf 6778691653) (lf 1035927976967716918) (lf 6778691653) (lf 6778691653)) (node (lf 1099008066820014244) (lf 7969903241739952013320) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359063) (lf 891802891542118436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 119855827861528) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 704552) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 1026940568519524438) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 7305586274501646270484) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 1106006) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 8486340038001930223660) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 1103500666968145956) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 891795194289324054) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 1117015860944044039) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366643761306) (lf 13422641224) (lf 103366643761306) (lf 103366643761306)) (node (lf 53332690001999) (lf 6125057697579801018376) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211569) (lf 999890383049900064) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 10469310492) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 9150566947541339553850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 666609714825691148) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 101166210482214) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 900805696441352220) (lf 13221666949) (lf 13221666949)) (node (lf 58826892337187) (lf 1008911876090232872) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465225) (lf 9150621008329054142554) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 765693303332274196) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 900819990092513334) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 1026915279752052780) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762026697) (lf 6124949611188743929864) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 747680008495218710) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233365) (lf 327704) (lf 48930482233365) (lf 48930482233365)) (node (lf 11732417495893667069982) (lf 125358956118106) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738600517712) (lf 8191102041038283653128) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 108858631045152) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 109961632350236) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 6272586616372495335436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309929) (lf 891806191687614506) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79791760533807327459983364) (lf 105562176487464) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 123151745466408) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 666609718516678668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988130267224) (lf 747678906165018644) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 96766755176584) (lf 1116994971498381370) (lf 96766755176584) (lf 96766755176584)) (node (lf 65425170161703) (lf 116560447045686) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825607806998102042) (lf 7453151213295266594824) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244315) (lf 972859988790345750) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 704536) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 8043681236124437119030) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 882780298319216648) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 828759099465662500) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 8486367050803601473564) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 109958277021768) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941733) (lf 76971182915596) (lf 1941733) (lf 1941733)) (node (lf 3252619) (lf 909834889216999492) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 85770966892568) (lf 7969885260326791331908) (lf 1597573)) (node (lf 56628540153895) (lf 1116978477548781596) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436432453) (lf 8265123246295321624660) (lf 5436432453) (lf 5436432453)) (node (lf 974947) (lf 882782498147827724) (lf 974947) (lf 974947))) (node (node (lf 24740957921293) (lf 1026915282369413164) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 11543429164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834326425623) (lf 1103489670777962516) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847519) (lf 972858889278717972) (lf 16577847519) (lf 16577847519))) (node (node (lf 83418980732527781374738436) (lf 1117009265149542484) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 7305604282303086018568) (lf 761941) (lf 761941)) (node (lf 3457321) (lf 891797393983979546) (lf 3457321) (lf 3457321))) (node (node (lf 10478164980977407000588) (lf 116555346771992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 7822320309438543102010) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 74773770665992) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359067) (lf 972867686445547556) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 125351036649483) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 15435874344) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 1026943867054456918) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 6272586620770541846548) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 15033524320) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 864785693569187884) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 134703329247300) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 6272631657866327261206) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 1117018061242564708) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 123159530176596) (lf 12685107373) (lf 12685107373)) (node (lf 15101321435) (lf 7305649318299359805448) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 96764002959392) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 85767678656540) (lf 6375612447) (lf 6375612447)) (node (lf 127007083520195) (lf 1035930175990972474) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 666609716033650700) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375461) (lf 1071957877524906022) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 1008892087498440732) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 954873077803057192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 1035951066711900256) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 882786895388737556) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 8412724198492798189612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007636) (lf 630578719991365640) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195157) (lf 972878684648833046) (lf 3195157) (lf 3195157))) (node (node (lf 10330573011789929414664) (lf 123151745089560) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028272) (lf 125359358771296) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212121) (lf 765686710423339016) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506497) (lf 6979977248) (lf 3506497) (lf 3506497))) (node (node (lf 87045020344130017658339344) (lf 123155772080156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745223) (lf 1035933474525855808) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 7305604284502109274124) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 101166881767472) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79174032212100) (lf 116557292929064) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532859376786243596) (lf 136347495612456) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510599237843) (lf 1103472078054785036) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531563521802424) (lf 7453250299084138692628) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127763) (lf 1026926277217255488) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 125356540198966) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 5682272789415183171592) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391773) (lf 747682203089240090) (lf 3391773) (lf 3391773))) (node (node (lf 120409073901723) (lf 15435874328) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235326147) (lf 8265096208204882935862) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 74773770518536) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 792723701350400036) (lf 3490125) (lf 3490125))) (node (node (lf 15235080355) (lf 8043681221830785957916) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 8486484168583169130568) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503516619794991923246) (lf 828752500785184780) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3449251) (lf 972886383511928902) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p32647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4da531c41314c5460e3b286baa303017404986b322dd45fe1bb8414a1ff43fc05e517d855643423bac8090ee945ee04c82b701b51b4602e80bd0da2201c35d8079000a457a8bcc2db01b5440605e91010271107604d841ca2ef01a415c80daa2eb01f488d81e4a1c30bd487046d9817a1b643d787e70c0545ce35f8724a2df10dc02e837722dd45c602e916f87ba0eda8b6c0bd0daa1afc03c46db8db602f2272c48b09c945ae02e814f027145a61ad82de882b177c20a51678696077a8b2c2f10459458e2a890508d5f01743575133829e44ca8b0c6d10179457e10d8222a2a3454405e47ef901e1fbc317515d80ba08e401e8074a2b70b641b551598d7e1ce28abc14f01ca08f415290e0a2ab0d7416751538aa2116a870c05d220e1ebc38e8221001e0014870510780ba1b0c3759106a1ff43fc11351518dae1d4e3f28752a1d7005405e90eb0d591ca63d78728a1df0264877514f820245320a1c0670285453603381d1028145260e1808f2291452e0fa829a8edf1d5c3b7514986aa05a43aa91478f5e1bea38ac71501791b4e36980bca1db0c8c05e90ed02d1414605e845b20a21b4236fc2bb0c25047601d805d01ca063c03b86df0239451607982dea287446c0ef513f80ba037c89f51418cda0c7289fc0a500ee44f635f86caa27703fc09b425b8646096a89cc51108c614d427850cb80d2432a89bc09104b544d616383628e8b203c3a2513380ba03940dd81df026e440c384507780ca012483b513185b20842367c7290f5e1b3a897c0f305120b7a889c09501e60a24889512d8ffa1d72895c67322531a3c3fd880f10191c7e3f5871ea1cf439c0f1512780ce04040a146758c8e118426385130ce91ade35b8792a1970ae48655125851206d23d0c80f0f41448e2fe86148ffb1ffc3fe51218db202f23c6c80f0f191d0e2e28bbc8d730d7c35c8742a23f171482046df8dbe202435e46b581e21ad2391c0bd21d61c8a88ec7f70e31446e38486bf8fee1afa0a2c06702894456030823d2229446602f80bd220204f288bc8190e85106604d8418815b025405647378e461cdc1655115807601d2364c8090d91433e86782caa08b18bc34790450fd9435e2c2862f21ae1efa889c0510151444638b910b90121c8a87fd0ff0e3143ee030910a8e2b1b4440386c68d6b025402380a88d671dbc05e86b50db51aae38a871d0d561acc35d876d21f51da636a80bc8d5f02f436886d50d561abc35d876921f743ec03c510f817a0edc36a910d8fee1da2885c1ef044544261bb84a10779441e03a8003026d1cde4048736a20b012403f50fda1fa02f2881c7f70dcd440637390ff8fee1b5287ec6d720ce04da39ec6b30e7943ee00383b68dcb201c37250f9877e16e287bc05f007a03940a790f580ea433605e90cd0d751be63f286f88157025405550dda1ba1c52879c1c1026d43c640387148deb202437a50ef83ea09aa3b2c8070ec943b637a90eb90121b4a874c70503c1439e05e90cd0e09061e04b8186a1cb030c16f50e381e201fa374c6e90fca1c6a870c13700ea437e37290dd900e1aea86dc70721b3202436f50d790321fb282ec09b20b94356359871c8fb7203c3ed421b8e3a02f435986d88427084c00e821aa1a71014042418b812e062a868c1ef0441062e084818aa19f02f439a90cd900e1b42865c1f3045902160328084a193122c09650c780d60de41e450c5803e430e01982109017202c34750c1812e062a85fc6050d4542f60fe81ff0c8919ee32684d70cf519d623b87930cea1ade35b8802a177194434e50b98a3a07642ac50b78caa172c33850b582ce066a84ed09d0e8542ce32d83b3094542c6332864d062219fa3acc1f900691ae635c8758a15f014410a473f90321cfa856c55721571e3440787b4a153191c33a50a7826a0bea3f8c7f10c5d1e3e3ff878ea14b198435150a38a82423a850cea31d9a0c8c76446ef8d6e1bba3a4c7a70f761d2284fc78b0f3f20643cf509d90321fe284dc69906d54266326867aa12f128c84ac78b0f2f20643cb5093866a0cdc1758264a1234234322508f85ba0b5406d508d805e00c42be508b84060afc13250898cbe12d4843c135094942161a2869ca1070af413250818ce2155c3dbc7fd0ffe1eda83fc64f0b1e1a5c247507d8c9612ac22f8474a0f7006c01883a6a0f3019483bc0f500fd41d604d844b07021072839d0731b360f6c6c75073a0d6367c1ef8d8ca0e30cfc19c506f8186031c2a4474d900e1d32836c3430d3941ae1f883d91b210f1603583c4a0d31dac833c7e50dd1419606680d30069418e324858920c31a3c3e187ff102107e60fb81f90c89417e035844b07894176226841ca0b7184c30d82bb08aa036a82cc10708dd1a063318680a0af019403f408180ca1014040468389b21a0a82ac64d0cc219fa829c06501ea020a828c8070f01413e347835f101a203c3ad504d8cb2133433a504b868e1a72824c5150d0e104c2f6904789de1a3c3cf90459032202a821c2bf04cd179634385ed08261792820c6470ce6161481fc7fb0f83203c3e047318d1e1cc43f58812a07b1a1c28a841309e940ee3238657097619d281cc111030940de32386590ce940d62338469006940ce34482e306960c9a818c5110d0e14d423184ee87f312c422c83f88497087c12546718c8e19c21fcc3b307f1) (ReplayFast.packedGroup 6 0x48761bc83ff0789486e02980aaa4330c8c1ac521786ee0f8c8c1c3b7230601e2406c05f09422034834813ca42b0a9c1ae8354a427193c10b5211807e039c12483ef00f1483e153835d22421d541aa520d8a5a06d2905c03f07ae0edc904d18300ed481e00d80aaa073140481c51bf814a46fc0f0514386ba06f48a15205838e0bd409b520380a602b2900c6110d3947fe2d685b10c8947f634c8612a3f70a3434e51f98a5e1a728fbd0e3035547d626c831ca3e70e141c18644a1db024415690ec8e47024415683230e45437686e8222a2770bd489d86e9044147c609691ef8a5e06c28f6c7e50f4613ba8f5c60b0d4147a621d87baa3cf00bc09351e586ca1a728f1c2f1028947861f9807723bf1b148eec78908b5476e22c9006a3b307440a351d7809e02b28eac5110fe5474e15d82dea3a31c94881913aa39f0abc3b451cd802e02aa8e5c04f0155471e0798051238d47261a385f90539471e14480aca38b0dcc1da51c380b20e9a8e0c14100620f128dfc6c90e0d46f61118013076d46ee22883cca37311441e551b7a1b2047a8dad11b03c146ce1bc91b188a20f12149c55503c10056833801485230a4c148869ca35f445c40551ad86f20f128d5c033075146a6326869ca34f1a6430d51a5894204f2874c7bb21d111ce239811ea3470de41e651a1804a08428cfc73d059d46761929044a33716641e6519983f208628c4c45306f20f1a8c0c04b20ad45fe2d0917586e60eda8b8c04701550a6622980da852b0a6434c8294a2d741842c351618f3e13ba8afc04f01610dfe1bf837d0c891cde0e287ba8e2301d486f90f284bb0a8c13781ed0e6e0972104c2090e221c928abc04920ad455640887b90aad454e0808140a27f053c8795109879e138a186d10b0e9d0c1e183863d06194416393875306a91b5603486d4a1ff01748ba50f780c2457a835c06121fd206621f91808d57018c3554817837643da38cc0610e31096e048825a902b10ec8a94813854e455220ac0930829203e049917e901b1104884411d81fa0472404c08d227d201e0dd91888fff06ec8b547f78376455a3f8c43922e11fae02a82108fd30fcc83546838c9a1a0a03cc05d00f101d602e807480f7017403d407780ba01da03ec05d00f9179e34285e68bc71a142f145e18d0a178227bc68709ed13ce34384f289df1a1c27745878c92161a0b4c08f02d10886030822084bb024412e416b811e05aa0b7c08f02dd0ee603183b8876f018c1db40a5811a02921dac06307690ef603183bc8777018c1dd416d811e05b2112c061044908a6030822884470184111422780c2089a09ec05f027904e602f81388277017c09d413780be04da23cc64b08f111f6325847c88f7192c23d44778c9611da12fc09104bd19ce3238672864f1a2419344f58d0e13d2278c68709e10cae344832a86531a2419446778c8e19da23ac64b08e9162632485888b0719242c145858c9216123f3c06722091f963ff87f08f9f1ffc3e7479b8ffe1e6a3e1c7ff0f851f8e407880c8e5f203c39746ff901e1bfa3eac7f70fa91c463fb87108dc31fdc37047bb900e45823b1c8070fc51d863b187608e971d8c3a547338ec61cca390c7630e411c0e3b187028de31d8c37847b98f761ee23d3c7bb0f4d1e4e3dd87928eff1eec3bf47738f761dca380c7bb0e011f7e3f587de8fa31fac3e8477d8fd61df23b8c7eb0ee11f163f587c48d63206435847d990321f623e5c8190f951d5e3ab87e88f631d5c3d847898eae1e223d7c7af0fcd1f5e3d787d68e271ebc38947ad8fca1eb2385c7e50e151ab640486ac8d1f205c3474811902a1a3a406c80d0d1d1fd6409868e8fe72044347462f8fea18ba3f6c7f30c5d1ac63f6862e802b1ac400a46ad8d5a00528a1c0e500ba450a8cbc32303860ab41aa517d80c245f2879c0ff00be43ca8c6c1b9231944e63439138a32b198c33d508b8132422a841c09921051a0632686808163025405845918c9e1642116c0690459105e04d84168837026c20d423580d208d2118c069046108be034822e846701a4119426b813209aa131c09904c5099604c826484cf02641334269813209a2248c65109210f1e03583c6828f019c0a3408780ca021a054c095015102be04a80ae8283019c0a0458f8c9e163a2cbc64f0b2d164e32785928b2b193c2ca44978ca2125a249c6510925123e328848e892b194424a408380ca020a33ec64d0cf919fe326867ea073025c81c4185812e06120c1c0970305062604b8188879301ac1e443cb80d60f2a8c9c6632131417e1c0905ea323012c829518f82b607828a1d14300e9463604780fd031e05a28bac55507e645d288ac0e7222906b61a18296835706b434d81aa9beb37d40c8818f1b7937d66fa81931cc5462e15380eb06ba0b2289dc1c300c20bd489d515186ba0b3229cc53922a20d628a3c04f024d0f3603583cc8ea3440c3a847558f5e1d5238ed1470e39434634d83668e330ac40e1832321a20d6438c87f70ea11dde3ab87768de7201c379518981f6052409b510f820600d2821c3db221d1c8e391825e8daf026482144ed80ca012c04144e989da13a482240bd8dae02f2871c04700ca438a8c3c04b20f146160239078a2cb118c824407f804a007403f4089809a0222373c0db00520502371c7e50dc51b5602e80bd00ba1b543fb86e722ca)) (q (ReplayFast.packedGroup 6 0x4af442e92c7013602644738866864f225c04f92c708820c9c428886111b6246c29182590bde0b8c65381671c7e245a46dc2590bde0b8c04a8029003202642908ca71c16064c0948e7c90c3027c45f8897013e4b1c220832710a2025404b80a31bb238fc4974327a58e225c04f8441013602644308525123a096419388db10b90c9e32382590bde143c344868f0e660c9a48ec897013e4b1c22088610a4a24bc78c4861a58e218405180950132025c7058dd904b224d2473c25911b7104c7e7462f8c5e22963c98474911f02540148019012e04b40d9455b8a3e48b2220d2c5117d027e44b809f114a156c2204833882640c22add2bd0c8e1a242ad885d1042144482687fb0fc617bc433455ba57a191c34488bb0a22156c3f187fb209a20a22adc52f068a17a485d4441914a191c04d80970882143c28c85111066245c82685090a161fe448a853308ba1e5c84444418a961a242ad84bf0881156e75185ef123911063238689206e1fec95587e284fb0e5c23a409f912e191c344851d04fa027c95788d910164af43cf88dd02ce44e446d409fa35e4b1c04f889686a715243534327a1a2028c161827a813f196428e86470d12026c04a808b0132025c95588110fc61ee43fd904d215212cc49382e30a3a09641938f171db2382c7e7835306a2027c0c88d9d086e11042ad427d8a3a225c3238689258e12fc13e888f0cb242a43fd87e30bde17cc49e488f897e147432392af0fc61fec854865711b509f625f851d0c8e1a2444792b10132191c34492af11ce1a3c12c87331fa2173447285f70ae6164410280a304f94b5e2fe86a2a56340dc3fd92b10fc5223e28e84bf0c8e1a2444787e30ff640dc439488f8bde223a96ace5b1c8606446da4f1b8a4a38fa78cc09b012a025c6ec8f1908423c6a969c09500320264015821705394b4604a809905360a542fd92b2a59f134c24752b98686025404c82d925714b161a28095012e4b12475d037096623aa966c5ef11e924d628786890c8e239c49786590a4e149449a85f52459230e436820711854b2e2b78584a58f20ec18c4e3f8136025c29f85089bd3026471f8de90322064c72b4de99c7e025404c8db1031e37a2497c92f10cd4b1629681b09d47191c41988d9123644a4826483b90760d148f848b1882613ba41dc0cb005608b48d7883b10a2229400c80bf20ae20a495e88a910da22ec0b388b1026a22e2458c0971d4633fc10f80731192465445852bd8136025c29392bc90774b0c41d88a4a58721444148119116920ee45a8851115200a400c8127235e20ec4148097117622e40b381351c55429e32f90a69077032c015822d0136025c96385090a1614cc22e853f0052006409392c510764b0c49152c7805200640938525258e22fa964c45f095e11da963c0cb005608b4962c0bf0032415c436882903b2395672a8ce7048239a2961c5210cbe04d42578119094a425423b4f7388263dca960c56f04b24afe20985e6a3e302540148019012e47c40d552bd88ca142a95dc019005608428d7c0c90052051a6eac095012e3bfc71e81951ba9329e3448099012e0cac65391aea427484c14e52b98bf20a6a95bc5ef04b20cac2f187478fbe1d1a780c7f50f8a160a71fc0950132025c6eb8f01032a38fa95ac7df0bc5485e21f9216a56700640158216a47348e42f1492f82ce24ba958c897255717bc46643278d120c9a6edcddb1bdf4aac72e81931bdd3c1e3a287409bb7376c78352af8bde239a49ac91d097e24d26f1c195031e378a921d2430fe54ab692d84749bb739140ca8ddaa557063c0c88db6a553064c6fc52a78d660ed2952c2bd03f608ba951c2b92535297e538839314bd4a8630f862909450c9e2f782591016445c193529f8402080c322529d81220a8c890529b83e608ba6cec0ff2201072e15881cb0ed1153e2a785551b394a66079828301594a5e22983caa52b0adc1325293a07e19ca948c56f0b0d4a3e210928d883e36e2945c647251344a481b5287a45e178a904d20907691d5e6e081531b4d19fe189867e84bb177c12e472b8eae1caa942c055025944f61389115227a0292239c7b9102101160228472a50703ec07f8da8a203017c8805173a2e644da940c059006949fe0f68273226d49f62bc866b0c8949ee223859d076d49e606c80c7045e00740415277839a04240a352658896499293ac2e5066549ce2b68584a4e3117c2548476a4df1f2c3df50d78ada435a936c52b0d3949ae295848e8263040c0c1412b8262006c09552698c7e163a933c465091d49961c083c6a4c71f0c3ee52618bee186a92fc5f70d390ebe1a385f90d390e961d2801f075d497684c86390b21496e3c98810a4b31df421852578a22156292ac52708ca1242929c78d0f82160c3148474a4a3119424a524f8fea1f7c2f3524d8c7e16442c7805906fa0e9a396c7d90e59492e2949246a4931ed42ab524782f2141a83fc39f20fd49163d192438f1e11da920c5770aea00d291fc4650a0945e61699178a47b0cfc34e52258a264892896c60d01b50d868968360a47712b491652398fbe1fd291bd1290ce148d616c8616a46707d413252318c921fd2917c7fd0fb948b689490a8a457076c0ce5229a2721e8c3fe90a8a44f15bc2f3522588c213d2911c0610eda443486a87690016088a910c09308861eea90fc01b0421) (ReplayFast.packedGroup 6 0x24f4011801711be20f426b812d10d6238c498806900ce33a471681551d5933a60a7814b1ca924c603480650046005c096806719d634140a48d2491c7237c49e883d09ae045c43586790c9a3d84738823f10d608ec0118017025a01ac0328025224a24c467a8ce90b42085c67892e305ea238a498d12501a6033c0328017004a05246e48d33126234ec2a48211042e14a42fd906c9a67034c0678065002e00946998d230a92084429492eea24b008c00b812d01a6033c0338065004a338c6898d071a0637242a48365042214a48924e7180ce01947388d149ec3008c00b812d00ce09047388e3b02aa3aea738c023002e04b4738806900ca39ec0a58d589ce34bb40118017025a01940128f6125c6085c975814b047239c27b0cf6125d9237e33283110cf920f649e828b00ce01944578117107a0f741ed8d1525da019c41e83dd00ca0f6c68a83d11b1219e4013801711be4b8c1d5848b25d733f4898c1491a69237e032883d07b601a41ee8d5908b2237a41ec06b00d2019441e8d511b224bac11d823f1a7e44c46b152eb80ca01ac03392eb1a1920f6035806707ea01cc41e8ef0a5e717ec34e520b8cca42627d5c45f08e93da61b9920a9ecf01ac03480651aa23d9c1218faa9ec3228c10f88c49e6b4564165428b8cc20a2c84c49099e6a242449084cb1205242625a84b912113cd641c882f096220d246fc8df043e24ca77ccd7302a23422769c1491a11396e72d814f02aa38ca72dce5b02963ac26b4c90103ba24ca374c2290dd204f26b3cd11029233e26b2c023002e04b2498c06700ca344c6d18d67047e4bb2485c88503ba21da47cc2371ad1235646f81dd11a9235e484882f03ba23e2437c14f02aa38e2415c92103ba23f2145c11700d6019c437828b062220ac43d88d725da3bbc47fc3e31df1235e033806525da3442420c5a119d520f618892ec9057045c437828b06221984415806900ca005c0128f69042e0844971883d1b3e355411f82d91ac920f6034806700e6235c485821f1da6053c79a482b8cc201a400b8025105e20ac7b4883d042e4b7c9718fc7043e2102145c6610c9a3d8479a88ff126220e40ed881f105e0344060806b00d2009c00b8f69107a4b7c7e3902b047a0f5c7f6902505be0a1c145869d0a5e0e9a96fc06b00d20f8c1208fc2907b01ac03480651b1a367c6aa85a10baa2104971883c926301ac034806503ba24240398d8d1b3e24c46aa48ff91f220b4039806b00d201946c68d9f1aaa16842ea890125c623fa498c5a10baa24cc97189309ec301ac0328823110a21ec43b81dd1a623d541f18f5e90df045c25384d710dd3cde79b8d3304823d82856c33d06d523066e48826912b230444a50958a521a7272ac06900ca395248cc06900ce0b94187486f80d60194204838d10de0c444358f35212a23ee418891903ba23ea84ac8bd0a32425441a845f215a11d284ac1dd11553cd603480651a623cd41208f5e90df0e3496f8881110a21fc43792ed0cbe146422f84a5212a11d296fcf6925be17dc30d9131802e009489883129ed301a403292f325ea35067b482411a814bd603480650476091c6aa52f380d201946cf8fc704723e72978c841105e0ecc41a52ef851641b2976c82325d7220409a886ea5d308f411c8f76a5cf01ac03486050b814b9611c8d9ea5c701ac03492e18ae616fa96fc017004a085a909c69524254b7682b801d04594b6e360876b07ba0ed40038076a42b06f490a52d98d56088a966c26b04ca0b94964c33f06694b060e68140a5730dcc1e983b4a56307ac957c2b304453a960238ea4a1a7013486952ab88a60f1a8f7c37b0839475e07e819302d546be33486a2a1bb140486050d189d605ba85fc3890c8942ee00e8126a09b140c83a4f19855608a278bc05707520eb4245840a9db304340a34ea581e2020a751c3610ced39f62278389082d38fe3fa87df0bc1382e3ef87a49baf05041874dd3867a49d26e6c97d13c204645a04dc9909e046445948c19182081c43546e780ce1b9a6cec069045e00ac06d4ca78ff61f042c1493d8cc2426249ac33d0d3924be30286670d41249e32a867091df17c4477491d8092021248bc56f0b0523ce296856491e319a435248ef872617442c148eb8d321a5c0d888e9a3ae06ba473c5730b1d23863bf87c687370e6c1d0803491bb014c05848d39a9a3ec41eb8fb290eb087c7de4861a572005241dd0dd00f1005600a883b11ee191c4698899259a21d447788eb10c21fec3f188db8d0a23d243ac015107623dc43a92c71132025496288550146386c2e685d311e623c446cc5f710cf181430948618a32144447492bd11d9214e3c5881d8f2e1292403c52102324b223a5c667217d005641d801511a1110604a809723dd10462f692c0864f026c04b85290a1109d613a8dd3083e373213ac421084e3ba212ac6630cf9046e065802b0459045e330867c813f11cc2ac4015a58e46bc44b809f088209d442988e1064e005478d88dc802b236429092af103a191c34480950116026404b81670d1e202c381879f244a028c2088dd71b92067c0ce82550236045c00a8806864f4af446e8167012a025c0518dd884eb46bc9638897013e1104193886104ea4af445d42758c8e032c04a80990056025c28b816705c61a2478b8dd91d4a09d4347874b06520bd41168f1490c3))) (q (q (ReplayFast.packedGroup 6 0x1ac2a784e500d23f040338ee51e9a053c3558241104520d62fb88e68d57153c272806b204113961f183d709ca153c0338eed0942222c7a9454f8a9e13941e78067004e005c41e83a709161aac1f18e3b094220d40a78e688d5701941e78027002e0e9c24586aa9a53034406091e523f60b7a41ec06b00ca34a441e854e92430964819490386820612445c14f1069170632b90a88a9f222c272806b0b82240c416854e9207008c00b852d0a5604a2445c4e5111620b403580650a66019c6c68d8f1a1a153424d85611241222e8558f4e8b8301ac2e0888b1d2e0fcc74a488b87c20f7474f45c180d601942e08cf4905b01ac03290ab20e620b41ec8d9e8a9f3564299806b00ce01946968d8f0a9e343424d8920905b01ac03290731b4113961e7888b105a39e47b083dd07ae0f84272890320451396272882d0ad143ee0f790f6a193008c00b8347024d42ae1f083e307ba40ba7b0c82d1cf23d3e0358d589e170aac87d4ee9850e1faa759c2f520313a66161823d1ecd39e641684e511160f3c03580651d32363c6c683e51cf2360274cc065079e3a646cd83d11cf2361a74cc065079e0f641e98d851cf3240c2b44e719a3e38b619f81829bbf19ac18a4d9582a235960dd81e48757009c00b86510c9e0eaa481c027002e12341d3482d911620b44818d651b2a0f440118017219201946c44d95911620b44818d6500ca367a66fcd95084e337a6e4c1791ad30b9419a4d6580ca0f6c1ea883d1b09240e416888b00d601946c6890307ce20f46c049198cd22462499d2a10b49240e416806500d63642416c06b00ce20b41f483d71dde3d540a78826905b222c4168826907b122c6b2482d8046005c864806b00ce20b41ee89031dc920b6774814f1e9d139641684e51ad220f44994d6987662482416c82d00d601946b48dc91b1d35a66b4806b1b92407c1f490289ad3139414589391ad2222a6e4c4e50516372449c4d699ad2372625b89209ad30f3c0138017074e122c03580651b1e35666ac83f307ea40b26acd02907ee40aa445c06b00ca222c694ccf51d2a0fd474c488b9a520f744454d33847a2212694c0650d571aac67c4d178a0647ba689c67119f71ac43fc45c199f60f6467c44e580ca152c42985c109ca33e2681c76b221a419c3b48009027113962a585c110a601ac03284e51b1934061ea8d8499e315bc2f5858499d715cc2c848f991f23562272c5c109c9235e3b9880289cb214c145806509ca235c6cd44e580ca214c1e7828b09ca36141ea8d9e99a71a741b2831c99a315b42c14623856243822e0c5c110a60f3c0358cd10c460fdc1f79029051601ac272901c8c470f3c14588d70c4533461e7828b07ae0f8c1f08cd109c6409a668c3e107c6170442983cf0516139481745c190a61704445c3e31d411706145806b00d239e474c82410b8220f444545c18b9622422dec5c10c7216f2494c1bb1b4d244e06091cc91ab235478581931be523560ca818f1bbd214e46a83f507e6214c1e78623851601ac271902c894718b431184a292171b9409b4903829e3d32480c64f24bd23ee03580671d6e052c730428d851a0b7a46ac28b11aa235e26484b112512356035885300ca20b46c748818516136a429c28b10a521fe01380170bee0ea2429c06507b60f741ec91091b4120f633392e6906f034c0138416906720cc66981931a2d20ce0ca818f19a120b61e7828b09c520ae03580651ada0f6c6ba46ab80d6019423cccfd07b633d2145c93d10660a2c26b88ae85170a2c41686ab106e052c0a7893d094e01ac0328023002e1374204838d107a11e40968e5510fd11e622f84790f1a1ed4415483d8046005c0968e55110920ae28c85588d5720dc416828b0296053c419893d094e01ac03289031242135c2048913071a14642ac90ab08f90a2e41b8833107a20b449e84a7051601ac03288810d56235c0aa84d7081223ec1c6882b0cbe117c42984788d5703a4035806900ce3aec75b8ead048210e42d086ab11fa235411148fd802600148c14881851620dc0748833107a20b449e806b00d2019c4408ebb1d6e3ab412084390b421aac11388d585623aca440c06900ce008c00b88d702aa135c0968e3b1c5a090448548379066033c41e80c1105a24f406980d100d2019c0328023002e20dc68a8d131a0a34042a488d709ae04b44858ce3047e08ec6e48d071a0614a416f8287225e06d241bc83d105a01a40328837026a20ac69282f51a5120de41b866100ca34d40358d2d00d234942d092e7118920de419883d105a24f4035806900ca008c00b88d70292235426b8665025a33f46758cf50b424b9c6b44833907a20b4145806b00d2019c330883711c620ac43b813511aa20cc2df8641061d21de035806700ca34541ed8d0c906f01ac03383f507ba3bc40a78f56906701ac43b88371102222c48583b31066238a41bc07311c6077441588371265238e03580651a6a0f6c696483780d6019441b487780d6019443b88fd120201cc41bc5cf07663642416c28b11c620b2419c3f51ead20b649e883d094e19340358065107220b441784d7081220d4418838d08be146423a878b0f1a1e7c3da855903b6207c0358065081203440608027002e0eb42fb861b05be0d1c34e8529106e20cc422483d907a209a674c5f70b1d24c61a182d906dd238e22c8838907b) (ReplayFast.packedGroup 6 0x2532442c3dd0519220633585730b7121fe43f90728fd321fc6cf87e91b4121fe8558d5890ef044486e485f81e245c2429c4650a0d21360e781309093145c85a483d8c8a0dfc41cc57b006920c60fd9082905b26dc4e5820713c120ae2fc82de875f14b41d7481f857208ba40dc2a701de41423afc4af096a12ec6154725810e021406386e3803e0f1229bc5f10b05139632a856d194e19ca147c5a3255d016e147805b00ce019443b8d1080b7016c147806707ba23fa147c05b09ca0f5c1ee83e3051e4092272c28f1cf10eae1e784e0871f144c2308474851f0a3c272806507560e3c0a58d30875713940a4838f80b60f3c013801707524bc433392e2851f0f3c1d5838f051e016c2728027002e1b8c0a48537107220c41d383a909aa4bc443f861b25c647946ef46e380b60f74471447388e61572356c50303091aae10885948a9f06540c78de4871f20b402d43558f721d7a155c63b0c860c3a147c28f00ca20ac6b8428f80b60f8c1ee900a851b20f41f483ef205506961438e9680b7153c272806b00d206947a08f33051a3cf402d8291051e0a2479582390182005c055806b196634a4296888508b23d52148c0c1002e02b202dc06b00ce3adc07d80691e66045447d803b079e016c01380171be6023406f82ab05221b2c052826d1d2e3cac8ae81eb0d7a1ab486c838f023e3d3423883a6852301ac6f980df00d23ccc08a88fb00760a42155c06b1be6037c0338eb701f601a4799811511f600ec06880cf0182008c0c688d503060c7c7a481c705620bd490290e10dd608e43aa8f2b06aa0d6c16f826d05023cec034806b1e6607bc15580df226e1c94148c6bf00ea09047ab428d89ca01ac03381a51d6e03ec0348f33022a153c47d91150d761b949028f48834b153c0358067051a069414881bb1dde0fd477842918a9e13940aa80e500760f3c035806900ce1b8c7e18eef1fd203ec88a823d054a1aec35586e50a961ffc484902910360a42371c54f09ca0554072806b00d20fd429b81e10e121afc37191151f891b8e0358fea8a6f152c42941a5834a14dc2a7881f07ea217c272884d01f60a340aa80e500760454068806b10920d6c44084710a5e047c0da86dd0dc644bc37286c1240a45747c74881879e153c40f83e907ea01ac0138017074e408242fc06b00d23f12426c06b00ce3bc2424c06b1d6644ca40fc28d0a9e1394033806b1dde03ec0aa80e500760f3c013801720560fbc96f901d00ea0e9c35e8471236d14de146854f09ca055440f4291837603ec0aa80e50076016c35d86bd0d821b943dd90d90e161ffc08f81e108e2152c29b8880851b153c272815501ca033c060806b00d2019c0118017031a06540c782911f863bbc7118f1f037602a40c1826d063e0a3488982831f2e3f548ae81eb055645ca146c06700d63bbc0348fc31fd20a3411e90e1202d0a46272818d0a9e0fd40ca806b12263892146c06b054a0ac47f041a58a9e139403580c1002e0a44146818d031e06941fa8849015623520d2c06b1c46069478f428d851a152c2a784e502aa039401d806b00ce207c42f8eef109a06ec355485f8a9e13940aa828d103e0a442a580e5007601ac03383f51092213403a86c10e1607840dd81b91d4d21361a2834701a203046e7484980d6069471242918d360a342b2854f09ca055408a80cf004602740ca881f068206ac29f90c0851b153c272815500760454738884d051a02740ca889d035638b4429806900d63f0c4248d33047a3a5c1438fe8851b39c442684e5022a01ac14681ab11aa388c429885e851b213434d86950d32153c27282911a66214c4428e9923ca0a32699c15501ca00ec035806900ce3f0c7778f1f1f2e08e438882f5202d21362a7806b00d206944268e231c0e214c7008d331c1d3806034806b1c0e1a6c34a869901a203048f2888505be08e41438e009ce3153c272815500d63ff44298838909b13940ca81a5113a1a642a781550076033c03580231c5a214c74f8183067e0cbc4268e711fa93a7e034806b1f860344060802506820d1c1a282631faa3a7c16f8fe89d3f06540aa80e5007644f2716c1bb01ca034406091bf10be1aac13683451b9f0b7c74b8e98913b139403580671dba3bbc6e788531139069606780c10046005c0d28e2d0151227634c80d100d6019c012819510be0d041a38263113a3b6c738c27104e61a6c34a806b1d2e39c47bd428d81a203041464e999d3201ac7b382391ef53a5e00b91a09ce3034406091e505bd214e2a8885298e749541d34831804e005c29583a68a9f019403584e500ce34342a781491a59153e2a788310a561394032806b0a9e152c6968d8d01da39c463983cf0d3a21fc41b8d81083e362a738c06500d6019c68681bb01f601a46a88e7103c21c2488192051af139c60358065032a336c06780c100d601940118017031a063c73880a88523005c0128291042120c641883cf00d601940138017074e0e446c049398c7e12522a7c54f09c9235e33888d707f5242624d84b1096e0a2c49c454f80ca01ac0338d0d079e24246c784e30516363469681490aa220e2272c54f09ca39e603580651d2e39e46c04e97911636241e88d9e9cf336341f38d909a030f9c6c6488b87b634023fbc2f50fed1aae0a791b500e9139635583ef07d21394035902a907b40741fa90208d57)) (q (ReplayFast.packedGroup 6 0x1a5c76d8eed25f3113c3534eb3a0a224bc2fb85f90bd2103c759868525f24d0c5b552f98d0a4d0c4f08edb0a3e09449824eb3a5f22aaa41bc8370bf21a6404d86a71d2e113c3068eb301b54c961289226814318d497e840f0a421a1449785f70bf217a499a931d0a4223c4325831f01424c9299ac521125e192c2fb85f90bd24d1c55586610d4217f499a53478bf217dc49785e925f14d163eb876c88fb11f43e353438a3e4c729a0c0c705be186299cc3b30b9612dc99c533f82fe141c31d86a4a67b48bc2f05339a67242a299dc7cb0ff14ce640087d10b494cde253893ca23f15b432a911ea66b38fc9925319a6320d8a36fc6df0c354cce3208334a6631d8489a532f8cca4c4e26e9098a5df12b42618bf0a55b192c9564eb78fe643fc3fe8251206e3adc4e8518f8f2a1bc40ae518383b6075c4bd46358c6a463c8c1931b26264bbc4ec532d8cc21a82977c635231e4c6c98988f1125e103c54e8b4516822d0c57b85ef0a461a14324932b25de2d1a995c65d0c921714895531b87124372989c6352636192c8c1840f13ca278428f9312a30714a41a08eb723063bb298dc63526354ca6330932789b2426298dc92f081e4c6c3bd518f867a463a3bdc521155245cc5b48b6d072e028c2b684310ef61f0c3c785370b8a2dc449e84a71f562d4298dc8f1125e4bf418f840f014217b4290864b125e4c6c992c68516ce2dac2b887f50cc21f7c35085fd0bc14bbe33092ef0d4102862f686850a42192c97c88110fc61dfc3fd80a101462bfc2189037071a0e44253840716654c2632a9308a5f32a9497c8aa6a647014405853218bfa4c7e1618618a63b0e5c2f6864b10221fcc80b877f0f8610c413988fe9d6f14a41a08eb6a17f0e1c85f50dda1ba105a1c4c033003e0e2286ec0d9018e4372104c0a3086102863259017072e15bc342864b10221fcc71f877f0f860abc21888ff0a6e028c05081ed24fe174c104531b8c964c4a98cc2c30c354c5e19e8d68a2e717c42fa8ae8a107099415b9082a1bb0b7c8b946ab882e113c309438987120dec3554635a1ba18d498b8a0b8a3e148c28d8a0aa1bb0cfc86e8e96924f171449353178a4a159298ac4ad16954c4e71f93118bfa184a23ec79308f9437686e861b0502164473e8612a61f0dec8328416a61b486420b518fa31e1a9427e930b8c7a3c42984c5c50ce54376128840f20a2437297cc39709c9437649790dd25f24c16325930521a22db41cb93078be21392982cb6916ce21fe2f6887ea607496c23e530185ca49f297fcb690ba6290297ec38125f7112c20b52f996d643445b852f7880e013420546358a5205e431a4e979d2e1a9297ac5eb0fc54bc60b284f2a5df17f471f52ed8d0a15bc2f592eba0c2161271fc6850ade17ac71f4a8f8bae172c54752e78ca248f2971c535013d1ede2ac87b70ce1443e04d848f09220dec88752df8fba1f0c48b52db8206049a96cc6470c922daa89dc34b2275243e02d890ea59f191c46747498e920caa960c6571f850d561aa8362a4931e8492452af8062007c09652a98fbe489e2f59226a5430c7465a529187121072938c4631835497e3c987c6a49f382c27a5247883a48661c4837b0b1d484e35286691605080e10181f50b2147ee25684c317ed47360e68109030946fe2b986630b7121fe2b890fe8fd321fc3f4509f88c2489484f8474a307460c8f551b7a0ae102233ac1190ce9468600f8216a31f1a948c1c6310d3945ce2278616a2e30ecc2d251438fca1f742f3513d83ea165231ac5070c6a48f289dc361206d44961078594a22b1f943ee51098c8e192c5a350ff8d0a493a457c05b115d43b63fd8670a1bf0afc30c485780b6215a86ecb41168a43463249016a16b076c0cd50ab83ba2522841c2bf0c2941ce0fd82bd04d5414633086a4933312cc4cc50178d0a17ac2b7924e9fc344a433b4fd596d617ac5b8419d83b606727e2c6890d0a2c5225ec4bd097e2ce27e1c4b324593f0625f84c113053e3e0e190ec8e47070c3914f6781d243fa272c5c509c93d8634892129e9f03a496d48758b9a21d27a4c0ef059d072e03081ca9e8303948c7480d8392203279ec2ad24313cee158913a903303a440c4dcf8c82373a47fc5eb11fd222e1f1888a9e670714868425b855a096a40ac0ed1029204e0758812901f10fc407411d82aa0472404c03910113b7629592ce9ce314a476e4d598a4e39c20fec1fd1ab11ab60e786ac9e5717ac9484f1f82124b0278cc51924e13c4619e833490ef073c43b48db8d12236a778c1cf20713b967598ee501593bbe20c841708ca0dec24a4eed8832105c0198387248e09a2772c01d003e099406c84169dbb05e42844edb8d321a5c75bc1790a0e190c19c4eb3818a031c1328ea78066105a74fc455057e036a659c24319653a66228921c833b1a3c381819c9d2f18f419946b78d6e40ea73cc4d30ac139c60bc88529c5b07cc1164e0f85ca0c22703c6570ce113de3d384f69c03134c2b44df38b92081c2f992729bcb0ae41194ddf805e006c10b4dcf866a0cec19f908a9ab30bfc11848fd83e608c2112c8fd044934ce0a786229a53437c03b4cb382aa00ec8a143b986e60ee2653c8fd25b1266e0f78f18922701540974909a01240442ef8fd091ff0e5c948454f8a9e4aa478848fb9cb635ca471c52b0921227628f899b0a2e) (q (ReplayFast.packedGroup 6 0x500606c82bf06a54ffe0868142a7fb17f485253fb833e40c2998c1dd26621a3a9fcc44d08311d9e86c8766a7ef1e7c27853f583ba027a9f9c417003e04b40d753f18a6641429f7c4630a6a42229f5c413207a13cc31493e78a6617842fe932ca71b0e6c2c750c380b2430c1d3538b805e00cc237535da12605e49cc443184e610c27e1cb4515ee2cec3428fc2983f307c294938aa667113420b507d872241f260fd38d183e44249e9933316ba4e3459e93b124762d22999d38d26662d1c5b2910908c22dc49d69048a6674e3488493e727624e3460f93eb26ba0d049e98413097e17dc99987a30f4a1e3c3ef838f071a33a42b593110bc14cce2fb922502ca4ccc1c6883ca6bb4f4c20988110f4e4d729f6c5fd0d414fae9e993b1271a307c5a284bf25124f3458153e9871a33a29f3d38d183e2cfc9e993b124762d2a9f2c60b0c254f8e0fa9294a7c315cc2c946358ae221fc35882510c6948ee32b923aa7bf14cc35253cd86824f32675c5f719d54bc629992f0a7bb07741b14c1f8a3e307a9edd129206e2bda9ecc533125d4f5e2fb8596a7ab17d42f68ad2a7a717b42fa8aa8a7a3118481e53cf803a00cc1d353cd9ad205c49e553c38f1a1f8c34386270d0a4f0c23a53cb91e246bc9e4c60b0a91307e28d8515183d4f1e31092aca78b146c5f24ae38bda17d457153c387223002611c6870d0a308a9dfc6590caa2e02982c0c926094bbe22f92ac905f016c417509f8a26427a615d39f066512f661584bd274626843af8c1c985730ac97793be9857305c61584b717c94f0604b8334a77f30242558c42a77b050418353bb917e22f49d053b996ba12cc5a453998cc21a9485284550a9203249cc53b788324ed6226844f26594ece9d48b6516a612d44c153b18d0e1a145ad53af8cb2195c57c53ad8a6a2d4a9d5c4e3091d12c62588973096a2cb2258c4cb096225da9d4d3a712f612ec5a553a7899a12cc4bb4fe18c8e3f829d2c335066e02649cf53a3899a12cc264898aa7430d049cf803502eb05d419a532b868235a40ba932a9347268c25d84cf17e1268e4c784b713454cae1a08d69265605c40a0539f85d60bb401a41b3812e02540d94ee586820cdc77281b0a1270cdc19a80990c7a424a985d30b0d494e76343868518b14e6e29a904897171a1c3428b8aa733073c9825093a1260cdc15f86a2a6570b94334932b061d4e5e199908b0c894e56405879f20794e4e1bd8416a723193c17585770c89492629a924920614e3e2f685f515dd4e36297938b868224029c4c5f723514e1e31d84812131375e1728dd6a70b059481e5333a666163a9a8c5bf0b76114c1e2530581aa424a7e1c6591f8542d60fc82109ab31994172879b86821e6a41ec68726091e6e19a833302e205d44188dd68e5700d4175883c89cb0dec20d419f8f361e8a050c0a124fe067c20c844f26a206740cf841b071245cc5b1840f16d219245ad85110d0e202c3cf903116a1067e05085270aca4144050852708ca141c0bf8651033e028429384650a0e05946ac819d16e22c9c4f28b630e562da42f8892f16da4c2427287fb071a1bfc24a811521694e0e2fc923ca16b147485a5381896613245fb537f88c613ba0ced05103394df683b8618a6f70ae430a53798a2a146c627457b8cd615ec3225355a6aa313c28b8a16a6ab144428e8a10833b06749aa53778b8a443a9bac51b0a2a2d529b9c5d3147d4d062fc858ea65720c4199531b96ae14445af5301a602277c28b8b54a603144428e89dca5cf191c916527f8a56159291bc25121fd443e3239236906f0fc41f583df2039067605084650a4e141c0bf819d0ca2067e41b8934833b0284293819f03391cae2fb931b0bee4dca0cfc5f7263617dc973419d814235649ba84650a4e141c0cf868525b23f5455589e7165205942b2852316ca028c0ce419f833e02842938d590e553ade1038a3a8e5715949b5419fa6ea02846ac85ed033e27840508d59081e3adc4f186471c7e17f42b7872a9d6f1a1499588f113a11cae0508d59109e191c23285270a0e1a14328840f0e56105c019801f2602443c2538eb68e5703649a0419fa6ea028423285270a0e0c7c2f6864702ca1a1420785650fe620443fe87c30e021dfc9bc819f245642d49bb81151c7e434424884951dde0abc253838d086a249c79586030e5649fa0cfc19f15314de6551819f814610c40cf838d022a12529bbc0a315494dd62fc93738142149c97353718a46146c50b4a138a36284a9b7c51b0a4627d29b6c5231381284e2918a12a6d7146c29189dea6d3148c4f053678a4e119402c805509290e262fb8388a6cb17dc30953638c9a0b943328644a27b44f41324acd88c62b3291ac5f924694d86172833aa52717ac9498916a6bf118c60e535da0622cea9adc5f30fc54d4e2899352a6b3245c452c8a50f8d4d5e22f8c3c814302849aad2f908314d4e1cb909ea6a317e4309534fa0c2245a13ec7fb0f1a09f289ec57722794d365b6934b8b9a29029a4c5f1268f0e5c956475d8f861d729a1c5ef10214cd60b2825106714c1623092ac9ddb0e5c9294edb840e4102759c03304c918d61708338814318d42f485f90bee028447890511db62d144ec892f0d0a2d045a18af7168e148c995477b8bfa1862050c6350bee17e4207892f1db602843bd89e4814318d40508eb29db7) (ReplayFast.packedGroup 6 0x40fc5698341167a308c31a433986822abc20990370ff61e843ed922704a20ce456693848c6b192494493430fe61fd43d387fd0fbe104c49392271702094449792f1067110c631a84311fa540f61b590178c221a8a7e9c179186650b45a34779862619f2218c27d0c7a4c9c1d2843082f30bb4321827d0a5a0d040bc924b0a1614f49f9443185ca0b84321864904fa50247e193b1276e10c45a88b4516060e5c28f845f0cbe18bc2b6874b16d910c63218fc30c7a4c9c1a0852d235217a417282e10ade10c43bc856f068214b48d485e905da501c0b290a50bfa104c91247798a3e19245a48afb072e4e22218c56f0c922cec57b8a9d167a2cac32f84130a2a118c1c986b11fa61efc3bc84309f8714fc925443188623caa76dc4d90ad1382e33293269ab30d040b8930498774fdc4054c318cc64c9a31acc310c6930ce28a851f184930c681f8c278a2a147c59e4c1f868205c419a4b8b8c1a1a8a4d5c5410d4d18d68b9903f135619845c589b5207e19849ce86670ca619241a08c33213e30c420988391016059431a4b8b8cc22e2a4d5c9ab183e26d43439173184e30ce9a38c32984f26ac60f8341213e2d1a60fcc1f184e11849384c278d0e45cc9a38b44983f45cc1a09016935745cc81f89ab17174e7461292ef187926ae13e88f30a6642644d5903f22e6189c60f49ab84fa13646ac9173207e1924613861d0d0a308c5c593c3187626ac3cc9086984f40fc8b98c1fa8222cf2566c461159926d6230935e92874e5c35148459c1640f213ec27d183e2d7c60f827d16d23f0c42248478c8e4b02422c84504fa307c55293a70a3650fa422cc1f287209f64228b6304fa309c321852f1286129c2488125091e211c42282eb12f64eec26783991661250e6138845279a211c17282e115fa19645aa856f0d0a192485487fb0fde118c5a54847a64a2d94422cc2705da0bac32193251db609f42979395094e1244247812512864e042668399108a211c9cf4943928a250c4da803509960e6460a53959db6309c55485f3264a2dc41728b030c9240fc9d88b5b0a224a2291dd08f06dd3b6e9e69395184e0b9491d851b1db548ee5508a9f09664e6a76dd3cd272a309c17293251db64ecc91d53cd984e190c772c1790a523b9428544f38bc2382c2795395a64a192461382e105ca1a142b7903f160a2d4c32f8b5d0a6a118c3f787992112260a81fc34102f2424a41cc6850a2a4e522bcc5791071309e61393a9207d4b2e32c88fe984f309c5b1903f184e2a8c5a58657286140fe61392ca987f17ac103903e91ff15bc2f588fe984f309c99293b2984f30fc2888687184e19241a093cd155217cc40887a70a221a1c9448b0316a244e40b28d68a79b4cac61f923b184d4e6e54f8a950a6a118c81b87f90f2e42244b2523b8c9248ec9cd8af8a47717ac28886870c924a22914c8ef165d207640e87f8987f30fc5ca93cc9db74ee4a1b4c3f984e4c945ca8aa12772146ca1b4c27984e4c943248b7127362d4a613d32516ba2e560bc93ea970712cc9144aef8cae19645c14ae988c650a247fc5d31db511f61cb847d11fd2b5e2f985eb15dd09f6a1d827d15ae307c6138adf18ba17bc3428647285630fa56bd43b04fa307c5a08519172a2ba4342864715ae45cc91d4b95a876307c13e8b41097e14641a0944118a650d4a1e8fc3172950f625f85190c8e45cc944543598a612fc28c86470bde50f43348d6924ea0594128923b245a187c3109435186d50f632385190bde12fca1e5441868205e46b48b69287f191c34285ef287b4a2457f543b84fa307ca1cd32516d550d69a1880b0f4e1f6427894350bc550de2f9864927624a2457d52dfa5be5062a1ac53327d950ce2e285d3151550c62f58a3b1d6e40fe2e9903e9f870d047e1427d84fa2cfc965864916c62d2c34285eb2857147c91d52cba64a2d927e1cd6902f24f3213ecc1f22e63f0c965827d279a50aaa17d289160550ae9d7827d276212fc28c942a84fb0d040bc8d69097e1464a178b0316a240dc22f827ca85f1a141a081791ad2192494492ef15f150b65558b5d263a2dc2965cfc3264a14645a98fc116e2117c34293469f874c945a38ad325964f347e152cb95a60d040bc8d691f87146c7e14ad38be617ac5694fc38c923f0a81fc671207e4b2aa15c649245950a632f81350a6a067aa13d08f06d5509692f88fe833f067c2785161a2c21efa9c4c65f27114c76342931c82eb0d040ba4a818a2a2a02a11d05128261522a10c4dd1279507e18981168ee71dcc3e3541da4ee050c1768334a837255c5168135146d4c76209931ca83315bc2f1534f8d0a4d3aa0bc7330f91314e343868518a550261759408a56b1fd42b792b4a82b087c2d35413a14a115482852e38a224b8a9f5c3410669067e0cf84a4a6bb11342a45225a44a4cd670585e0853301ac14c532586824d7280bc64908261a1c4059017266a4faa84fc413072e0e3c84f879102ca1f7c9928338a8232d5c5a492ef872e4bba9cdc463273545ce2f69172a81f186ca06d1870811502e8f983cca5db192497653eb8f3e1f649f55359872e4d62a04d0a5057e099292cd2590f49501e0d781b1280b013c09653998b1e0164108538988be18ba60fc341273214a49c48c1ea6871a149a152298cae48a29ccc3412732307a125c2c70495500e2fe85332659))))) (q (q (q (ReplayFast.packedGroup 6 0x1a40338065063221ac6848ecb04823b82067c8a328b214cc14580d3019e01a40118bd281a7516429980cf01a61524451828b0b5622f4034806712320c3c31b8827096a233c453903b0ff6200c3dc90b9109e0d14294869d0bd21a249678ecea8b323c4451545785e20c62a2ac42d1f55422631e863b0a0e1a6c19a4ecf8a361f8a462c167227118ae9c1827c8b5722dc45e8ecf28aa14cc2598653215220043fc87d10e7e16aca2c86691146199c462865305fa18ac35385fd2112169a2d5c6530cce231433488a30a661284a2b84b3215220043e886a70bfa16ac844c5cd10d53b3e33488a3116e01ac034806728b242247678135104d422645e945528b219a445188b70966194c85487f90e7e4224316849f05f9422645b865328aa22f42598669114642a43fc87972112209aa2cc6691146199c4629457843e21aa40ec81d0b81515633088cea8a703940ef911b00ed51461eb9024a89f14bc842544d873e33a2898c14b22610be6171834b05f1512e2f587c10fb649cca24d3b3040a094414b5447826a3b5a49cc9390b2951162fb9443873e239aa0cc5b5207d3d261548f489e7b070c79e4aaf8bd62aba9d9c5eb2831245e2f5891682ef14a40bb52678bf64eca907c52724cd13a634384e8a1fb017c87e5209837a483a681c05f1a053d3e1f4803f00ed1ffe0a78f4f07ba419c3ff8011000648229adc04b0eb14c0e324935a85af192c98142d185ae0b4406d54418a2a1fcaa18c525286150fe0248082a0fb147c83e543d8d32185aa1dc057074d50e60c78f5d883e3d72a1bc5430ac90d861b08672a25b182c89654358a8247aaa18c53f0ac950be19e8368a85b076c28e8558a857014c02b81aaa853025c04a81b0a83b025c04d850aa837025c04a81aaa82318ec31e8112a81303c405653f78aea0e742c74bd58a2a147c5ea52e9a5d2165a41ec5131079341e0aa81491a0d4fce320863906154f6e37a86bca79b16cc32253c5868a48329e1c51f27894eee28d8846a76715dc1068590a74f41cc9d385baa757080c13553a78c1209aa9d1c2e921813f262bb932a9f3f3e7c6d082391f914e8614e829f05a609aa9cdc4131471130e12c827886730ce425684c317893b4e7c68e1b04e63f4272dce5b1a4e3b4c6775399a1b6047a9cac341159d4e260e781aa86bf09bc1af52f181364bc2525c51f14954e160258084980302fc06582de82ef05dc6005381856e099a9afc389082d4c7606c931ca6af01340425343871e11d422f8b48a1cb0354872532b8bee164298ec0c705bd4c160fa826883ef19040fb9398a43f00bc90f52f780b2163a978c37b00694bbe16c829ea5d30e9c2ba8590a13f427c55552c18a5e4eaa944c5f70c9e49c61a08acf04f9492e18e900ca45314a42368177245248b6999850aa45314a460d8507082e05dc83249b5936a4d5c61252258512186a8fdc66b1f061912857c03b00ed35866b08d3d25d23d924d1d3a31345428e0868644a13f2c5c12c8b709adb0f6c1fa8d6c9f070b9c84f4d619f06358284fc2e90069421e1449260a07f0b04117503d9fb2406c1918f229fe7188423a4fdb88b215727e9c1770a153e0e12182371a993d0e82a866506253ca66ba8fdf047a3ef2772c52f206a00d409184909d87172c5194eb38c860c226b0cfa925d23582659c057025931860e88306820f0414083864498470ba41844bc397863ea41208d60983714a42824a8d951a087c6304c0188da141a5e9c31d27792f0e11f82491a99156e32384ad0ab52b3e296869c9287029c14d47e188d6105a31ac45108150e2e8fd8beb096e306a19ccbc3096e2f4a0bcc4ab098a25da0bac3390fc205d41728643071605e413e84d322e63b9431a490f88164bdc82b419da7f206723cdc515180105d60bc917307162e540ba866d183e1e6c0a3890f062e40342e9866d062e506c76f490f84fa134c31ac90f275e4ec43248943276218d45ad4943a75e19c43fd87c10c9215bc91685152451243e2e887f58ba628ca1c5c38b0fc309f427bc52d0ad10e2e13e852d02f219441a0869d031a134c26a932b283a243c18b84f70c8618f41758fc3171609943a586a50d460cdc5b8823523721504308809708320e2c0da8ea5215e1fd46118e851ade3f6c7f98cb31e850e2e3208643024a122c1c5939e89ef05e4328827d09aa14b4995831709a6243c1a0869d207e0cd4199816516e209444798533128606d43f084f709291f8602992030752031475944f78bd2117431d86a30bfa50643f08b5d184613da4a1d03f0ca209f41a093c111e6150420c84d30e9646e419984d5024a120c24589430c720e2c9d081f518462b3c8044c2388262d72567cf870b023fda557c56f0bc11fd669e8ec31eca3ddc7c187f71e510ce613e852d06820ce431b863d086340f434e433984fa4b141a08c1f06660dac16a826511e600948514179955e0ce4172843102f22d6c34387f516892abe557833905ca0b8421881790d0a15bc324851f072e2b3c5508a9508c219643174acfa63a50da566c1351dbd2abe19c82e508622abc0bc8b3c955f14542f586850c924f6a31ac51524590ce6218903f0f360ce431a8b5b0d0e1fd62898aa90c9217cca1746358f3640fc1a0909f15422bec32c88ff14710ce65a2903f0f3610c431a8339159d1e6e334879a8c6b40fc59e85150862) (ReplayFast.packedGroup 6 0x1a5c30951618be609fca0b8586a2b30e5c5a350e78c9a194459d8fc11695425e51d8b5f040e2a8a840c651167d41b68949308a09f131c59d4ff18ada3c027d6c0e91e9d3dbe2f5934e86c319641b041b3822a1a4c34a865103664b0a784d41d0a91179627984130bca18a492744f38bda104c28a84f29e0b1974a0a4ef9a8be379430a4edfa76a4c32198c3311de24e5a759c0a7053d3a56344904e9d0319441a391f89cff0e1c27f841c9ccf494c8764e61803a46aa727c5fb0b212e760e78334957b2af45ef8259173923e672788f91a89393e727823d04723dfa727cf6f04863eb2723c3ad09a60ea2383caa7162609645b642c98e0e090c1644e438ca2149c34e4e418cae14d48404e398a4a14b40c24df1808e50226f6c51308c215bc1cb8537082645826eec057091d35ee7d5845f212d22c623188b0913f192c4ba48639af6218c44f4dd98a5e12526bec6950d2606ba6bdc195113d35be7f885a11f5d348615882269a3b18ec7594d1b857e09aa17cc65d043e0be235cd03306961ae268bcd171f1a3f7c11b8fbc9a2f345c122823b1f51345e7bb823f1ec933fe1c9853699ef192c29087e299cb135484c4ce399c6064c0c78df099c737740ca8f08937f26fc6dd4b759b82393c0c88e66942b391c0c88e5e937f39840c88e48913f37b40c78dd890c7064c782481d840e2daa40ccaff040e2a5239dc04b21691c36431889f04e637a2383c03d16e91b86124807c8d9300f403b41e383c61c2c39d44799df2056c0a78ede88af08cc117830321790486090848b03cd0ec6083812683cf14ac2b441d581fe05aa0ccc34503610486295856903aa03847408199008211c42a5835b142a0484046927f1d32079c78f8ced229a4c5c01783b10372078c383870d0dea1b243aa8919014a139c1368e3708ae35c42108d6e88af0bc4180847908ae35f223cc4211af6115e8cb835705420ac41318d488763347c68d8d2100c610e41808d1d1a3206f415890e683cf0d6c2a58d1103ce06e467f82530842343a129c44d1a2d079e07081e30e0e1bd42108d0f089a47bc273850323ae33fa090c4710a960d6c07081d5008206640aa81e70e121b8409041d59d020664295856909a6135440e84790aca15a474c809d278a00e40ea80e106b6152c0f187070d9202944a4807304a6115c74a83b1137d07560dc81bb28e63c7c0ea8e3884a709b402e85650ad23a6404e93c501c202341ad854b03c61c1c38286f50f760a844a488191e3e33b48a69473262e00bc07c816904c605ac1298e7f09ce38da23cc52b1d0206642b484d309aa20742b28cf91d3211e240ec5650ad23a642538533013a4f14070835b0a96252c4fe8a07103a33e467a843919ca338c0dd81e323ba1c3a672c0e11e3e453467280f90372078c38386f502d6139c2108cf71c6f11348f7481d829e195ca1889ff08c620726edc1bb029e514a6b2c14f1c750b268ac82c896eb090c03a458b807201da29ec6590cae2dd20ccce810a5619442b484d309aa122c0cc858b0a7a17e40518aca8a7b19442958e810ad2134c26a848b0332162c34c85651d3206540c8818d28e614f4740852b0ad2159474c848b09aa06646838191032a51cc78f881919ea33e41ed8cfc8b1706542b485651d3206440c6893520da2ce4a3981cf1e3e061c2818d071032162a683c0a312d520660a7886f03ab0f7471b41998a5615a424584d50aca3a643288199126a1a740ea818d039e50c40c3458b99f2108467b41d5832a0644070809d011a0d6c7248e4d1c86018c21c83651c82376c15381bd017a1d4ca2b8356833314ac2b4848b0902134c25385651d3206540c8818d1d02027432881992862150494a8d0703aa3a647248e4d19ca51c48a68ced005e00c40858669060219149488ddb1c7a162c2be8e4b0562166440c498b8306067e00d9398833314cc0ca819903220634070835b0a9650c494a8ce528e600e44c58077131a195c3608463033e1c2c6b252958a8650c434c8187030a14f401782ed06664a541b554739c9239341ee8ce486530b8c1944d079cb63c7c721453d839e025c2fd8d070752009c018853c9a0f073c04b8017003614f60c2853d05a30b441b54ced83a205122d5c5ab1a0e33b2a38ce2b029e3392740c52b009a15a42698084942b03ec50a4e7f9d02108473f539980620ea250ac1bb02920654020939903c927de0258217268208424a8ca1512a207744fb429381da0a4aa37c1fb057a08b2a36c049025951ae0a281430186006c041546988960e041e65467a4460edc87bc00d002643daa32c37b266506b62fc81aca8c7469c1b554618a4a14fc283545f858208caa24c53d0ac13cd60738f3500f1495e29a9256a63308ac10851378a3a027a73cc52b1cf144163ca876126311eae29d816b0dea1eaa190c69b0ac907c619081f1220a44da2c2c56f0f8a1f7ca248584a2b70d0c8ad545d927a129c9f8809ea56b192495a545b8b46167c801516d80ba45b2753c0a1057e113c753826aa8b342f411853db8132025414a8868a59f00ec07e818f01ca05ac9ed8076a573111495c51a58872127495c4e31887e0ddc1da491981fa06e40b548a782121ab2429c1c9234916ae0aa814f1c610a2e2938852819f22dc2d580cf27be0a2a067c0cf104d034e2fc906c819f033c178813501a5213e073807881a7)) (q (ReplayFast.packedGroup 6 0x2702443c95f12b2076c4a34833821e060a366c8f9110e20cc36688f9110e20cc69d488791f20914123823b1a951b3611f8d368d8f146c598435583ba0d542ac416981fe053c0728039032205a4052826d22d244ca0b4c0ff0d961b1c36691030de61c2c879916702d122061ee83d11b11219607a808890a30f9c814483981ea021a2adc5ed1071153e32b855a88ef11dc25684bf124511de48a84b312350c3622f84ad08ed008604a80970a9e06ac18680210cda026c04c88bb11ca47c444b8341068a22a4466825908260c747e7454f8042219442892bd116a20a418692bd0cda025404b84c70a9e3c6c26f4869a06e4274819486580520064093885b91762144466841310b5153e2a78b7490bb148c28a885c90b7026c04a80971bea216c78681951bc1216e04d8095012e37d47254855873e49a476e48418d0e1a24476470d8a2a146c49645dd812a02648e4430da57a00a400c812c804300844684255882617b499a84ee8117096495a40218116033401680210799046e1fa83ef1d210086066802d01160f14010802d0032025c08d88df04aa0c349d292c68237198c33d811b10ca02540148019012e04b40d585dd0a46147c42d45dd915a177400c8029025a025404b81ab25861c3404a809703561a246498c7b192e064442a45dd812a025c00c8029025a06ac9618095012e06ac04d88bf10a223340ed8de90bba398a386c095012e0064014812d03564b0c45c88bf116a3c64325925a8237198c04c80970e1a181444b884120e2190408d85ba8e1b022c066809500520064015809704da21a42d6919309ae487409681ab258633a4386486984da219404593250cc6033401480190056464c33d921d024e4b0c9b2870d8432222438648658116033401688d1078a30c41e6484b867a4f02410c6491c7d1ace31e86410b710c361a1833d00290a3649f905084af0f8c146408b861a032c05f80950052006404c802b11a22194440866510da090412b88c90d664b4441591a9053a19f484c821723e2049c04588a91042212c9618e73064639da425c86d048222043328865017e032c12b86b325a219f48f880190052049c41591a9213200ac04c8095053a085c045882111924b844548097257a135c42588d502ce0f8c4834821812e3bfc6ea8e3d02aa2082045c019005247c409380cb1192026c04a808b0056025c11783010b3220d424392c3115221a444c8da91c9639147268e491c5610fc1bb81c7055a221a44cc86906462262434c0991bd2395c4348e2e913302546f78e5d1c6a21a60a788208d6721b44408865017e032c16f82470492017404d80950116006404c802b012e08444348f771efa3c4c7bd8dfd1ee208bc180843f06ee0f8c06f85991d823de41db81c1055a1aca12bc86d048e0924440866510ca032c05f8019013200ac04b867d04ae226416f82111e263dc41918f789133092404a80290032025c1a3812711320a1c456882910a2075c72c8deb03263c0a44cc8ad003200a40938247012a025c414885103ae379c77e81931ca5095e12b88411151095e123824900ba032c05f809b012a022c00c80990056025c16f821110d23c4c7bd8dfd1ee23df4180843f06ee037c01c8ec126c23de447a81c101fe2264156825721d524fe06680c9257a13542a44881822e21941894869819602fc00c802b05be0844419486591be21f2419c2410492091c7b1430d861a219444088d10bee199443490991066025401480190056025c0d588e50fd604b4245859691930b949e048339192006401481270056032c117883310a123961a391f09083026404b82e520e120ce04a80971066210446a4881861a2194302888090cb219447280cb017e21f416f48e591ca21e443048e5a83e234246ac8d5137d2196930830c9097212c43285cf10b11c3604a80970356026c7368e8f0b021c346de4889812a4a3c44448939b5a16046dc4889812a36fc2138e90861b0c34434c0bf0032415a421c099012e4d82186c8430e9621a446485a105e2032c04a8019013200ac04b822f042e34dc6a48d1919ae07b41398d4f1e7a0c3412d48438e9621a444985a1124a168447280c9013602540148147108604d466788891a1d224e01480c9019600ac11a8893028e3412449c0cb005608d404d8d53087e025466b80971a3202646a4806301fe353c6aa8d2501c606447c7488d83220782444c4211a21221e03180e32085220e88683b690fb2184439c099012e21ca43cc099012e0cfc19b4873867a0cda434c87310d2181404c8d5d0136362c6c985df128921a604b8d1f012a336c06580bf00320264015887911be085c69f8869052a20ac14e8d2d068e06444284869812a336c04c8d5d04e6300443482451ac521e62cc80cb005608b46a88019252a02646ae823b10f244447854879813235740f780971a3e025466d827304b635e2439c88d112622242e485c7019200a443e934f110621e40a388731a1a04d44124879910e237c43c882503ba34b2444c0cb003200ac9868888912724fc2e48892a69f00b400c840b1c8e1022446c88d01960064015930d845e354411d9295842e34fa948c03300620bba93fc5f92351494e297924f868a24025ebc6850bda148c3f149f397ae14744f942d1868e0b424f7c51b0a4627ba892c5fb074644928eec0f30155475e28e87e2a357) (q (ReplayFast.packedGroup 6 0x20fe2268dc2869f03d415c822f069e415a3d6c6cb0f121bb21a7cda71b561fdc6e2801f0096013444993e11b6e36e46e28dbf07ce36ac07a82b9010e0d3c2018dbb08720dcc663876b0f5a248c999841b1b86139c2a884a10a750d3e6df8dab1b8a00840348dc1080e15540a885b5078226b441f8dc701b6159c21e81cf069e36a26eac22d005e050a6caccad048e36b46da83012195364e1e783ef078e0de46dc4d8b8b3235f66df82bd1b62024415c8db30582371c02f82a101de10f436c4d63864605ba6aec1c700be0bd437487692232447400782288dd3002400586e89a7b02442da8dbb00c6371406e80c70186031405f8d3d199a34146df8dab1b6610e4151826f048a1fdc8674d3d8b6a36ec6e280dd007a0f8c12380791a7a1aea6a9c26f059534f66df8d3d087210f46dd85b51b8d34f66d580dd012234f46a8c2ad1b6d352e08590a29a7b01743fb87ba9a4f36fc69e80dd01ea33346d58d271b5e03146a88dbb1a9608ba6a8cdab01ea33340a781bb00ba36fc06e83dd0d921afc6678db69a9700cc06383cc9a7b10dc21c8d3b9b7a51a46dd4d27829e06ec11c86231b6d34960a78cbe9a47128465f4d218876458a68fc43d1b7d34660108dc49a0b019407a80da914f229c281920d0682062a66dc1bd054e1eea667c091055a1da2665c37f250133266da83011b4d331e1db927b0b3216846e38daf00fe40fa662c3d11b7201341e78084998716846e24cbf828e369a65ec43d1b8d32c60f98dad00fe07fe0ff81fb1b62081406380f51b660a541378cb1080237142c98893048a2892658c033078932b60748078994332841db4ca981de116a27ec2bf089e105c20c803309fa09ac9c18264994b0c046da4ca1a68a17621bac37706ea36ec6dc84010111327e04890fa993708fc6e24c939b6e204c6d54c8b8a061062644c4391b7d321e0758daa990b06fc6d54c81837236aa4a3c59f1076251a63ecdab0fef06f46db43bf9b7e1664152883b18f21b4421c843d087636ec6e38dc31b5636dc3fb8da703a20efc82f483b8002002c41d45ad812610dc36843bf877e008411f85ad0b3201ac63e82f11a4243c435d8079006e050408691fa98fb051c76c810b23fd31d66d3875721c1206e1668dc48ec74a946d842cd8872018c1ed8dab1b6e06f4166927b06e200341bb881b1b7a154463a42cd8ec632047a48dab047e36bc6db81bd01de0aa4166826d0872018c8868769012231f2640cdab18ff0d746db4c7d906236c23b1c59d055210e439a87630c0531d69998dc298e3371411d91871b59078e8c5835d037a078a637c347014e06d25e1d12d0c2d2ed65da8d8707ba408a5dac3d107ae366a49fc685127d218e43192d494f73d1469381531d6127064b289cb02322a724dfc46304a924fe3438689176924b69478e909247248c74d84271b7d248e216891b883e36f248ac14f02750d3e076805f02a215541f8845b0f061e043c291030f761c2c879834f1b2923e622994190b6a00cc1e643ab87560b6449f82d911f21a4c326831d198a15a448d48f991f2438c869892d190210b466148f98c9a0c7247ac1bb093a04ea365c4390aaa0f6422d4581803e0f1a1d5c64d05b20c7447c86930ad2194447a86cb280a0b643268cad137e248c47c854b0d260b6c2b2914d194a06ec1d5815501ca193c32886c90d821c2c0f0818d0b02373247cc91b198a193432884de8b03486c65f8581198d1b2e16c89c1122a1b2c16c826d101206343268651063a29ea365cbc301d22454491803d0c9a0b64136831d138223e405286cb0d7e01e41238cc691f319340c688f894f704ac53d89be9787193416c831d198529ee0ca8cac925b193449649c18c9a0c74640492d863a32fa3fac7f51665248e16982d91246039406f8cab225e31f2491c915124623d432882d904da29ec52b892d196232144e08809031a06544898c9e925b0a04496864f0ca201641d64b7580ae04ba491c92314f70b641448a578c9a4a82491c2d9124600fc47a8a57191231fc1f48281138224b403b86c50f1220546459333083e321a52bc8f505b209b448a864d254219444e08809031a0654489842d194127063288155250a26fa491c64d1245251e15982410da123d632682d9063a251c47a8101194a27040a78cac938323d408081031952193c6ef8cb5128e00bc1698ca50c6218dc1858cbd045a32ec11c81eb1e7523d601786310c6e193416982d9063a23d44e08ca5061632f4116896d05ea32ea4e0c8f50c9a0b6418e89bf021232a46568d7d031e252247ac94705b2193447a49bf8c9a0c7464d49bb81d2478248dc91b21cd251e00d82db05b2251a48dc64d0ca2246c25484b3168d246e326891b2101257e22983cc92b331242e98a7a928f415c49f491b895a2d9248ac91b122a0f3c3278651074a332248dc64d05b20c7448d83ef198d246e16c891b127f193418e8c6e925b00cc00f8f6092470c74656491b879e20e248ac3cf122a0f9c1f4883918e924561e7864f0ca20e941e78ccb07ea20e463848f98ca204ac47ac31d195a055464d48ed91da3e347de82391ae923b64768241047634f2476cf65048e3532472cbc31e5123560e784fb030d22260fb8212910f222444348b5915222b679282411a4522a6123823b1a492266230924509dd222644481dd03b226ea444ca5703ae) (ReplayFast.packedGroup 6 0x1d94099800900221eec15882a71b5e36cc4278ccd254a16642da87f11b75213e0fd834e8ec7071c02f88f5029e001c63f86bb0d7e1d943728137001200444278dc711f236ec21c87f1199e16643b14c7f91ea224e03b83f51b89001e0e3805f11ea00040038003007a04dc6d686ed22064a8c3b785990fe236ec2da8dc7109f10f415a87688fab003c0a047ad847a213a1b9cdbb06e616746e243739b760dcc21c83cf0bb30edc8868783102916c66dc8dbb06e610e4031809b079e23d4007844d0b62371c6d5840900ca03d48bb917b1b5e36c46db85a3037a220c66745b1889a003c15d8d05081113fe47a84ff0d9636ea27fc3cf09fe20546e144ff87020f3c2aa84a718f21034654843d1b8e39f483a85d909fe36b44af85b103f227da2ecc5d918fa1eb22eccdc5048a08141e784011b72224c6db88130e721f542ec85991be91eb6666824302b631fc7b343df88a6003c15d8d191a090ee607281d382b601da09dc09104de433a05ac00f05420aa46828db280ff20e46d9400f80fe333400783cf0f5a36ec06b80c3077101fe0078dbf0f5a36ec06b83f307d232846e0400f9b7e003c3d68dbb086e3782007cdb71b7e23d409d81d3199a02d46d5807f1b5e01840db82b1001e369c0e88d211b85003e03f8daf00c236fc47a80b5036e0ac43b4911d0f5a36ec17a8229001e0f7c87e86d182a2370205acdbf11ea1eb46dd807f1b5e035c049808f016a36f46d48381039a073c6d38db71b86357424d83c5080637020e9cdab1b7e23d403f8daf03a6023c00080091b5207346d38db7029e34a490241d39b7e23d409d807f1b5e06dc6e2824103a61b42715c2411b8923d60768daa827716643d68dbb0276333447a84011b721eb46dd8df5a8d2248a47ac7ad1b76035c1e5413b8b321eb46dd8dbf01ae23d409d83c724ca0de448ad28f1b7923d603f86e39b5e074e1588db68277166403f8daf0276370448a8dc50482074c00086e282771eb46dd807f1b5e06dc1ff8dc51b72090401f916d012604ea3d6cdbf00fe36bc03081b70f5a369c0e681d11b6e36a46e18dab0562023c07688f5199a0f7469048f59bea36fc3d68da7039a36a404781b700fe36bc0308dab01da36dc15881d11b860f3c69047ad9b7e10e403f8daf00c206dc3d68dc11b5603b447a84a11b86073c6db8da925060ac417a808f0ed243f4886814f199a37d46fec3cf080a37148bf8db891eb36dc6df8dab087203b403f8daf0562330c6ae47ad9b5636fc07687ad02a201fc6d782c911e937d606180869a6703946d54cb19b56053c6d34ca1a43a36e20e9c07f1b5e09040e98dc307ee01f435f8947839636da371c91500fe36bc03081b721ea023c6d481cd0dc51ffe12082b3128d1d3694f826a83a701fc6d781b703a2369c0e98db68dc731d46db42c985ea36da0e9cd331b5504eea348dbc80ff01fc06a87ff1b6901fe164813b1b8e01fc0618dc503a636ec2ce8ca083a7074c09d8cb1069e36cc6e382a91b560bc403f81b71b6e0d7440987350e9a0d5a09dcda700fe030c06a86e3045e04eca0c85991b7632846f7c711199932866e29057010e012c02683cf1b72224c1b98dbf08723282371c0c3003a415c164cdab1b4e33340a782c887bf035c061840307731b8c04141d38186035496e407f80fe369c06180d503a6333482b801d194a08b20e9c07f1b4e03546da8dd5060238b203fc3b900fe333438881d28773030c06a822d003a07cc82b8dd5199901fe03f80c3045604cc6e2834f1b6609148c08dac80ff030c06a807f045d074e6e28ccd01aa091c6d68db51c5a0c040e9413b81aa08bc6e294191b7608b41788599036e030c1dc83df199a0f8c6f78dc3088a32946d384a10d5e41a409d4def83a2074e6d381d31b550f7e6e2905721a6012c9f0889312c10ee6a0c8dbb01aa08bc6e28dc107be08b41788599018637bc6e181d11b4e36ac0e9849d11ea415c376804d0ede0ee46dc4defa83236ec24c895a9bab36b41238dc4922b37040ad8daa8fff0c046ea4711829e36aa357c4a1077516de0068db1077a166495242c99b8a074e66680e501aa074c6e382c90e22091c6d68e2d25461abc17885991b760f8c2db8dc3039e36a489f86ed20ce1dbc3608077000e1fc46df47118592074c6e38ccd01ca36dc0db80d701aa017463c871105e2432c6d6803d28be08b4a3780750b3216cc2da8db10d7e42f46dd8ccf242e11146de8e7f1b851c460e98dc7199a03940db80d70ffe36b401e871100ea36a435d81cf0dca370c48a84a1093636ec6e085b5243a51a46dc8dbd083e36fa3ffc1d31b8e333407286af1b760f8c2db807d1b861aec0e786e5227e36a2164cccd01ca36dc0db80d51b660a9c1ae824905920bc48cf9106859333346db835d054e03947168dad059209b41378db103f609920e9cccd01ca074c6d481cf0ffd205e40b8deba8de02446d847ff8bfa1a9a357c0d50b6a4a6a2dbc0e5094211143ff8dbe83a737a40db8ccd011e074c6dd859d088e0f8c3578deb048e07cc6d641d3826605940e9808f1bd2035c6668c791bde00cc0f98dad079a091c2db8817217a110c73f8dbc9bdf37a46668d1f1bd703fc04781b701aa1b526f4c2b51b6d379e178822c9bc34bf46de4d3da0ae3332693c2af1b8e0a8c6d98d3d1a4d08961f182410b420892663d46f1b61)))) (q (q (ReplayFast.packedGroup 6 0x17c3718435089e115436d8dbd1b8636fc3b783770942213c1da416f80e2369c0598daf059236cc6db816f190e00bc36985b909fe34646d8416f990e0bcc6e380b31b5e01c46d381c1000a36ec37180f90062036415f8db71b620bd4191816f0e4616e2179cd3b00e2369c0598daf000a36ec22381c10dc6023c02f91210f5e168c30140b3805e02cc1798c87103e36ca179c0b30da600bc37582bd057236c46db8db305e616e2375c0b319411b4e0028c891b7513fe0388da7011e017c27f45b980e2369c047805f064613fe9048daa816736dc0028dbb191201c4002816501660b0469d8da70382023c02f86e322421d5437d8f3d06b236c418f90728167504435985b90c7e044a002c0b30b32001417880711b4e00bc6d581bb09fe36da368c0c7078913fe17a8daf1afa08b212fcdbf0876370a059c031079a001417880711b4e1b8c07c8031005e036421a84510896114c11a8dc31b7a36fc6e38daf0392024c47a80b322020f246d383cf0da21ffc66640b39b7e23d40388da700be10d42288dc303921b8c2258dbd01261eec35d8005006204d424d83c91b820ffc2018db91e9e3332002c0711b4e1b8c07c8031000a10d4228844b1b8636f46df81c9012623d488c849b1b8202cc1e483ff251902ce00284511b8601c46d38435039236fc47a86e3089636f4049805f22421ebc2298dc70b32180a002c031078a01c41e7889320ce1b0427f8ccd000a36bc0598db30da61d5c1ff825f1b711b4e64386e11b8902ce01786d305721c72002c4ff199a224c83386c10dd643541e786e30f5a00146d980b30da513fe44986ed0f1210042018dab1b7e36e46e0892309fe36cc36983df197900161e786e31c56001403c47ad847a1eb4002c0050441224e0388da7026601c46d380f9026e1b446f747298b6a1862393c241107641aa368c4030da236aa369c0711b4e017c37180310e4e0ae415b8daf1b6e36c40e380910da634ec3b4472780e2369c37180f9004600a400780db1a0a03746df8ccd1b56053c0dd813721fa419c00086c111251c7668f8dc70b6a08ba37dc02f1bcd1b4e88e919b133513a688c82f385e208c212fd2111b8905be37d87550e521bdc88e81ef05ea096c11082c7232d01c601880711b8e05bc6f082f300e2371c1608daf04be0afc6d8801b018a0aec6d9828f22fa0bc465f428f847a34f212fc2f300e2371c1608daf00c204246d48db7057e36c419182bb1b66321c64080d9011e1b8c07c80310e2e447437a87230ed105be17980711b8e0b046d782bf1b6207bc15d8db3190e36dc06c81091b52043408586e318f216648ff8dbb1b8a08fc63b871d044501c61798d511b660adc15c8db11b5e05bc38b80710b323c2c6388e2b199901c60b7871705e635446d982b91b5e01840848da91b6e0adc6d8832303de042c19d8c81011e1b8c39386d304be36ec2d1828f18e23334038898684bf0bcc06c8031079905be0848da905e635446d98db7056e36c419182b91b5e07bc64080d90dc603e4018910b0dea097c0b785df09d135466a88daf1b6a0c0465f4d51993635423ffc7ff1b89354668f8061190e32040848da9011e1b8c890873d192532060848c811b5134866de859928d13296273841c98ff36bc354c2f71b890bce6db81091b52042c07c802f0d52354437c82f308aa113c6f48dc285e7354437c86a91a7604246d48c7f1b5e04340858029005e31e4179859923fe36ec6e282f71a4231de0e186e301f200c41918c9f0e4705bc21f84e989ce10746de42f7801e08fc1208db31a0a3332179cd510df204246d481c3021603e4018802f1bea0bcc6de8ca520ba36c42738d6285e700c43548df51a7604246d4808f0dc6070c63f8daf00c2042c0868d5d22421ca46a887530df203e40178c7718f232946d8869f03de0c8c79e825b0c8a1c8c0b782f705e615ac2f784e89beb04246d480310216354437c80f9005e370c20b8de99b7a3ccc1918d209abb35746e184451bc3257c6dd4d5d92be36ec999843f1b7935463548d3b021236a40e18c7f1b5e0184047810d02161b8c63c80bd1b7e10e421b8dbb1b7a47fca3446a98d5234ee47a8dbe9a4332946d846a99b8e1aa40848da9011e1b8c0e18c7f1b5e0184393912121aa3484694c59f1b89348663f8daf02160424017800f194a36c48f1899a8e4f111c2218d3a8d53003c354866b02891aa66e381091b52070c63f8daf00c2023c08586e301f200c40178ca51b6207bc191872704be177c6de8d21017a1be40b784e720ba1aa2690c031086a105a393c08f0dc603e4393910b0df21b4c0b784470886139c6dd90751b79329613592c904c931fe6528c7e9a330c7c1354cbf801e0512650c02f045d31fe017822c8dc71b8c6f48dc6827b04f48348e30909f0f746628ccc901b20346d346e3854200bc371826b1aa236c2371c0290542008c3718031003600bc63c939f109e23e611785af8b5e4f32427c0310052008c00d939f0dc604443f8d2c910620cea36cc1411b4d17fe017800f197e10f447a85990066017c09986d91b5e07ec6d88091055e44843d785ff0bbe4bec6de46d9826623d40f4802b001e0acc36c8091012636c46de82b703ea112c6d68d05199a08e46d58223029e43c435d915c8db30acc02f843d11ea1b62099c1bb1b5500260e386bf00be23d46678db10d76) (ReplayFast.packedGroup 6 0x37140108065001e08fc03f80db051e36fa03fcdc5047e02d46dd85a100c2371c6d582bf00fe36c20fdc04d20ad07a60308dc71b560b04952903f25361fdc6d8801d1b5a415c04880b51b76018c6e280dd01ea36cc6df82a304de091421c90ce816b02d40308dc71b7e089c4af40b59b8a01846e383df1b6636fc0108065000a16642da8daf054a08fc0fd8739223a088c0f481eb1b5a012c05a41fb80c2371c1ef8db31b8a16d46d7823f192501fe785911d0e7213a2030cdc50042019400280610b3e16746d78dbb1b7e01fc6d6804b03e602d6113803480ff3714030859d1b76167c6d7859900fe03140ff822e80ff371403085990b3a36ec6df843d11ea167c6d792a51b620abc0108dab001e01fc1e78401080636e46e0855508b6248c3c3844b0e7a45dc6d982451aa501fe04192790b0101866df80611b7637141668db3107201fc6e080611b7637141668db31b5610146dc83731b8616c448d407f80fe231c0308dbb1b8a0f6c47a844700c600846d586cb0f061e2488683b707760ddc24c849d1b7a370c6d38357089a02d436d407f80c236ec6e282cd1b6603d41ed88f5088e17f40108dab001e16f48bb807f03f636e42028dc10d961e0c88683b707760ddc24c883f1b7907ee0308dbb0bfa16f403f8dc50042003c1668db301ea45dc6d583731b86113448d407f9b8a0b3403f406180c2031c2258dbf1b7a07ec2fe80611b7e4c8418f8dab08a2370c2a8844b06b24c442fc85f715c2316c62f82070ade248c8b0431f9b5611446e18dbf0aa20c7c5458359a356159218fc44b1b7a36fc06381fb8782022494740619b8a0084032800500c207ec6d9823f048a36bc6d6804b03e600d41bc838513ed07ee0308dc50042003c07a917718e236ba030cdc50042003c0308daf264236cc07a917680c3371401080b51b5607ec6e181bf1b6e0c7c6d98c8700c2204a18fc1fb1b8636ac0df84491b8a008405a8065001e03d48bd8db11a76327a0fdcdab0fee371401080b51b5607ec6d98c8709d201860308dc50042019400287390e6a44749108223256236f40f48dad0702012c01a41fb9b8a008405a8065001e03d48bd8db11b6e0c7c17a81fa863f3c2c38d87530e2e1dd407a8005001e1c641ac8da9063e430427385031b7a110c1ba841489d3204c6db43bf854a10e41ed85a119521e0c886911d23790ef622782bb1a090d5e6d5800f037e06e46e18da9089a229c2818548869f36ac0028551229a370a164c43907a245d215ecdab087211546e18cc50aa232a2147cdbb1b5e0a9447a84351036371c22a8dc3109e3214661946683f7004c6d3413b9b8e11546e1806311ea10d40f981fb1b5a36c41518c85027509766d98c8708a6112c6e38dbd045e07cc0fd8dad1b62091412e422988a20f34113c3790702245210dc14f199107066f28dab1b7e05be6da82f10602369c3b18db6826708f41528c87000a003c35f911d00fa1eb43ab82f1028d043e11e82a5190e16642d68dbd077e3712059cda7038e31d2038cd331999004e3ea8005806200146dd80b31b52004c21a8445087e089c6e140139a7601c46d381331b6e00146dd80711b4e043c6d7816f1b860bd410d80131b8e070422a8cc30dc6043c6d780290d5241aa009c10f1b5e00146dd80711b4e017c37185a3077a1da4835910d223a326c1148db3002607ac1db8dad1b7e0f748c38ccc843705bc6e180b31b5200c406c821b0126089e1648dbc8437086c6d980c5021e36bc0388da700be1b8c00d8769223a089c6e382bf1b620a3c8be4227800a36ec37185a31936089a10dc10f1b5e00146dd80711b4e017c37182bb056e371c6d885a30122086c4cd410f821e0af40388da71b6e071c6c542bd82de370c08782bd1b620b046e380910dc60ae46d98c8700e2369c02f8db7038e1b6c3bb834f0f761c14890875501b203e4017800f1b560d7427481c70a92152c0f2813506ad0d3e0598da9000a36ec2738503101e36f2087cdbf00e2369c27f810f1b8e0d3c6f7410f816636a4088810f005e31e447c44ff9b7e34ec0598da90222043c0388da70dc603e40178c7909fe33346d581bb069e371c2d781c1046a0bc487e434f800a36ec038802f1b8a0d3c1668db289ff01c46d38d3b0dc603e401783bd02661b521dec16f1b8602cc6d48031012636f4179c44d0593140c20e416f9b6e00146dd80f900e2369c16488530dda1dbc881816f1b5e0724250805f0dc634ec88c8ccf0b6d0b260b78daf05e201c46d381c9005e08c46c5822c82df01c46d382c9000a36ec0b78dc70b4601c46d381c909421b8c07c8d3b0dd244620b7c16f1b660aec17981c1816636a4018802f0122024c6d881c11b790bce69d80711b4e07240028dbb09421b8c07c82c9223105be0388da7039200146dd84a100be1b8c07c801b190e0bcc6668dab02de371c1de91010db605443b78dc11bfa02121dec02f012236c41de8d1a82df321c0388da7039200146dd84a10dc6168c64d816e877b00146dd80711b4e03e418f8db705ea214c3a8921485e7321c0388da7039200146dd84a10dc608f4661816e8383113c1358181083905be91190f7077902ce0b782f31b8e02cc6d780711b4e070404780051b761b8c07c8029001e0aec69d84ff1a0a33346d58dbf029e10e416490fc89ff0bcc6e380711b4e070404780051b76)) (q (ReplayFast.packedGroup 6 0x31c06280bf001a33346df8dab001e053c6d78db70d52188a007cc891b7610ec21e8dc31b8e16d411440058026369c00180dd001a33346db81c71b56053c002807f1b5d00160098da7001a33340028db31b5601e48658dad102e002e0068ccd21963752002c079001a33340028243047a04cc6d681f31b5d001600180dd001a333402e80131b4e36dc0e3800b0ed244743dd86bb00f2031c05a8db9000a36bc17a862320d61eb46df859900de01c48d18dba800b01e40068ccd000a00f46d681f300060314116400580f2004c6d38db7038e0034666805d000603740058005001e012c87a40b5801a333401f810e801701e46db80131b4e000c06280910002002c6d880b51b5a07d4099810f0d7643c409e8e2d1b5d04f617a82208267000c062800d199a08f41168dae821f000c06e800d199a0014007804b00e902d603c80131b4e36dc0068ccd048602d46d782f510e102d66f58079806e36bc6df8003001a01e407b40b383e6332a03cc00d00f2333201bc0131b4e36dc0e3800301ba0034666803700ff38ac31140378026369c0068dee800731f46df80b3016a36ec01b80031b5e0a940068ccd047a321c03f8db9007e0fa48b6883b0126348203fc10f1b62026405980b51b7601ac01b80031b5e0a940068ccd047a321c02e800f06f201fc3b480931b7a112c06d82bf1b8e04cc2cc883b02770f3c82f4133800636bc69488c680ff02d46dd8133078a04cc05a8dbb089636f404983c90b3201fc6db410f9b7e02cc05a8dbb006e000c6d782a5001a333411e8c8700ba024464f929d0ed216643d786bf021e36e41bc813324ca4aac6de8dc70bbe1802099c00d199a00dc0018daf047a36fc35f810f1b7202d46dd83cf07fe04ca087c03f07d232b203fc0b3006e000c6d782a5001a333411e8c87000a003c03f906a816700dc0018daf054a321c0068ccd047a004c08780b31b6d043e12f80b51b763a646dc8dbf001a333405c80b51b7600dc0018daf086e0fa46de810f28d102d66df8037000636bc152800d199a08f464383dd0872330c653407f85ea1b62001c00305824c7c01b40039b7e01a401b82c3001a33340078dc5004209241fa80db00fe09746dd82cd1b8e04ec22a844f046a370c6de82f1190a3324250813d1c62000c3b786c500e101fe6e28037058601fc3948dba80ff16640068ccd07ea00dc1668dc708aa113c6e18dbd22de44343c188151b5500de6d980371b8901e60b78daa80e30f746564061847207ac01e8cad04161c4c3614037801a333401b8599038200dc010800f0b3e16846e38dbb05760a6201bc00d199a00dc0348daf0482019c6d3800d199a1c444114037804200346668005001e31e401b8241048e36bc6d68db522ee432c0f98303086a0bfc6998ccb1b7201846dd8f69043636aa030cdb90896248a01bc0611b8e0034666800f00fe00dc6d785bd056602d48bd8db100e202447858db7223a01e40098da7038e0bd468f872680f3003466683ef07ee36e46e08e991a3e072c6e1403780fe01846e38021001e45dc01b8dbb0d6636fc0068ccd07c600840028c7911ea01e46d690cb03e619ac6658db9059200fc3b786c5195900de21a800508a20f0c1e08dbf1b8607fc01b9065045617fa0ffc00d199a36fc1fa88f5195a1b0c36287d70f12176c22d866d0a9615342718dc080ff0034666807f038307046d741e9a17a08ba03cc00d199a0f8c01e8435000a003c90b80791b7a1aec22687651b860eec3578cc91a4501fe0308dc7001a333400782b3016a45ec6d880711e1643c435d81e91b76111c03f41e9801a33346c9800d199a01f403c803f002636e43ab837907fe0f1a05ac2b3001a333421a8d3b00fe36ec228844b1b7e370c6de83f5190a16b203fc3e3194d0186010800d199a003c15d8dbf01b623d421a8453089e11546dd8dbd1b8645bc049910d00c201fc90b803d1b5a4a8c4a38dae80ff00346668241048e36bc9518dac80c300846df800d199a113c6de84531b7645bc3b786c50eda435422a8dc3086a0fd447a80611b5e16cc03f8d95196201da03fc00d199a001463c8003007e00f46dc8dad219607cc66582f1060a2032030c00d199a00140078241044a01f4178804b9a4a36aa006c00f00ca371401080611b8e07a4006804b1b660aec30380da809736fc00681e90b3202d46dd80611b8e37140108065001e10e41ed807f0582036c22782bd1b7a1e0c1bb8882801b07a40308dc71b8a0084032800518f2031407a8db31b7e07fc6d785b3001a09146d68db5009638b40f982ff006a16bc6658387122900366e280f51b6636fc05a8dbb07b610e46d5800d1b4e0d3c113400d9b8a03d46d98dbf016a36ec1ed84391b560034113cca90f0e1cf4274400d83d236fc07a8db301ba166405a8dbb1b8a36ac63d800d04470a9c6db400d83760f6c21c806304461d943dd800d076d088e0dd83db08721cd43e982cf0596176c0ee85f52776340c1dd41ff816a36ec6e28dbf07b610e407a8db301ba031c06281e90b3200846d582f7054a088c1df41e9816a36ec6e280211b5607a46d785a103fe031406380dd01ea0bdc6d98dbf077e0a9421c83db04470d3c494946683ff02d46dd8dc503d236bc2d080611b8e00846d58065001e01fc6d982bb077a36fc06d8dbd08720f6c22a83770bb2370a03fcdaf016a) (q (ReplayFast.packedGroup 6 0x2da446c8b6d0cb60e445b186a91482173433887fb0c8e27942d682d9155202bc0518c8d089116b6119926116d108ce11985a58c062d42119c23316e216944978b6d124e1fec3e0915b0b5a2aa22d2cb5104662dc446588cd0b4a17c435745a5a7623f142a38545067a509a119ca4116a21694a17867516da26041888b03043e04d433c86610d4a2e2c67682331da919e64c08311160604d433a8b6d043e172433c86a5171633b41198ed68b4b169433ac605214916965b685a50cb62d422d2c5a511be2c0a2d2cb51162a0b8c5b6856d1f8a192435489e507222d8c369834324fe19d435887e50f161e8c4628b5b0a4e169233ac45f0ce91b4e58a82e305e22db42b68fc50c9a19242bf8aa90cc22904109821f040e17246f987bf0f961ac422e845f28b22d147b584d70b520ecc59b46b799f6249a354c6a916a11ace30291ae8d5f0e445b18601108d1aa61a28391119623348ad836b06d209f416e8b152702290435483111606260409a90510e9642946768b6d28be44b410f81cf21411aa61c8860322b609f47e2860116e2195c2c04675968a118c0388b5a8c4715148f545838b063eaa126c5cd043e0932307cfc525cd103620691a30815181e0b2850a8c070e445b184b5130118061c8851b16c517fe6f9875d2269177e17190a68bb313540a08101021a238a2dcc51702ce30ea2d8c51f1dd9082e325820a8b5f15b4782457d8c9e4bca260c4bb15990e461c884c1127a2dc2260c5b1072313044978b6d0b5e2cdc1c88b4509aa2d445b885b30afa0e341c98b690b1e195c2b5863927da4ce22bec391168a13545b8898116a213044978b6d0b5e2cdc2e583b30cae129c2be88d68723260425384c1125e2db42d78b3707222d4483e83b30f221dc452080730b9e0fea2dbc6490b8e15b42f8906119fd16ce34b84c10ac217dc5b485af166e13044978b6d0ada23bc3e28801094e42da2c1d25f0b0516be26085b316a226042698b450b5e2dc447989e50a42046435b830c8b6716bc5b885b189821584295852d0a4a2d144f28b5b125e2db432a8675130116be26084d90acd16b66f98a408b4b0ef45a245a38ca249b22bec073148113a67788456898313a430985a50ad2129c22a857d16e214cc29f860516b62d442d18b6d08c6195c5a2934b0a2613043fd87f90f1a1e843cb8fab061a4dfc2528981083e05247af45a58afa2dc4299850f0a5614b4292855f168a27945ad846116a212b43028b6d269613043fd878d0f423eac186937f287213c22d1c52b0afa2dc427488cb119a186c2b484a716a2195c29f854327622d6c8bc85150b034f4c973457d89d2219c5a8893d09aa2d1422f84d9166e129c2998b6d21661e643c6907c89ff15b42e385a489d314fc5ad851516a24ec42fb8b690c9217a42748b710fc61fec81d898089d3429429f8b5b0a2a2d449d885f716d21a5c2f486050d3e15a45b684a70cb64ddc5b884d5264e2d141d28b3723720e5c2e383b3204113067038b508943150c2a0908f06d9043e087902888f34d9c8cc427f8146148c398827e88a719a418444518c92192c5f344498bea475a221d29123e510d610f813505f9105602b848b20f604b21efcf311d96053c6a643c7882621142f043c3a17a40fa1e0c659077f191c89543bd895201d21c3d08f00150dd610982170bf2452a1b9ce031f3610847ce4359837607821abc155259d0d3e32082e905ce0e6c674431f83fe15f484690ba8607199c2a0860f0d410bde32d87970f9624ca0c4c1830312073c28242f59b0a10846c142cf84ea3b9a166d1f307890b2e599839716550b2652f82c907222992164c39714bd0afe4f18b43023225fa15ecff32151080e2fb82028567055c14990db008907be0f791d104b50abe3f986250b0501c61a18070854b040c0c24299a3e60f22147c44f23dd09c625f910e84bf17e4475425d84ba097c45682710aa23502138cf6d0482350a12fc8a9048e08ec6ab85511aa9097612e8f2d1f4215447ce425d84ba097c11c8f390aa23f2a12fcd350aa2368a12ed2e51f8d08f65ab8a39154237cc5ac4229a62e374c08492a5061d089e1cb8536844b189482042238cae2d220d7c347035d057633b815d0dde200a105c521041508864818332843717e430d420b8232490a0ffc031003e049a0f5c11913bd072e59e811913b907063af81c1098e133460b400980123844701826f1c19071e34c836683831d7c621875f09823072099c1331362268425489a882df073c9ae415985ca4e8a09ec8fb027a38cc0ac8d08827b054c0a68cee826704cc98a899c826712fc4cc410f976a0fa46c740bb8cca3c7c18540b380d202ca05cc47914f502d631f8ce880ff12b403a4079815a06aa03ac45f072e147c23a40718bf2390a037d1870c35012e1a0865123f100de32086390611004e78f9360801f04ac72d400d80ca1014772400b868a0daa004c0091f9a09cc7bf400984ee09c47ba400781da47a2002c05325e1000e00382f1006e36bc0098da7000a000c00490cb1b5a349c6634009801a003a003c005000e088c6d940079b6e000c6df80371b5e002c0098da7001a33346d5814f000a02ec05b80dd056a001c6e380750d760024485400b8006031c06280bf18fe36ac002800d199a36dc1538db31b7e05bc005400f81ee000a002c0050172004c6d3800301ba) (ReplayFast.packedGroup 6 0x23b420483651202391a413c3af01591d662e48cd081a312bc7d540c180ca01ac20488a3004e005c9308e4680cf149c928405b804a005c033805b00d2019406080d105be0844366406780ce033a0d2c8b51e5a34d411c8f3880cf019c10d83ab0bf22b3c03385f90b46209c02d8023002e04a44608e5480cf209c10d805b105e01a403380652192069472a88b50eb1209e41788271156075c0ee88bd11d61a6c1a388571db60c72475c8ab105e077445e81d704360eac2fc8827159e215c8fa88a2905f033c41788ef09b2228a46bc3411b91224621c83b490f717ec740405b80b621ec06788d711d6136444848ef863a209a475c93d11ae22421afc34b06be40ca46bd141104d23561a38296919f08cc466c5ed077d22de34394408b4b17c42d248a380d6019420548279146209a459c1bf03c1228e03380650046005c4518471025a396a451c8b3119a22bc03388cf1146130445b48a380d2019c18388a2919f134c06748cd822e233a465c48b1965231e22f8d12910b14ac700471b8e36367ca28902a8e37221438d8d9091630b8c57e48ada54a383a454cced20a1125e2978496914f18e431d84d720fd0c362908119061922663288107090a1ac2449c57703e61642446c9171107498c557488198ba09645dc487190e2064c0c88e6490e3000c0c78df690a71a443094851817e020a427c733098521360d5827d218120fe20090c68da30de420086d090770f544284833a04e40b41e8902e8e9f0cfc19941c188264d4a099c1c102651bd60e18f3d06461d3c37a816c90471914167c46d08d600d213ac275059e37442168ef2887b10f422d481f890a416240dc91316ea165240bc051042d203e28d936c8443088419d480d889e105a3ffc0991d3d1cde04787368fef0cf419947d5a29a0c3a3e9c0a10e211ef63de89c90b8a27123dec5c90ba628723dbc5230a3e27ea3d9d01128b63ef225ac9a3181212d44cb476d8bf61db4933839a8997268c4d48bf90996310a3d7c877109a235424847ad95ae2bac2f78c668f4707fc77743c788c6059c1e34557850e186a17bc2f70f66155a3c3c5c70ada33fa3bbc6690b8714fc35242cd859a170a194c3291e0e0be23bac6a50f7214cca16476f8ede2cd42eb8a3e8abb17442f8855c8ee719542e686728ab31ed40ee93df0ab11dbe2e68ec28edb1db42c7412f8062007c097476da482083c2cb41cb839625e23b1c98313ce04645a3432986960ca23afce6919ce092472c475d9cd21d668988eba8eaf192c58d4183906642440c1475583b644da3a9c64b14691d464f985210a3227d239cc64105d24e3239acb5f13c2076c59142b185620ab47d2473193e2077450047299cfa1412393c6410c7a190c94f93a68e47062428546af83721aba2d8c5f10b6108a6174822886af06e41ab46cb81da1b2a38ec51311311c6e1ed8880898717bc26146e18a2a22c2073c0e70dc11c6629294488ddb00bc37641758afe05d2319c0d528010a6631982988b17037c2c541ad85b206b238bc49925711c4e0c789188dd717e437547118a4e48fa0c5c1cd03151bfe032935a8c5f192c31746fb8bd64d62376c01b245111f628f847c8dd70d0c97746e98bd64b7a371c33d21251b662a3933e8af70b9c2bd46d58ba22a3a1c1c37907061252369c64716b905be281816e8d6301543ac46af81c222321f0c05306f60ea2087c10f176a0f841ec83d31b09043e08786af07da0f946c646afa03a0fcc6c0410f821e407a14cc6390c820a62300c125024615e22c1c56d0b8a12b42c145a58a360e5c25f8e668abb191c3f9910f0f86187c47744738b8a3042119c20b16e208cc23985f725fd11ce119820b16e2219c9a642338c02082c5b88b510cae0e445b184b308e608cc59387b70a66157458a8ea304662c9c1a592128abb0e445b18233164e082c5b8847316a212cc32b87b70a6619c440187b90aba495c5ad87fb0f1a1bfc0508e7113ca1a9431d90890a0a0594293922b28aa2d12239c233164e0e4436a8b62884b117431f93e908e90fe63b983f884171694326839116c6146c3578b45084a116459b8b5108be24f4239820b0da62da41cb883d255a1ac45ad46d387222d8c4c0851b0b4a08cc593926105864fc41aa447387222d8c1198b27084a26040ee8b510d5e2d1428d85a50bd210ac36c44258d5e2d141c88b630a3616941198b27084a27940ed855d0f6a1e344c08b5102323c62212c6af168a1b4c23985e907222d8c28d85a504662c9c4c08b5103ba109436cd1051f5511ce3578b450c960e445b1851b0b4a08cc59384730dab07744c046d38c9a0e449d886b19f8a18ae294862a884b0e445b1851b0b4a193421286b124922d6a358c5290bd2412c9e946af96a208cc593839116c61abc4f281db0a361694330867b166e3f6c3d98a4127e216943a590a516da17f41d985cf05ed1abe4c085a50cf22cdc1c88b630a3608cc59381dd1fb61ef43b08a41226a2aa4354c5f91d0119e626b893c8bbf0d2c2ef420b872208cc4c08b2716c627940ed85a509ae2d445a2812b08be046464b820a8c07175432f83b30ada087c2d4415d826a0572224c22f254615dc2c8423384662da49b2823316d223645b686a913ca0e445b18b510b5a11245b888df20a229044c08b0328be33b40ec821f026a3ab22d6c2dd24c111265a886030466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cca4ccd2d909961f8c3fd8b3920762cb24cbc2bd094e13da4c6c16715d1241e29f8906930f1efc3ec93b2930314ac10a49478a46146c50049339c36402c2168ffa9253081c599487790ee1a920a9c973125224cc0a981511a5e34ac20f8d30926724cc0a78d871b36107c6cb49339ea23d747ac4929925224cc6858d11083e343a499c15b1d5e090c75549299dee3bac20f8ef49237246c4948421083e384a494cff7085a385a060c0c119be107c2168cdc9237386480384271ff1246686089158a861a9224bc38d092d242e59c897309762cb2481cc0f132212ec5f948fb8996303c5f98bfd0cae145497348f99806263425d8bee91df11947e142cd8a2239020e0c63f0c860b320cdcb2b0336070447790a528261f34a1783110e96517c599812b1466275c4b98af5166a172408c821f1cf523d62a188a506d51f36439833d0f9a456c6ac48ef8382066c3a5942f063219a41728dd311e208a495287d491d7151435348a585ba229212dc25b0cd24c5c47882290a860612452c4fd10fe26aa16bc2d70d49096e29f825a8eb3195c1df4451a7e244da0cdc19b16550b2e07980ae8337066c9e1845109962ccc2f887f30f861e3c51982cb0e962292165c2cb0eb122662f684130ae248da00bc01711311ffe00b87fe9047005c41142cf802e0b3a358c0170d611db600b876c8e73005c39c4601802e1802250c01709410d3e00b834e8af3005c2bc4387802e0e1a002c0170009230600b8cca917b005c5e142d1802e0b4245ac01723f522be00b92409157005c615487f802e44b2435c0171dc920be00b8f828f9b005ca1347b7802e48ea395c017273d1c0600b93a48cff005c395439b802e0e6a2b0c01722f5148600b917889fb005c847447b802e416a06dc01701b500d600b803488e7005c81a43398bf2219a16bd3c90d45066e3e681c103360ce40958b33074a17c43db8521072e0b5c478874b0a7e4edc23987011d1e117c2b084fd08f50b5e3db85210cc2132c33f84a705ad1f360e0819b0672275a380cbff112a30422c1c7cd1e0913f692f87588673193459993370579066e0e0819b17962f4419c89f10a4217c41cb8bc510fe160c3c58bcd0f3e199c302892f086214cc5e386e1179d0ce65e888a317aa17c41cb8bc50672160c15e8bcd0d22219a15ec3af02e9066e4b9819b0a5a13842b4419b966617c428f8451099620443f987010f261ff415e84fd140e04640eb847b03361174230816528c2300a15ec51f098e0e5c15e47b7823225ca2d2c1d706c515865318a6888e72fdc44a8bee83832cac22881c10ac21edc59988ab10d61694457882f17ee29845fa839708e522be26e9192905f17c441745a597e2117c60385eb0b4922ae33085c28fc314fca3087e10a111ede3db8b2a905f12a422f84cb268d1ede0e084511666228c59885f10a32132c3f9878f077a2cb2310c4a9255916961cb84cb266e4ab22b0c1c10b4a2f9c2f8882f0f6e1584310482f8be2228c9e1862197ca2fb4265884717c1158629285608b4b11444178b330a3e12f416585f109961fcc956878f0c424b9c2d248a5980a0ef45fa482f966617c428f81c10a7e24bc41748a38a7e23ca43fc07f178921ae29085191401158629f84e10ac1213e956862125cd169660483bd17f114de28f83970b4a187c31088a50a6d1e962d890ec8cdf4f642dc45e79a361a8a277c4ef19e10e2e2b8838a8b3737cc10382c709df213c3e441c183822caa1c5c2e30cba1f948f687dd27cd07060e08b3307162cba239c5c91edd0e2e1cb85f110d50c9617186590fc907b62e985c514cd070622884cb03822ff45f18c030be2147c3f9878f00fe2fba0e0c1ed08a2145443f85f103822fac5f684130ade43fc12c8ac1114617e44338be8838311440e0892f0a6611841cb85f10a2a132c19284130cde13bc3d288670fbe17e42088aca864b30541c5883c8383114423084cb0bce11cc60a859b182501d62b7841308c20e5c28a81c100ea18bc3c883252551166e2b784130be2145487f88210ab60c942cd904488e717c4265866f08e5179e23083970be2145426588ab082615bc6f68917111a14cc3df87c50bfa1a843cf87d90ca64f442f383250fd922ae2658ff118212236209888c9147132c836487f8a2a07b422884cb17ce303c2308c0d0bda104c2ad90490a6624bc60586550ae2467443f41ed974e2eac5d18b9f072e17c40f6883c912b104c28a839708c224f4253838f0f221e2c3ef879f155e500c277466f8ade104c23083970a3e4ab47b7855b21a219bc8ce486ba66e20f242bc655077d20be59c8b2b166a0b2c5998583165902c605888dd009e1252367c3412129092e2e6824a89fb2fb41cb8c0e89971a1411944b58a4e135410a44318a7e1a8217ac22724be01d2148c4b50995096e35286310c761a9c19e8e972616149427e8504842b14fc2b141ed974212b45cf415d89c64952094c687208d010e021827303da0294367825a819f352c0a040c185ea3362035c52b09c1019625d815c802f005c435405b8be222da00bc017115d009619e843080473b340a78d4e802f033c02d915b002e009403288a30abe008c108932b004f18e4352402380ca14ac2968291002e009c1d68025042a008c09488c1112a39ac7378069885a000a032c05b00d601a40328027002e009410880c11146) (ReplayFast.packedGroup 6 0x216633782e5067a2e74478466f90b200843374859a2b61d2c8d785fd10b21ea436a917327760536344814c90b317142e9879b149e2a4c4b18a2704b240ec91793b29093205c3d486d51426211a40bd43327761e6a36ac6d515111ee64b085cd13651ebe3d78b670b9a28f23d7c5c526e51ea653c85cd18891e8e2e285d30be6289a1d8c28b089a1d1a18fc31f07611e6e33685c512b11b562e68c5a833350cc5af4173868a14a40b9819883db1b540f686d511f629923a7c06713160a2a0ccc8e903311d1e23285270e071c8c081850a8d6f0b7430d469186420da2346c51f0a46145450445d7a62e05fc6eb45d18bae174451e46298cda138a303ca130ba6203a2ffc4fd0c35176601085b98a42086a2d9c82b08f5166e348861a80eb195c03a4585896e133c4ad453d852e205c14d44e99bba1242263d1730fc512c6358849488ff25345eb899e88f311e44ba84bb167511e625684c712ed104678f8dce85231194148438b91e211548d7427f8bea09fa192c2e511e20c3c2a18f1f02820cec01792cc842b149410a430b85ca0d046b48f1f061d0b4622a82d08523194423c414d8d0a2ef2069c5eb0b09022e045814d11be034a0cdc7a32665034e0cd808b029a198432880d30522149c01242918cc20dac105c6a505ae073c8ad86e281a7066c045814d04160a4451980d3042621843308623072213f433a852708ca1944a2c81830d9a142c48e8eee8523034c04593b71666084c185415388c647b2069c08b03360534038834304164edc2fc85a30ca2034c16c866105221bac0d6885f0c6609ac3a6802f1cc211fc0a181528523066c045814d041617e41a185a310ce01c45998b090c9217c41c593b70ca2034c28788fd1bbe050c1488af5165a2cbc4b984b11319082e0a6819b0d52082c192827c8417066c328808b0cc21aa4109841108ca0e440a28a9b08a214f4519820715ea082c5848b2d09d225ca29ec19b0ca2022c33086a908221194228821315360e440a28ba714ca2dec4c88c0d17e624a4274c13504b23afa228d29f04d110460cd86a90116084c2088b3282a7054c5194411a76e1aa4185c8a9153628cc57a8b2d165e25cc1198207026a104c762414d811619840cd814d17161144478874b082214f4274856305ca1984328942308ca4d8c8468141061e115c185456385ca07440e787f1061d13a617286610ca213542a190550bb20c3c27487f08a7b0dac13e441185ca17e4354833f0e9e4b2472192a5081f47341874291852227fa0a6c14d081e2ccc3a58b190ac628cc208853d0b922cd229eca9b040e0b1c2778c110a7a26522b1cba514922acc4c28ba90a7b07742ff4451a83e022a208cac7180a166c603440f83360dac045438b899630145fd8b7917e2301c28a841308c60e2a0a6c19b01161aa4599814d13ae2c6459881db0c92132c25885f108a10e462a39050829b12d459786a913ae0534584436b8cc233920a6c167096a148c29584d50d522c6459689730ac6118c0eb85330a861ebc27885d9276e08cc3d484130e063c84754814d10910cae19e866911e20cac8d7408b81162ce2195c3311ba5022e346808b0336266c3a583251666240c4a384cb0c8e1fcc3fe930916690c96439833d0ca214ac34e8325114a426a192c33d0a861a9c900836a8523280c4f48a0513fa252c4de8413026a087c768408b966617c459986470d1a132c192808b11e21d2c299841113ae2cc428e88110fc61ee43fd82912172249c4c9408b81160c9459986470d1a066c26583910a7a2c24598851d1016445c57a82e315362cbc2328527046615bc12c90ff0656103c303453d833601c459743918d1a022c599819b07222bd454d8233259628ca1c8c0710d5227fa045c3251666191c34684cb16120e4447891af0a6617f48ad808b02ce16e4314862d0a7a4adc119453d8c5213cc564408b8d1a456c8d785fd099610444e68a01140a14440454411a35e066c328852f068a480400543918a2a2ccc1928b090722104432c84cb05224b9a208c4e70c8e132c556879b10162df43ec841087231a34599819b0ca2034c2878af50cb20e4426581ed077d0e463029234864b2ccc3468b09064a0e4447889070cdd0e460cd853d15ea0b8c1c88747165d14f6328852b01a62a6a192cb09064a066c328868d0a56034c599853d0cde216444d89050b662432337c8f10a8619a4a1a88f509fa469a29ecb0916660c9457a853d13ae19bc2318b2c8cdf191c265866f05c6191c265890b0d6e2cd23a3c25908ca14fca30871102ca103c1958747244d1ade2b686b6908b09648a145b382ce118c422432583361944346852b01a62ccc4518749132e2c2432384cb165a2a6c59785b315ea118c208856f064a1f724cbc345258a23d447847498ca2513a27ac41308c6059c3a484f492071aa413e468d8d1a25ca47dc5cd181523e629f87d28d1b1a342918998908b2114208468d8d1a1b1c4cc48ef84b24eca3cdcb790a222dda346c99913ae066c328868d0f3623bc15e851511f11e6e59c890b0f36066c32883af206e2c243fd87f90e8a1cfc58c85df20662b0c12c8bf68f371a340cd8651132e2bd459c819b0ca20ebc54d8b0911e614fc3cd825911f61fec81d851517dd23ee3ed93b30bfa46ba346c9030d1a228c47d49a189c63d124cec1dd227526664cc899b8be2)) (q (ReplayFast.packedGroup 6 0x9f4258874322e607b212fc0c304be002c0e785c083db06649dd869083b717443a5800f110a194430384a10e9607b48b980750cda0c6c0ed8caf1091128600785d1110a17443a5800f0c4e066425084b30d231e6c3d446278ca2181e2fb944d073e4f94320863927ae502ca0744a18e9601d433684a1063250ba2e0c6110d4d12863a1860722e64a2c4f841f78d0e1a1462985c518a9003e33785f70ba2213c30993e50c9e1d2c03a866d1df2003c938895909ee23cc18d8691094e1a7c29f893f03ee4f5c476838d234621a46b78a310b82189c3fd8a4b0f1a0d2c4ad8a4483ef17dc32781f71332502c4a5400f80ea1744427866f0bee186c25090e527ca1d2c348840d028a19b418d84a70dbe50c416f80f3001e22743b744a18942213a313c0750f5e42a43fd878d13d24b9c2e6862727a9213e3a5866f109e249c03a89470f5e193c2fb9271140227a2176c2ed02f60cea427c66f141627f43a589c724c203cc42749c793fa1d2c50580af109f251c3b7c0750e961ebc85487fb0cde17dc9f2866d26be0c544e385cd109e4b9c3b78cc1084e320a4e3c5810d0a320c4e380a3145111b6236854702fa14324fec66f0c9e17dc4fe9271249e14a449f850f00ea1d2c3d789470b0127f6010866f0bee16b432789fd0dc624d4298817f09f621fc35349fd941601d43a587af128e27f4500c5cd0b0227fe344868514a127f650580750f5e27a64f4884f25cd279628f85151841256601088f5868a23d447947438d121a143a189e88d23008430d86df21ca3412250c0750cda0c6401084a10d211ebe32a89e4896317dc010852f289a0e7c258863f12b222ba1cdc39b19d119be3a587ae83db07b433749fb971e12fc5c049f78a36147c59f49f58a36147c5bf436786320d9a4f9c51f0a4627624f5c51f0a4627aa4f8c075145a174c57f484585c621124f4c6890d0a2efa4f2c6570cb22e12427c5f50bda2bb23b7c78d0c8e1f8c4278685185d17462e8876e90d32a4c5238a27149e21a452d44318a4a10c24e6c20527ad10c631c84308ba323642e8488b8e8e49523fac5f50bda2b222e8c5d10fe9095e12b888b1a0236024e2cd6d1ae20f8c7fe45d191b217424e1c893042124662e18918909f11d442749bd8256000a313c9bd08eb189c23a49bd909e3eac51185ef14f92616292872290d3096443448fb8af216ea03ac8fb00ea26f44c249bf8a362c824dec39f0bee236430993d727ee257ca07489b8c9e163444d47298d121a1455c41599e3e056418744318c7e14fc394843093570d1c2be45c18b8226ac85449af8cae26ae32a8b4e933f257c8dd86a09333487c862821108de07e24cbc6690faa23c24cac6571675264e02880550369264606a80ce925315cc970837926a123ee03a8991125223ec32786690b1a00841a7864512c223643528993021a45324c9d29b061d23ee33486a5125201d44c8805911b223ec9e782110bee25444c986130c1617624c9c66d063a3182494c0750bee184c3058961004223643368ce90c8215dc4a8898d125233a247dc8d90bee19a432788f1249a07e44a8899311f6456c86249938c821f548ad921e93232584010807511b217dc336932b0c8215dc4a893e5125226364b086690b5a23c406d898b83a20c3a4c2c07511b21dba494c31d1251076e44385cd03b5258e2fa85ed157d258630691ae92bb14b4842495b871e257453a851f01a1252e2fb861b00360e84a06894a902f11542b244b180360e8c40b93f70c9e00842c7863f0c7212c24acc1231bb10ade13282b721bd243e482890e924f146c28f892692a308bc81f937a8dff1bfc1cd8408929717dc01085971f920e6a4a3c947121a12cc4934947897e12b462085cd14ed24a62bb822f006d249e61485cd14dd243660c85cd14d9241e2f68232920b257c30941db92a2075c0ed89ae91f717dc474cce92386164244dc4810c89216699980a0902f00842cb8591074622ba36ac6410da91ef66b98e8902aa3d123dcd38526ae165a3d1d03f2546185215fc12b1d123d1415f85cd110d1b560fb859088af0ae422b454fa11a041a16ac669122907b62e28b2482e317c476740758e96191c03a88f1235e14cc29f85fd02e21ea40f685cd18ca459462841ed9522459454141718b8a174c3cd8a93150a14542b789be80eb01d43a581710c8e216433488f1235e14cc22a85630bb209f40f687b90daa19bc0ee854f0b9a319457382d51431153e5488a2513860b5634285ef226d07b633686470b8a174ca1987a30f7a0b545498685226d01d63a581ed102e01d444d85cd1776319434485ed110a31142a78c2c913707b45268a910d1217b444287a90a9e29c203ac74b102e07b433685c50ba62a4c4b1889b0f7a23cc27b853f110a129c03a489b8c8e2f5c3fd903b0f35205e3a588170daa23a42e68bbb11363192474c74b149a2a4444dc6890bda4eec3d448178e9617142e98a4f15261a242f5881680eb24fc2e285d30f36293c5498a8500ea29ca42cc8590b8a174ca1984cd12c521663dc84cd0da919be5ee85cd14b10b5633685c50ba61ef40ed8a5a82e319bc98b8dd30e9600840f6889b05aa2164479817108aa0e1a16ad15b0c26186434b82d505ba099400e803320ae22142b283ad2376102244dc66f22b609f442cc859235e19bc305915b262e008427e859b0655) (ReplayFast.packedGroup 6 0x3a2c96181ed263a0b7c9af80f3049740242108e1a83db402c2fb861b04e20a1c144876d1202386c01885250842106c804407f80c2003c336831b1e8e11b4030800f00ca07b4336831b1e8e221c342824b00fe51149e9875084971a142e285ed0ea107b6336831b1e8e221c806827103da11b403f41eda88a137a03fc66d063623f443a8b2480c301942fb864f0cb219b418d800f0ce21fec40087f90e8a1c7c3e8873f00fe4e5418b8061243e092c94281ed0d2217dc30d91870286396a0f6c06511b207b2125c2050c9e17dc9ca86590cda0c6c00784b1086a176446c84c11242092c58944b1a60a19b418d8a3112e22c1c54c85d904b24e1458c80731ab501863368065001e0c6c03f864f0bee4e5418b806119d6196433887f90e7e20043e8871f0ff61d140f684b109820b1c490869116122c4c039824c898313044b48ab70bbe2b62260c571043e0be42d48ab307662ad2258c07f00ca193c2fb9395001e0c5c67581ed0cb219c43fd8745086b28844908a2e83db003c32c86710ff21cfc3fd8745146225c458381ed164a0b8c21a406199d617dc309861b1df2474c36b806101e63b4a18bc64f075d01fe00786590ce21fec3a280650bee193c336831b096249c42d1807f09821a4429b85f70c9e49c400786590ce21fec3a2866d063617640f684e3062d1766982800f288a3f4447e88750e0d01fe336831b0a6e01942e2866d19d6168c2fb864f096249c418d85d91f16130403f8ef91f71176603285c50c5114de00785368b47003c34285ed137e3f8229bc66d0bb113065178957133a28ea258c06510f6003c336831b0bb109c6675826d00c2499c11840d38a5e240203fc239046e35cc41c8fdc80c315fc1e7900d27ae3e347de90d31aea018480540658cb2003c32386710ff601943b7806500fe034c5a0800f0cb219c43fc87970e7e2d344be872b08be04d42528533014239c45ab93ef11e62d7a069c06500fe003c32c86710ff21cfc3fe8647169a1cac25891730e4e09f2032c00f00fe034c032800f0bd61a144f98fe080cb196433887fb0f82245c1c68cf10bd61a1432882710a5613049c1882d1fc2145c29b806506c7255c103896480cb196433888050ec2075c03283628a6f2a7c61f8a3680cb196433888030dde04d40328161022a090c0338a388983196433887fb0ff21cfc323830d97ae14da138c66d063611b47a340d380fe003c32c86710ff21cfc3fd8745061a130413880d302ea168a069c67110020d1c2fc83af0756448c06942718cb2003c33887fb098217ac342866d09be0c5c4bd827112e913063a38b3a862f19b418d84c10cde49dc89391f6861b003c32c86710ff601fc3fc873f0e8a0c3418b81750e32168e34885df152e30fc5174317868e17e42d1430d801e01fc32c86710ff61f0467888050ec21fe439f87450d5205d438c90970d22177c0ee8a97226a28ba03fcb23001e196433887fb00fe2c743c6831713aa25c41868b1a862f003c3de86590ce22c7440087d1062e2c6451886030e962c923dec07f26de003c2f587ab8d0a3f8203fc00f0cb219c43fd87c100fe2c8c67887a99462081c54c407f8cb21ea459185f9068e003c33887fb0f1a168c58e807f16351ea6591800f0cb21a142f589bf077d1d4632c8751221d1e6e5cd825915751dbe5eb89e08e9f4dac3f14747801e16c23a1c66f28d61302337c4c1224e1ef2236d1830cdd0c5e336831708da25c2395c97d0bbe2c42393c8f9116e2d5a38cc17503d91bb61d98fd68a6f276c4ea89490bbe274a21ec4bf0a6d03be077843c8b8718dc39342258c3a0892166c4b30599146631e85c286fb0df440f41c380621bb20b4c1c302d11126342923881770c4405d42af8c920aba138c51904e10036026800c838b07143d542b985721122112c68b044903ae0758cda800f06fc00341e381d6078a12ac51504a9179628a85e483e30ab40f846fb8a3e1bea348c965124225ba337d0ab13bd0ec680c8d7f07ae4052098c747082e035c09883b08c4f035c3a7460f8a2e0f02303c4a70ad204ca2ecc4df201917462918515141d15862b0833288db134c0cc84c086430d040da41f78a3628ea0b9c0c302e506660a1912708d2238a0bdc4d3241e1c644458399082d003e0bd800f0bf23a04190817b001e17e42e893e503324fdc1cf85c5079a503a0ccc5d102f6003c2fc832127ca17640fb81990c0d07de2a18e7883330c8400785f902f611b4328833f247a168c721850f0d2207dc0cc460788da1d0c42441f783ee211a2e2c39f27ad17060c88808896319442fc9395120511fe3958b9c88db17c42f68a910b9a31920bdc00f0bf24f940bd85d1001e0084337876d0062193c19085f90cda0ebc2ec80c309be243a190c339001d0afe0e886a484c3196432a8b9282f7003c0bd80c3018e17620bdc00f0bf24f9400785f90ba2008443384b10cde193c3b6801b00620f3420b846d22b60afc2a190570ace1024253838d06421a74287817b00ea1ebc32390a90ff61fe43c6873f268611fc4868a350c1e17341308bad0bbe2e02190c54306410afe00785f910ce01d43368947062a137c15f42618bda29742e68bde82f70cfc018801b11561c04130817b01b512c62fc80210a4222f2250d3890a9107b61198b1d16162a7c4908af883b717144d2400f801e1d2c2e8888503b6))) (q (q (ReplayFast.packedGroup 6 0x1714295806102420d0c2be4121824220e46758121049a19b46f2831911d90936090852b00c2003c32785f7059628844db80a323ca386a090cceb00c2003c3368319049a23740908e1a849b14ac030866d06320dbc480859d049a164c118915f053235845198a21147e26dc51b80a3076638521b7d357123a09341b7486f83fe04c2434cb3509922d8242ac69b053d11d623a87e2909f148c104440f881e4b22424d2a50665211e2f885f5144920ce3348832908b095c204808a8013032404c80bf019603346ce9057001120ee45788228013008404a80088bcb09642f2483788262eda004c0090d9a4f6a419c13f061d207e8719187053520664e480a31455202627e920111d520164c38cf084f717e413d47418a362a0217cc7e30e820be2377c6ef1fc117960b385e48ff349cc93785ae8ddf1bbc1df47ef8c3e195413085df040e2ac20b0c46508620582254c45f09521bea2c1c5c90ade512c2c147e1843e511a3dec7bd170e196c5cc47bd8cba197c62447a5843e04d476447719e5a3b1c0a78d448edf17bc422439b915e0e6a31ac51d06c1189e31a840c833f189c0cf89848ebb19248b5475199c6285400145878b0e3cac2b68c68863721bc6b34235863608d23a3c69f0e211d16344868517811d0e36b86a28e5f33b43524187830e1cae0e786a48e4f1514282471f8292342a38dc65513651c6632b865518891c3630f85de8ddf195432c89fa8bcf179c37781dd142d1c1e3248ff0854b0cd435582a48ddf26242f389f88d570354132833284eb147c9a440c18b6203040a582748b3f053c77143f787ee167c67e4691a52e184a1d8c3b10d2235dc1f190128d230fbc1ea8d788cdf1e4c1de462789ca51943138eee864f0c9c167850687a719bc41b83d3204a0f64810466f8cde20ca316cad30c5919be41d902307b6407a1e9c3e507a640aa316c5f515a118a6450825911ed183e283850d0d2e1aaa2f3c1d903ae2f6a2efc64925d517763438689176d11de23b891f127612a449545d99aea3d1c0a78ee08b6b1d3414a45a5a3121fa2292cf5f07ba3d5a1fbc75d02aa35921f8c5a50a4a0fdc1f583f11b0916c6491892d1d1d169629285a507da0f946cf45a59b120fcc81245258a4a16941f383e91b4116966cd83ef205d168e20c93f923d5167e8988d148b3b17dc2bb85948a6f14dc6a642739d7a3b241398dca8af315e42cf85a1200915e67d9859d1f7d14de7d983dd1f6d1496813902307ea361a28cc5b5252d0a0614093e289df09cc66b44e1910633c20f2c0e503c9095e12b871a824304847a344c1938a35d480583dd200512ee8dc9297265912de2098a868967081c27744b18a4a1f8221ac5290af90ff699d8672832f148c0cb43fb88ca01fc1bd850a878349f42bc88b486c3195c259910e8697107c2168e2686370b0435142af8ce61fec3fe87c1055d0c5e34483c0861b12b43d2429d8132025414e42fb8bf24b4a145c51b077d09ee2ee85211d66036a138c63d0bcd093634d8699127107b695e870c832f14544ee41618cce057e28c864482a31a1432392f480ff1194916828a80c308cc030807f12d90186030807f09762be205ac685077d01fe03f847900c101fe05a807f02be196403084a7001e191c33987fd03da0e7c907897927a622da05ac07f02be0184007917312fa196433987fd094e191c949838d116e483c4bc407f80c2133c336890b00c2057c25d84cd00fe065c007815102c2129c1cf80b524d5058632c8685094e003c56a89a3176617bc1cf827d077e483c5068517186901fe03084cf0cda242c0078061094e058425d86590ce61fec0af86850c8e45cc73c853300fe1f8c28a853f186d01fe32c8647252601fc1c6862d241e41245a4419780c212ec58e415f82be065c32c800f0c8e19cc25887fa83db25cc25b8976832f01840cb84bb209d065e0b08061099e12ec0af84a70cda065c48585fb10a9065e00786590d0a2d342f59293071a483c4ed860f169105869d4806082bf0184354847882a3196433987f90e7e0b8c1a582fb02a20d8203fc6730ff61a14323856f25261fbc1c6807e80c308cc030896d001e057c0308161032e07b433b88050ec22a5416385a513a107b600786770ff6191c5eb89b8832f058403085ed0d0a003c7f081970a3e2bda0cbc00f032e193c2fb927115e619dc40087710ff61cbc5168a9515e20b1c12c84c304f6081446c85c515f22c0457a83b300e60fec21683fc832f19dc3fd87c1145a20646788afe82c301840b0800f0cee1fec3238bd713a105862f6806102c2003c18b887b13ea1eaa0b0c061001e1aa457f86770ff616c457b415f80c22bca03fc45d1db90196752891d036901860308065001e196433887fb0c8e01fc0f6827102be12c400786590ce21fec0b088010e3e191c5eb89cb13ae0b1c039824d11b2278a0b0c7450d0a288421a89b70bde33dc1e08a350a2e23e451c415f84e228c454c8b190bde25c403989d50cb219c440186ef0d0a2c7409a815f02c2065c7f0427183da196433887fb0cda0c6c3238271061a12c65eb8948861b196433887fb0c8e2f5c33684e10e86276a138c5f70c9e196433887f90e7e1fec323852b247a0c320f6c66d063607b423689a083db19b418d866d09c62c743a1897080ff018403285f70cda0c6c007807f10aa186c80586df0256) (ReplayFast.packedGroup 6 0x192c5a045df83e61e8a0b8c64902e1175e3a5881a870728e41038aa083ff07fc1c145d1819e42340a040bb85ca02ec98b45afa172287a295cae512d607644e7449789aa42c21cac395092d0fe61c983f90f0d09d622f82748a470e9412b44ffa3fa0cca24bc3b30cb63eac6bd87910a661f4424b86a089eb117c32d862e89c319a470744cd8c92435a24bc5fd09fd11e617283c0861341cc184443da5da08ca218c2510dd10b4660f86a505a21a8a1fdc6b1078f00cc8d043618cda0cc416c888b02c10cc62bf832f8426034a186d2350425058600781610a4617c40af82050e19058600789d10cb217c4186815f040a08940b0832ba6d60efa0b0c65102be081488f870d13c605840cb430d93b20c344ed415f920e057c01b832f14260cac03a8b4d16be132c1b0432f82be00dc9b4803702be0cac03a8907169a195c1df86870eee2d5a0afc32f06560f1c9b585150cd217c403a815f044646bc2e883310ce617f42b7842326790f1e2f8832b00ea08cc34283bf0e9626ba197c9f3065617c403a82af04661a1419743318ba2088c949432f877e0e5c4ca415f8ca21194218815e8657034c03042af8c8e0abc30f861d1e010c9e34485de862f147c291894c861717242d742718a520c9a100c20104e10a2e29383fa80ff149c03f426785d220ca130c8a70cf5066e226819a84b70cbc198424d8c160e1a0fbc32b262d072e334830a838f06340e5417b85ce1ce2006c399001905ce8c290770355054e22b830e8013006400440d3a2b600dc007817b01a60e2c8d788f10f9a17f435982f1049a0634336835b0dae054c20c8173038e0e1c12f81cf03a21d2409984df1df640f4791901b1fb203fc1569148838f225c11988c3062d05ce49f803722e607dc28d8fe1077e133438d4153868a05cc2948387257a223a069c00f02f619b406982d91115034e1268037001e05ec069860504b6071c13e893f22e64dd40a9425b81a600dc007817b049a09f4306826722e61814305814d04c2071c20c825a838f09f4430860b068a19b40b981c684b70a2c0fbd09715be313462e88811ee5034e01b800f02f609340694153801e13d40fb83c681a709f400a9173001e19b4445874b0d461a9c31886530a66096c49f843d01a64dd449f8647046615bc47f8a97152a2a7c55082e302a510f68b9931b092d096e1a281730a522022126c00f02f608a696288f4838f0c643db417ba2b600dc0bd81c7049a1acc8b9822904b6203c4ff83c790ae28fa12dd1730d664dac7e2843d10ae2a9a114c6b311e219a419e82e5262e158c11488490bae0612126c1c70eee46bc2fe817b0cda00dc12d9173046615bc1268317105a081c51b8a39078e28ba18bc80509c209642098b0c849b272c54f8aa1078e2a5a0e3c03702f609340e3936b08f2211c5178317145910f6103870c838f45cc1198685038e28ec4db8635146d071e33682330dc605943a587af087a071c47f8aa3153e2e0c550443d91fe2a8c21e8a9c89eb13d430e86590fdd09363a5817b08f219b451f856d145a19641268a2f144200dc42380150a56079c11985fd0ce209649434479a75e11e2295c6a706cf15042a184fd287a0d9a23cc17b0a5608ca0f3c4a703ce11e2295c6470ce623fc3fd8bd7139513d61df870d0d12081c54b424d8cda096a0bdc03702f613d43598a1322e61c6412644f5806e05ec509874b22e60984126449784c2314c1df41c78ca221cc19e817f0a4e390c4048319038d05ee01b866d04b605ec8d788f10eee17f42998496895b118c12a4497954a27841198b110bca2d5a0bdc74b0cda00dc12d8aa526d227841198aff162209641718497169a13d40bd8b56892f00dc336825b16222bfc171823316ce15c4130814d16822d3432384ad118d096e19e874b04b60c641b4419f894e125a0bdc52b08ca05ec437819f08a11c36112870d077d222e1a2836691074a4485f4509812e026c2844877868a425221ac347086900de67580368ddf03d42064071a0de1ffa01bc0710dde19b418e803682a7104c0a948758cae195449248698a4249820c0c52703020fea40dc669067e22b493a44758c8e11d43fd86710c3a4f1a23ac78d08e91eae3448685175d1d063fa83be8ddf33ac038838b11e219a42fb932b0b5a3f244b0864112a20c3c0e886e6806f17dc9958fc912a200da319c3a300691676083881a8b27265c320932a88a321bc03341c18cd620c413386d708a203640e0430798464534183436f8c7621da166c63304cd034e3a083be80e301c4030834501a601848ad800f19d601c40308345059a27dc9e982330d0a1bba166c5f70c9e2b3a118c685119901c60308071059a1baa038c071046227cc67593bf001e2a742fa824c859b16b490d93d6846308c4030836f097e0b3457e436f846208cc2f6807113d60dba118c90704610dbe007829e8463003c030807119d63f24118836f0b2627cc14f459399d6003c25f89df14762d842d693d7043e486c3758e0901462a8a1b7c061059b17dc30d932b0c7221f448a88a480e31714038429f8f5608ca090c0f5053d01c61b780610cda01c437581ad05b23a94a3783191ac101c6090836f00c2003c51d8a3308b201c451c82cd146d0dbe090836f27a633ac00788690caa4dac126436f8c8e04849e9800f0cee1fec9b584cb0fc5093626583be8243)) (q (ReplayFast.packedGroup 6 0xe047d9844511a64a9a085c323011e14e437a40ff9f5e098c1368283050a3ea41b68d6106ba078c52a853514a503e61ef810b028103be202891c81cf10841bd8fb481bb06f47d740b7883e3ed2003c0b71f7203746a680071c0a3cc40ad80f31f5212147de88e501ce1b0c39e8446800f3cc406e8d4d007202dc7dc8007090a3edc2aa83b902b61b0438586af1e2a017c7d8842103bd03767db80f11c0a02f406e86d11f6503760788e051e6202dc7dc80071f6e03747d884211f6a0dec71b82f309ce3c540c881b901de05ac07c80ff229a3b2a077c6fd0f121b2a06ec0f100be381205bcfb708ce381405b80bd885a3ec205bc0ef1e6203d47d484671c0a3edc05b8fb3000e0374063804d080a10847da837b05e60e9c78a848b037239d405e82a71f7d03be23380b71f66001c7988e051a9a3edc24280ef01ee0aa437b87090586162c35d842d1f6205b4129c6af08423c540efc2531f6905b60468fb70872018c06e8cb90a96154c83784e7084210bc7da85031e2a06440dc81df02da1eec1a68e9488cf001c24280f101e635347d482a908ce039c7de446781e23cc40798fa90d861cf4472844790263eba154cf3108ce353205bc007090a3edc74c8fb11f7a02dc70280f101e635344728fa924221b0c20f87d71f6a51a42cc800f0bb502de0038e991f62017e2168fb6800f3edc7dd80070aa23cc2003cfbb00be3ecc00380b71c090a9e21682a6816f02dc7db8421085a3ed4153cfb106f62032077c06d090a030c07741c991963ec205bcfbf016e3ea407a8d4d1e6212147db80c3102a1e0c077c6bf088d02de04680631f6e10ec24280dd055203bc3c087bb0e6e0724220400780be3ecc7dd8fb70876121406e845b1e6203c46a680631f6e10ec24280dd0f02001c07981d31f51017e02f853b1f6a0e0405b8e0501e60a9a05bcfbb00be14ec7da8381016e353407a82a788f23ea205bc0b7090a037479882a71cea05540ca91b50b1511e61548478854f3edc21d848501ba477c036848501860a9c2c5453b9f6e074c7d480f308423812153d15307bd074e1538fae80bf3edc7dd843b00be381407880f31f52074c6a6805d1e623edc21d848501ba1e04003c0010e6e14941ef400180ba1e0c3c086bf000e000403b41d3890a32a47db405f9f6e3eec21d80dd018e02340e98ecb00be072436d87b1085a10847d88fb520ea139c29d849b243a3ee20e9c1d31e61149678f8f1483a702347db8fbb03a6001c292857b88423ed2292c05d1a9a417ca3484030ace05147de868100ea24da0e9c4851f6e037406386bb085a10847d88fb5243a417c7dc84011a9a00e40e944859f6e031c1e784851f720f941ec8fb1235a3eca242cfb7018e12147de83e7243a3ec2242cfb71f660f6c7de4479901a3efa233c3df02aa453c73a44478b160f7c0aa91531ce9110678a8f1f1d950fee33487d520a10b3e1678fd300690f8e3ff86a2849b097c12643c181ca43a21b4c7f52251092e2d283f08327092c80540bd832603f40478063088e0aa405e86f9194a05aa089c63f0c82044a1a2c5f911a90d0632485e4861b11b4a2e430988c61c32182c01d23cd0b0604891ce83830b040e04079a85601e2160c2c107c60f6c69842c19eaa0fd469642af9486207455542a389c6513426f426fa18a15cc33193511c5a036416083c5237d08ae1888368842f0064428420d841e083401a41c18a4a34d20a9c6390c82054c9f941b58bee486420b933325f1069e0da81b1020651b20cfd09703ba01663d48b22801b003c407866b001900f602c805327410036354857f22e6003401e857f04661a140cf851b0a2a425c4518382833f0abc0cf8fe0807b15fc10980d30cda0c747c6400d901e0634336800d068e0d041a281a3034e0c742bf82130ca23e3470d8f470f520d8c07081dd212e22140e08776801b048c092880f0ca215fc336822b090a11e4182831d001a15ec987880f007a170c184403d921208ca006c66d0afe203c1158485060a0c743288125024611e4245852f0c1215ec900874d042e00347c68fd11fbe40346ba826f0546090c01e85851e6900360929057010a02fc0064305824619441fd422b901e15fc33683050456034c3548212845714bc2478467024a0c7468e822b285221aa182c123024a203c32884830c0a15ec2208601006a43e42bf8483101e1814336830d063a04940918651078215ec48e857f042e3e3447d830525820ebc2ec8362861b0c340694479919211e21fdc0d325660fea407c36100c114ae2958ae524ae2b72404cc57171a087c54347ef920a10223dbd2ab0c250fbe3db83d507de34b2396c25909861cb49d945a98b9215b42d440cf83a2033a3e8d38b03f105160a181450036030c82b47cda3e6267a3dbcf4d07c634aa090d0e30242021a3d1d45f21491cc67328d3102963ae21e4c73103b2075c5e441ff83fe0f22350d1b9252e1a823bbcf8d1c363f4478e80431fe90ba61749090888b3ecc2228fba8ddb033401683cd004202644a0892b12221bb4314c62912891ce626b90b08e3721c478788711bc6393238cd03f214911ce31f912508e51c3629a82548dd317dc15c46d78ae20952353c66b106a33ac494805926310da61a283688ce311943289367216918d63258b2a8c5f0a64863858e8c3f2c8c0ee897c8c3b08bc9c581e88bcb) (q (ReplayFast.packedGroup 6 0x18c0008f3101da026c01f8e75000e012406d82a10102322c78a4081811e06e40c783c080033cc47db80ed000a3ec401c8fbb037e154403d81e1031a217c6a683e9000101ee01c80051f621c2435f8fad1a9a03e4022405f800a3ec41e783d120be3eca002c03f1cea00140718e04800b0dec01f8e750072001c02980ab031a017c6a6803b00f60f3c7db80e900ee1af486c8005075a11c408f80fb01fa1102002c0072406499c002939300a6001c055844d02ee139203dc053000e02ac901837b074e21ec1f0405f80a6001c0408045807e039c70280bd008e011402f8fb10802029202fc07b01ce381405e8047000e02aa022c0e71c0a02f402380070156020c7dd8fb91f661264222803f1cea011478a80fd0072063402f8fb11f6e15340e284e71f7a0a3c2bc85bd134d02f604180bd1f75020e041801f2665020ea328fb101ce381400380ab00f70634798803f1cea3ee40228f1501fa06e41598fb6808b039c702800701063eec022818d240e1ab2022cfb71f72020c7dd844d0a0647bc7d8803f1cea00e40778ecb01f6011436e8765234a01ea077c0831f76073c08493bd23b1020e7db8fb9007215340778f31037e03b40f0870f0f12020c40a40ef81ce381405e818d10bd039e01f8e7501c7010479840df807e39d4020c195008102f67dc803f1cea353401d803902863eda052c37b18e641d2041c3d902763eca020cfb7017a3edc2bd80410276020c7dc8fb71e62155406f8d4d0802417a020c0831f6e00fc73a804108423ed41bd93331f6e3ecc21c8fb90072001c7dd854d137607ec6a640839f6e02f40418007080a0222041cfb701c600fc73a80391a9a10b47d880830b161aec36284210de61e247da80a51f6610e422d854b01ce3eec0b78e371e2a139c3898f3081cf205479840a587fe417a041cfb7014a353203dd0751f65017e38b87670089015e93091912655013e21083a700a63812024c03f1cea00e40e881cf1d963cc478a818f06b100fe0738fb1009e015c2a58039000e01240818f1500be05b46a6803f00f61b0438591cb1e621abc702405f81ce3ec402f8fb907d63ef2024c0e71f62017c7dc800700920f3c1f680828093013c0858f1501de3534024812681df3cc40738fb100be3ee402780570a9600e407786c10e161abc8a38e048217042c02f856700ad042e073805f009e015c778926b025503be01f83b881cf3edc07380ef0216017c0b6840b2875042e027812e81df11c47d9805f1f720f6421c80570a9600e40d08b2d09a21a0c1cf879d1f7a1d9408583ba81cf3edc0738e05084205aa073c007009e472a02fc0ef1f6e017c7d8848b00be3ec40278007243650ec0738e0481df015c02784d30255017e094804f9976015c02f8e05000e013c413405f80ae06342a5805f1f6203bc6a68f311f6e04e406fc0df0072162c0ad86c11f761c2c45941398a5a15a44798e990a6d03be7988fb700ae017c7d88139000e03bc7dc818d0a9600e42b381911f660f6421c80110fce3b2a008c1bb06b212740088704832310048d9413981c23cc203dcd4d007201ec2c588e511da444c70240579f6e072402b81911f7100463b286e5076a004409c41c9807225ea0adc0390b161b04385825280fb3534000c815037e03b401c87830f0a000435f870b0b1601f436481e51c0a0b147b291131f5102de6a680390d7e02da094c007085a472c702405780ae045c26f40b78b1601f470288e5238e23b2041d43f1a99015e01c8fb702523ee405b8057131e07247d9808306f23edc0948fb9016e15348d88fba81073edc05b81c91f66056c7d84057800e0f941f98fb11a9a015c04141c982523ee47db83d9016e06845964143887615344dd40b79f7a04a47dc8fb7007202dc1cf81c9080241540a18191135a26c403a800d02c1050e7de8fb900721034313814301ae3eec8a9849b1d9507267de81291f7200e47d981a120aa003c4d441a1893212747dd914f1d9502de7db8fb1241e101c83a80b6832315547984129825200e44bb412982523eda0b6c00722ad04a62458fb102da3ecc0038429085a107c2158e05009e472c798818d03423c5409490571a9904a60dc80ed007232e47d686bb0d821bcc38581e10aa23eec8a78ecb093e04a40ea416d89163ec420f816ba5fa3ed20add05f016d055e0078b6e8287269c085c1db135100e601c8f308203414426f40a587ea3ef201cc007007235340528ecb0292455c73a40a5807235340528e7502ae03fe7dc80f9a1a63ec47db842d21c63812052c0391a9a001c3f3408d9f6a01b620f8fb6807300e403681551cea0f7c0808453028500e6036815b1f720aa40aa8e7507be04040728cbb0c8618f432080f91c0a05ac17882e505ce3ebc4658fb102da07247d98445132214947dd81bf01ca06447d780391f76017407f808d1f4a0ac4085408d811a098c68d826d1f7e029415a87148393040465d81411e3e032478a8191084e3ed41c094690d6216ec7b28d1b00863e920b6c10111963ec41f48fb682d701b40aa8e75224e0f7a07fc1c91f5e023402e8427238a3ed48868ccf0ed23e9415a8ea71f7d03e6036815b1f720aa40aa8e7507be039402e80f9224e073478a808f1f5e035402780951f7606fc08082f105ca0b9c4178127025a0dc40c68271091603fc7d282b10646042c5d884eb1f6a) (ReplayFast.packedGroup 6 0x3d1c80780ed102a0174048843b037e1e043dd82ad1fe902ae16d80ab006e003c8e3819309ca24ca055c12b0ec63a1c74580210eda006c01880ab083602d42108e8481ff03bc2b384d901fd042611d8cd68207380c704823919c103fe478831881fb0b9420740ef81fa03bc2fb85410a86148430d40fd8bee219c07e85f701fe4d943068543127a186c8a284d909aa4934374864f0abe1a7433081030ef205641a481ab082a454c0a9858e820703fc07e85f726ca198430687790c361ba419240ff820603fc2998b5d11b22dbc5a984630dae08ca07ec0ef01f9040e077810301fb17dc07e861a820700dc336806111b2150c4b0929b243e2f4a077c0ef11b214cc08140ef817e00642fb864f127a045c2af84d509b21a749b2861b25d20d9407741038042234443a86730ff61e8411988b90dc222ea07fc5fd26c903f62a0854309f903ee1c4905c81f3043c59c40ef850e474a075c349120101ae2b3806b0ac903a6683895481cf487c99540e58af21eca071cb6f14fe0ecc53540df83ea420a06ec2af1969031e1b1897c817b0abc7c640b78a524e0c31b8b94816b1d8c4de40a987ce33ca052c0d7018e036406685b2812708cc0079292811f19dc3ba8802811b0b941104083843e000202fc97100be25ba040c97511b225f44bb895712e6175422f84ab0df608ca03ec66102f20e5203dc65712ed01de00786730ff61f6c119929300c219a4342896526064b5c2b785eb08461782036c00f0cda0c740368ceb1f1a25f419c836280db236419c821280c749848c385f719d2503c1c287ee80bf25ec44f897513ee1a243f187fb00be24f4031945c80bf3f0402f406383ba227c4ba846d094e27dc34488110d1e1e4c399897700c63eac4bc838d0a520e5c4be89ab12ca08cc4ab82c7139a130a031c8110f4e20f429a9031083e455202fc98300be40dc03a896c80bf3f844c14053920e199434483411c1619f484c89f70622129c029805f167e09d45a5405f93ee1a2402f806316362c7492d83bc80c71a240ee881112ea19bc4bb405f93ee1a24a2e40538d122d7c30f945c809f18fc2c68494809319541fe85a6808f4e1409040458c721de2020cd7f0b3e3d2a01fc00f016900e63318ceb007209ba01dc00f0eb100e684c85f719d620d42b983a107fe270c2df401190ce1e8a003c6cd0786001c0088da504863e8a008c249048a351a003cfef1ad6091c7c040058192073c089803480033cc401c8007000a06fc7db80df01da154470280411f62486c0c681e10e1200ec7db80df1c0a01047d880072436014c0568347002200047da8379009e0ea4297857c8077004406f8e051f6600ec7528536807700047da83770d7e44347db80ed007e39d401c8891007642bc6a640119f6e00047da807d008a3ecc1e780df1c0a00147db8551037e00fc73a800707fe10047dc8d4d00da0042022c3cf01be38140028fb7037e00047da8039000e0ddc0208fb1008a3ee424c88910ed61c2c0368292808b0f3c06f8e05000a3edc2a880ed037e00e40038405016e1c2403681e08077001424c80fe802300ec1dc911b1e8100160008fb5000a10dc7db4005800a3eec02280771f7e3ebc0de80051f723eec0008fb5012600fc73a80070022353401d80e5077201ec36082b10e161ffc02485551f6d004601f8e751f7601dc7df80071f5e017c031804705621ffc0e78f15031e03f40e88ecb037a00147dc80391f6e155415980111f6206447d940639f7600047da80631f663edc0c8807d883e3ec2023cfbb00ee3efc22a8faf037a00147dc80011f6a024c01f8e75000e448439e80df1c0a0254023807d031a063c0548f1504da073c06d82bb22a23ea203ec1bd00023ed404987bb0e0a00e41498fb680ef01dc06f8e0480f7017403d4077800a3eec03b8045808a3eda03bcfaf056a06f40028fb900023ed4049803f1cea01dc6a6805d0076039403dd0cd077101de0208fb11f5e0ad40028fb91f7606447d980631f6e06f40008fb5012600e400380ed0aaa43a4036c18d2435017e0768fb6808b3ee41e783e507b23ec48d98fb2800b3eec002805f008a037c0368536808b00e401f8e751f7601ec6a6803b01ca01dc35d86f30dca1afc02280011f6a00147d9843f00c6024c06f8e0500a6020476580fb037604dc3dd807d039e3c547d78351231902067dd804501be381402980051f6600e401f8e7500f6353401d80e500ee1aec35f81d101ba01f604a80011f6a10fc0318093000e1eec15081d301b63ea422a8fbf05824a647d2407b808a017c003808880db3a94702405f808a0f3c0008fb5000a3ecc1bb843f00c6024c01f8e750072001c2028fb71a9a3ef4076803b00ee02dc35d86f70eca1b941db85791f5e06f40758ccf1f4a1ffc0e781d11e2a3b2c07e818f231a376c35c8136808b3ec4020c001011900160008fb51d3201b47d84001807e39d4798800100823812000cf31000a3ec401c8fb701da0004225844d1f663eec03d83d1037e15440f0818d10be01f2000c0011f6e3cc4022803f1cea017c0408fb320ea417c82684e708063c541ab8d4c81030004022803f0102353442f8df10106157c0d7850327f1020e0408d4d1be2217c000803f02de06bc294841881033edc02f80011e6200fc73a80810a9605bc08e8f14810300e47db80051f623eb4360870b0872))))) (q (q (q (ReplayFast.packedGroup 6 0x1522069caa304b215fc2b8803f16ca28ec84b85c91be620143df85fd0f96034c8d78afc807f2a8c11985ef0d0a003c01f874b16c21954195403f954617d43a58b61022600fc287874b16c219545518233001e09f42b88673161e1fec12c87db0bc617f492791af00c100fe3a58b610caa00fc119411382262d7a08fc27d26d5047612687488227425c88f410d85ca4e5c81c8d6882173be400040ffa5ae23ba077cea107d23a4a069d3fd1e0902ee332867a813f3d5c7a983d71a6902065ae80ef16a501ee26b805f09a601ec040809f120617745b28b530a2207743f18b290f321d249f7825f27962c1204fc07b0102135c26989030bba129c5b292e316a5020626b8b5c80f7135c5ae84d709a6017c03d8081094e2d945a9853524ae1ed43d080ee8103456c2f3407b89ae2d7426b84d300be01ec2f38b6526aa129c34393ad013d01ee26b84d326aa017c253807b0dc64e740b287e30f6a02045ae80ff08c6156a03dc4d709a64d5402f84a70bba1f8c40587990f6a1e7c3ec80bb0e962dbc03d80819896318c62c8535010101ee26b805f09a601ec2fe91af16ba03fc0698b6481ff135c5a940d3a7de44e44f6816716e502ee2958ada810316bc631407b8ae2178c2f08259106d01de9fd93ee80db03249e5886080bf02ec4be8077130624f403d806d12f602044b6851b12e217c4324823300be1a142b784d7101625cc0b8830d222e0e4c3ad86a912061d744b2835f12dd02ee05d80d311b225fc4c1865500ba25ec28d82310465034e05d898311b225fc2e68956817723644bf805d00be09844b980bb0b9e255a05dc05d00be17dc9b285fd046623644bf857112f625dc18489791dbe1c44299826112e60ecc22c893d094e146c17b40938cc20b9404990a508220c3a049d36305ca0aac08683fa80fb07fc2368f5680bf08cc342897b0bda01f44be88d926ca25fc2fe857100be25e4184897680bf198441493650bee193402f809312e216b404ec87f0a8e1a9202fc8770d9e017a049c9f7113e027203ec2330bda19344fb8975113e1a144bd889500f625e44b8805f0c560c32036c07b00d901de336880f00ee1acc4bf406d80da19d44bf406d80da25cc994806d12e617c4324898300fa4c1c3fe8397116e25d44bc84d3130101b63c387c5100201f4326806d12ca0ebc049823280fb4c244c1406d8f0e01b43e3877f072601f44bc82330be2225420989750412135427b894880fb1984a1a864d042a14fc03e84b1094e05dc15e891880db146c28f897b12ea0dac036407b8afe255c33a897f0b9201ea049c6610bf24c9c433897312fe0e4c2e3807d12f24ff4446407d812612d44bb807d12e9024e4a483170a2e12d44bc40818a9608cc04093fd12f625bc2b785eb0c92024c4b8805f0176146c22440bb92f6146c12c89650d52192434285eb013b0c344bd409392de08ac188894912621474224825912c902064bd82330ade17ac3428649010202ec852905112e217f42998093129211b428e945c81270b9411988d727d625e40b284f2810301dc3a5897e80db260c03b806d12fd01de4c18081046615bc2f5800f0caa4104102809300ee057c1cb86a912e902064c18655046615bc2f5880f001e410498482050ff61f6c8d785fd0bc609446e9896f11de06b44b2407b92fa01ec19e808113060d840699275235e081412885fd100a08ca040c07b12ae25f42f880bb214a25b42fe8081018e0274089839312e646543fc897e813b42942fe80bb12da17c44ba83970215020608e80ff12e901ee4be85f100f6020410280c7068603fc4ba811f12e60e4c93f85f906d61bac287886712f602744bf8459086623843c3411f81fe19e44ba40ff8cc203fc09b408180f625bc4be85f10102049c094897512ca0e5c85285890bfa1efc3ec88ef0465020603d897d12e60e4c08f8975074a02041098f94823f25f42f88973072616243df87cb00f6255c08f812112da04bc09bc33912fd04be30189768103198423880ff010225fa094c07b0cc225f42f8812712ea0e5c07f858912fe1f1c618879312f60ef44bb412780f625bc344895712fa17c4090919512da25fc171865d043e49cc26687bf0e7e1f2c17e85a9093e25da08fc07b0cc2047c063807b024e0dac4bd412792fa0e4c4b786890be2146c831412186221ce424b893112e625ec10980c708b23e2203dc97d0be2260c0698205046615bc03d9040823b0d0c414811d0cd249d417291af0176255c119825105a217f44c185d3100a08140af411d92da0d844c1866112ae04740898393023f19ec4b9411d8baa24f426b8972822742942fe85f10217042c302897e82170c2c9378cd081ff15b42f883430a3e0e5c11387bf0f8a1f2c07f896f0d4617f4085896d0616255a085d275086208ca07fc689246103be370823281db119492640e9850e498202ed43100b902d66238413187102ae0a48d0c80bb0174077905080d7287c2098a1080bb03bc02e806a81234bdc2c8405d81de49842b3805d230e434c9eb405d81de2214479856709b203fc93080ab05960f3c02e8091016a04ac3b18cee816b03bc1e7926101fe23cc442856709b202ac165805d016a03bc1e792610bee03fc47988850ace1364055805d1032090446c82b9000102466ba8f471c3603a40aa812b1d15017601b800f0502461c8058d751fa2) (ReplayFast.packedGroup 6 0x2cbc0ea80a300ba1d2c00586e900920b345ae866111be1cbc02f8b0d16922d6457d8aa1046628e412c87a4814716b402e80af022609843698c4f15ba28449c7805f2772028c03d81d91bf1044e02e85f70c9e14c44808b5d022e47948d340498bee0174327893504fa14c41058639289900de02481cb0e96044c92792530a1e00dc0ea9289127e088c0dd8aef0b0108a6237864f0fa21bfa111c5f70c9e19a48d787d1207e487c4448996822701240e585f703aa057c06f811326021d2c0dd85df243e22244cb87f715de087649f85808397044c5ab915b040e2a82089c22902be01748ad8212809301240898b57127e236402e8b5926ea195400788ce82272c3400786890be215fc1118673077e1fec61381970f821aa4006823c8093093402484cb01162b1402e85f517f64eec59640498092018433485f700ba23c49f281128093018403a874b22e601246298c510caa0efc28d89e5110a3132024d1af0bfa1d2c03a93b104662d642b7865500920efc10e81cb032d0936030866d063a175a124d4070255091e2a2854709f9049e5b78809024e14d4123421f843e2c12123cb87010629fa122d00f0b424002121c6a505ae0cf45ce42418bda0e5c92c93d0847f279c0518aaa847721bc0954239980630541848c08831f17dc102932b0aee165c92e89512106063c20287b8846301d411841678f82059a11bc38910b108c60dd8676845735a427d88f0844f50c403e421580ba01f2104c5fb11cd02e605c805e840f003c03e851b275217cc14f406b90c601ac50391db142d080e18d873083ff0c5448d41f59cb6017a0f6c07d00be11b40ec89d481d714c40754143828621040108875077d07ae302861883cf031c6e689c1040e02e20f2c12b00424b0c74541099de213a496d84908207040c0848cd5048237ea084c2470211078ea378de5052d078632686610f99077e09590e3034d076e43f90a483ab0b6493041d38fd2431c1f841c99bbe4a120e2c01b003e105c39141bfa73608ca0dec05d042506ee0f393a880e319a419f8d6924ea23c40e780710d4506e60178123020a0a920d7c46500ce0f8428541ad8b921f820d0c2bb214906561fb805e832306440ca8f2f048a3ce20cac23b046e3cfa0c8cf271e4a08fc796418f831e08ec11c8d5e831f3e9c1238d4882f308ec2d082411a7d05de139814f1a9213bc69b416d86360fd41f3871f19e5052e75a8d2b0296397a0b5c2d30c1a18520b3c233001e33c20add3b5082d03360e18348817328d408c89b6813b02e402f407780ee02743a989f71462017c0ee82330d0a17b4a2e409d80ee507c26b85f711b218bc3dc8a3300ee02742cb858f0c7e15dc06686a90fd63762066c887013f0fbc04f409d89ae23642fb809d0aee2544320848b074619943dc93f712c2033401a8267061e3c7c03f9422819b02fc06480cd0042209437383f6813b0e8c33285f727ee4cac44d828d105d0116022858e80ef16b446f886d145a017c04e82331472104c03b409d8cc202749b241598b8e0fe2050c44d0141054e2fa884e8293041448941458f5e1ef20a1c1ed13ed04ee342876e8273193c41d41378cd20c92097c34704f504a6325945c824f2a345c8407d8072456c01fc039007e0ce45b0403f807222fc2cc803f00fa28ec2e785c916622d7c090c5f924ce25449f2811e80fb00fca0f8b650b9a28ea01fc03f283e08cc01f80390bf2166459088bf147601f49b292671dbe182c38c805f023e2cc43dc80731b3234d42368413086a2d5208fc76d04ce21a203ec2330ae200fc3308b5f00fa27dc59f8227072e1f1c3c990991696129c7d5407d807e19842cc8b2100721aa433d846d1662047c2938b4b076601f208fc23316aa4edc2098f5a807f2d943238655007e27dc33987fb046603fe34280d38bda1f8a029c5ed257d00fe01c86a913be2d943238a3b0ee61fec5eb8232807308cc01f8b6501a62d8408f8b0f00a603fc324803916bd014e02988d916bd014e5518a3b007e2d94331867d06222c84163857f09661754598919500a503fe0698b61147600fc5b28afd01fe2cfc8ca8b4b00722cc402f8b5f212e084c03985d5026a35140a28ec681ff047c58788b115fa08cc0698b61154600fc5b286630d0a2d2c22f865f00722d7c2b787e50fba03fa08fc0d316c2047c5af8835071a00fc5b285f70ae6024445f8ceb2326129c3318aa3046617bc342864d243e2224862867f113611744fb92ad167d047e13e80d316c208cc55189df014615fc01f8b652326129c51d8eb70426047c5989195167e017c0f5847c823f0e4c2ea8e0311ba3e52069c59904662a8c51d81271662173c06985f7023e2c3c12c812127ee1edc5a583b31fae080c134411f8bee28ec59885cf04fa04a2069ca3b024e2cc42e7823316be425c069811e824f28ec119812716be425c06985c9023f4bb408f8b0e824f00fc5b28261024327dc59f864b147617dc01f8b650cc2048413e81271662173c094cb311546277c0518599169618bc1d98e250d6a237412b41279546277c051803f16ca19ec02f8b3f025607ac00182cb24c1048601f8b65127a129c9b285fd0cc228ec2fb82330ae2166455185ef0d0a193458782590bc61f743ef878f0f9e2d2c32d8121166219ec59f845f1f561fb41c682e127ae1f34a0741218cb6173c8b841138ac6)) (q (ReplayFast.packedGroup 6 0x1e344b1855915c501fe13383fa8077019c01d406d92c20e2c06d403b8cd217dc03586d50076012e4c588f08077015c2fb93e512c200ec682861a807717dc036809d002e012c86288e900da01fc04e804b0cd2017435386a1002e12f44fb858d07e203e459686570075012e2fb861300da015c33493e5265639f4025409d8bee4f944b080570d6e036a03fc05d00da19a4327827d03ee08dc42191af0c16012a036c05d0c9e01ac036827d03ee0c74270406d80d6017433480170e8601fc036809d0bee05ec9f2898c813b17dc30988d90bee4f9493086ef23a501fe02e801713ee06ec46c89af007501b601084770c523f62035c5f7112623644a8406780ba005c26f405791b217dc0158029257625442c9404f8bee236402b809324c20b0c027406380ba2cfc03b8a6c80af224c38c404f80ba005c9ea88df00c62cfc4fb87ab009e1a3c3b0873300ae09e403393dd00bd019e3cd8bd880c7005c02e8b3f13ee442459d8a9d11be24f403b8757094e227c16383550a6623c2027c01700ba2cfc4fb85f7040a33ac02788df127a165c7e490d312a249841618063113e1d4c3ab81dd0349018e347876100ae28d458d933100bd015e55d93dd12cd013e88487e30ff608c45a3404b802e017426d84bd0096003c925404b80ba17dc0258017097a136c46c86a1221227dc9c786a30d4a1834299926100ce341426587e917da2cb4604845f22aa0d2c956404ba1ca186a01dcfc50b01005e930809d0bee4fdc00b9443073e17144cf940e802f17dc9fb93e5082e013c02e80170076149c232850b0e22138c084403b802e015c2fb805d0c2618142fe804f260200ec271824b01ea50fa01dcb2d09961fd401d80b316dd005e2fb805d013a184c30293f7009e14bc025890100c6049409181a309c6414c03f81d30fea0394457932b002e163a031c5f700ce018c0d54067a38e03cc901859680c7017402785f70182015c0ae804b03160dbc0fa88652581015e03185f727ee02749f2841701da015c29384651c86142c033806d06920cb41d193910271015e2fb805d27ca184c302804f27ee105c1e280c1059603ec5b780ed0bfa02cc2fb93f7013a4f9420b805d059603ec30986df00d613040c3919100ae34142cb857721160bb431940fb801e064a076c097012a4af40d5885a81cb050c37640d9a32221942cb40c180c60c74027c09d00c617dc02e8edf21324fdc060852f009e4cac2cb85770746122ca0d82cf24c2033687294228157080c1fb81c107ea0f6c0558cf4809f14bc480809d0c9e013c1d193872169013e29785f70b1e15dc0278ee90c35030604e90990bee19ec76f8063019a46a424384890b2e186c9919385243e43940a080c0819b018c2fb8867022e193c1a480cd270e498422b8093283d033604e869b0bee193c2c785970c7e0154027409d8cce018c33480610c72513402e85f727ee16443db809d015d02ce5968c150ae208e2057c6670cc22dbc334831511fa0394000869f024e091204ec639289a199c2fb93f70f6e1644048858f0cc2018c334806116de4af4721806d006a07cc18a90dd0e8e0392036c1810199018e2fb874900c60e7c1ce806d0c7618f431c859101be1fdc02b809d0a4e01fc0da921f031102762fb806d0c721644333805d0e92018c980863d01be1fdc1cf86610ca607ac59c82a303a501b603180af0bee1d241ce805d0c9e01b404e852700fe188c49a81b5031205f42ff409d80c60e7c02e85f7015e0e741d1864f0d461a9430585490c36074443290b5265615dc002848d0916479404e406d812e4af4371806c815f0e7c2fb805d0c9e18fc321938701da11a41be8591048601b4059899700ae4ffc18c81f480c717dc3a4864f00c6149c2328067126a1c0c1c4813080ab015485a4063906a02bc03185c4815f017406c85f70e92043c352906f015e078c305854903a203ec89e820b00da193c0ed93d7243e43142c7863f0d620306060805e83b717dc2768596821f17dc3a4805d01b244f40f1820b106a18e43298661289a4a5c98081eb1672076c02e82a3021d082e3fb863d041507ae0dd821c83c733a431c86a281b3035406c860d06a5076e9c293570b290766327859c82cf08140b387fb0461075634c859119d615dc4a841cb80ba0cfc480822b00e1056647e81e2824304843a5838302b20b0c090803716b22a842e385f324e61f243908a39049e01cc02f415982b2048401b857f0396171c58f8aa104260e0c51c82c71efd072e0f58b5882b3048401b83cf0cc215fc10983830e96056435291b928c60f3c7cc8f9d10720f746a241ad90fa076a0acc5d50b8e2a12094c1cf20a1048609080370afe1d2c2fc83cf0cc212ec1e7861b19ca20e42914121806e1d2c8ad8b49007e05645ac41138e9a4e2c1354037806e002c04580110bf22d745ab823307061984993867b16922cf403e8083a84a0ef2008c0370016022c5ae808311be22a4433801116ae2d2402f8afb147206b45ac40838cc219ec99386130c0a08cc5ab8b4916b22cf401f84a90b9228e2005c00b165e00e645d808300ba00e431c866119d2513461e89b5189e4e749c79379071a188461240399176020c5ae805d0cf627dc58f803927a6017c59e93b103ba04a2041c74b0bee048477c941f16de2a1c18a80831719028e93385f72756346c16986148017) (q (ReplayFast.packedGroup 6 0x198402a8b46807b00f402ac6690093009c03040478ada15c4633403d807a19843348b470092011c0118b6a808f1984521866716de011c5a940498cc22d4c521866716de00445b580478ada172417a403d8cc204ca01dc2130179009e8ad8011004d00d635284550d45009e8ad832e8017017c0558a32800b00440378639004e00142fd926101b2002c933857312a2426410a825d00d5009e02e826100de18e484c85fb0016165c202838d004e129c933857312a208548ad800504ba01dc056805f00c629d40ee9105071d002e93082db00de15cc2ba820f0b1a002c01e91b6801701bc005887b0b1a456c02e932f0075002e037858d004e49841438901000a499c2fd857312a20854336915b00ba027414c804704ae28cc596805f0792002c29a8f36804f01bc31c85fb0c7e0124036861b05b600140138097006a05f402a404980de18fc34d80490a12141c282936524c2113c094852080df17ec2c885570bf61644048926700ba09b405180a5016602d4332909903b201bc26e83cf24c2477406080970052032401092c302820fdc05740c18c9e0d3c41140b5a2b6507a059c0a5014601742988900814b17ec8d49341090e42648ad8f42814701048ad91f1283e01742fd85910c9e1994997876d069e49841448645020e04440d5403d92be4d9201ac57524ce17ec1068035007a165a033c06d22b60174323806104621fec3fe8067014627bc7e287f281471a243a7406780ba003c34581bb00cd01fe0118057800a23c2011d15b000a24bc02b8022804f183c90c850c804700140138e4e800b236403680a3009217ec0028023053a0a5c9f28520804717ec912800500da028c024915b00ba17ec14d807f004602942a4402380922404011915b0c9e13e432286690cc2015a03fc5fb00da028c024829b05b6001493389510046456c31c80550052453403f40af800633f472885c11cd101fe18780b2800b01b493385fb12a20124480802322b6032406b85470096491c0308005210e01fc2c6941f03fd01fe933915b00ba193c9a091a3015e2304322810708e601fc298400583a2030c93385fb1c9e165c9d08575007a486c0d48004809317ec0748e4f0c72017434d863f03aa008c8d382db016a012c6758048816b4f947848054804717ec320859100460a1c8d340b3a83e015a011c0b511b217ec31e92670c8205ac117806d040202442c8915b00ba193c059881f0182008c417830727ee4cbc18e40238c82017418982ef0046017c08282a30279030693385fb02d6236411793e522b6047ca0f876d062a04140fa40b58c8217ec9f2806d04024d042c8926700ba193c1368097005202fc064802105de152495e84350292079496181fb01660bfc71d8e511cf63a0c74683f703dd019e03382328167190431e80ce815b01dc529409d80ba09842984093839e11ea036c5fb10ce17ec0e5816b24ce08b4024d15b283e0122035c05d012601f2033d36b0bda3f8202bc8fd00930c54030804880a3034c119404b8cd2012a027c54711e101260008b6f008b087c52140438cd201d404740418d52005a01fc68723a900ee2fb80448047045c008915b0625004601c88d900d600440308023148624f451b805d00ee00fa011d41f00c20c545b7821f00010046028838d007617dc36a806b11b200e400b805d0c9e0d6c02b80670cc2045c84c81e128420dfc25385ad074222a408092610c2602b40d6887d0a66091c0e791e50bfa06dc02482cd0022013c298818d035604540118063037e1c72011d32b0ad601744fb80231676118c12a82328047040c0d280e1265615ac49f805d08c20e3c38e878b0f3e1e5c278805f00fa01b401180410ee2010c0c7406d816a4fbc2568b968047008c54f817902ed008e1c7878b0f2e118427a93ef0cb6128c25285a1029e05dc01181f11a91019e033806c809301240bf86e280db01b42fb93e511b200ec206406d802e015c02e84bd09b601b40078b3880db015c5198051007601ac00b806c80af236401c80170bee01741e7862f284212f426d83cf063240347ff800f00ae038a036d0c31f3d015e00785cf16dd015643f86a280a3015c2fb85972576163c90f88af00a2193c31f863900aa4f9406f86d5002e0174036807f01d61a9411081cf067501fe25086a480db015c2fb85972576163c90f88af00a2193c31f863900aa0174036884d0e5606aa036c5f70b2e01742c7863900ae487c327863f00aa00ec01c80170a62240493083650d4a47640fa40578bee163c31c93e526be23642cb90c5133e4aec90f88af00a2193c31f8055040a00ec01c801700ba49842048257058618d402b8c1b09962a6c13f89d680af28cc3fa8533048e07fc84c84a700da1b3c0d5816500ad01b631a8b19099601f43aa89d680af2c6459a8b0906522bd201dc5f700ae163c31c803a80af013483c9260809f487c114403b8c9e165c2c7863f0e7500e62fb803b00d61b5402b807f00da498407a805f0076013c90f805d127a01ac46f803f007207740d2809380ee28da01cc05d002e00ec46f932f00d617dc01f804f01ce15ac90f86130bfa19b41198b1d14620c240d28039038607b2027c05d002e00ec997864f11b219a42fb86d50f9a015c20483a1071a0e6c02e801713ee00ec46f893d0cd201ac0498fc900be193c0fc845d1f8a129c0278425255a) (ReplayFast.packedGroup 6 0x203a037c06f0afe028a054c05125560f4a04ec0df28d902463a586a50d462dbc29985fd0dad02162fc80ae803f14a40d781aa803724f426c8051018a006c12b80850036031449e90510a82150c26c84d5012246e48d891c10066007c957821127c2027428c90a4813b01440ca86cd00be0b240b6814a810b006c0629051127a13640288257010a00b48d84085834241442a1854101b603cc00d80c5127a136402884d50122095c8dc91b1006600c400f92af013a06ac054821127c1006e82885410a8624f426c821700360684682401b927a136475280c520a2150402884d5012250c49c280b9016a021448e801b003e027420e81ab138216c205cc93d09b21c9205ac0b9016a0f9c1e88e251f3209dc7f540b581da02d41ed8e2104ee3e5205cc0b901c60f547f28f9304ee387a071cfed1f3a09dc71440b99c463fa413b8f968153084c09580a91b9a02e40f385d51f3a35141f48f94818b24f426c84d5000a0e9205acf9104ee387204ed4310cc204a471c891906420612048c93d013a13649c284d9016a12ec18191ad0412027426c80b509760c0c04840b589aa136402880050a45027604e82db127a027433080b50abe1a9205ac0b50a82159205ac4d900a2135405a8019005a085c1e283a704ad02d60d0943701b5027633080e9052a039c04e85650a860f8a04ec93d013a03a407b409d89aa031407480e7052a50c433080b5013a038a05ad43109b2021400f80e901ce24740618c6f0036061426a846f018a198434c80b5215a35a43bc40ed9fce0f6c7f140eb92a6253c44a894c81d303a449e40a981d6046c0548cf881d703bc67e40e989b2014475284d50cc200142fc83a510ce1a8412b40e78d2e2152072d4310019022e045888281c7022c08940e181160c7a06fc08b0a9d0376045844281b3022c08640d38116334a003c08b000d034604587d0819f022c3e640cb81160ba2060c08b0ba102f604581e8816f022c30e40b5811616d2057c08b212900960458024815b022c0c140a781164802052c08b04b50276045923c80ab022c8f24043811642f201bc07d13ce2c5c4628b52802b212c00a400d806e029c0064037824200360218b5d00aa01045ab803716ba00342e586550ce61fec3e08786801b010c5ae8055001a010c5ae805500822d5a006c00d16b101d644280508087017c021803680c3022c9c1404380c22d74267804316ae027403a815f032e0814112855c808701740214061808602bc4ee8b1f03ae2d2405684d5167a201c3ca86f1014a0182056d20b169212e40578b1f13ba075c0218afb026a02b426a819900ba464c5ab8b590b8e3bea056cb3d038e463c4034061967a071c2628162808702b40578b1f00fa27745ae80af00c200dc2648042816701fc00b409d815e02740b08b88815f02b40138b5c815b0484053c00516ad02960398a388147018c03088f1235e19a42b1860b02be028c2a4808b0a4e4e0c14840a38e96258494d8136813b0bc403040998b42055a045c08b0b3502461e383c48117022c34a86372782032c06480bf012a00a400c80990056025c3288f611802005417881b320f205040968c9d192a31ac647800302d23242045c65100c60274326805f0d26193c34a86510756084c04582af012231b48c281df034e1d8c64c40919956193418c86930d2a19440aa80911932073409f8248813b1934327809d07560aba04ec3ab0c9a1a4c32786510426295c27e860710a6205c26f8cb68123193c3288155029e323c0e48ca28117193c326821301b90146028800501150146028808a80df06ec0ba405180ba1b1c59c80510c8e132c0378369046101be59c800f09962bd432c874080a32ce40378b330c8e132c011823100a21fea037cb39101e08c43fd857f0c8e132c4cd86c70fc5018e119806300de012411887fb13ee0542037c05500de019e0248067007101be02482310ff6015403189f70c8e024402a8063008a027403e84bf00dd0276013800f00c6011459f8b1b0376023a048c0ff143501be013800f00fa27840478b2280ab012402a805700dd01de0a687e280ab01bc11887fb00c627dc3238077012223c42a38054812301bc4b08045012200d4097409180de0d1c17d806300ee258402290ef012200d429040918bf20d1c4a188bc80ef02dc038406f8c8e018c4fb82310ff609f401c84c700d71ca4103814c80c7018c02482310ff601ac4b082d5008a50d402e852d068e04bc1d782fb0756036c4c980a706e901ae035807500ba50c40dd9173184e191c3f18475072e314a035c07500ba50c432387c10c5a309c3f186870c4a308467f803680c7057c0de804904621feca18864700c6217442188db00a1018e2fc804912c20114a1a82310ff60b54a1886470a42185c302815f253603f43468055927e0142022c0450cc219a4024866716de018c023803d286226d402a91090ca618f458288d116d62d74119915900de01ac03b8343246a0b642fe8583148501de2098513155608fc09d8241162e0594788406b8466104c5b58b530a262c1402385f900d501be318895d11e6097c2a08386808b198433480490cce2dbc0318047007a50c44da80552212194c6198b0516a62dac5ae91590466104c022806b955604ec58b805f01a212bc3c881750efa054c4f3404596de17e418a80450215018e02e803c80ab)))) (q (q (ReplayFast.packedGroup 6 0x4b64013884500f61a42009c01110f217e4309861b002a01c416d85fd00da0cfc8ad874b0025000600a801110f217e4309861b00e20b6c2fe806d067e456c3a58001002701141a080550d4a0c4c17080930cfa0cdc11982510091000600885f90c360cfc3a5801510f2184c305852100e2056416d915b1206507c0728233062a067442f800103fe03a4026883f01120e6423f824480230054008803d0cc2005c96c80850042004c03d84e28027004c00a8011007a18f431d85270fa6009436c869f0c3247f407a85608027008400980110cc2005401e801700ce021496c863b04fa00bc03d85270fa6009405886d90d3e186427e805c805f0054008803d002e18f43a5802f0796211401987d31cc21a7c15b84fe806700443308015071a1d2c072803d002e003c02885c704661a14042827d00ee1c1a017c011002a18f431d827d01ae182c30c86130d2e009498e86e30fee061401782b6804b028439340218e96008401281d300a100960088015007a0084011866104fa01ac8fe8233002e4b643a580e50c7a189c3e9800d11320cca011c74b0c16012a010c0110cc2019c0128011002a00f431d8697004612449be8699002a004401e80170cc218f413e860b0d3e18449c987d306660cd40dc883100420612012c6df0c26186c3058d05004a0cf48724025802217f40128015007a005c3308085001e08cc31e874b0d560ccc019825127661f743e18035071a038c0514035880e02a2012c015002200f431e863b04fa1d2c41f8023241e124c34b869b054a184c019895e80231d2c00980350c86010c00a827d0022084c03a80250076507c02e82cb01dd009634b802480771ad410983130cfa00ec072800f01c617240628dfe80eb005413e80131716186c03a91450022507c02e40758c361b8c35282dd10e6024a02ec21301c6017201ac74b019e00d415b87f70022084c009874b046a507c07183151f0a3e3404c800080ab1a945ce887e806b1a9400a827d0d46015434c803480ab00cc00e8333014a1c0201ac61b0022004c5c5833d05be439407a802b006600bc3a580cf028e211478b809101f1004e00a827d0e9619a44b0803905ca23c48d7856301b21a6434d91a7002600bc01a88310fe202f4280808c806b210c4b08669006a23c42b180db0066007407a91af0e9613844af88451cc20eb433d80d2802719a44b082e50e9608bc15b8013061d012e206824b00a10126006868701ca003c0238145016a44549d940238c76123c01e4021846642b406a923304ca0bac02580e3062a345c0478f868007008c330867d062600540118661000624f4010867d0e9619ec25d8051214a4144837808728c60d9412b8487014d00860118049004624f40018015022e0084061812922b64294a31861100aa14c40b980230cc21d2c0318079081203743f740638cc200143a580df11964abc3f740218046000c00a94228007008c330862300c619ec0408003038600841c3941f0045008600c812d2835000e01180630cc219ec03a80050476022c00c802d012a008496183ad1d3a000c2138e928117022c0408023012203b4a31941e81db008c30890a4812311ec35b941e811741440114063804624f43a580230cc2018c23280750102188c95e80050a4e142c0568387283d010e021823481030e4401140758cc2022c0ad4063802a1372024c661002a4c4a011c04900460042024c74b01ca003c96c85f10102038c8ad8075007e012402d80630d120be2040c00f0be21d2c072856d002a01f401f805b0a3617241934075802a27dc354806a80bb0c540768dfe803701143524015803650c40068233002a0114029c0b501210056a18800d0036017400780150bfa1814072823308262abc3ee87c30f0e01d200ac01b00ba003c2f89431001a145434392d9002a39e429988110f4e020200ac01b0c26005402e800f2862003428a868700a2014c33385b701c9014e00d805d2862168c0068233082617e410980e3063a3e1a00ac6a3235e184c2fc801b00ba18f400a805300a20d9c73c40538036199c072863d28620034119800f0ade1e1c3df87d900a609443fb80b881f30c540fa40f79a2e00fa065c469019503be366803e801f003c5b54091801e024201bc00f006d011e00780468077003c01d40ed801e08fa074c00f024d0206007808080f7003c03d40e7801e2d92072c00f16dd038e00782ae818b003c40c40b9801e427a05ac00f136902be00787448147003c2c3408f801e12da042c00f0f5901de007935480d7003c9b84067801e2342031c00f1651016e0078b168093003c5824041801e2aaa01fc00f1485009e7ea800f801e01f40138063007e1aa402482310ffa191ca18800d22e622da01fc027009219a401f82d5286a057c10992b30b7100fe03e800f801e009e031804100cd003e031803f03760124013800f00b61aa40358b2280df013c06d406b80b619a404789e0807f01ac01f854b04fa012411887fb00b6191c8b9851b00ed00fe02482310ffa19a4031864700de003401f801722e501be031867102bd01ae01c804880b7203c0b3806b04621ff4323805b001901ae035815f068e0212035c331101e08c43fe80a30afe191c8b9806b0d1205c445b8227001901ae40782310ffa028c2bf91730c8e01ac45b80e480d701bc2bf806b02e22c3a051c7fb0462) (ReplayFast.packedGroup 5 0x244fb874b01ca08cc00780e300164bb2008c009000e003400080030cd2004402982328023000400186692132129c00a915b0bf24f9400483410586001c00686870e960044290812911e214cc009809d230a434c0d580170ea21c6c00c8b4116362cfc11985eb0ea9006602f811900d1005e4fb80eb00fa0d544ea40138002000c33485f927ca0044478853300121d2c29082bf2132005426e915b0586018c84c84a713ee0082008c007002a0324a114009801200040018669002a456c35480070e96004405d80510d4220e40f681c08023003400792d9046601dc2f5868710221e9c01b40098012003c3a580e5000e003400a80e301ce144421e800b8b9200fa004c0070002000c00a88df0199001e000800312c219a43a580150c4600242328527257a004c06180110032001c68284fd05b6029c0798291017a0d2400b831d213202ec06080510d422114245801f001602ac82880c702de0dcc2ea85cf1365006600280b2800f000400180090cd21d2c065852708ca188c00386a90e4607140708eee800f00040048003002219a43a580cb000e000c47892bd0a4e119408e819b0e45001e0008003001211943a592bd0026149c8d380070516142ca34884501e206c42284007a34e0004001866912c20024232874b017a4af400980c3052200442fe8527015a006418e90990176019402886a1000e095c78f848b0015006633e80f6802300048d780028013000400186690022405c30c80110bee1d2c00c80e5008e000405780030012004c2fc86990d2e17a400a801b28d2257c018846b0e46137c01180f1034d006e007801513ee006c1c680e30eb9006e26f840707a6014200cc0110bf217dc00080030bd2005447885330cd2426425388df068227dc00c814d00fa017c9fa8b2280334264253834113ee01f41198fc500be4fd458e805901062c6a009c6690c46258403740098bee17e4000800312c21d2c0158019017e086403388df10560022008c6130c360004001801100720b0c2fe80130466003c071805b0e5a0102009c0150002000c334861b0586004401c80130c46006c2a389611a0a184c01184a7048e14cc4fb874b09ba0304031802180fa017c1fb835514622c942e48b22803700044788002802f084c33e88ed007d004e00080030cd2004401c861b0c461d2c00c802d079a0eb4422801920f1004630d8001000625843a58011012e00ac014809b045e004c28586431a3a0fec06940138d360bec002807e802319a4311804f0a41000600885f900c221e4309861b0c16148400085270a8e006a000c0110bf2184c036806122b61d2c00a80710002008c009941f090e)) (q (ReplayFast.packedGroup 3 0x5439a8a3d032202f438c81fd060a033c3af8dcd0176120404f80508023000400186690016237c0028009002a186c8d386970022004c39a81911479004e87180650cf6069a008c0010006002c003874b002a1c6400e88f120de415a007c0010006002c33480090bf2001400383470d520d14068853c801b001c006801500fa1444003800d0012104c3bd88208017001c006801500fa144400880010172002c119800f08264342008c2330016003c0048007001a00542fc86150bfa01f428884131041002e000800b0005002600080030012002e02b80388013000400180110012237c8728015000e508a004c011002a) (q (ReplayFast.packedGroup 2 0x2c00280090002086c1094001801a002c0028a3d0026004400080030cd2002c33e909911be0014004800712c21d2c00a86cd017a4a9418081fd001e033c05b80bb0902120c028809f0762017c1fb85ab002e173c1ae8abc802f01cc0cf8d388027004400080030cd2002c33e909911be001400489610e96) (ReplayFast.packedGroup 0 0x466)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32647 : (runProg 6 (evenMask 217) (s32647,get4 s32647 0) p32647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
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
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h90 h95 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7751 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4995,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,(R Z5683 u117 117),Z1848,Z1848⟩,⟨(R (R Z2849 u56 56) u63 63),Z6952,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4154 u84 84) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1103,(R Z5165 u84 84),Z1103,Z1103⟩,⟨Z2164,(R Z6062 u28 28),Z2164,Z2164⟩,⟨(R Z3121 u116 116),(R Z7113 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R (R Z5322 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2334,(R Z6749 u80 80),Z2334,Z2334⟩,⟨Z3456,(R Z7295 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z644,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z644,Z644⟩,⟨(R u65 Z1698 65),Z5468,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6856,Z2576,Z2576⟩,⟨Z3689,Z7521,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3976 u76 76),(R Z7801 u116 116),(R u65 Z24 65)⟩,⟨Z938,(R (R (R Z5057 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨(R u38 Z1928 38),Z5762,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2940 57),(R Z7014 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u38 Z265 38),Z4248,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1129,(R (R Z5200 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2207,(R Z6150 u104 104),Z2207,Z2207⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7165 u104 104) u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4594 u107 107),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1458,(R (R Z5345 u26 26) u90 90),Z1458,Z1458⟩,⟨(R u62 Z2367 62),(R Z6774 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3515,Z7384,Z3515,Z3515⟩⟩,⟨⟨Z683,(R Z4866 u76 76),Z683,Z683⟩,⟨Z1754,(R Z5523 u107 107),Z1754,Z1754⟩,⟨Z2623,(R Z6879 u116 116),Z2623,Z2623⟩,⟨Z3735,(R Z7564 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4030 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z980,Z980⟩,⟨(R u7 Z1992 7),(R Z5797 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7057,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4290 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,(R Z6547 u28 28),Z2255,Z2255⟩,⟨Z3355,Z7204,Z3355,Z3355⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4704,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1536 126),(R (R Z5376 u26 26) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2435 127),(R Z6801 u104 104),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3574,(R (R Z7446 u28 28) u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R Z4914 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,(R Z5582 u117 117),Z1797,Z1797⟩,⟨(R Z2664 u116 116),Z6897,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3776,Z7605,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R Z5129 u84 84) u107 107),Z1051,Z1051⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7075 u80 80),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4344,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,Z5293,Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6729 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3415,(R (R Z7255 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4762 u76 76) u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5398 u26 26) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6829 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3619,(R (R Z7486 u80 80) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z780,(R (R Z4946 u26 26) u90 90),Z780,Z780⟩,⟨Z1827,(R Z5663 u107 107),Z1827,Z1827⟩,⟨Z2740,Z6926,Z2740,Z2740⟩,⟨Z3808,(R Z7698 u95 95),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R (R Z7757 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R Z885 u26 26),Z5013,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5691,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2858 120),(R Z6969 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4168 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1114,(R Z5172 u84 84),Z1114,Z1114⟩,⟨Z2175,(R Z6082 u104 104),Z2175,Z2175⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u95 95),(R (R Z5328 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2345 u125 125),(R Z6754 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3471,(R Z7299 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z650,(R Z4836 u76 76),Z650,Z650⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2586,(R Z6861 u116 116),Z2586,Z2586⟩,⟨Z3696,(R (R Z7526 u28 28) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7823 u104 104),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5069 u84 84) u117 117),Z943,Z943⟩,⟨(R u38 Z1935 38),Z5769,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u57 Z2945 57),(R (R Z7029 u104 104) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,(R (R Z4260 u26 26) u90 90),Z294,Z294⟩,⟨(R u7 Z1139 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R Z6254 u28 28),Z2243,Z2243⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z7182,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4614 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1470 u30 30),(R (R Z5350 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2384 126),(R (R Z6784 u80 80) u95 95),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R (R Z7401 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z696,(R (R Z4874 u76 76) u107 107),Z696,Z696⟩,⟨(R Z1761 u102 102),Z5527,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2637,Z6885,Z2637,Z2637⟩,⟨Z3741,(R Z7578 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4050 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5103 u84 84),Z989,Z989⟩,⟨(R u7 Z1997 7),(R Z5809 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7061,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4296 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R Z5254 u117 117),Z1203,Z1203⟩,⟨Z2259,(R Z6610 u104 104),Z2259,Z2259⟩,⟨Z3373,Z7215,Z3373,Z3373⟩⟩,⟨⟨Z547,(R (R (R Z4735 u26 26) u76 76) u90 90),Z547,Z547⟩,⟨(R Z1547 u90 90),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2449 u107 107),Z6806,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3595,(R (R Z7454 u80 80) u95 95),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R Z4919 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),Z5591,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2670,Z6901,Z2670,Z2670⟩,⟨Z3783,(R Z7628 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5134 u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2119 121),(R Z5864 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7080 u80 80) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4384,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5299 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2304,Z6734,Z2304,Z2304⟩,⟨Z3427,(R Z7267 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z4779 u76 76),Z620,Z620⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6837 u116 116),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3645,(R Z7496 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z811,Z4954,Z811,Z811⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨Z2772,(R Z6934 u80 80),Z2772,Z2772⟩,⟨Z3825,(R Z7713 u104 104),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R (R Z7768 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5034,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1876 38),(R Z5698 u117 117),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 Z2908 120),(R Z6990 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R (R Z5179 u84 84) u117 117),Z1119,Z1119⟩,⟨Z2185,Z6106,Z2185,Z2185⟩,⟨(R u126 Z3204 126),(R Z7147 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4508,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R (R Z5334 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u62 Z2351 62),(R Z6759 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3491,(R Z7303 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z654,(R Z4843 u76 76),Z654,Z654⟩,⟨(R u38 Z1723 38),Z5492,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2608 u116 116),(R Z6867 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3712,Z7539,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4010 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1949 38),Z5781,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2949 121),Z7042,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4268 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1146 7),Z5217,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,(R Z6318 u80 80),Z2247,Z2247⟩,⟨Z3323,(R (R Z7192 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4650,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1490,(R (R Z5356 u26 26) u90 90),Z1490,Z1490⟩,⟨(R Z2396 u102 102),(R (R Z6788 u80 80) u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3531,(R (R Z7413 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z702 u80 80),(R Z4887 u76 76),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1770,(R Z5551 u107 107),Z1770,Z1770⟩,⟨Z2656,Z6889,Z2656,Z2656⟩,⟨Z3757,(R Z7589 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4060 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5111 u84 84) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z5823,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7066 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4308 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5271,Z1210,Z1210⟩,⟨Z2264,Z6715,Z2264,Z2264⟩,⟨Z3382,Z7221,Z3382,Z3382⟩⟩,⟨⟨Z553,(R Z4746 u76 76),Z553,Z553⟩,⟨Z1564,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1564,Z1564⟩,⟨Z2463,Z6811,Z2463,Z2463⟩,⟨Z3609,(R Z7464 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4937 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z5596,Z1819,Z1819⟩,⟨Z2680,Z6911,Z2680,Z2680⟩,⟨Z3789,(R (R Z7650 u28 28) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z158,(R Z4131 u84 84),Z158,Z158⟩,⟨Z1079,(R Z5151 u84 84),Z1079,Z1079⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R Z3092 u64 64),(R Z7093 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4400,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R (R Z5313 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2318,(R Z6739 u95 95),Z2318,Z2318⟩,⟨Z3439,(R Z7276 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z628,(R (R (R Z4786 u26 26) u76 76) u90 90),Z628,Z628⟩,⟨Z1659,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,Z7501,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z828 1),Z4979,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1835,(R Z5673 u107 107),Z1835,Z1835⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6938 u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3837,(R (R Z7734 u28 28) u95 95),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R (R Z7780 u95 95) u116 116),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),Z5042,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5756 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R Z6996 u28 28) u104 104),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4200,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R Z5195 u26 26) u90 90),Z1125,Z1125⟩,⟨Z2194,Z6114,Z2194,Z2194⟩,⟨(R u126 Z3208 126),(R Z7156 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z453,Z4562,Z453,Z453⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5340 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z6766,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,(R Z7356 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z667,(R (R Z4859 u76 76) u107 107),Z667,Z667⟩,⟨Z1740,Z5501,Z1740,Z1740⟩,⟨Z2613,(R Z6872 u116 116),Z2613,Z2613⟩,⟨Z3718,(R Z7550 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4022 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R (R (R Z5080 u26 26) u84 84) u90 90),Z973,Z973⟩,⟨(R u7 Z1984 7),(R Z5791 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7048 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5231 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2251,(R Z6409 u28 28),Z2251,Z2251⟩,⟨Z3341,(R (R Z7197 u80 80) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z515,Z4666,Z515,Z515⟩,⟨(R Z1498 u125 125),(R (R Z5361 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2412,Z6794,Z2412,Z2412⟩,⟨Z3547,(R (R Z7421 u80 80) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R Z4906 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1789,Z5566,Z1789,Z1789⟩,⟨(R Z2660 u116 116),Z6893,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3762,(R Z7593 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4076,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R Z5121 u84 84),Z1032,Z1032⟩,⟨(R u38 Z2041 38),(R Z5833 u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z3022 57),(R Z7071 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4332,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1223 120),(R Z5280 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2285,Z6723,Z2285,Z2285⟩,⟨Z3388,(R Z7228 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z561,(R (R Z4755 u76 76) u84 84),Z561,Z561⟩,⟨(R Z1579 u63 63),(R (R Z5392 u26 26) u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2477 u64 64),(R Z6816 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3614,(R Z7475 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z771,(R (R Z4942 u26 26) u90 90),Z771,Z771⟩,⟨Z1823,(R Z5613 u117 117),Z1823,Z1823⟩,⟨(R Z2689 u56 56),(R Z6922 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3801,(R Z7683 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z164,(R Z4140 u84 84),Z164,Z164⟩,⟨(R Z1098 u30 30),(R (R Z5159 u84 84) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2160,Z6030,Z2160,Z2160⟩,⟨Z3107,Z7100,Z3107,Z3107⟩⟩,⟨⟨Z387,Z4422,Z387,Z387⟩,⟨(R Z1363 u28 28),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2322,(R Z6743 u104 104),Z2322,Z2322⟩,⟨Z3446,(R (R Z7285 u104 104) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z635,(R (R (R Z4791 u26 26) u76 76) u90 90),Z635,Z635⟩,⟨(R u65 Z1689 65),Z5447,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6849 u95 95),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,(R Z7513 u95 95),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z847 65),Z4989,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1839,(R Z5678 u107 107),Z1839,Z1839⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6942 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3858,(R (R Z7743 u28 28) u104 104),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R (R Z7752 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4997,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,Z5685,Z1853,Z1853⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6957 u116 116),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4156 u84 84) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1105,(R Z5166 u84 84),Z1105,Z1105⟩,⟨Z2166,(R Z6063 u28 28),Z2166,Z2166⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7116 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4478 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1376,Z1376⟩,⟨Z2336,Z6750,Z2336,Z2336⟩,⟨Z3458,(R Z7296 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z646,(R (R (R Z4797 u26 26) u76 76) u90 90),Z646,Z646⟩,⟨(R u65 Z1700 65),(R Z5473 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6857,Z2581,Z2581⟩,⟨Z3691,(R (R Z7522 u28 28) u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u76 76) u84 84),(R Z7808 u104 104),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5064 u84 84) u107 107),Z940,Z940⟩,⟨(R u38 Z1929 38),(R Z5764 u117 117),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z2941 57),(R Z7017 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4254 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1132 7),(R (R Z5201 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,Z6178,Z2210,Z2210⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7175,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z473,(R Z4596 u107 107),Z473,Z473⟩,⟨Z1461,(R (R Z5346 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6779 u80 80),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3519,(R Z7393 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z684,(R (R Z4869 u76 76) u107 107),Z684,Z684⟩,⟨Z1758,Z5524,Z1758,Z1758⟩,⟨Z2632,(R Z6881 u116 116),Z2632,Z2632⟩,⟨Z3737,(R Z7566 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4032 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R (R (R Z5086 u26 26) u84 84) u90 90),Z982,Z982⟩,⟨(R u7 Z1993 7),(R Z5800 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7058 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4292 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5249 u107 107),Z1182,Z1182⟩,⟨Z2256,(R (R Z6550 u28 28) u104 104),Z2256,Z2256⟩,⟨Z3357,(R Z7205 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4714 u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R (R Z5377 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2437 127),Z6803,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3589,(R (R Z7447 u28 28) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R Z4915 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1803,Z5588,Z1803,Z1803⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,⟨Z3778,(R Z7613 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4100,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z5130 u84 84),Z1070,Z1070⟩,⟨(R u57 Z2095 57),(R Z5848 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),(R Z7076 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4350,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5294 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6731,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3417,(R (R Z7263 u95 95) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4763 u76 76) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6832,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3620,Z7490,Z3620,Z3620⟩⟩,⟨⟨Z782,(R (R Z4947 u26 26) u90 90),Z782,Z782⟩,⟨Z1828,Z5664,Z1828,Z1828⟩,⟨Z2741,(R Z6927 u104 104),Z2741,Z2741⟩,⟨Z3818,Z7705,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z13 1)⟩,⟨Z887,Z5014,Z887,Z887⟩,⟨(R (R Z1869 u104 104) u116 116),Z5693,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6972 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z194,(R Z4170 u84 84),Z194,Z194⟩,⟨Z1115,(R Z5173 u84 84),Z1115,Z1115⟩,⟨Z2177,Z6090,Z2177,Z2177⟩,⟨(R u62 Z3181 62),(R (R Z7135 u28 28) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u95 95),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2346 u125 125),Z6756,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,(R Z7300 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z651,(R (R Z4840 u76 76) u107 107),Z651,Z651⟩,⟨Z1706,(R Z5484 u117 117),Z1706,Z1706⟩,⟨Z2592,Z6863,Z2592,Z2592⟩,⟨Z3707,(R Z7527 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3990 u76 76),(R (R Z7825 u104 104) u116 116),(R u65 Z29 65)⟩,⟨Z958,(R Z5071 u84 84),Z958,Z958⟩,⟨(R u38 Z1936 38),Z5772,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2946 57),Z7037,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4262 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1141 7),(R (R Z5206 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,(R Z6294 u80 80),Z2244,Z2244⟩,⟨Z3318,(R Z7188 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4616 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1472 u30 30),(R (R Z5353 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2386 126),(R Z6785 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,(R Z7404 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4879 u76 76) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1762,Z5530,Z1762,Z1762⟩,⟨Z2638,(R Z6886 u80 80),Z2638,Z2638⟩,⟨Z3752,Z7581,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4052 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z992 u28 28),(R Z5105 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2016 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7062,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),Z5256,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2260,(R Z6622 u116 116),Z2260,Z2260⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z548,(R Z4739 u76 76),Z548,Z548⟩,⟨Z1554,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1554,Z1554⟩,⟨Z2454,Z6807,Z2454,Z2454⟩,⟨Z3596,(R (R (R Z7459 u80 80) u95 95) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4921 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u107 107),Z5592,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2674,Z6904,Z2674,Z2674⟩,⟨Z3784,(R Z7630 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5136 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7087,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4388 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,Z6735,Z2310,Z2310⟩,⟨Z3428,Z7268,Z3428,Z3428⟩⟩,⟨⟨Z621,(R Z4782 u76 76),Z621,Z621⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z5406 u26 26) u90 90),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨Z2507,Z6838,Z2507,Z2507⟩,⟨Z3647,Z7497,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R Z5668 u117 117),Z1832,Z1832⟩,⟨(R u62 Z2777 62),(R Z6935 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R Z7716 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R Z7769 u95 95),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5036,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1879 38),Z5700,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6993 u28 28),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z5183 u84 84) u117 117),Z1121,Z1121⟩,⟨Z2186,Z6107,Z2186,Z2186⟩,⟨(R u126 Z3205 126),(R Z7150 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,(R Z4554 u107 107),Z436,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5335 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2354 62),Z6761,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3495,Z7309,Z3495,Z3495⟩⟩,⟨⟨Z657,(R Z4844 u76 76),Z657,Z657⟩,⟨(R u38 Z1724 38),Z5494,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2610 u116 116),Z6868,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3713,(R Z7541 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4012 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1950 38),(R Z5784 u117 117),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2951 121),(R Z7043 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4274 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5223,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,(R Z6322 u80 80),Z2248,Z2248⟩,⟨Z3326,(R (R Z7193 u80 80) u95 95),Z3326,Z3326⟩⟩,⟨⟨Z493,Z4654,Z493,Z493⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5357 u26 26) u90 90),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2401,(R Z6790 u80 80),Z2401,Z2401⟩,⟨Z3534,(R Z7416 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z703,(R Z4889 u76 76),Z703,Z703⟩,⟨Z1773,(R Z5552 u107 107),Z1773,Z1773⟩,⟨Z2657,Z6890,Z2657,Z2657⟩,⟨Z3758,(R Z7590 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R (R Z5118 u84 84) u107 107),Z1025,Z1025⟩,⟨(R u71 Z2022 71),(R Z5824 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z7068 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),Z4316,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R Z5273 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2279,(R Z6716 u80 80),Z2279,Z2279⟩,⟨Z3384,(R Z7222 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z555,(R (R Z4747 u76 76) u117 117),Z555,Z555⟩,⟨Z1565,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1565,Z1565⟩,⟨Z2469,Z6812,Z2469,Z2469⟩,⟨Z3610,(R (R Z7466 u80 80) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R Z4938 u26 26) u90 90),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1820,(R Z5608 u107 107),Z1820,Z1820⟩,⟨Z2681,(R Z6912 u104 104),Z2681,Z2681⟩,⟨Z3793,Z7661,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z161,(R Z4132 u84 84),Z161,Z161⟩,⟨Z1082,(R Z5152 u84 84),Z1082,Z1082⟩,⟨Z2151,Z6002,Z2151,Z2151⟩,⟨(R (R Z3093 u28 28) u64 64),Z7095,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4404,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,(R (R Z5314 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2319,Z6740,Z2319,Z2319⟩,⟨Z3441,(R Z7278 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z629,(R (R (R Z4787 u26 26) u76 76) u90 90),Z629,Z629⟩,⟨(R u1 Z1663 1),Z5429,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z6844 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,Z7506,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z840 65),Z4981,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R Z5674 u107 107),Z1836,Z1836⟩,⟨(R u62 Z2790 62),(R Z6939 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3839,(R (R Z7735 u28 28) u95 95),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3903 u84 84),(R (R Z7792 u95 95) u116 116),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5043 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5757 u107 107) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z6999 u28 28) u116 116),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4208,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,(R (R Z5196 u26 26) u90 90),Z1126,Z1126⟩,⟨Z2196,(R Z6130 u28 28),Z2196,Z2196⟩,⟨(R u126 Z3209 126),(R Z7158 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z458,Z4564,Z458,Z458⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5342 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6769 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3503,(R (R Z7357 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z675 u30 30),(R Z4860 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1741,Z5511,Z1741,Z1741⟩,⟨Z2618,(R Z6874 u104 104),Z2618,Z2618⟩,⟨Z3719,(R Z7555 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4024 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R (R (R Z5081 u26 26) u84 84) u90 90),Z974,Z974⟩,⟨(R u7 Z1986 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z7051 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4284 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5237,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2252,(R Z6410 u28 28),Z2252,Z2252⟩,⟨Z3351,(R (R Z7200 u80 80) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z518,Z4668,Z518,Z518⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R Z5373 u26 26) u90 90) u107 107),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2423,Z6795,Z2423,Z2423⟩,⟨Z3548,(R Z7427 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z710 7),(R Z4908 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,Z5572,Z1790,Z1790⟩,⟨(R Z2661 u116 116),Z6894,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,(R Z7594 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,⟨Z1044,(R Z5122 u84 84),Z1044,Z1044⟩,⟨(R Z2055 u56 56),Z5838,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3032 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4336 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),(R Z5283 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2289 u107 107),Z6724,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3390,Z7231,Z3390,Z3390⟩⟩,⟨⟨Z564,(R (R (R Z4759 u76 76) u84 84) u107 107),Z564,Z564⟩,⟨Z1606,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1606,Z1606⟩,⟨(R Z2478 u64 64),(R Z6819 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3615,(R (R Z7477 u80 80) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z774,(R (R (R Z4943 u26 26) u90 90) u107 107),Z774,Z774⟩,⟨Z1824,Z5636,Z1824,Z1824⟩,⟨(R Z2691 u56 56),(R Z6923 u95 95),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3803,(R Z7691 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z165,(R Z4142 u84 84),Z165,Z165⟩,⟨(R Z1100 u30 30),(R (R Z5160 u84 84) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2161,Z6031,Z2161,Z2161⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7105 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4430,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R (R Z5319 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,Z6744,Z2325,Z2325⟩,⟨Z3447,(R Z7288 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z637,(R (R (R Z4792 u26 26) u76 76) u90 90),Z637,Z637⟩,⟨(R u65 Z1692 65),Z5448,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6850 u95 95),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3674,Z7515,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z849 65),Z4992,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1842,Z5680,Z1842,Z1842⟩,⟨(R u126 Z2816 126),Z6946,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R (R Z7746 u28 28) u116 116),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7753 u28 28),(R u1 Z6 1)⟩,⟨Z864,(R Z4998 u117 117),Z864,Z864⟩,⟨Z1859,Z5688,Z1859,Z1859⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6961 u28 28),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4162 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1108,(R Z5167 u84 84),Z1108,Z1108⟩,⟨Z2171,Z6070,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7131 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4480 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R (R Z5325 u26 26) u90 90),Z1381,Z1381⟩,⟨(R Z2342 u125 125),Z6751,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3469,(R (R Z7297 u28 28) u80 80),Z3469,Z3469⟩⟩,⟨⟨Z647,(R Z4814 u76 76),Z647,Z647⟩,⟨(R u65 Z1701 65),(R Z5476 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2582,(R Z6858 u104 104),Z2582,Z2582⟩,⟨Z3692,(R Z7524 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3980 u76 76) u84 84),(R (R Z7810 u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z941,(R Z5067 u84 84),Z941,Z941⟩,⟨(R u38 Z1930 38),Z5766,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z2942 57),(R Z7020 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z268,(R (R Z4256 u26 26) u90 90),Z268,Z268⟩,⟨(R u7 Z1135 7),(R (R Z5202 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R Z6194 u28 28),Z2212,Z2212⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z7178 u28 28),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z484,(R Z4604 u107 107),Z484,Z484⟩,⟨Z1464,(R (R Z5347 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u126 Z2377 126),(R Z6780 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R Z7398 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z686,(R (R Z4870 u76 76) u107 107),Z686,Z686⟩,⟨(R Z1759 u102 102),Z5525,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2634,(R Z6883 u116 116),Z2634,Z2634⟩,⟨Z3738,(R Z7568 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4034 u76 76) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R Z5092 u84 84),Z983,Z983⟩,⟨(R u7 Z1995 7),(R Z5802 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7059 u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4294 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1187,Z5250,Z1187,Z1187⟩,⟨Z2257,(R Z6554 u28 28),Z2257,Z2257⟩,⟨Z3359,Z7209,Z3359,Z3359⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4716 u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2441 127),(R Z6804 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3591,(R (R Z7449 u28 28) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R Z4916 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),(R Z5589 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2668,(R Z6899 u116 116),Z2668,Z2668⟩,⟨Z3780,(R Z7616 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4104,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5132 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2115 121),(R Z5853 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R (R Z7077 u80 80) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4352,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z5296,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2294 u76 76),Z6732,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3422,Z7265,Z3422,Z3422⟩⟩,⟨⟨Z599,(R (R (R Z4768 u26 26) u76 76) u90 90),Z599,Z599⟩,⟨Z1643,(R (R Z5401 u26 26) u90 90),Z1643,Z1643⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6834 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3642,(R Z7491 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z783,(R (R (R Z4948 u26 26) u90 90) u117 117),Z783,Z783⟩,⟨Z1829,Z5665,Z1829,Z1829⟩,⟨Z2743,Z6928,Z2743,Z2743⟩,⟨Z3823,(R Z7707 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R (R Z7764 u28 28) u116 116),(R u1 Z14 1)⟩,⟨Z897,(R Z5022 u107 107),Z897,Z897⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5694 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6980 u116 116),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R Z5176 u84 84),Z1116,Z1116⟩,⟨Z2180,(R Z6095 u116 116),Z2180,Z2180⟩,⟨(R u62 Z3191 62),(R (R Z7143 u95 95) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4500 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u95 95),(R (R Z5332 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2347 u125 125),Z6757,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3473,(R Z7301 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z652,(R Z4841 u76 76),Z652,Z652⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨Z2596,(R Z6864 u104 104),Z2596,Z2596⟩,⟨Z3708,(R (R Z7529 u28 28) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3998 u76 76),(R Z7828 u116 116),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1937 38),Z5774,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2947 57),Z7040,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4264 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1143 7),Z5210,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,(R (R Z6310 u28 28) u80 80),Z2245,Z2245⟩,⟨Z3319,(R Z7189 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4624,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1479,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1479,Z1479⟩,⟨(R u126 Z2390 126),(R Z6786 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3527,(R (R Z7409 u80 80) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R Z700 u80 80),(R Z4883 u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1763 u102 102),Z5546,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,Z6887,Z2651,Z2651⟩,⟨Z3754,(R Z7586 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4054,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z995 u28 28),(R Z5109 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2018 71),Z5817,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7063 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R Z5268 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2261,Z6713,Z2261,Z2261⟩,⟨Z3376,(R Z7218 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z550,(R Z4741 u76 76),Z550,Z550⟩,⟨Z1555,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1555,Z1555⟩,⟨Z2459,(R Z6808 u28 28),Z2459,Z2459⟩,⟨Z3606,(R Z7461 u80 80),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z742 71),Z4925,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),Z5593,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2675,Z6909,Z2675,Z2675⟩,⟨Z3786,(R Z7641 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4128 u26 26) u84 84) u90 90),Z141,Z141⟩,⟨Z1076,(R (R Z5148 u84 84) u107 107),Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z5974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7089,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),Z4392,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5303 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,Z6737,Z2313,Z2313⟩,⟨Z3430,(R Z7270 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z623,(R (R (R Z4784 u26 26) u76 76) u90 90),Z623,Z623⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z5408 u26 26) u90 90) u117 117),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6841 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7498,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),Z4964,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z5670,Z1833,Z1833⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z6936 u28 28) u80 80),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3833,(R (R Z7725 u104 104) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R (R Z7774 u95 95) u116 116),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),Z5037,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z5703 u117 117),Z1897,Z1897⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6994 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4190 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,(R (R Z5193 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2187,(R Z6110 u80 80),Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R Z7153 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,(R Z4556 u107 107),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5336 u26 26) u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6762 u116 116),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z663,(R (R Z4845 u76 76) u117 117),Z663,Z663⟩,⟨Z1726,(R Z5495 u117 117),Z1726,Z1726⟩,⟨Z2611,(R Z6869 u104 104),Z2611,Z2611⟩,⟨Z3715,(R Z7544 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4014 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R (R Z5078 u26 26) u84 84) u90 90),Z969,Z969⟩,⟨Z1977,(R Z5789 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z7044 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4276 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5226 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2249,(R Z6362 u28 28),Z2249,Z2249⟩,⟨Z3328,(R Z7194 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z503,(R Z4660 u117 117),Z503,Z503⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5358 u26 26) u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2402,(R (R Z6791 u80 80) u116 116),Z2402,Z2402⟩,⟨Z3545,(R (R Z7418 u80 80) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4899 u76 76) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1787,(R Z5562 u117 117),Z1787,Z1787⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩,⟨Z3759,(R Z7591 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,(R Z5119 u84 84),Z1028,Z1028⟩,⟨(R u71 Z2023 71),(R Z5828 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7069 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4318,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),(R Z5278 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2280,Z6717,Z2280,Z2280⟩,⟨Z3385,Z7223,Z3385,Z3385⟩⟩,⟨⟨Z557,(R Z4749 u76 76),Z557,Z557⟩,⟨Z1574,(R (R Z5390 u26 26) u90 90),Z1574,Z1574⟩,⟨Z2472,(R Z6813 u104 104),Z2472,Z2472⟩,⟨Z3611,(R (R Z7469 u80 80) u104 104),Z3611,Z3611⟩⟩,⟨⟨Z759,(R (R Z4939 u26 26) u90 90),Z759,Z759⟩,⟨Z1821,Z5609,Z1821,Z1821⟩,⟨Z2682,Z6919,Z2682,Z2682⟩,⟨Z3795,(R Z7668 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z162,(R Z4136 u84 84),Z162,Z162⟩,⟨Z1086,(R (R Z5157 u84 84) u107 107),Z1086,Z1086⟩,⟨Z2157,(R Z6022 u116 116),Z2157,Z2157⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7097 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4408 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R (R Z5315 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2320,Z6741,Z2320,Z2320⟩,⟨Z3443,Z7279,Z3443,Z3443⟩⟩,⟨⟨Z631,(R (R (R Z4789 u26 26) u76 76) u90 90),Z631,Z631⟩,⟨(R u1 Z1666 1),(R Z5445 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z7510 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),Z4984,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,(R Z5675 u107 107),Z1837,Z1837⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6940 u80 80),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3840,(R (R (R Z7739 u28 28) u95 95) u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R Z7798 u104 104),(R u65 Z22 65)⟩,⟨Z917,Z5049,Z917,Z917⟩,⟨(R Z1923 u117 117),(R Z5759 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2938 57),Z7009,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z247,Z4226,Z247,Z247⟩,⟨Z1127,(R (R Z5198 u26 26) u90 90),Z1127,Z1127⟩,⟨Z2198,(R Z6134 u95 95),Z2198,Z2198⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7161 u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4576 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5343 u26 26) u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2364 62),(R Z6770 u95 95),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,(R (R Z7360 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z676 u30 30),(R Z4861 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1746,Z5516,Z1746,Z1746⟩,⟨Z2619,(R Z6875 u104 104),Z2619,Z2619⟩,⟨Z3725,(R (R Z7559 u104 104) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4026 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R (R (R Z5082 u26 26) u84 84) u90 90),Z976,Z976⟩,⟨(R u7 Z1987 7),(R Z5794 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7055,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4286 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5242,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,(R (R Z6534 u28 28) u95 95),Z2253,Z2253⟩,⟨Z3352,Z7202,Z3352,Z3352⟩⟩,⟨⟨Z519,(R Z4680 u117 117),Z519,Z519⟩,⟨(R u126 Z1530 126),(R (R Z5374 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2429,(R Z6796 u28 28),Z2429,Z2429⟩,⟨Z3550,(R Z7437 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z4909 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,(R Z5573 u117 117),Z1791,Z1791⟩,⟨(R Z2662 u116 116),Z6895,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3764,(R (R Z7595 u28 28) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z5123 u84 84) u117 117),Z1046,Z1046⟩,⟨Z2083,(R Z5839 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R (R Z7073 u80 80) u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨(R u120 Z1228 120),Z5290,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6725,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3412,(R Z7250 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4760 u76 76) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1614,(R (R Z5395 u26 26) u90 90),Z1614,Z1614⟩,⟨(R Z2480 u64 64),Z6822,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3616,(R (R Z7479 u80 80) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z777,(R (R Z4944 u26 26) u90 90),Z777,Z777⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨Z2729,Z6924,Z2729,Z2729⟩,⟨Z3805,(R Z7693 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z166,(R Z4144 u84 84),Z166,Z166⟩,⟨(R Z1101 u30 30),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2162,(R Z6042 u80 80),Z2162,Z2162⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7108 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4434 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R (R Z5320 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,(R Z6746 u116 116),Z2330,Z2330⟩,⟨Z3449,(R Z7293 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z638,(R (R (R Z4793 u26 26) u76 76) u90 90),Z638,Z638⟩,⟨(R u65 Z1694 65),(R Z5450 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),(R (R Z6851 u95 95) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,Z7516,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z851 65),(R Z4993 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1843,Z5681,Z1843,Z1843⟩,⟨Z2825,Z6948,Z2825,Z2825⟩,⟨Z3860,(R (R Z7749 u28 28) u104 104),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R (R Z7754 u28 28) u104 104),(R u1 Z7 1)⟩,⟨Z877,Z5000,Z877,Z877⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5689 u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 Z2857 120),Z6964,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4164 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1113,(R Z5170 u84 84),Z1113,Z1113⟩,⟨Z2173,Z6078,Z2173,Z2173⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7132 u28 28) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4484,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u95 95),(R (R Z5327 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2344 u125 125),Z6753,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3470,(R (R Z7298 u80 80) u95 95),Z3470,Z3470⟩⟩,⟨⟨Z649,(R Z4821 u76 76),Z649,Z649⟩,⟨(R u65 Z1703 65),(R Z5479 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6859,Z2585,Z2585⟩,⟨Z3694,(R Z7525 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7813 u116 116),(R u65 Z27 65)⟩,⟨Z942,(R Z5068 u84 84),Z942,Z942⟩,⟨(R u38 Z1931 38),Z5768,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2943 57),Z7023,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z287,(R (R Z4258 u26 26) u90 90),Z287,Z287⟩,⟨(R u7 Z1137 7),(R (R Z5203 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z6245,Z2242,Z2242⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z7181,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4608 u107 107) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2380 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,(R Z7400 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z695,(R (R Z4871 u76 76) u107 107),Z695,Z695⟩,⟨(R Z1760 u102 102),Z5526,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2635,Z6884,Z2635,Z2635⟩,⟨Z3739,(R Z7576 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4036 u76 76) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R Z5097 u84 84),Z986,Z986⟩,⟨(R u7 Z1996 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7060,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4295 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,Z5251,Z1193,Z1193⟩,⟨Z2258,(R (R Z6562 u28 28) u116 116),Z2258,Z2258⟩,⟨Z3372,(R Z7213 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4733 u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1546 126),(R (R Z5380 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2443 127),Z6805,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3594,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4917 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z5590,Z1814,Z1814⟩,⟨Z2669,Z6900,Z2669,Z2669⟩,⟨Z3782,(R (R Z7625 u104 104) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4108 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5133 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2117 121),(R Z5858 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7078 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4356 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5298,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z6733 u80 80),Z2295,Z2295⟩,⟨Z3425,Z7266,Z3425,Z3425⟩⟩,⟨⟨Z609,(R Z4774 u76 76),Z609,Z609⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z5403 u26 26) u90 90),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6836,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3644,Z7494,Z3644,Z3644⟩⟩,⟨⟨Z784,(R (R Z4950 u26 26) u90 90),Z784,Z784⟩,⟨Z1830,Z5666,Z1830,Z1830⟩,⟨Z2744,(R Z6932 u80 80),Z2744,Z2744⟩,⟨Z3824,(R Z7710 u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R (R Z7766 u28 28) u116 116),(R u1 Z15 1)⟩,⟨Z909,(R Z5032 u117 117),Z909,Z909⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R u127 Z2868 127),Z6985,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4176 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5178 u84 84),Z1118,Z1118⟩,⟨Z2183,Z6102,Z2183,Z2183⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7146,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1393 u95 95),(R (R Z5333 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2348,Z6758,Z2348,Z2348⟩,⟨Z3475,(R (R Z7302 u80 80) u104 104),Z3475,Z3475⟩⟩,⟨⟨Z653,(R Z4842 u76 76),Z653,Z653⟩,⟨(R u38 Z1713 38),Z5489,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2607 u116 116),Z6865,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3710,(R Z7532 u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4002 u76 76),(R (R Z7844 u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1940 38),(R Z5779 u117 117),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z2948 57),Z7041,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4266 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1145 7),Z5212,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,(R (R Z6311 u28 28) u80 80),Z2246,Z2246⟩,⟨Z3322,(R Z7191 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z491 u90 90),(R Z4636 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1481,(R (R Z5355 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u126 Z2393 126),(R Z6787 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,(R Z7412 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R Z701 u80 80),(R Z4884 u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1764 u102 102),(R Z5547 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2652,Z6888,Z2652,Z2652⟩,⟨Z3756,(R (R Z7588 u28 28) u95 95),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4058 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z996 u28 28),(R Z5110 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7064,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4306 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),Z5269,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2262,Z6714,Z2262,Z2262⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩,⟨⟨Z551,(R Z4745 u76 76),Z551,Z551⟩,⟨Z1558,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1558,Z1558⟩,⟨Z2461,(R Z6809 u95 95),Z2461,Z2461⟩,⟨Z3608,(R (R Z7463 u80 80) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z746 71),Z4935,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z5594 u117 117),Z1818,Z1818⟩,⟨Z2676,Z6910,Z2676,Z2676⟩,⟨Z3787,(R Z7646 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z156,(R Z4130 u84 84),Z156,Z156⟩,⟨Z1077,(R Z5150 u84 84),Z1077,Z1077⟩,⟨(R Z2131 u107 107),(R Z5990 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3079,(R Z7090 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z344 7),Z4396,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u90 90),(R Z5308 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2316,(R Z6738 u28 28),Z2316,Z2316⟩,⟨Z3437,(R Z7273 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z625,(R (R (R Z4785 u26 26) u76 76) u90 90),Z625,Z625⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5410 u26 26) u90 90),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6842 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7499 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),Z4972,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5672 u107 107),Z1834,Z1834⟩,⟨(R u62 Z2781 62),(R (R Z6937 u80 80) u95 95),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R Z7732 u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R (R Z7777 u95 95) u104 104),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5040,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5754 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6995 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4192 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R (R Z5194 u26 26) u90 90),Z1124,Z1124⟩,⟨Z2188,(R Z6111 u80 80),Z2188,Z2188⟩,⟨(R u126 Z3207 126),Z7154,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z447,Z4560,Z447,Z447⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5338 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2358 62),(R Z6764 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3500,(R Z7333 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z665,(R Z4847 u76 76),Z665,Z665⟩,⟨(R u38 Z1729 38),(R Z5499 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2612 u116 116),Z6870,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3716,(R Z7547 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R Z4018 u76 76),Z35,Z35⟩,⟨Z971,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z971,Z971⟩,⟨(R u7 Z1981 7),(R Z5790 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7046,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5230,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,Z6386,Z2250,Z2250⟩,⟨Z3337,(R Z7195 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z514,Z4665,Z514,Z514⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2406,Z6793,Z2406,Z2406⟩,⟨Z3546,(R Z7420 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z705,(R (R (R Z4905 u26 26) u84 84) u90 90),Z705,Z705⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨Z2659,(R Z6892 u95 95),Z2659,Z2659⟩,⟨Z3760,(R (R Z7592 u28 28) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,(R Z5120 u84 84),Z1030,Z1030⟩,⟨(R u38 Z2031 38),Z5830,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u57 Z3021 57),(R Z7070 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4322,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R Z5279 u107 107),Z1222,Z1222⟩,⟨Z2282,Z6718,Z2282,Z2282⟩,⟨Z3386,(R Z7225 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z559,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z559,Z559⟩,⟨(R Z1578 u63 63),(R (R Z5391 u26 26) u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2475 u64 64),Z6815,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3613,(R (R Z7472 u80 80) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z770,(R (R Z4940 u26 26) u90 90),Z770,Z770⟩,⟨Z1822,Z5610,Z1822,Z1822⟩,⟨Z2686,Z6920,Z2686,Z2686⟩,⟨Z3799,(R Z7671 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z163,(R Z4138 u84 84),Z163,Z163⟩,⟨Z1088,(R (R Z5158 u84 84) u107 107),Z1088,Z1088⟩,⟨Z2159,Z6029,Z2159,Z2159⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7098 u95 95),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4416,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1359,(R (R Z5317 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2321,Z6742,Z2321,Z2321⟩,⟨Z3445,(R Z7283 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z632,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z632,Z632⟩,⟨(R u1 Z1672 1),Z5446,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z6848 u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R Z7512 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),Z4986,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,(R (R Z5676 u107 107) u117 117),Z1838,Z1838⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6941 u80 80) u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3854,(R Z7742 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u76 76),Z7799,(R u65 Z23 65)⟩,⟨Z926,(R Z5052 u117 117),Z926,Z926⟩,⟨(R u38 Z1925 38),Z5761,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2939 57),(R Z7011 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z261,Z4232,Z261,Z261⟩,⟨Z1128,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1128,Z1128⟩,⟨Z2204,Z6138,Z2204,Z2204⟩,⟨(R u127 Z3254 127),(R Z7163 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z462,Z4584,Z462,Z462⟩,⟨Z1447,(R (R Z5344 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6772,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3512,(R Z7378 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4864 u76 76) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1752,Z5522,Z1752,Z1752⟩,⟨Z2620,(R (R Z6876 u104 104) u116 116),Z2620,Z2620⟩,⟨Z3733,(R Z7562 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4027 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z977,(R (R (R Z5083 u26 26) u84 84) u90 90),Z977,Z977⟩,⟨(R u7 Z1990 7),(R Z5796 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7056,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4288 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5243 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z6538 u28 28),Z2254,Z2254⟩,⟨Z3353,Z7203,Z3353,Z3353⟩⟩,⟨⟨Z531,Z4688,Z531,Z531⟩,⟨(R u126 Z1535 126),(R (R Z5375 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2430 127),Z6799,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3572,(R (R Z7442 u80 80) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4912 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1794,(R Z5577 u117 117),Z1794,Z1794⟩,⟨(R Z2663 u116 116),(R Z6896 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3775,(R Z7596 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5128 u84 84),Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z5843 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z7074 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),Z5292,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6726 u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3413,(R Z7253 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4761 u76 76) u84 84),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5397 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2481,(R Z6827 u116 116),Z2481,Z2481⟩,⟨Z3618,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z779,(R (R Z4945 u26 26) u90 90),Z779,Z779⟩,⟨Z1826,(R Z5643 u117 117),Z1826,Z1826⟩,⟨Z2735,Z6925,Z2735,Z2735⟩,⟨Z3806,(R (R Z7695 u28 28) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4150 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1102 u30 30),(R (R Z5163 u84 84) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2163,Z6046,Z2163,Z2163⟩,⟨(R Z3120 u128 128),Z7112,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4446,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R (R Z5321 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2332,Z6748,Z2332,Z2332⟩,⟨Z3452,(R Z7294 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z641,(R (R (R Z4794 u26 26) u76 76) u90 90),Z641,Z641⟩,⟨(R u65 Z1695 65),Z5466,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R (R Z6854 u95 95) u116 116),Z2560,Z2560⟩,⟨Z3677,(R Z7520 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z853 65),Z4994,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,Z5682,Z1846,Z1846⟩,⟨(R Z2848 u56 56),(R Z6949 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3861,(R Z7750 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32647 ok32647)
