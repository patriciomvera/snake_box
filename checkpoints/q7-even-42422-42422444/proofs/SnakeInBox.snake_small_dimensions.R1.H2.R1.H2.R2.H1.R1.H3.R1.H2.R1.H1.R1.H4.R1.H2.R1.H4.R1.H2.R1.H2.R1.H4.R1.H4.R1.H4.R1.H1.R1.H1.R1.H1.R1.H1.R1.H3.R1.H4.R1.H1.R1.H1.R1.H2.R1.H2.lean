import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s22819 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264979100320919928860) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 125359358771296) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502109321) (lf 14496858200) (lf 119310502109321) (lf 119310502109321)) (lf 2039929)) (node (node (lf 9887580933094851559428) (lf 116554004594728) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846771849111306380) (lf 134703731736650) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151174) (lf 127557845188696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162407)) (node (node (lf 117108525670533) (lf 8264979114614571089974) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 891813890416492552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772442819) (lf 3457387)) (node (node (lf 88521223348365) (lf 116561118134336) (lf 88521223348365) (lf 88521223348365)) (node (lf 869298094524989600) (lf 7010483406417541988374) (lf 869298094524989600) (lf 869298094524989600)) (lf 1925227) (lf 954873081225707592))) (node (node (node (lf 1335443) (lf 8634031075386093895708) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 134701181370376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772246211) (lf 7969885246033140170794) (lf 15772246211) (lf 15772246211)) (lf 893021)) (node (node (lf 1433745) (lf 15301640232) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 2007224) (lf 11745452199) (lf 11745452199)) (lf 136903762026697) (lf 3424565)) (node (node (lf 14563942551) (lf 8634031089679745056822) (lf 14563942551) (lf 14563942551)) (node (lf 105016045559963) (lf 828743704692031500) (lf 105016045559963) (lf 105016045559963)) (lf 1892455) (lf 3187075)) (node (node (lf 6375858207) (lf 1053952271081717832) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 127553416003606) (lf 125907571876035) (lf 125907571876035)) (lf 16040943823) (lf 123154362794070))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 134701181468692) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972615) (lf 972881985465417790) (lf 14966972615) (lf 14966972615)) (lf 3260681)) (node (node (lf 2214731785) (lf 7822257251347178405932) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 1103509466953613406) (lf 864788446912544912) (lf 864788446912544912)) (lf 6510321749) (lf 3522881)) (node (node (lf 972878685320429716) (lf 9150639002936354357302) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12684992669) (lf 8560262104693537964044) (lf 12684992669) (lf 12684992669)) (lf 131407143526599) (lf 819740903416971292)) (node (node (lf 10625612834976808796176) (lf 1053958868151484500) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47833655337027) (lf 1044925284241702944) (lf 47833655337027) (lf 47833655337027)) (lf 1007715) (lf 15704580202))) (node (node (node (lf 9740061023700435124228) (lf 1035927976698888232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351139265060642858) (lf 16442900502) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 51132995510293) (lf 999917876880851032) (lf 51132995510293) (lf 51132995510293)) (lf 3277079)) (node (node (lf 14161191059) (lf 11543429164) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 6125039683181291503624) (lf 1499191) (lf 1499191)) (lf 15101313240) (lf 3440993)) (node (node (lf 6862900449933387776138) (lf 1026922976333447226) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 882806691967041556) (lf 860289795624386718) (lf 860289795624386718)) (lf 66527500754985) (lf 1105960)) (node (node (lf 1335331) (lf 1026943867054456918) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 101166479605802) (lf 48933166964805) (lf 48933166964805)) (lf 1728691) (lf 8412490002516081475612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412580074508629049372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 136354475212896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 855785095410728998) (lf 972888033719779464) (lf 972888033719779464)) (lf 206716307046488)) (node (node (lf 95118293082253) (lf 14227767336) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 134705745002600) (lf 3288719399) (lf 3288719399)) (lf 48934106603593) (lf 3457321)) (node (node (lf 10256777031044682629126) (lf 8412580088802280210486) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 1071957875511640072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 59930430971973) (lf 3482023)) (node (node (lf 846764701413228692) (lf 9150593972437638709312) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624713411) (lf 101166076837910) (lf 13624713411) (lf 13624713411)) (lf 109412288167125515646877738) (lf 1035937874518523976))) (node (node (node (lf 1089541) (lf 1026906483659030556) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1103489669972656136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1654924) (lf 882806693846089776) (lf 1654924) (lf 1654924)) (lf 3162371)) (node (node (lf 1695883) (lf 15704342568) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 16443228222) (lf 16040452263) (lf 16040452263)) (lf 15101272265) (lf 3359031)) (node (node (lf 10805747849) (lf 1026920777310191670) (lf 10805747849) (lf 10805747849)) (node (lf 105015911211163) (lf 828747003226963980) (lf 105015911211163) (lf 105015911211163)) (lf 108203214782563847118798918) (lf 3416479)) (node (node (lf 14966595743) (lf 9150593976835685220424) (lf 14966595743) (lf 14966595743)) (node (lf 14295834821) (lf 7010483408616565243930) (lf 14295834821) (lf 14295834821)) (lf 131407411994831) (lf 126452897726550))) (node (node (node (lf 1105927) (lf 128653330300956) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 134702523645972) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 13154844740) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 10805715085) (lf 8633941012189639344172) (lf 10805715085) (lf 10805715085)) (node (lf 417811) (lf 76974940848136) (lf 417811) (lf 417811)) (lf 53332690001999) (lf 3457353)) (node (node (lf 1269787) (lf 7822284280641524072506) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 828747003763834900) (lf 35738356211759) (lf 35738356211759)) (lf 131407143297191) (lf 85771235803164)) (node (node (lf 123705863954589) (lf 8634085149367948017748) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 12349341728) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 900805692213231644))) (node (node (node (lf 13490069641) (lf 954865381221548072) (lf 13490069641) (lf 13490069641)) (node (lf 103915728511147) (lf 134701181567008) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544200349672429617172) (lf 118760007204926) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 9150593961442522431532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 8560009900915381501960) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101264032) (lf 3375461)) (node (node (lf 15944730714125) (lf 8486511182484352008250) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 107762072190996) (lf 175926223028256) (lf 175926223028256)) (lf 57731139051561) (lf 954863185621057590)) (node (node (lf 11208532131) (lf 15033172054) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 972874287541846064) (lf 48933166964745) (lf 48933166964745)) (lf 2007253) (lf 94568469331996)))) (node (node (node (node (lf 1335429) (lf 900805693153017884) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 128658162139236) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1071957877524906022) (lf 1663051) (lf 1663051)) (lf 1121531563521933528)) (node (node (lf 11610988677) (lf 704552) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 1103500667102363686) (lf 7449468971) (lf 7449468971)) (lf 66526426882121) (lf 3391789)) (node (node (lf 12282159251) (lf 8265042165009354391606) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 7969885227341442498568) (lf 16711688377) (lf 16711688377)) (lf 1603340847750594628) (lf 3252619)) (node (node (lf 2214846491) (lf 126456722931776) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 8560036930209727168534) (lf 14161600707) (lf 14161600707)) (lf 130857655943338) (lf 13422911560))) (node (node (node (lf 1409392645) (lf 10469687324) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 1103503963624030216) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 108863462883376) (lf 5302214727) (lf 5302214727)) (lf 3285391)) (node (node (lf 1433759) (lf 7822239236948668891180) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 1103500669115629636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14967005387) (lf 3391803)) (node (node (lf 14563844233) (lf 8486511180285328752694) (lf 14563844233) (lf 14563844233)) (node (lf 855787295844155546) (lf 101166076755980) (lf 855787295844155546) (lf 855787295844155546)) (lf 128108608643271) (lf 3539325)) (node (node (lf 12819095703) (lf 125357748158536) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 1044925283839049754) (lf 117111478853765) (lf 117111478853765)) (lf 15973810352) (lf 1138774))) (node (node (node (lf 581639) (lf 1053936877918584872) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 1103500665894404116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1745107) (lf 999907981276201030) (lf 1745107) (lf 1745107)) (lf 3211535)) (node (node (lf 11879587985) (lf 109962706092076) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 8191020976244990836744) (lf 12282388627) (lf 12282388627)) (lf 1843297) (lf 3391829)) (node (node (lf 10404224881745549475850) (lf 9150485882748046737466) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 106115691372703) (lf 101166076821524) (lf 106115691372703) (lf 106115691372703)) (lf 9076843046387410583718) (lf 10470088732)) (node (node (lf 10805813393) (lf 8634103163766457532500) (lf 10805813393) (lf 10805813393)) (node (lf 127007083520195) (lf 8560181050895361425440) (lf 127007083520195) (lf 127007083520195)) (lf 2007267) (lf 1026906483658653724))) (node (node (node (lf 352267) (lf 12482723880) (lf 352267) (lf 352267)) (node (lf 103915460059277) (lf 1103500666699710496) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098997070630109332) (lf 122058944790596) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3440925)) (node (node (lf 5704491029) (lf 125355869110316) (lf 5704491029) (lf 5704491029)) (node (lf 135802505339063) (lf 972867688593031176) (lf 135802505339063) (lf 135802505339063)) (lf 7181492323) (lf 3506533)) (node (node (lf 51129505521677) (lf 8486529196882861523002) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691323553) (lf 118757188632596) (lf 106115691323553) (lf 106115691323553)) (lf 128108608659657) (lf 12214919222)) (node (node (lf 11476983971) (lf 1117019159478976598) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1507492) (lf 57729259970569) (lf 57729259970569)) (lf 8121147447) (lf 819740899860201500)))) (node (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 136355146301546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 8560181054193896308774) (lf 15772278987) (lf 15772278987)) (lf 1007723)) (node (node (lf 81605370723245044590002182) (lf 15033172008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1103500667773452336) (lf 11879702699) (lf 11879702699)) (lf 66526963769417) (lf 3244337)) (node (node (lf 12416376981) (lf 954863182332723254) (lf 12416376981) (lf 12416376981)) (node (lf 11585104751532957909034) (lf 122054918258696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1099005867797004484) (lf 3449251)) (node (node (lf 2080595991) (lf 8265096218100487585864) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 107762206408726) (lf 55531042054213) (lf 55531042054213)) (lf 7315693613) (lf 1026937272333533268))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 134702523580428) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 8560262124484747264048) (lf 7449862223) (lf 7449862223)) (lf 3514795)) (node (node (lf 1187857) (lf 8486322023603420708908) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 16443326538) (lf 106114751766673) (lf 106114751766673)) (lf 14899888330) (lf 3350935)) (node (node (lf 14564139169) (lf 8634103147273783115830) (lf 14564139169) (lf 14564139169)) (node (lf 12685107373) (lf 12349177868) (lf 12685107373) (lf 12685107373)) (lf 131407277777063) (lf 9060401163)) (node (node (lf 1318945) (lf 128656283091016) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 747687708834709536) (lf 15369543813) (lf 15369543813)) (lf 1007735) (lf 1117015861950873696))) (node (node (node (lf 1630343) (lf 954863182198259752) (lf 1630343) (lf 1630343)) (node (lf 8633913991695749628042) (lf 1103473178237517846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728659) (lf 14497022040) (lf 1728659) (lf 1728659)) (lf 3227925)) (node (node (lf 1812127763) (lf 9150539918246993887276) (lf 1812127763) (lf 1812127763)) (node (lf 2523186) (lf 8191029983444245594120) (lf 2523186) (lf 2523186)) (lf 1585320401457348696) (lf 3424599)) (node (node (lf 102815008776339) (lf 8486457139288823463994) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144299327662) (lf 1044925283436396564) (lf 864796144299327662) (lf 864796144299327662)) (lf 66527500755045) (lf 9328836648)) (node (node (lf 15100813457) (lf 126458065109076) (lf 15100813457) (lf 15100813457)) (node (lf 1035937878814244998) (lf 101166211170342) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023635) (lf 6715389547731715719196))) (node (node (node (lf 1400971) (lf 1026930672914726952) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 134701986906160) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775721031) (lf 127556637229126) (lf 52232775721031) (lf 52232775721031)) (lf 3211553)) (node (node (lf 117108525670547) (lf 136350985551916) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 93467615510536) (lf 105015642841255) (lf 105015642841255)) (lf 15369789603) (lf 3457383)) (node (node (lf 10478164980977407000588) (lf 136351925076026) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 8560289130689348747284) (lf 869299194305118384) (lf 869299194305118384)) (lf 16712016101) (lf 954868683179196480)) (node (node (lf 15235113123) (lf 16643981398) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 13288898630) (lf 128106595147973) (lf 128106595147973)) (lf 16712130791) (lf 8633895967397272535068))))) (node (node (node (node (node (lf 286725) (lf 8412553052910864777244) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 126458870415456) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595131529) (lf 15570600040) (lf 128106595131529) (lf 128106595131529)) (lf 1693419988264484952)) (node (node (lf 9887652990688889487364) (lf 1008922871206674472) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846773498580074636) (lf 2007204) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103367511405016791359471638) (lf 8560289168072744091736) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 8412553067204515938358) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 12349145096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15772442787) (lf 3539307)) (node (node (lf 103914654638221) (lf 1116998268757917760) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 7305631311597431685142) (lf 4765294659) (lf 4765294659)) (lf 109412288176133265261609034) (lf 109960223178824))) (node (node (node (lf 1597587) (lf 9150539909450900865052) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 1103473177297993736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624713357) (lf 118758665027626) (lf 13624713357) (lf 13624713357)) (lf 208915397443676)) (node (node (lf 1695889) (lf 1117019159478976552) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 134704671424600) (lf 12819226795) (lf 12819226795)) (lf 14564368585) (lf 3473717)) (node (node (lf 12416376969) (lf 9150539923744552026166) (lf 12416376969) (lf 12416376969)) (node (lf 103916399648939) (lf 81373255860236) (lf 103916399648939) (lf 103916399648939)) (lf 61029942616103) (lf 3219847)) (node (node (lf 10805829787) (lf 1117002666804428872) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 8560289131788860375062) (lf 14295802051) (lf 14295802051)) (lf 16040943791) (lf 123154631229526))) (node (node (node (lf 11074183301) (lf 8634112140179386712092) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 90169886597140) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 1044939579503476798) (lf 16040714439) (lf 16040714439)) (lf 3293449)) (node (node (lf 3288473609) (lf 102266124582956) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 738667313829609480) (lf 1466419) (lf 1466419)) (lf 6510321693) (lf 3547567)) (node (node (lf 972878684649324680) (lf 128655075131446) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864795044787617948) (lf 738672812193136660) (lf 864795044787617948) (lf 864795044787617948)) (lf 131407143526567) (lf 900805696441352220)) (node (node (lf 10625756950164884652048) (lf 1117009263874195540) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56629748359235) (lf 6494001599448057430048) (lf 56629748359235) (lf 56629748359235)) (lf 1007699) (lf 16644104312))) (node (node (node (lf 9740205138888510980100) (lf 1053942375476805672) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351139264859291660) (lf 1103503964563554326) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12544200349672429731908) (lf 1071984267011932264) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3293463)) (node (node (lf 10403111059) (lf 8412724198492798189612) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 828750301493461000) (lf 30239992635415) (lf 30239992635415)) (lf 123709958062240) (lf 3490145)) (node (node (lf 1286173) (lf 1116994970223034426) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 891813891221798932) (lf 1581121) (lf 1581121)) (lf 57731273269289) (lf 1138728)) (node (node (lf 2886000675) (lf 1035951066443415638) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 101166882258992) (lf 57729259987013) (lf 57729259987013)) (lf 1108019663920054450) (lf 8486276978811053899804)))) (node (node (node (node (lf 1106053) (lf 8633941003393546321948) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 9150621013826612281444) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044945627757707400) (lf 12349390886) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905775456441)) (node (node (lf 10537279629) (lf 123151745466408) (lf 10537279629) (lf 10537279629)) (node (lf 4228259887) (lf 134702523793446) (lf 4228259887) (lf 4228259887)) (lf 66526426882133) (lf 3522857)) (node (node (lf 10256777044238822162438) (lf 9150449851752004452406) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 104462731952136) (lf 12953526455) (lf 12953526455)) (lf 13134568226422340206660) (lf 3359091)) (node (node (lf 846764701413228684) (lf 123158187999296) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161584323) (lf 11007082518) (lf 14161584323) (lf 14161584323)) (lf 131407411765419) (lf 1053952273028038728))) (node (node (node (lf 872488965) (lf 1035913683047989276) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 1103490769484300296) (lf 26940786663433) (lf 26940786663433)) (node (lf 13557596300) (lf 12349472816) (lf 13557596300) (lf 13557596300)) (lf 3195139)) (node (node (lf 1302663) (lf 16643981352) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 1103500668712976446) (lf 16040583343) (lf 16040583343)) (lf 16711950553) (lf 3408183)) (node (node (lf 12416458901) (lf 1116992771199778870) (lf 12416458901) (lf 12416458901)) (node (lf 102816351084699) (lf 738678309214486540) (lf 102816351084699) (lf 102816351084699)) (lf 108203214782563847118798886) (lf 3441021)) (node (node (lf 10671579287) (lf 123158724870216) (lf 10671579287) (lf 10671579287)) (node (lf 15369576645) (lf 7969714100451206758426) (lf 15369576645) (lf 15369576645)) (lf 1076488969238724782) (lf 136348502523990))) (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 1103489670777962516) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 1044942878038360132) (lf 5839167571) (lf 5839167571)) (lf 3260685)) (node (node (lf 11879456909) (lf 105564659515436) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 738671711876186120) (lf 3959873587) (lf 3959873587)) (lf 15101321423) (lf 3162443)) (node (node (lf 85231410240267290920763402) (lf 8265006138411358617658) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 738678309751357460) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9076870068535266394310) (lf 1008892087498440732)) (node (node (lf 12953329823) (lf 9150593983432754987092) (lf 12953329823) (lf 12953329823)) (node (lf 56630687883331) (lf 972878685319921696) (lf 56630687883331) (lf 56630687883331)) (lf 679987) (lf 954848888546983964))) (node (node (node (lf 900799099506311300) (lf 102260353220648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 134702523744288) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 8191327250706466537534) (lf 117112149942421) (lf 117112149942421)) (lf 3293467)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 101166076723208) (lf 101717107957927) (lf 101717107957927)) (lf 1859683) (lf 3391845)) (node (node (lf 51129237069845) (lf 8634085135074296856634) (lf 51129237069845) (lf 51129237069845)) (node (lf 175926222913568) (lf 108861583835156) (lf 175926222913568) (lf 175926222913568)) (lf 66527500509225) (lf 100064618528822)) (node (node (lf 11476967587) (lf 1035953265466703958) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 104465954013246) (lf 57729259986953) (lf 57729259986953)) (lf 2023543) (lf 6863008536317934354460)))) (node (node (node (node (lf 1597573) (lf 8486403079600620503068) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 136354743648356) (lf 56628540153895) (lf 56628540153895)) (node (lf 1486230763019452426) (lf 107763280150566) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1121531563521933496)) (node (node (lf 11611119757) (lf 1026943867054456872) (lf 11611119757) (lf 11611119757)) (node (lf 4228243495) (lf 1103503965637296166) (lf 4228243495) (lf 4228243495)) (lf 53332287332425) (lf 3440941)) (node (node (lf 12282224791) (lf 8486403093894271664182) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 8191246156226359771144) (lf 136352328261814) (lf 136352328261814)) (lf 1603340847951945796) (lf 3375481)) (node (node (lf 2214846487) (lf 128655746220096) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 12349259798) (lf 15235342531) (lf 15235342531)) (lf 129207784521898) (lf 116557292945492))) (node (node (node (lf 4630683653) (lf 8412724189696705167388) (lf 4630683653) (lf 4630683653)) (node (lf 1333122667527872550) (lf 1103509461182251016) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 7449731147) (lf 118759067680816) (lf 7449731147) (lf 7449731147)) (lf 3318163)) (node (node (lf 1695903) (lf 819749695953223724) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 16443293766) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 14967005339) (lf 3440955)) (node (node (lf 14564139157) (lf 9150593966940080570422) (lf 14564139157) (lf 14564139157)) (node (lf 846779546229620890) (lf 11007000588) (lf 846779546229620890) (lf 846779546229620890)) (lf 128108608643239) (lf 3383707)) (node (node (lf 14966579351) (lf 9150620998433449492552) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 7969786158045244817434) (lf 125907571875973) (lf 125907571875973)) (lf 1949872) (lf 1026943869403299936))) (node (node (node (lf 1122439) (lf 1116987273641295912) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 1103509461987557396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916739) (lf 1044943977549987910) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 792721505079361672) (lf 8265096202707324796972) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550824099) (lf 738672811387830280) (lf 12550824099) (lf 12550824099)) (lf 53332690051161) (lf 3490133)) (node (node (lf 10671595675) (lf 109963645616186) (lf 10671595675) (lf 10671595675)) (node (lf 105015911309487) (lf 891802896105521172) (lf 105015911309487) (lf 105015911309487)) (lf 9076870068535266164902) (lf 109960223064104)) (node (node (lf 12953329821) (lf 9150611997831264501844) (lf 12953329821) (lf 12953329821)) (node (lf 127007486189767) (lf 122056528871456) (lf 127007486189767) (lf 127007486189767)) (lf 2007251) (lf 1053928081825529884))) (node (node (node (lf 614411) (lf 1116998268757737512) (lf 614411) (lf 614411)) (node (lf 103915728511141) (lf 1103503965234642976) (lf 103915728511141) (lf 103915728511141)) (node (lf 9002984002601856041108) (lf 127556503011396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490077)) (node (node (lf 10182981046450943836164) (lf 126455380754476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 828753600028393480) (lf 101717107859607) (lf 101717107859607)) (lf 15504023779) (lf 3539301)) (node (node (lf 51129237020685) (lf 125356808634426) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557171377) (lf 122055723565076) (lf 106115557171377) (lf 106115557171377)) (lf 16712016103) (lf 12483354682)) (node (node (lf 12013854883) (lf 15435874390) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 118759605174360) (lf 57730333745161) (lf 57730333745161)) (lf 7986798679) (lf 8264961085922410414108)))) (node (node (node (node (lf 1204363) (lf 954848888681562140) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1103463281693196296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 118758396592166) (lf 1663171) (lf 1663171)) (lf 1007675)) (node (node (lf 1187979) (lf 1035953265466703912) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1103509463866605616) (lf 11879702695) (lf 11879702695)) (lf 123709622493385) (lf 3309873)) (node (node (lf 14563860629) (lf 8265096208204882935862) (lf 14563860629) (lf 14563860629)) (node (lf 11585104751532957909018) (lf 127552476479496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1099005867797004452) (lf 3473785)) (node (node (lf 4228112411) (lf 9150539933640156676168) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 108861718052886) (lf 55531042021381) (lf 55531042021381)) (lf 1957999) (lf 1035944471588290644))) (node (node (node (lf 13221568645) (lf 8486529180390187106332) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 1103489670241091596) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 882809992917844030) (lf 13893198023) (lf 13893198023)) (lf 3178761)) (node (node (lf 1140957193) (lf 8633895976193365557292) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 16443441240) (lf 12953460909) (lf 12953460909)) (lf 14899888282) (lf 3408193)) (node (node (lf 14564139145) (lf 125356540198966) (lf 14564139145) (lf 14564139145)) (node (lf 12685107357) (lf 107761535320076) (lf 12685107357) (lf 12685107357)) (lf 135805324288199) (lf 85770966990876)) (node (node (lf 53330676293663) (lf 136352864600136) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182341) (lf 792723705108496416) (lf 125908377182341) (lf 125908377182341)) (lf 974947) (lf 15033491552))) (node (node (node (lf 1122313) (lf 100061329932328) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 134702523662358) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 14899675230) (lf 1744981) (lf 1744981)) (lf 3162391)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 20669939732) (lf 828747002958528520) (lf 20669939732) (lf 20669939732)) (lf 12986944728738600517664) (lf 3490135)) (node (node (lf 10671579283) (lf 8634031091878768312378) (lf 10671579283) (lf 10671579283)) (node (lf 864796144299327646) (lf 91269397528596) (lf 864796144299327646) (lf 864796144299327646)) (lf 57731273498697) (lf 123154362794024)) (node (node (lf 15101075617) (lf 9150639019429028773972) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177416278150) (lf 891803996690890790) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2023603) (lf 6862963500321660567580))) (node (node (node (lf 1663115) (lf 1035937872303685672) (lf 1663115) (lf 1663115)) (node (lf 846773498580123812) (lf 16443179172) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232775720983) (lf 8191327255104513048646) (lf 52232775720983) (lf 52232775720983)) (lf 3244321)) (node (node (lf 10537312389) (lf 7379535399074901999670) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 96766150443016) (lf 135802505322663) (lf 135802505322663)) (lf 15772475619) (lf 3359083)) (node (node (lf 10478164982626875768844) (lf 109964048269376) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 869299194305118368) (lf 5903651740395191353366) (lf 869299194305118368) (lf 869299194305118368)) (lf 15638241481) (lf 105562176667712)) (node (node (lf 8338730055520019054755) (lf 8486529217773582450784) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125705) (lf 972886382169751622) (lf 119310502125705) (lf 119310502125705)) (lf 16712130743) (lf 9150404801462079504412))))) (node (node (node (node (node (lf 286731) (lf 8633913981795782049820) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 9150639026026098540640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 15973253230) (lf 128107668906121) (lf 128107668906121)) (lf 206716307161192)) (node (node (lf 9887652997285959254020) (lf 1026937269984591912) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 134704671260760) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 3309863)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 972878683709308936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8634112179769926238370) (lf 3285391)) (node (node (lf 103914386137229) (lf 12885606464) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 747687708163620886) (lf 5033746499) (lf 5033746499)) (lf 109412288176133265261609002) (lf 1008916276754251848))) (node (node (node (lf 1597603) (lf 116558702215196) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 134702523547656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1654980) (lf 8560262121186212380714) (lf 1654980) (lf 1654980)) (lf 2007229)) (node (node (lf 1302667) (lf 15435874344) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 134705074077790) (lf 16040452267) (lf 16040452267)) (lf 16711885013) (lf 3506485)) (node (node (lf 14563860617) (lf 116560447045686) (lf 14563860617) (lf 14563860617)) (node (lf 103916399648923) (lf 738675010679554060) (lf 103916399648923) (lf 103916399648923)) (lf 57731273252903) (lf 3375485)) (node (node (lf 10805829783) (lf 13422477384) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 738678310154010650) (lf 15369543875) (lf 15369543875)) (lf 16040911055) (lf 125353386082390))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 1103473178103300116) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 1071961177267748926) (lf 16040845519) (lf 16040845519)) (lf 3178765)) (node (node (lf 3288604689) (lf 7379562415175108132908) (lf 3288604689) (lf 3288604689)) (node (lf 450611) (lf 6272523563778688778248) (lf 450611) (lf 450611)) (lf 6241820701) (lf 3162439)) (node (node (lf 972878685320429704) (lf 136351656640566) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1564735) (lf 82473304375316) (lf 1564735) (lf 1564735)) (lf 135805726941383) (lf 954848891969896476)) (node (node (lf 10625756967207516225552) (lf 14227783764) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47834058006599) (lf 8560036935707285307424) (lf 47834058006599) (lf 47834058006599)) (lf 1007667) (lf 819740897712603164))) (node (node (node (lf 79791760605864921497911300) (lf 1116992771199516712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351139265060642828) (lf 1103509462121775126) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 12544200349672429731860) (lf 107764890763326) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3162395)) (node (node (lf 12013756563) (lf 8486511174787770613804) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 7305631303900850290696) (lf 34638307581975) (lf 34638307581975)) (lf 15101313184) (lf 3514795)) (node (node (lf 18143888236565) (lf 12482953274) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 12349243412) (lf 35738356162593) (lf 35738356162593)) (lf 66527500738633) (lf 900814492534374444)) (node (node (lf 3422871587) (lf 1053965465221333078) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 891809494249029680) (lf 40136939708425) (lf 40136939708425)) (lf 2040053) (lf 8633850931400998748188)))) (node (node (node (node (lf 1138821) (lf 105563585773596) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258696) (lf 972878685722574886) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 136905775325369)) (node (node (lf 11611021453) (lf 125351037157416) (lf 11611021453) (lf 11611021453)) (node (lf 3154468903) (lf 1103490771497566246) (lf 3154468903) (lf 3154468903)) (lf 53332287348809) (lf 3309867)) (node (node (lf 10256777044239291965446) (lf 7822320307239519846454) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184567) (lf 107761266884616) (lf 136902151184567) (lf 136902151184567)) (lf 1603340847951945826) (lf 3391859)) (node (node (lf 846763051944411276) (lf 8634103152771341254720) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 7969741119849947774998) (lf 15235326147) (lf 15235326147)) (lf 130857656139978) (lf 1117002667811340360))) (node (node (node (lf 1409359877) (lf 1053928081825906716) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128487) (lf 16442785800) (lf 57727649128487) (lf 57727649128487)) (node (lf 1605772) (lf 972878686393663536) (lf 1605772) (lf 1605772)) (lf 3227907)) (node (node (lf 1433735) (lf 6863008545114027376684) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1103509464806129726) (lf 1450033) (lf 1450033)) (lf 16711885001) (lf 3424567)) (node (node (lf 14563942549) (lf 12214517814) (lf 14563942549) (lf 14563942549)) (node (lf 855787295844221098) (lf 828750301761896460) (lf 855787295844221098) (lf 855787295844221098)) (lf 108203214755541699262988326) (lf 3473789)) (node (node (lf 12819095707) (lf 8486529204579442917448) (lf 12819095707) (lf 12819095707)) (node (lf 13490495621) (lf 101166076870682) (lf 13490495621) (lf 13490495621)) (lf 16040927409) (lf 1106006))) (node (node (node (lf 188423) (lf 819749693805658152) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 1103490770289606676) (lf 102816082649251) (lf 102816082649251)) (node (lf 5704933443) (lf 13289062470) (lf 5704933443) (lf 5704933443)) (lf 3293453)) (node (node (lf 10805715081) (lf 8486403088396713525292) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 828743704423596040) (lf 12550856883) (lf 12550856883)) (lf 15101321375) (lf 3195211)) (node (node (lf 10404098780955983101962) (lf 105565599039546) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691405495) (lf 828750302298767380) (lf 106115691405495) (lf 106115691405495)) (lf 9076870068535266394278) (lf 1026906486007955484)) (node (node (lf 15100813471) (lf 123159530176596) (lf 15100813471) (lf 15100813471)) (node (lf 56630687948871) (lf 107762877497376) (lf 56630687948871) (lf 56630687948871)) (lf 13651140118577370775602) (lf 85767678656540))) (node (node (node (lf 106507) (lf 1008908577555300392) (lf 106507) (lf 106507)) (node (lf 103915460059301) (lf 1103490771094913056) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307415701) (lf 108864805060676) (lf 119311307415701) (lf 119311307415701)) (lf 3375389)) (node (node (lf 1946329107) (lf 8634103141776224976940) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957911) (lf 891802895300214792) (lf 101717107957911) (lf 101717107957911)) (lf 6913040483) (lf 3424613)) (node (node (lf 18143888187405) (lf 9150593969139103825978) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421881) (lf 8191246162823429537812) (lf 106115691421881) (lf 106115691421881)) (lf 15638257893) (lf 1008906381149601846)) (node (node (lf 12013838499) (lf 1117018059967332438) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 107764488896580) (lf 57730333745221) (lf 57730333745221)) (lf 8121147495) (lf 7379517370382741323804)))) (node (node (node (node (lf 1204359) (lf 8633977032190565351452) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 128658296356966) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175328513094792527882) (lf 108862791794726) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1121531563521802424)) (node (node (lf 6346382602072256233604) (lf 1035951066443415592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 134702523826218) (lf 7449468967) (lf 7449468967)) (lf 66526963769429) (lf 3457325)) (node (node (lf 819742003734659206) (lf 9150485880549023481910) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 111059801817096) (lf 1531963) (lf 1531963)) (lf 128108474425541) (lf 3408249)) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 972878684648833046) (lf 15235375299) (lf 15235375299)) (lf 7315742821) (lf 116557561380948))) (node (node (node (lf 9463472261) (lf 8634085118581622439964) (lf 9463472261) (lf 9463472261)) (node (lf 1333122667058085896) (lf 134701181403148) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6375989319) (lf 127555160834096) (lf 6375989319) (lf 6375989319)) (lf 3416479)) (node (node (lf 1695919) (lf 8264961094718503436332) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 1103500669249847366) (lf 11879702701) (lf 11879702701)) (lf 14966939803) (lf 3309887)) (node (node (lf 12416458889) (lf 123157516910646) (lf 12416458889) (lf 12416458889)) (node (lf 855786745484361882) (lf 1044925282899525644) (lf 855786745484361882) (lf 855786745484361882)) (lf 135805726957799) (lf 9060024331)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 12349292570) (lf 15369674949) (lf 15369674949)) (lf 15973810352) (lf 1035951068658057312))) (node (node (node (lf 1237127) (lf 11543085096) (lf 1237127) (lf 1237127)) (node (lf 8633913991695816810634) (lf 1103469879702585366) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916691) (lf 1071965575314260038) (lf 14295916691) (lf 14295916691)) (lf 3260687)) (node (node (lf 1543675923) (lf 8412670155297269645356) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 7305586267904576503816) (lf 12550824083) (lf 12550824083)) (lf 53332690018337) (lf 3539285)) (node (node (lf 10537361555) (lf 8265096210403906191418) (lf 10537361555) (lf 10537361555)) (node (lf 105015911309471) (lf 11007066132) (lf 105015911309471) (lf 105015911309471)) (lf 9076870067985174806694) (lf 116557292929064)) (node (node (lf 15100813469) (lf 125358553464916) (lf 15100813469) (lf 15100813469)) (node (lf 927851487757353094) (lf 127554087092256) (lf 927851487757353094) (lf 927851487757353094)) (lf 2007219) (lf 1116978477548240924))) (node (node (node (lf 1155211) (lf 12885426216) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 134701315817510) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098995421161226388) (lf 118760544075846) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522845)) (node (node (lf 10537312403) (lf 9150638997438796218412) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 91268592222216) (lf 135802102669479) (lf 135802102669479)) (lf 15772459235) (lf 3359079)) (node (node (lf 10478164982626875818004) (lf 126456320278586) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557105825) (lf 127553281785876) (lf 106115557105825) (lf 106115557105825)) (lf 15638257865) (lf 12482723851)) (node (node (lf 15235080355) (lf 1117021358502264918) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098123534404) (lf 127555698196584) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 7986798647) (lf 8412535038512355262492)))) (node (node (node (node (lf 1335435) (lf 8412670146501176623132) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 1103464381204840456) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772246211) (lf 127554489745446) (lf 15772246211) (lf 15772246211)) (lf 1007725)) (node (node (lf 1187975) (lf 1053967664244621352) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 134702926594110) (lf 12819243183) (lf 12819243183)) (lf 136904298930389) (lf 3375413)) (node (node (lf 10805764233) (lf 8412670160794827784246) (lf 10805764233) (lf 10805764233)) (node (lf 11585104749883086422042) (lf 8191327221019652587528) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1099004218327990436) (lf 3506553)) (node (node (lf 4228112407) (lf 116561655005256) (lf 4228112407) (lf 4228112407)) (node (lf 13490495683) (lf 8191246163922941165590) (lf 13490495683) (lf 13490495683)) (lf 1648378493627121710) (lf 1053958870097805396))) (node (node (node (lf 10000375941) (lf 8634103132980131954716) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 16442818572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 891817192172601406) (lf 14966972619) (lf 14966972619)) (lf 3211529)) (node (node (lf 2214731789) (lf 9150404810258172526636) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 16443490398) (lf 11879686289) (lf 11879686289)) (lf 14899822746) (lf 3440961)) (node (node (lf 828750302433935496) (lf 9150620988537844842550) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559213) (lf 108861046964236) (lf 12953559213) (lf 12953559213)) (lf 135805324288167) (lf 774704906874748956)) (node (node (lf 53330676293661) (lf 1008922871206690900) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 101166076919840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974931) (lf 15301927012))) (node (node (node (lf 40134925950981) (lf 1008906378532012072) (lf 40134925950981) (lf 40134925950981)) (node (lf 26941055131661) (lf 1103489670912180246) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 15570763880) (lf 46734814781461) (lf 46734814781461)) (lf 3211543)) (node (node (lf 10403094675) (lf 1035922479141011500) (lf 10403094675) (lf 10403094675)) (node (lf 20669939732) (lf 84671522357256) (lf 20669939732) (lf 20669939732)) (lf 1585320401323098144) (lf 3318163)) (node (node (lf 12550660251) (lf 9150539925943575281722) (lf 12550660251) (lf 12550660251)) (node (lf 864796144299262110) (lf 8560036929110215540756) (lf 864796144299262110) (lf 864796144299262110)) (lf 57731273498665) (lf 125353386082344)) (node (node (lf 123708011454609) (lf 128657088397396) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 11141414950) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859795) (lf 7084324429206577840156))) (node (node (node (lf 1155085) (lf 1117002666804314152) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 12349374587) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 8560262136579375169606) (lf 48934106488855) (lf 48934106488855)) (lf 3277089)) (node (node (lf 14295474325) (lf 7822257256844736544822) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322647) (lf 855785093397463048) (lf 135802505322647) (lf 135802505322647)) (lf 15504007363) (lf 3391851)) (node (node (lf 86322065875085) (lf 954868679890862144) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305052832) (lf 738675011350642710) (lf 869299194305052832) (lf 869299194305052832)) (lf 16712016073) (lf 1026926277217255488)) (node (node (lf 125905692565667) (lf 8634103170363527299168) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 1044943976207810630) (lf 128106595147913) (lf 128106595147913)) (lf 16577781943) (lf 100066027552796))))) (node (node (node (node (node (lf 286739) (lf 102265050841116) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 128657893703776) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874296258756) (lf 1044953871812460632) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 206716307161176)) (node (node (lf 9731940485) (lf 1117009263874179112) (lf 9731940485) (lf 9731940485)) (node (lf 3288719403) (lf 134705073913950) (lf 3288719403) (lf 3288719403)) (lf 53332287348821) (lf 3408169)) (node (node (lf 10256632915856606773254) (lf 7379562420672666271798) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 999900281473581064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 3342703)) (node (node (lf 720662262378037388) (lf 8412724209487914467392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 792723704437407766) (lf 13356277955) (lf 13356277955)) (lf 109412288176133265261412394) (lf 1026930675263766600))) (node (node (node (lf 7158066364012550996100) (lf 1008892084881113116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 1103486371437723656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13557596300) (lf 855785096081817648) (lf 13557596300) (lf 13557596300)) (lf 1999036)) (node (node (lf 1433739) (lf 1117021358502264872) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 1103489673596534846) (lf 12819226791) (lf 12819226791)) (lf 136904298930377) (lf 3522869)) (node (node (lf 14564139159) (lf 1008906378532274230) (lf 14564139159) (lf 14564139159)) (node (lf 103916399583387) (lf 6272586616372495335436) (lf 103916399583387) (lf 103916399583387)) (lf 61029808136231) (lf 3391869)) (node (node (lf 12819112095) (lf 8634085142770878251080) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 828750302701420570) (lf 125908377182403) (lf 125908377182403)) (lf 16040911023) (lf 125353654517846))) (node (node (node (lf 13221798021) (lf 9150638988642703196188) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 1103478675661520916) (lf 102815948431523) (lf 102815948431523)) (node (lf 1071978770998051014) (lf 891820490707484740) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3195149)) (node (node (lf 9731940489) (lf 8486367059599694495788) (lf 9731940489) (lf 9731940489)) (node (lf 483379) (lf 828739306377019400) (lf 483379) (lf 483379)) (lf 1826911) (lf 3408201)) (node (node (lf 972878685320413320) (lf 7379562422871689527354) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356244535) (lf 738675011216424980) (lf 35738356244535) (lf 35738356244535)) (lf 135805726941351) (lf 85770967367708)) (node (node (lf 10805829789) (lf 8412724220483030745172) (lf 10805829789) (lf 10805829789)) (node (lf 56630151028807) (lf 8560081971703559094304) (lf 56630151028807) (lf 56630151028807)) (lf 811091) (lf 837755296490520604))) (node (node (node (lf 13490004101) (lf 12214255656) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292645) (lf 16442933274) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200348022960848916) (lf 108864402407486) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3195163)) (node (node (lf 14161240211) (lf 8634085127377715462188) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 87970057289736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123709958062240) (lf 3539297)) (node (node (lf 18143888236557) (lf 8412724206189379584058) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 972878684514615316) (lf 175926223028272) (lf 175926223028272)) (lf 66527500738601) (lf 900819990092513334)) (node (node (lf 10699552943005631823907) (lf 1117015860944044118) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 57730333745223) (lf 11812503600) (lf 57730333745223) (lf 57730333745223)) (lf 2007269) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204357) (lf 7822320292945868685340) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 9150639028225121796196) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044953874296242312) (lf 999900283486847014) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 136904835801273)) (node (node (lf 10537246853) (lf 136347495612456) (lf 10537246853) (lf 10537246853)) (node (lf 4228243499) (lf 16443031590) (lf 4228243499) (lf 4228243499)) (lf 66526963769431) (lf 3375405)) (node (node (lf 10671546515) (lf 900819986804178998) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 108860778528776) (lf 16711622839) (lf 16711622839)) (lf 1603338648727339076) (lf 3539315)) (node (node (lf 846764701413179532) (lf 125357211287616) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624729795) (lf 8191102048734865047574) (lf 13624729795) (lf 13624729795)) (lf 130857656139946) (lf 13422878792))) (node (node (node (lf 4630585349) (lf 1116978477548617756) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 1103500665089097736) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 107763951239216) (lf 1695823) (lf 1695823)) (lf 3260675)) (node (node (lf 1695879) (lf 7084369473998944649260) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 16443277380) (lf 35737416605737) (lf 35737416605737)) (lf 1117015867454554312) (lf 3359035)) (node (node (lf 12416360585) (lf 8412724203990356328502) (lf 12416360585) (lf 12416360585)) (node (lf 855787295844221082) (lf 747687707492532236) (lf 855787295844221082) (lf 855787295844221082)) (lf 131407277777123) (lf 3506557)) (node (node (lf 14966579355) (lf 9150611991234194735176) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 11007115290) (lf 125908377215173) (lf 125908377215173)) (lf 1949928) (lf 704523))) (node (node (node (lf 319495) (lf 1026915279751708712) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 16442884116) (lf 129205167022243) (lf 129205167022243)) (node (lf 5704933395) (lf 972886383511928902) (lf 5704933395) (lf 5704933395)) (lf 3162383)) (node (node (lf 11879456905) (lf 9150485875051465343020) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 81372987424776) (lf 12282388643) (lf 12282388643)) (lf 123160269275294) (lf 3375445)) (node (node (lf 10404224882845128286218) (lf 7822320309438543102010) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 106115691405487) (lf 87970862596116) (lf 106115691405487) (lf 106115691405487)) (lf 8781695141208057757862) (lf 1053928083772227612)) (node (node (lf 123708011454623) (lf 8486529211176512684116) (lf 123708011454623) (lf 123708011454623)) (node (lf 98530627489893313900199942) (lf 108862389141536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023669) (lf 1008892084880736284))) (node (node (node (lf 221195) (lf 1116994970222805032) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 16442982432) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109380) (lf 118760409858116) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3391773)) (node (node (lf 5704425491) (lf 9150611975841031946284) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091735) (lf 11006967816) (lf 105015777091735) (lf 105015777091735)) (lf 7181475939) (lf 3457381)) (node (node (lf 51129505521685) (lf 123157785346106) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691389089) (lf 111060607123476) (lf 106115691389089) (lf 106115691389089)) (lf 136904835916005) (lf 1035927978913873974)) (node (node (lf 15235063971) (lf 15301640278) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 108864000524358) (lf 48933166948361) (lf 48933166948361)) (lf 8121147479) (lf 7822239228152575868956)))) (node (node (node (node (lf 1335431) (lf 9150485866255372320796) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 136354877866086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695947) (lf 7969885243834116915238) (lf 1695947) (lf 1695947)) (lf 1121530463204868280)) (node (node (lf 647215) (lf 1117015860944044072) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 16443113520) (lf 7449600047) (lf 7449600047)) (lf 66526426865737) (lf 3522861)) (node (node (lf 10134659209) (lf 109963377180726) (lf 10134659209) (lf 10134659209)) (node (lf 34638576050203) (lf 118756383326216) (lf 34638576050203) (lf 34638576050203)) (lf 128108474179749) (lf 3424633)) (node (node (lf 6375612447) (lf 954873077937373256) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 999900282413105174) (lf 1613893) (lf 1613893)) (lf 7315742765) (lf 1008922873824018516))) (node (node (node (lf 10000343173) (lf 9150593952646429409308) (lf 10000343173) (lf 10000343173)) (node (lf 1333122667527872520) (lf 1103473177566429196) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 7449731143) (lf 8191327243009885143088) (lf 7449731143) (lf 7449731143)) (lf 3449251)) (node (node (lf 7600842271574581133446) (lf 8412535047308448284716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 1103503967784779846) (lf 12953460911) (lf 12953460911)) (lf 14161633435) (lf 3326271)) (node (node (lf 14563942537) (lf 8486529194683838267446) (lf 14563942537) (lf 14563942537)) (node (lf 12953559227) (lf 1071946880663797772) (lf 12953559227) (lf 12953559227)) (lf 131407277777095) (lf 105562176487435)) (node (node (lf 8191210140627843104918) (lf 9150639012831959007304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295801989) (lf 972878684917268506) (lf 14295801989) (lf 14295801989)) (lf 1900720) (lf 1053965467167572064))) (node (node (node (lf 1368199) (lf 837769590141796392) (lf 1368199) (lf 1368199)) (node (lf 8633913990596238000266) (lf 134701181485078) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728707) (lf 13557497930) (lf 1728707) (lf 1728707)) (lf 3195157)) (node (node (lf 1812111379) (lf 8634031084182186917932) (lf 1812111379) (lf 1812111379)) (node (lf 837769598262853778) (lf 82472499068936) (lf 837769598262853778) (lf 837769598262853778)) (lf 53332555800609) (lf 3359063)) (node (node (lf 12550643867) (lf 8412670162993851039802) (lf 12550643867) (lf 12550643867)) (node (lf 7084410014100092207262) (lf 972867689398337556) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1908841) (lf 9060401192)) (node (node (lf 123705863938193) (lf 9150621005030519259220) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 8191327234213792120864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023651) (lf 10469310492))) (node (node (node (lf 1269899) (lf 954873077803057192) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 134701584252970) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098997070629994644) (lf 122059079008326) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178785)) (node (node (lf 14295408787) (lf 128654404042796) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 8560036922513145774088) (lf 135802102669463) (lf 135802102669463)) (lf 15369789635) (lf 3408231)) (node (node (lf 10478164982626875817996) (lf 128655343566906) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288670369) (lf 130851816718356) (lf 106115288670369) (lf 106115288670369)) (lf 136904835915977) (lf 900825487650652224)) (node (node (lf 12013887651) (lf 15704342614) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 130854233079918) (lf 119310502125765) (lf 119310502125765)) (lf 7986667575) (lf 8486322014807327686684)))) (node (node (node (node (lf 1597579) (lf 8486457122796149047324) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 1103469878763061256) (lf 127005875364007) (lf 127005875364007)) (node (lf 1925323) (lf 108863060230186) (lf 1925323) (lf 1925323)) (lf 1007709)) (node (node (lf 1302673) (lf 1117018059967332392) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 134703463465030) (lf 16040468655) (lf 16040468655)) (lf 15101272277) (lf 3391797)) (node (node (lf 12416458903) (lf 8486457137089800208438) (lf 12416458903) (lf 12416458903)) (node (lf 105016045559979) (lf 738671712144621580) (lf 105016045559979) (lf 105016045559979)) (lf 1099005867796758692) (lf 3539321)) (node (node (lf 6375596055) (lf 1008916274136924232) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 118757322850326) (lf 117111478853827) (lf 117111478853827)) (lf 16040943847) (lf 14228185172))) (node (node (node (lf 11074117765) (lf 9150611967044938924060) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1103469879568367636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 12752191550) (lf 16040714443) (lf 16040714443)) (lf 3227913)) (node (node (lf 3288473613) (lf 100067101294636) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1103509466550960216) (lf 12953460881) (lf 12953460881)) (lf 14094516378) (lf 3506497)) (node (node (lf 972865490509791368) (lf 126456051843126) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559197) (lf 127552744914956) (lf 12953559197) (lf 12953559197)) (lf 128108608413863) (lf 819740903148535836)) (node (node (lf 53330676293649) (lf 1026937269984608340) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 11007164448) (lf 1630279) (lf 1630279)) (lf 974899) (lf 15436144742))) (node (node (node (lf 40134926016521) (lf 1026920777309929512) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416781) (lf 1103490770423824406) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933972254741) (lf 15973417070) (lf 48933972254741) (lf 48933972254741)) (lf 3227927)) (node (node (lf 12013707411) (lf 1053936877918928940) (lf 12013707411) (lf 12013707411)) (node (lf 2523156) (lf 738678308946051080) (lf 2523156) (lf 2523156)) (lf 123710025179297) (lf 3408225)) (node (node (lf 12550627475) (lf 116560715481146) (lf 12550627475) (lf 12550627475)) (node (lf 864796144030826654) (lf 96766955749396) (lf 864796144030826654) (lf 864796144030826654)) (lf 66527500755017) (lf 126452897726504)) (node (node (lf 8265006124671624773776) (lf 136353669906516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 972868789983707174) (lf 1646665) (lf 1646665)) (lf 1859763) (lf 7379472334386467536924))) (node (node (node (lf 80999653353768227677749252) (lf 13422362664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 134703463301190) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232641372183) (lf 122060286967896) (lf 52232641372183) (lf 52232641372183)) (lf 3359011)) (node (node (lf 14295408773) (lf 837769592020877366) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 882806691161735176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15504007331) (lf 3441003)) (node (node (lf 103914386186381) (lf 8412670166292385923136) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194036617376) (lf 7010456384819777716246) (lf 869299194036617376) (lf 869299194036617376)) (lf 1117020816129425608) (lf 12886007872)) (node (node (lf 125905692565637) (lf 9150612004428334268512) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 13557334090) (lf 128107668906181) (lf 128107668906181)) (lf 136356019617974) (lf 7379535384781250838556))))))
set_option maxRecDepth 524288 in
private def p22819 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x104e0398412810301b4040441580e6105218cc61b06310c7630d831c8637186c18d415180de054236cc7190db11ab638c86ac8dcb1c6437646cb8e521c3a348c7290d2119be394866e8c5b1c4431646598e221962327c7210c9d18a639086288d871c8436546c18d861b02353c6c30d4d1a5e36186968d171b0c34546758d8619d2371c6e50dc51b6e37286da8da71b9436946738dca19ca380c7090e011be638486f88d931c2436446ef8e121bba317c7330c5d079e39981e68df71ccc37d46f58e661bd235cc6b90e0d19f6382867c8c571c8c31546238e62188a393c72f0c451c3e39386228e171cb4311467f8e56188a2e6c70f0b9918be38585cc83cf19fc0f340098c5e0022316c62d001118ae31580088c5318a40044d2980960644061822b005a05946944d11809e344268dc0d9009a346a69ac0571a69333603c8ccc999301e4664451b8bce146a110c057044108a602b8228844b015c112422380ae088a113c057044d096603c825884a301e4128425380f2094a12ac07904a9326e03c8c9a84af01e412b46118bca1842238c5e908e10f5e02c83d6822b015408a409580ea025228fc5e70a3d14762f3851c88ef17a423b44738bd211ca237c5e908dd11d62f4847480d7014c03546138bca184a30ac5e50c29058603b816087b301641ec43db80b20f6a66cc5f919b132ce1c78cb2995700e46554c8780ae321a694cd2900c135fe12d82009afb1404013426384c635ee35186958e121a52691c0c31a450f7602c83dc9af306a426746658c8a1c843324d7781aa041a6bac1e9040d35ce08880e8993b01e464e4d71854a16aa6b7c053007201aa6b6c57500d535ae0fd80269ad312a42744d6787fa01aa68fcd1f0105359636186c106d5358e03a807b085134461468d108d9b1c8c3664d6180f20a6405b4d5f857a02da32acd210851026604c86550211357602b829b016d356e01580829ab30a6c2d94d13853216ca687c04b02111c362b682068c9f193c04c46dd8e521c342e6469985760df2342c63f0d31198e060822b0512012c33186dd0d0a085c00380031a25198e02586430cc6343a68cc00901323464315468d8dba1a326abc29f0b55355610182071aa707ac13f46b58d6a1b743354d1f9a3e02626a8c03f04de353e0f582008ca3194404c4d4d853e16ba6a5cd3706d5352606582c09a5334a40e04d47857609fa6a2c04b017601fc0318d438c7e192211ec3170479342602b8d089a8301c411e4d3f855e0daa69ec5571a7716942d746b18e521ac2326c68d0dba193269cc0cb04ea0b02690c075019609d46904d378e2e1af269ac29b044134ce3028d318c461c5439487269a5f1a8c344c7090d1118e631c86d29a130a6c68447178e321c5a368c7290da134b616382da9a570b1c16c4361835a0d8231ac6350c45060606481809a3b031c68e4d0d813e029468646838e221a0a694c67b0c7f1c4431f4d23809e08ac69146af8e661aba693c2d91a4b33cc3024d23805a0182323c7230c8d327e2e68623193e1c2a37ec50d0b9a1bf43744d21807e025268fc64f0e42191268ec075006a0252329c6530131343e0308001020d1a6e32a80988c6318c404c465f8e22197a32ac65f0e22194a318c6310ca918ce319869a830301d40c08d0c8cb71c8432d466980c20264687863a8cc31c1433446318c6219840834d1b8332041a340c7210d01199e39186668d8b1c843624d198e46194268bc6770385345604f82c09a27041c030865b0e4218ea32bc7230cad1bf6399870a84171ca437e4203840600441054d1183c6085a687c7210c9d343601e80949a17027c05083609a1307a41104d0780ae0a9c0f482229a0b01641c383d88e4b004c012820086b71c94311435986b602c41ac4d038bd20ea42374d018d3a0b6266fccdf0d5d33fe0f981f50bc52e361098b8c99fb129467dc5e50622185231cc6390e3933e619f8cf78bd2189a67ac5ed0abe180a679c7150d3f1ca434f4cf18be60f242404cef8bca0c3c30a4ce9836a33a41ae4ced8bf6179418686148d7f1b8c31c86bf06d133662f28cd899d707bc01346a98e661aa2674c0b5099d339e19d862699cb12b466a4ce38bca189a670c57d0b5d1a860de83688c6f1a841b486370d79337e399869c99bb0b6c65ac623196a1a8266dc2c504260b9a66cc5730c21335e06882c099ab17942be86108d9f120436786d78e661b5a669c32f06620b4c1294cd18e321a82667c2bf056e02da666c1f9054a094a665c5d1194133261508252998f0ed42124cc5883e109228cc5e70a31330e2448cc18896118a65fc32f066601e40f582a304a532f658b8b1b07ce2c3a65dc339066532e619e862687ab01641ea453b8e0a1982298c3d70a6214ec2f14cb78c461bb465ac7190e5507be0f681ef0bc532ce02c843b07a932c62d785b7053e32be22280b6995b027405581de8c2f179430b4cab80a6033c0354ca980a6100c03546358e5618dc35087270c6a1c546464ca78ba632961a086269947174c650c33f0c4d327e3998724993b0a9412a4c9b83e2094264cc605192f143464ac7150dd71ca43754c938ba6189a648c5e10bb206ac0d68302991f17c4303445588a611540134c8d8c0e322e2df82d89913186c16583470631321e0f882a10451243e643890f0932249a643c48f09222442642c2130465) (q (ReplayFast.packedGroup 6 0x136436f86e10da21b64231848107c60f9457b41bb80b2015c02a8ead0f061e8439c87930ed61dec2b184c10bea0b145e28b9118322d7426c81bf037603541e386e101321ab41a482e69d5b3ab43c287811d57130475584d89d5b016402b856307923062755c44b0dbe1b8434f86d919e21d9c754c2c505b13a9e3da879b0ede130416284d90dbe1d7634f82d88eb7016402b8ea48eab016402b875b0eae1d4c3aa84c10896136436f86e10da21b646618cf107321d7c3ae8ea589e615425e3c00b0d1b005c103466b8bba17840fd431786720cba143c44307ad08f65e3822b1789052e05180a10b55001e67f822080070c5c12e8003029600040038286800719ac330868d0c9608f4001807e8c9b339c04a434b80e201bc57c832915b90a360d0829706950a1e143864c84370a3410d4ea382fa3872750c0c700d507760ee84e49d3f1c2c380858296af1bec34e4b5396a62d5c23e8b429d3b0cdc3134e9b8bda180a250c4a11a053a661cc8e9789de142a2dec5bd0b7e399274ac5bf0c093a4e0d38e309d23107c215457189e615c21d9c341012609fa1d0c3a10766009a747c599055e0992746c49f1c09366e03d80791b353a2e379868b04653a2607582dc9d0f19fc66882d89cfb01ec03c8e7c8ae315c428c4e858bf2184a741ce3309b53a0625586149cff1b4c2314e7d8bae164a5a6c59f0b612d261d5851896432d345a48167164139ee38a869f1a5939e616d86a70e3e181a73bc075001a01e400e8e75840e0a02739c50d1ce31bbc3514d43867a350a737c2c505b52c7e5a58167163d383e7078622996b32d46954e6d8bce189a735c7151cd31a7c6954e6789de143272fc07b00ee397a732c4651cc70b6c730c6a70da9397e22884be9cbb003400e82009cb714bc2f14e598e02161272bc2811a8f003400e82069a8701d403c8d468e0b00ac0318d430e0939560e9837a8c7318e42324e539c0e118a728c2a103e2088a727c29b1c8d39362dd85c70901392e34f82de86331abc18c4e4983ee07e42f14e4783d2088a58cc4d5163139160d6832902c1390e06881a7016d39060688e3f835202da71ec44307b538ee14c826703d6094271ccc950c09350627785108c9b097403f864d1a8138de14e82c09c6b09746918d4300fd38ce37187269c6301e415180b68133013404c4e2f808e009a716c5fd0bc50ae615c833d1c57023413f4e11816a028c111801100d51a6e21d8e10821b064c34d810c9c53334435e4e278126063a712c4ed0a19388e225848708c9388637a86e88dfb13b437e4e1f8bf615e43094e1d81ba058270dc3a908ed38662ee85189c2f11446814e1585460d7a709c45108dd38461c783d69c1f19d40bc4e0d8dca1bfa705c5e51949382630885d70a35381e36987269c0b11442384e0388a211d2700c57b0a3137fe0498157031937f62288587876a11d21adc59706b61bec2c34dfb875e11da6fcc0d109c206a465845898e161c042c4468f8df61a3a6fbc3b50a3937d624284e09bd3122c6f484649be713d42c64df1883e12e26f7c157097537b627c80269bd7166c2d74de98da6379e38e86069bcb13e427b80269bc7114425c4d5f856a357a6f0c3390c4d34de69b836883af075c0e480b69bbf127c2704ddd81fa11c2336c0f102f10c7618e86af0cd9376e125858e9bb3188c2dc86069baf13d428d4dd586b60b1c357831c9ba734c43014dd184960cb26e7c2bb0b653736163831c9b9707ac1294dc99a62181a6e3c1bd02ed371618e86b30e2e181a1b0c4ef0b110866151832906c100163298005043110ce03984330c9d370e03a80c9016d370600782009b7f0e1c1fb83d49b7b0c5c1a54dbb8086081a6dcc031009a02f46da87111b6f196c3224db582da01fa6d9c5e7040d06ae27d858c81c706ac07181609b6312a42734daf819e32a601d8ca88413178c0f7802709ee08226d6c19d05ca041a11fc28d03c608fa073c16101ce12e26bec5031af915062a085450bc50e4e1c983910bc50dd61ba862686e30a740688371058136ae6bd82609b530dcc3134d178cb6345a6d3c4f50a31369614f82c09b4713b428842918522194a6d0c3170336052a6cfc2770c4d36760da8cae9b3713ec2c94d998b4202da6cbc0db022936560e180810c8e19e26c9c38d077932be1558cae9b2311041ed4d8f89ea164a32cc6590c91363616383189b1700941034d8985b21a7c6c3c6bb06cd361629b83dc8a770424004c53b0011360e13c86269b030e1c1ea4d7785c20c4a6b6c64f1a2d359e00b82009ab7110c1c383d69a8b1b043114d1f870e0fe41de4d0f807e032413c873383060252398c2ab06bd1cbe1d58ccb0a311cb628b83bc8e570e1c1de423f80fe193411f47298c461b041b4438d871a0e2c2f1430785ce1aa434e42ff85fe176c183472380da347a298c0590a6108f6038823c8e4301b46a247198aae32f2388c1931aed1c3e0298d6c8e1301646b347078326343a331c1930cc51c160368d5a8ddb010c100406580960192030c04b00c1018e02580628b0f18642c345898c3216222c2c6190b09160e30c8582829701bc0a54217809e085a041c06d010502160368084847f01c411f414d80de053203fc06d00fd0f3e02883ce829f01bc0a7421b809e086a10cc04f04310426026810882170134085410d809a0432083c04d020d) (ReplayFast.packedGroup 6 0x189402c8b7716ea2f92589c0ad013a2c4a5bbc00b1acd2dd6056809d1b520b025b4c16d16d12dbe04e800b04de0252315c07103c618aa5b5c03116d302f40404b5f82da36525adc00b002e360c1004b458062196605e8658963b1464514c5dd08e900060008053160600045144b0780a62b9a568c05900a62c3c63f8b1a945328a456846ed80aa014c56b423d802a002c24f8102800300043768059189a04cc5b5420585ca198a096c4f30a3100060008059178a1bb400083e502662da2000c23d0dda04cc583812d00aa000423f8b44800304b45838435047a0f7c2a9805700aa2b441f58b75168a2d6c0cf82051646108c5b7872316be01cc02480008e4702b404e8da91b3e0b02102c3df0aa600ac05d820516be36a402b8b5b015a027402482c10b5a096c5bb82950e45081605d802b00ae2d6c024800b002e0a243918b5504b6145c1024b0780b22dac11e8a2982661bb206cc0c101b11ee635382de847b1bb411e846d16c908f602983df0f7208f458147b980b23132396c5ef0c0d036606c8b068ddb04b437687b90e5a28a45728b19098e014c23c84e10f4204ac58e4b1980b2014c5874a2980b2015458c8c7917ba2e6c618847b14512c6602b805507d2306c5cf8b1918652e463028cf305b50006061822b0512193c04c863b0002018258cc47f145308ac3ab46ed8dda1cb602c8ad116d60fa45b846ed825a131c02980170e5a1ee427086ed02562c645148ae508f21e8458ec4d515cd2c6658883e918012c4602c8bf88f7301643dc8c4d07d23162574c05900a60fd465e472d87be016431385530e5a2acc1f283e918dd0fd61f483f495cb014c58b4a29898e016402a805315ca2c4458c8ad508f61e821fac3eb190104b65748b1d07d22e4409683f5145231625d1c59905be2de67388512963b2e4409683f500b228a462646ed84e61bb2574c3f5025a2e443dc8a29825613a23dcc05316051ed619c81608e5b01640298a2f14560f8451446c99a4a39ba2a9c019001617a42f383bc87eb2e441fa85528d8f393429443f597220fd41cb8c4a87eb04b45c883df00b204cc24f8c49189a08f61f58c5d0e5a2fc2096c12d07ea08f43dc87b4847b2e4411e86c700a62c0c11e813317211b1e0dd83df00b21b1c0998ba3181d1b1e1ef80190016312c236856d077908f61fa8b9115d20fac1f486c90d8e08f2574c0af0156014c64184cf16391ee61e487a08d930f9463743f5825a06ec3dc805907ea1e5c24b8ae918e90fd65bc8b910d920fd4625c05902662f125bccb910d920164029813316011b2670983f5825a06ec3dc83df07ea1e5c24b84af16f11b1e00b8c4a87eb04b40dd87b9072e0ed43d9856519060fd436386c90d3e1c6c3018d898b7e0b6a641c12d0376320c3dc4c9f8e2a1a7c7374c8389221e8263cc05900ae30525e3cc7507e631e25c8cb9100b22daa5c8cad107d62dd45e38ad0960f059c5c84ad180a62b3a096c05309a204b4583875515a12c1e2688b06846b1a8c344823498ff0f8c5864c7b89de16542864b07825a2c1a5b6c4f30a352c1e0dd80530aa62c1c58b455380a604cc581412d8aa62db4099812c98ef182460cce4b0e292db660c83e907ca2db42a9801718de312e60085171b7530660dd8b0717b908f61f4823c96f302bc0558059099e31ea5b6c553025a2db45bc813307e62f7602c8c7496f306ec5838059026631f25b6c3e9025a154c09983eb047b02bc11e8c828aa72f742a983eb0eaa2de22a9c0af015601642678b6c8a9f154c2eb854e97bb01645b58bc787ca2da45ee83b5178e2d525eec3df07ca2da43968b54825b2d945ee812d18b206ec5834bdd80aa014c0a283df037612bc2368bdc981f303c1f883e518a5303e62383eb18952f7602c8bc5989a2f0e1f28c488e5b0064005872c974711b42574b9d8a2e2f1a5c8c06d0056020432486450c7e197c32780610422041a5c7c4b5085119660b68658970b172c2df848096bb107c2c64b1384ee0b02583c499091a1eaa57bc09308592ba61ef8ad9837612ba3d4c75d0e291e6e73d86088f13166428946598102196407947858982136a3bdc2c10b6d1ab619d86ac8edb112c678476b867a0aec1c047698bf60c34309476788fa2e123afc57d08191d6e02b8bdc8ea71d4c3c284890f411d4e24384930f0506ee3aa81ba856339c416c41bf8d0a0ac20ddc1bb18fe06ec3d687690eb6016402b80550ed62e3c5ce83e9061e1d7c3a9876719b206fa3afc05500b22e7402b8b8f0ed215f45d18525045e33643af476b80b21eb423e8c768ed3016402a8053163a2b6423e8b1285c70b8c6c4475b80a61d5458381bb0eaa015402c805718c231445cb8c0f07d211f43c18cd50bf217ec3d4876b04261d5a3aac0af047b02ac26741bb837602ac05784cf0c1e316a0ddc485095a12943bd83110c1a0c3c09981390eaa06ec3b88ea70f5a17dc02c80570eb6154427584fb0f761e7c3de87c10982112c162823c837714840dd82130eda1da4755876a8ef702ac05784cf0ef6184c2fc87ad0f120f243df4789895a1e3a3bdc05918a11dbe1a0809305051ce61a08e268d5b055c0c4423d8b2a186464f423180ae014c118823d15d108c602b805315be08bc1188bc2878f3984696434984562f8a0dfc2130f1106ee02b805303761e243da879b0f521dbc260844b0bee))) (q (ReplayFast.packedGroup 6 0xc740bc426d80f609b4313478b81e2383a3c3cd310c111d4e5308a8f14de2aa454b8205145909b672285e50b6e16cc15285ab0aea1d4c136816103461ed42578aba84db17940ae81df04da1ed455d475386fa068c05b80010f161e1c3c1878d0ea618642ca85ef1b912b46010815f04b22b2615285b28f6b1ed463884d517992b161898aa28f6b117c5b984d5169d1e862478dc8852706f414940038516000a3adc1b3022902660608098800b02f4002428f851e36f231fc5df0c7d0fd62f783f486af01d41ab473b8b2a3a6239bc29d1c851cd60188db48e670cec6ff472180561c82398c03116d11c8e2ca8d408e3306d439847118982388a384c04d0e211c1e06787088ddb00d475046db8542326a33ec1570cf712ec2f083328cef01bc0388dcc8cd3111415280b682ef188c33a81768cbb055c1a5465983d20882329c2cd060119462ae85991c49193e14d82268c8f1bac34346418042003c103463f865e0cd419c8ccc8c63089c1548d5881930324399462b83d2089229bc5df0aa113262f083048437365c0a341e383c6086a209c04302050fd6245844b09050f162fe84f30a950dce1b9871887832c6c1b9c3f5178d0d5e02980c7195d0d2e22884ba842b06bc70e42118bc60e34107c4ff004d041e29b828681e707c466440c597b608ac5f240998332345c68d40978a0210742c6407f8536088a039c0410129006600c8797091e1e4a00cc49509161e82000c05500a600042648ad700aa0fac00c8ba1173a2e2a024c22b051219a200cc0550dda0f945cc400580622d7a000c4c90002085436d800501e6041c1ef85530272014c04c801900fe2c545738ac900920314108404981aa014c1088193070a10c403980490512083c36684128033002c1ef8019077a116c06a805700a600c404b865915c1025e0298049012d026609c805700a6012404c8af5012f025c57342939c66137204bc03100da03540c980bd012e2da204cc3df0aa604e40298ae715920264108c72315f502661ef819300a62c54218807300ae2bd42a980d5009203141448099042218c423f82e105ca2c2c14984d1038607140b283630c4e0d5c56e429383760ed4257410787be1b6c0798553000a085409c800101aa132402b80530092108c149834b06e62bd4573819302da02f45b580978c92191c32f820f0212025c1e0810686e700140298ac8869736a4056809d00a601c40368ac50c4e0b8e13482c0852703cc211800500a60a4c0368ac885271b6c00282150272014c57380f3084600140298ac90326001400080d50992015c029804902da02f45b58647041e2bd41448afa84db17a425740998326031404c41c184021472079c00500a60704079806d00de2b243da8adc81e70704264800500fe014c0798afb05121b6c10a8139160e03140c9800101aa01241078b0d04da0e0c019862a84db014c57c8aef04da2dda0e0c4c9000a01fc02980f315f60a2436d821502722c1c0628193000203540248b0d070600cc14982e30422083c0e0862b02c605b457c8ac916de2bba171c05300e201bc39b8af915ba0c2c10c837c852701fc14480c5015a02ac029836306ca2c2c149834b06b90a4e0298b0d00660e0c0c9807f01aa012410786470c562be45778b691aa22b22107c65d041e1942108c67b0cee197c327820f878a0422079c0050db6085409c8001160e2b4430780f300a618941b98b1316ea0a4c56440f380a60014516862680ff015c0298af4800b13241f583e500021b6c10a813900ae2b6403f8005183a304c5ce875a800b0f7c1f2873b00920014079872317cd03ce024800507be0f9439d83eb01e630d413a8b74800b064c06080d51a4608ac144863b0c7e196c340870707920f1400240f3832603041ef83e50e7603540248b9d0e4630bc691822b051218ec31f87350ca6196c1e2870680ff0f941f582e300fe2cec5ce8b3e80ff0fac1f2805700fe30745ce8c1280ff05b403680c1005a0f7c024800b002e03cc030820f0cba191c6bf807e841f064c060802d01aa1c443838211041e0f041e28d1885c70fac5998c030eb6183c1ef83e50e7603cc6918be70c4e0dcc5ba829384b62f72079c16d00da064c06080490c761904079865b0cfa0a24149871105c6070256cc3e507d62f345ea8b9d177d1cee2a98aae8db7132436d83e907ca2ba46378b9d18011b6e57284c908fa1eb2316c05500a604fa10ac0530db62c0a083c03100da03540c98b69017a1924322865f0c5a193c10a81068db713241f58059178a31745ce8bf08caf067c23f81088993016462684c90cae2c6402c86db173a2fe236dc059178d132609c84c88caf132458c8059027231d41f78c6c89931b6c02c8bce81e7064c06a80c1005a012431d863d0c82196c32786570cfa1c1c07981c308b613442648ad88db71cec02c8ab30c4d120622585ef09021b6c6f3473b963200040758c0f173e2cf403e816d030e015c02c8c150e762c441158b7704e630c259ec059167a18945ad8b10973f01643da8b9f16790d5e05680ab06420d5a607c00101d60154029813c973f00040b68b190156016400a8c0f02c20ce4193873d173e307a607c05700b23054056809d002e0cec1a0833f04a2307c60782c11861303e0b680c1005a38d23dac0ab013a0054005817f0f6a02525cfc25d173d2f766bb8db8973f) (q (ReplayFast.packedGroup 6 0xae459fc5e719711d0e03d8c331071154e261882484871d0c03d83390e8a106c1238553082e324c25d879f04851d0e04284c5098201ec19c87450836091c2a98417167e20e42708c930976090c25487428e5306f43944bdb9ce20b725e7cbdb12fd2d3e2ac8e9a92ff16f45e747c18aae16ba3ccc3950a091df62f685610d911de66b287028e9713cc2b6851a8e8b11640af84ba8b871a9435386d30c46170c233468d986a27fa06ec40700761032042c339010a19f406e462d887e16aa06ec0dd0503179c6f041779abe1a340fe827a81bb021419c867b02ba057c0a48ce3082e106c03d82b9186603740bb89c9138e272c4418567199905de19c89dd0c320a043bc87450c5a1e640de807d0b2a05da140c33900f6357c5a7868d04f609fc0f6807d065a0d1415585b50aae333440e897f0d42371c33786ba81bb01ec0428417067219ec0ae82b9186605246718c19001603743e0862d00fa0a043a5462d8016005c73a4281995a0164029800b002e18b425782070502108c20585570c4e33343be4c1980f6021420b83390cf605740af841b1abe1a3413d81ed18320cb2666c61909de165465b850c8f530b143d44c33867213942708de10baa173c1968c1900aa015c056835f02720c1260ccd5f169e0aac2d9468d9abe009c048827e8573105c19c807b19720aec15c85d30baa09ec13f84bb065a02440ae834f0d1a02da3d9c61909de165474f477d8e9a1ecc3be4b4f9abe38ac05b489b8ad6157c44d4b339832181a58cc5f112592b66059835e8f6b0e243c54797867a338a3c5c4a508dd068e22884bb1992105c3c58b4f034600840ad8ad88347114425d8cc90f2e32bc20d84170bd201ec58c8e490bd607ac0fc8df7029208e42088627034609a45998ccd15a230cc4d88a0109321ed44b94ccd943226e44bb8dcd0d661c5c30286070aca12644fe4b338bf22cca4f2c49909222792664c5e91bc132f6000878e8f1b00043c6477780021dda657c4a31a05327e0af82470486009c04683b708591e862f787a0993706b41ae4c8387562bda63fc2ad06d531e66a5860698e3123c4df4c4b891627821b0c59506c130d624389ec98672b445094c1f8ace22a260ecce31431306e0e380b6981f07440c54be78bce32925e2c1d509c91b7630c84f10bda1b745e24bdd83f207ac28d4bdb892a2f5624589e48ae30eac2b84bcf8c0e2b9638a869f0da22b925e6ce6108c92f1e3d48608978b1c543024bbf868a1a825d0c6cb0cfe1c546688d890c092dde2b784f316ed2e7e0de817a825b15bc0964b9d9c0e119a5bbc5f90a952dd666882de932f123c24c8996878303c45ba437386e60f025bac1bd16e739bc714836a96df159c64c472188961c825b5c013040d2da629a8d70967b10fc2d94085967a0212589c44b1625086e10d8144969f005c0568258967b2cf403d841b082e2cfc049834102aa054c5a7825916320a64141804715ed2d7e6e68b5b99be34aa5a7c01703d6357c1414b3f82ae2cf665384ba967715e428d4b1581e21c42387c57d0b6d02160428b150976174c313826904e2105c20d870e966735c42d94b1984b202b4013472181e22c4a387c721085a16cc38782a5077a004412c4b158976174c6f04b138bde37a2588c04708592c1e1d6842c95f31a9c16d4ae9993e323a570c6d50d4e39ba513c3b90f3b07fc28e423d8af60eac2054085810a08f420b81a28e9f334416d423d8672189c123815f082e106c03d84e1047a154e04e808d0aa508f62f3823900f61044121823d0f3a289c3a741a38f1613940d181610042005456cc2591ac22b22554c3b908590436026810c944f03c452745898c321622200c141080204f24d1c0f112d51d0e00087428e9f1d34568874e92d711a44aace6105bd1e0600087808f3b1e745688798863b06f40ba4085863a1e2c3cb8084900312bc0a047b7854a16c23d9c0f1037a28fa3cbc011001e096405881608f17028404f825900420582042c417010a179c31382690e41037606e81028ea7124c24a848713451cfe18981408e4316cc2db82a504db15b42d54085882e09b4216831d08360ef404282690e1f16dc195c5b301c715d46b8408580f62ba40718627010a1c3c14c8259002e008405b8103034628f45278a6f02da2092042cae901c6096c390829904b200840f88103147a293c01880f101de0214324865f06551c8614181eb040d0cae5478aa91b5a298218ec26d082e106c03d825b0672057c1958329048e189c18e82430aa7009c2168047057a0a0a18ec5cf0016015402b8103061210b42a983df147a293c18e80f10f3d0c7602b805500a61c8439f8a2714460b9450e426d882e106c03e842304e20244046826d00f6052411c86270bce1d2c121831d12aa271c3c589c8863b05242f38239063a1d4c078883310021e2e2ca8ae08ea71d4c0588e1d149d1d4e12c80210206293a18ec835063a25aa121c24302ba02da3a5c7b30f6e1d2c3cb85950c321e2a136c27104d609b456c80e300f62ba4313870f8b6616dc15285ab04b214e43878017016e068c3a94ae9854639140d68015016d2b6611c807b0822057c12380270f3a2b44736879895a318642ca8ad884db09c4736827104d62b441364ae588ca172c16d426d820609b2570c61b1ba92b7638b867095b313bc2c447b5858e371218ec0f1058e) (ReplayFast.packedGroup 6 0x9741b54c1d8b2a165c4784c0f872e03ac23a4bcd9ce60b7a5b9ccc901092d3e0758e0495d317f41084ae181d612142384ad1891e27024cfc5e5059a17ec2f1498d859a0cd239dc5951c723a5a378c3990e7639fc37848d3996e3a5a405c6a719151e0637286bc8ef3011c1de473d8bda372237dc48b13d10d3e1a7898c8c6b237c31642a38afa12b430b42098792157c248820884db13043f942098c0e1c6c37c852883bb0b142fa862e810b07740428c33104902160ee8745082e021403d82a30bce082474e863509c21394242826d101607344c088db00f61e0405b88df0aae27742cb89df11121824157873d0e3d18d60ee82a30bce3a74042863513021bec4ee89cd0c32165c26181bd0ef11bee46981bd0af216dc156836b0d761a7c75486fb11611de62bc85b7055a35141b546358546077403d80850e8a082431a473d8d821a5c353836b0e7a0992347c51f0a360ee46f6463593ba236c4e689df133a18642cb84c3093218d2151c1dd010a0a8c27084ab09c2121420889dd11b627544ef868f0de61bbc353871b19190a8e0ee808508220a8a39ec16d05bd1ba663889c68cfb39c416f42a393ba236c4ea89cd0c321654261877883bb02140ee82a30dd2179c74e84170cfa13842728485037209b4405873d1019237e6a685b68e7b1fa442588310bde181c38f86c11a7e1f5a33ec08503ba0a8c374873d0cf922766ab85b68e7b1fa441c88490b2e130430c86230d4e1bec75487fc8cfb02140ee82a300f61d1410486e90fd220e440c884b1092130424986190b2e18d2151c33b082e055c33e84bb0bba178465f832f0a3a0a8c21182530316227400b8e9284130eac2bd82090a32147c19d81570bbe32fa374c6e909ca13840ee85e71d3a105c1368085101606e424280f1098a25fc50c873d11f1202e2bc8d231b4a16da136c0a101a216dc13685b28fc70b3437fc5fd06091ba604281dd0bce3a7407886e90dfd1f7e57087108dff13144c988cb131618642cb87270da61c444c246e9810a1ba403d874503ba058c10486fe8f67112c387cbcd1cdd1bfe37f8a071afe23aa37fc70f0dfe124c24389a48dff06f4078873d143215e40de80f10dfe27da39ec4c50c32165c31187270cea1b4c0ba8d1708c91c3e47c88e10af206f407886ff8e221b542db86c118fd1bee1878e1e8dd303c403d80850e8a07740b18209098a0ae44bf83618916125c4cf4209875615ec21685191a3a177c11e80590bce0eac2bd842d0a32147c2ee85d7007e08220eec70f082e106c04281dd06c213842728c330f661bfc39e86e9108e346440546e98b3201ec20884ef0d1e1ba437986fb0d2e160c2cd85af0b660ab4132807d085a0ffc1de800b11be20323d9c4e108221ecc3ef84ab108d1f7e27084e5095606e43f3868f0de61b0469f87d48f671384255883e8e7b1f9c68c87dc8dff30cc4048d19107d0d860ee870f06c2212419d8c1c86c307743878417010a104439e87b30676055c33e8ce3097608e42f08361065e1bfc1518cd104a6005c44e8e3106aa2b442608ea912651ece20887e911da165430c87798e161bbc347474d8bf6350239ec8410676338c50941dd8e1e077461988488e071ea464741dd8e1e105c042807b0e061de427084e5186612140ee84ef0b2a01ec208873d0d1e1ba437d85830b362ba42d7473d8e7a1f740e78ccf15d216da0eec4e510121d340ee47798e1e0214619877916e6104447685950c321c2c33f87b30dde1c5c2cd8d59169e1a3c3ef8d310fc51de661988408e071c3c04284110e0613842728485037230cc420859509de1de4574c4ef0b2a155c473cc970c111c0e20b807b0822239c574833b02ae19f425d82390bc20d8419786ff0e060d1466886c106d206e40c48bcf81d60b7a574cae916e7122c24a882695d3165430c863511db130441c48e79082055c33e84bb0bc230d419d832f0546094c00b889d016e3a4c1aa818901d625fc2608ae9125d237e0e78cce8ef316bc2db859b055a1de2347c4ef0b2a1c8c28683970aae10b42d785b700fa166c15685830d1e099244ec08b181d1c3e0428d67179e22743878a190bca3a744c9470f942223dc2cc88e701e2286416f80f1098a170c1cc89431372281c38781bd055a2dca44ec0f1098a227447688df11ea346446448ed941e34644c6489d913a239e27084e5037212146b2489d81e213141a7889d11bf166450c820305be1a9c311830f14f9227607888e705be1a94369871111bd0d3e47689fd037a227469f8e2905bd077619b8e9d03ba0d3a6b2c0f1098a0b7c4b586a5072e19cc216807d02f50d3e2ea81cf199e02dc2d9834f1ac9359e0428d669b1303c473788be9acf186407884c51ace23c46bfc619098a165c6bbc67f19a203c416f4d678b2a1ee2625c0f1098a0ae4625897e9acb0a941964d598aca1cea6a5c5731a830c3c3094bcf81e213145e78df512fd1de63bc85829a6315d42d7467d867619f23dcc7b90c45348e2bc85ae9a1315b43a5854f0b6a0f146844d19866e338a68bc449029212ea61ac48b092a27821cac02500260e5233dc0b5014619ea619c33b02ae324c25d4c19855a16da3a1c43f016d19ee1608b3c872b0e541c481c085731254121c0f112fd021620b8085067201ec121867b02ba055c15c8c330e86154e2a989cc8e87130426287428573)))) (q (q (ReplayFast.packedGroup 6 0x1432107c4fd041d37ae1d484249ba7165430c867f19a21b946e94de98ace22626ecc3a308e91d4e2cc8de88e4737643a942b185621c8a6f4c67f0a231b9466882df05b203ac2e4851108e9379e1af82ab054e153a6ecc5d319cd23d62cc859511e937562b38858992b32543044dd38e46117c16f48d78b32165446b4c95992a399a6e3c6d70e2537162fc85730c2536f62fb89e89b77398423348c78afa231a6dac3111ca936b615782609a9717e46a54511872e14426cbc0fd094a11c26cac4ef0b09234e30c88d29aff1a5c379475382ae0cec25f8def082e1d4c2674d679d5239c473346478562399a11bc647046d359638584ef1cb13566109852a906b0ea441a4d578552001a6a6c519008e08026a2c411072e1092463c4ad118d307660e84be9a830ccc70a832e9a33028c2674d178c322862677c3971c01334e1548220996f0b1466e4c9f91a2157c4794c978bce13cc7164add95ba1a9c16c85c50b7e3722645ce9505b1098e13182d8923f17c42f6891e955313e410049a9811e2aa2249c933092624524cbc2af06cd1f9648d849712211d4e05287e486c30d843a98997191526665ba832c86c326641b089a8933326f44e58491133132361ea854e935326a424489e69917270c246899a98ff17c42f6893e8383009400984f70381307621e84ce97f70cbc198807916e92f4e03b807906612dd616982d5004d2dce03b807503192b7638f8dd893430a6412948c98bde17c449348c78622185a421c48f0932269241ac0fd094611da416c4490b961e6240ac5510a9a110c1ea47e5816206d466947b58bce339a3ccce8908e91e2e0f782008e9f1aec1b5417b837a19d40bd47458bda374a32ecc990e2a17243ae44a18b7e0ac21a7c03d012905d6075848518ed05be07e8476810b02146ef8175010a114432e816f0bd23784463834f106a1294250881519b21a6c421882d040612341e48bfa869f1d3c22884bb0bd237840a48a070f160d3c2cc874511920c74338cb750ce10d3e3a2834e8f17130c4c987450cea0c723a2c0eb094a381233ac6710cea334431185c505b50c867388e24863b130c18e417582de02143a784510cba12ec65781750642281a318c48f09322682285c83d0b321f92190c9931432284442489b9037a130c2b284990c1207d638e86e309b905d63a78451195e05241da867308ea11bc0758485132628644248a07137228540de8cf509862b740ba416f810a05bc0fa849d09c107d6042816f0bd237844638c1d010a114425d85e902de189c192861908222dcc385870103ea15cc2fc85e309d637ac2c141f5810a05bc30c8b730e161c0433f86e50d961a1c22884bb118e105c3a281f50bae17ec19084ef17a60e5c285855711390c862f48627064e0c946f087b500f61ef43c583b7004e080c31881fa83eb17a43138325064210442f184eb0f3207d42c1859b0f160e5c44e85b30aae0ab474b8c7f061e194a63fca0d1142321449d489d913a16ba5b9c08502de19744638bd316e60e5c2528c7e96e72dcc5004c0f8bf612946774bd388a21e2a5b9c4c31081231e22883b50f1523162fe84ff0bc51f7601e80cb01291e362f48ce68eef0b1473c474f8bd23a722c4cc0b04562c0a26bc5ed0bde27ca269c0fd08e9068e68e842c82f3177c196416f810a17a474e816e82ef159c3eb416f810a114425d8caf082e106c0bc816f0e8a01ec0d1878d02ed068e0d1865d132a212c1da845108ea303c07584bb02921864504831d0cea188c2cb88f8834717a46f0865d0346130c42541a3876a114423a8c0f141105e60b7808502f233241da845108ea303c075846f090a19cc32e81a30986392c38a84d70c0d068e3398e4b0e2a134c303417982de18640bc81a282ef057419c8c9f02ed068e0428451076a11d4075846f090a372433f85bf0e9d05e60b78085076a19cc228847501d611bc242865d097632bc0a4859716e6068c3ee88c5118e33d438a866f0b1205e20d1c08508a2197425d8caf082e106c0ae874500f60ce40d1877702ed2dce2cb808508a2197425d8caf02de0ed4339847501d611bc242814916e6303c5e987e8981f13940c0842c97a7165c46888eb11e60c7456e8cf48ce713cc2b685188b1301f421644d78bda2112269c5ed140505be04284d302de1974425416f810a2dcc26984d70b12130c6ef88e902de26220b8ccb30a9d05be60786bb098605bc69f889682df130c0b7817105be1a8c34a8e8f112d162632e883f0986377c4ff44d7810a135c2ca84510c3219fc66886e50ce5135e50984d38b12021432e8c8b08a232bc64b8c0f0e2a323465b848509ae134c7028bd30256316a65bc6090aca2062104c4f10411325e32e8840991716242618c8b191b02142288caf191a11bc1cb8c7f98fe3812646c485093e303c38a86090aca26aa607c451181d322e0428589191a13846458588991f12444f04c8d893e322e2618a0098ff03ac638c67d0e45303e375869f0ce71c8c60782de8b132dcc0428589010a197461984510c3219fc66887170dca19cc4204c338b2a165c3f0458988a232bc2c4898f199a15944bd458988a218642088c1d0cfe334438b86e50b1219ce646848508de0e5c39145899bbe114425d81490ce603ac23884850b1119ce30c87b88b13186436586bb0e4e19cc6e488f1140216ec0de8dc70b12) (q (ReplayFast.packedGroup 6 0xd9c3a2820d11c2387c1198871113222a4448861b119713042cb87a08e8b01ec39184cf17663084013814903f60b3c71c83471b9a3acc45f435b81ea1adc5af872301c21d14339874b0ada0e941dc820103d232342cd84290822262c4a689931302232c260861b04760d6a3a2cb5f0e4603d44c5894d1cea2604260861b0e8930865d984bb0cd6009a39ecc9f0e7a2f2e2b5855f11492ece0aa8e2a97570a6412a46b7816a1ada5afc0e1169b107c2144b0581d631da488c299053e163a486c4f50e96167c71d858e8fcb13d428d8e9b0edb011c28c475b8ada2d3236ec0b11a291ae60a58da48d6f028c16046b583d6095a0f6c5df03da3532331c23b16bd18de0108dc08b3b0e2401344d38b3a1ae435b44b781aa0422131c2bb0505068616a811481c3038407ac5e71941038607a80e1030b114426941838fca126448641118c6e0b6207ac7b501ea04440bfc4851bd9044607a809301c219cc2f381a10a3a147c27b84f909ea189c0bf81850306095c2ab85df0bba01d425d84c7011e13a465e802701d2049c0888263181a2f82131c07d18fe098a0f7c301024e0c220d0c0f50126038433985e7007e080427c8519007e155c100807d0c4e05fc68784e5098e06842ec84b6834306840f744b7897e17ac20f82639d2a12dc3018a1912f230342cb82c704c512de38a87130d3e1b5c69581c192ea257c4a9876d12c90686258842481eb0d84488809301c219cc2f380f5007e08046a884f90a32155c0458425082e068415682c10c4e02c40bf8e3500fa112425786dd1846303430487150d2209942cb8e5912ed06862ab803f040207a40f68d510dda058c0e08e930bb212dc25781a0851f0aac2d541a198b20c4c6118c0d0c121c5434f875b05c22f2c1a283090232047c58281a10cc60a3c5b8466397660d945d5428f81ae368435a828e83831a6c0f484b103de12bc2ff84cf05c206a40d986631cce03ac25788e10e7a31dc50b8c0d13f20f2461040f581c232f40e080750bce14742ee84f9011e30c420b80270bba055425d85df099e06cc07a80e898633a3c25f4c2f88820f5a616c3090625303675588f8928b25e41a3894497af032c75649118126038433985e709ea147428c8bb7011610642ab803f0dda01d41008d51002e163c2d185ad0c4e02dc0bf81851a1e24441a28e3317970d845e5860911f222ac4bc89971c5234aa5e5c7150e3e1a7c36083671a5621c415788c2922307a42578e6706c224425dbc4f51be6164c0f58e9e8383024c07081c096cf106c21247459326232c4ca89910b2e1d12582cbd718d60d9461b4afb95f630bc1f28c30922b054c25d491196ce2edc5828c2d181a2f2c6208d288cc72e545828c2d181a198c5e5490d921a244424a891481c31ed404980e10ada1d2c020820101161dec01280b50b4e0f546844ea78bb220526a4c5fd1ad6178a3b2c703122d03863b2825b01c216dc46f8d488eb734ac4a6473d933a26e44da89ab098218642cb873d13750bb64da856110fd03863b2825b00821bb403a85e70a2a145c75780cb0582108c1da83a5015a0a6414d862702fe061406482ed09ca3a9c189813d01c21d6a176c0410dda01d41764eb3868e08ec4a14eaf88461d9412d8eaf0b6601042f3862701921394222817f0a2e14543768075197a3acc6c7814b0b56367415483a51d4e0c4c7588beb1d6b219c438834710e93ace65e876504b601042f38627019213942228075054a022c26680b69d632bac1a48bd89d5f0ed47574e1f8e3e1b0438d86891c3e22244c0836504653abe257851706c23002756c14b0b653aae50c823b12f11d96049876501960b0414f85af012601043b280cb08460b0414d8299015a0e9403a85e70a2e189c0bf80e1004e19ac25f4ea79ad607ec07080269d43133c25e47658eca16da64fcc9f11f13a7e2c985a304a13a6e27a85931a9e146a3b2c4230ec93a4e25d8e8f82fe189a6b5c2cf1d1d1d963b285b291c3236c36e844b11c11d9604987651d363a4c28b851500821bb403a85e7029637dc1d28d6b0c4e05fc06484e5088a36742d582a901c2009c0fd82cf06261d6c1024d6b9ad61114313817f097935ae02087650dda01d42d582a90c4e061406482ed895e04fc0a3831305da35ac088813e9d373a4c0498ac904a91b7646188f911ee23cc16386dc9d27145c28a8093008201d42f38df30b2616842d18251002e37dc0458627016e061406486ed1d263a6626684e49d2b23e446d88d111c223cc301844b1b8e33c2749c4af06c2399c62c4e8f85a2009a744c2a9044539fe73381469cf71e7c24387ac9ceb21d44c8856312f5399e1898113027d06de0e381b69cb30b1c5e34e4d9a56257a722c0930851124e249892299871b446614c41988230b41b28bca81c3116425f40df81be03842f14c1b895a18420e8c1d11835390e18783009c733aa44824e339c66265271ac4cf097538ce4a68d2b0d4e1c7c30285ed132138b602a80ab06ba0bfa715c4590975389e26b86048113022413f4e23937212444fb4e1f930234fc4444b7996f20b62349c5110d2609823b2c0010ec938760ab84be9c2b028404f835e8b0713bc2c1420595d62e245ec8be317d608145de4e0f8c322772703c4a9081d35fe6bf82648aef15dc3084dff894e13a26fac4ab19f537b60ea84e889fb07546b444a18942) (ReplayFast.packedGroup 6 0x2b525d3cbf9086e30125cac04508dd1b3e660844b0d9d2dfe1258331065a177c25a85928e8b13ec3a24b29972a2dfc5944b978b3e06aa0c4c62503112e560b68b28971b30f42928c0884b30a9412c4b2d802601aa594cb2d02ca2ca25bfc169174d1e2e01c878a85eb089c11182f519fd062e19f818a863706545bf42cb85960c6a5c1c1af02c12c9e24f84e892ff01c40378b268f772f6c3c4443b8072146410342a189e615bc28d41f183e20a84110438f88760e3c1ee47ad93ba127c503400985d2042402680088f3f107c25f465d93aa127c50045bb8552089a250c65d0b76128232ec65d0c091e1607884c512fd06fe06181bf00c91e0e10e820085cf130c741410985ce0ba40ce81088eff13ec2a64773967a16842c6477189de1bbc2864699867a1a623aac0470b391d46293852318a51c2667f8224879f10c41c283ce829b035c0c8814c8d5b095412881f90b19136e0cc8108865f1cc46db8708860b13d42c740af9a2a1aea056c0c300c9027626384da802f005c04e80af0f5a02b409c8133090a1eec39687150d3e00043c784a30f3e130415c87510d5a3532056c485015a1cb438a86d1000234243c740ad815a1dc43d4872c83771a7c75440ad815a015c02a81bb1c5908c627d8dda815f02bc3e141bb859a0c12057c09d095a32f2055c3a908110276000809d002e1e3c05780010f1e1eb43dd805900a6123c39687150da2381467a879e813b005c11880ab013902be66a87c281571eb405580eb0f76015c02a80fd0ea202bc3e185ef1cf21cb416182c50e3e1dc4360830b06122efc3bf40af800233543c740ab8f76016402a848f0f8606ec095847b08f213545c1409d84621eb400b87bb00aa014c04e848f0f8633f407e8cad028902763d680af0156133c5ca809c84631eb407580170f7601540298015001639ec3cf81030e221b5436986d10d4e1c7436f8231028a06e45ca878484631eb405780ab099e02b4696877306761cb43e18cfb061e0d7c6f781f582ae1784197409d80b201545cb8c6108fa314200bc5d90f06005c6cb87bb1cf607d200bcc8d03ea121402a8053195a04fc6468cad0f761e0c0dd81f509aa1d5424285cf0bb202b4055809d00aa014c00a800b002e040c0a28e130c1612ec00081610f1e0ebc1038de1058208c43b047838f7607d43c187c2803312146ee801883eb07d45c681bb0f852e363d68b8d03ea1f0a5cac05900aa313c23f8b94971b17ec2fc877100021e3c25687bf00ae015460b8b8c83eb32340fa877e99eb130467a8cc083eb1eec6d081f5037a36520fac7bb03ea130c6d08d958bd6181c38a869f098e36543a841f58bd61eec0fa86069b431eec64680af0156133c3bf85eb0c0e1c743718b330ea21c5434f8d958bb237bc6a6cd2b0ee534de0ab8d2986760cba68ac6b11a291e0e24787829a0703c4737478380021e0c2ec8d029a2b0b1c18d4d0989461eec02a80530f3e1c4407580f1027a074c3a84d03890a340c00c4cf5872e1022646c7550b9e17646464b8d971a1d82646cc8d0975305e02c805708fe11ec3df87610426305a64fc3af1c01323605580151d3a189c19f816098ff1314234462f8c360b1c317482d8d3e186c163882d0c5d2bce5798527160118e631c860298d70aec2db4c4180b2014c11e4c398bfa09842ef8308986f0ce46e84a2994521472618c5491d11160e2ca8582984b16546ca4c238b2a3a5a1abc1b506ad1cd605e8734984317ec1878e8081b3013406c4c0d8f72097e12f8e4b0e9d301e0788d2c978b127c2384b5f9a6e18125abc29f1c812cce0de84c309b5072627084e9039232c2215c07500f610aa4c9c07700f612fa4a2c5a70b691cf627b83a70a311ae64fc89bb0912277a001c0bf000519ee4c884f1132518f62ef85d70605124e333863c872b151c2f1435b836a0d72130c5fd0aa1060e0c1849283af13e40fe851a82ff12bc0a2416f928a2652070cbe702de05fc07041c18b4624442d94187847609820b7c0e1090a0d841da816e81c303d407085e706b6339c0e0873d0ce61d2c2b684f3008e358c1d284290b6e237c33d839503ae139410084b503d220540c385eb01d62ccc5ab41c18bce0d6c67380f501c22d7c21683b5178a131c35c855703822d5e47c8a190b2e2d5a0e0ce5903811ae635c85ae838325d44a981c11b8e33d235cc6b90b6d2d5e4ca88f9115625e460682af1b5634aa2c2c23b1a562d5c2c24b41879227e2574c3b50859253630d861912ed0d6e070842d076a0d6a470c3b50ce51d162cf858e8e7b13d43a5856d0b3e2edc2c786db02e10d6e1ad8b5f0e46345c50c88f913be28244bc8597098232d235ac14b0b69167603d859c8d1306d4197435b81ea1d141ad874b0ce60ee410081e903da0e942798ea7192e0c4c2578c5886b71d145af872306b6038439e8689095e30e45a0825d180e1ad461248cb898222223a2cb5f0e46155c30487150d3e15b43448d2b05b225dc4af896f12ca171446546898e4623822a2c09b014e0b021cac09d015a0b021adc0f50d6e179c1ad86730e9615b427983a5077218dc65581ed0402005c00e81e9191a3a9c1088ae90a8a12bc1b9876486b7038421480f506b62d7c35c85ae86b703d435b839516be1c8c65e835b17561b7415680e10aae182421689a90e2a1c6c38f85150a2e1a7c35886890d82))) (q (ReplayFast.packedGroup 6 0x2a940f1c4411571045e018812f025229aa018c2bb0bca00c41708313154100c605d8a2d14de06e4274811704d600c4551875900ce02f453d4117817628b401881b9157601d609782bb0bca0c4c17985e50bd213a41b08067017a2a6c03a8035888600d205ec5e71ae900d66188549004a0f72018c0bb0b9e17542f282bb04b600c4511803515222a2c189812f02460c245228a59003236e423e847b146e2a3454986ed06ae01d61fe85ae806b04ec545403184d600d408b8123149206e401a82bb022e0494274812301760ad455181b90c4a0ab412d8a7b1a72099c0c78a39152a02f40b68735006208fc3d386490d0634440f1855d046e31ea01ac26b006a096c03a812f154109ae05d8a2c80eb28f45278db914c100d63838035154217542e785e505760c4c18482bd017609d402c80751442295c37683fb025e2a1452085af003211ec6ce8a86806b1c1c2ea85d104ea09ac0fd80bb156a29ec516807500a600d4376813b004e0e7420347078e0e09d453d470784d616b413a80bb145a36bc53380350e0d299e2f385d10b9e17942aa857f14ce28b42028aa694cf04bc0998408817702ec5418aeb14cd02ee5758a3d04b602ea575c2751505299e1ef8a6708592b1602281029573179c31282bd1abe358403a8e56956b179c3208a82955f2abc1f28ab2955b17945624aa795762a6e54d8a5708fa29fa54dc019149d298e23e847914c5297e23d8018949b297c55a8a4d156e006243bc44307b9043e08780e88f931f2443b4a6f82762a82395c0410e55299e2f385e9008e10a452ec38907791dfe2cf877e94672fd45ec822f15d5139e0e684e683db07b410149e38982130c3e54161814a02da072c0e502c1272e492895f068e2602488c965125a0d1c4c242e39222168c2d8400d997a16bc2d088df0b6e00343088e7d1c82176427484cf035e1e7a00fc61b12a5003666285af0b42237c2db8cbd001a007c0d780b701962e3a00fc5af083e12ac2d088df0b6e0b8c671400d801a007c1e78e5f0779270601d806a85c712fc26785d90bba027c309859306220b8a415c601105603824dfc44b091611924c1c07b00f201dc19a85e1097d25f60788b5688570ed4215482b80f601d41d58426814b02a4052807b00ee3a822a5c5db0bbe152a408c4a908191ca626187288f572c7c5a3470596562e940b48b4a817702ec38247a580f201dc1668cba8527130c14945378bb614da3d1c07b00f2164a236c46d07790cc603c807706720cc211ac23505b91e761d5857b085a147c69085b68f2b1a6c21442d7804a008c16b4793876a28a23aec5951acd1d26611873b0de616fc57c47478046115c39bc4bf170612e2362c6210d7b159c250465b8986130440e46578672136c123899889b7009c0af8bfa896f105c26584b8879f01e403d8d8e86ef0eec3ce436f89f207f46fb40ed859203b416d41c989861b2a077c5e71959018e0908302803300640318aa080331d242f285d30e8e00643d5406398c2018c1bb82ad037207242f285e901de270c4be836b0d761af434f8717191503be630806306ee0ab40dc81c90bce179422f80ef092a27b44c1836b0d76071e375810b8eba172428740ef8e92318403180d1026a20ac67a84850bca279c3c987a301de071c3d2873681df117c41587490392179c24a8c35139615d44f140639022318409a882b0f2a33d42f48a2d005a26f4031863b0cb6042c1fc80ef1389042e3ca802d137a018c31d865b0d8a1e5467a8ab314c20f3c06a865709b62ae455e84b514cd03be63085e508be03bc52e810b096e0b841b78aa6937b030c54b481198c204d43ca8cf5039217945198a65153600b406a80c3102120ae3a487589023018c31d865b096e042c55682e106df0dbc18947378b9e17542f2873706ee357461647958e9217942f4879483cb079416c479587be0d823acc5e50bd20d823a4c48518c207543a381c9137a1e5422f849701e21d644e588110e9229bc415479598c207544de84850e8e07640e681c90bce17442f489bf0f2a12842ca89c109c2070405b843d088a163267dc5f11a4a3aa267acc61023e2a8266ec0471b160ef2630cc6101e233744de8497092a20446b4879299bb03ac2f3873918a132b613a8202991b172416c4c618bd22712628c20315052d7e2f38039040e07ac10186250dda32ac13f47078c4a0ff438386ed04fd29be2ba8c4e93c3166425049cb89da17b430287150dd6143a26aca6f09aa2af23d3c5e70bca1e9c41f44b7833a12da3acc5e70eb1234e2ca88d2937b17942f489c301e220ba447c5f116bd20de41b80f113951cae2f385e90e5520a60598cb08f4f179c2f4881d092a20ca3d2c5af088610323acc0f110511d5e34485ae8393155c24285e5137a1e943ab888f0eb203c424a87cd0392222a3d2c5e50f4a27e20e4c82703911e962ab84850bce12542b389e10f4e1e94627c5b71bf213a24dec5e50bd226f44e14c1781e21f3a3e4c0f10f9126f62f385e9137e159c440482783b213a23c9c5e9104e03c44de47478bd21e4c0788746956f11f423d8ab6980b17f41844bf98bea35625edc5bb0c9e16c25dfcd2f04652d5e2628cdc81bf037c0134215897e085425c42f98bc6155467f82f895df2bbc1f48bf885f30a9c17c822095ab0ed42374689888a2d5a028c1af0d110136025804d00a2) (q (ReplayFast.packedGroup 6 0x16635f84dc80ab0e8c237405387ca304a000c0011979005e07887de8003005c000800b83b635a2000c001114632f2000c7610016000418780550f8632f402c805308120e5c3c78b7f0e2a1bac28787bc80ab01543df478f988232f202accbd00b2014c2ba8811002d000600080550f1d1d7e1628bd8815713b451f4055801601640298313095a1d7a005c01700a6015465e84a9028a07540058cbd00b2014c05548a38952005a293c52717dd227e2fc86148a4f149c5fb47ab8f56227c50585691365227e2b1855d135d1eae43e889f0ab6228a2a5c5df0bb617842a88d570a951c361da8b1c8b97170c16d85c50b962e72382c55d19091a5e27c81e90a3510ee61183c59c1a160a14fc7ab0e0a05b40b28b24817f2ce405f8c2a817b1a5c0c3407f807207a403f806b0142028c72380bd053e360421d4221952603c473140bd80a600e40f480bd00fe0884035809b0142391c1e28543040e14e421d85fd074a35ac66f43c5807201fc03580a11c8e07a411083c5007201fc03580a11c8e07a43864ca786720cb258cc5ef16312e0622a847480ff2e0465381e9087607a403f4b818af62e0266fc5e31977116422b8026887700e410384f30875083e2ee820e80ff01fc74485b4995b122c24a888a878b07a41e28206994f07a401c83ab040d2ea601c8206970300e46ba4b7b89d206a4270449388262b1428e431b807e081a0cdc61b12f103060a684930181066628182490b1d064e0cd8199032606745d4419b863606440cd8b8086370c6c5bd4c8d898a35da074c15f08b203a2334c0790cd1143e276850e99170cdc1964221844201aa06fc053006e037a63fc4450b6528de1ac8b751a81283e1ce8b66818300b4060806090b32174432849510b10e862db8429019601ca081c57b0206075c1d0430584960c1247ac599055e28da2a6c5db0bbe1532039c42900e61092477c8f511de165c5074c759a560c862ae832098db1d2c2b68c6184e616da287c55d0a1d02be0a480ae98970b446b94c318682212a616c4a31c352fee7378cdf05952fe613882790a3a108c2c94bd98be22e425ddc0cd1add2dfe2f685610c0905de0bb8840815f02bc1b4410397761462009c0230026040a00acbb905bd002e005801500a62dfa5ddcde503fe147a3f5c7eb01e223f25dcc80701e2257a5c7c0470a2e347a5bfc1030285083e074820e85970d1c1654b79858e191a173c1bd05cd2d5e40280f112b52ca66b8827c964327546258840963f03dc07f80268e8f106c3a34a5586722dfa0c3c597030d19b6262866c8007066c00143b189460ec24bfc5d114a908de03d8236904f12a4413414d82ca0532036c06d12fd191e2ca864681b3064c06c4b0f8b2e191a131c33d04c5231616788c4960f131415c489b8aca226a57cc087160d2bae19b8bfa95bf010c67544c98bb2132208fcadf023e0fa41f08b0c95bf31d463683ef161d29562eb85df14a90a9e1538226957303f407084a31bf52ad622485dd19de118a556cca71b2d2a8e2b983111d092a7e2fc8b771d4a2db4154865894b7128c70b46c787921b1a239c33f14b50ec607f83b108e507ee10e81fa953713b45fc4a9589da156c2944469867a11a2549c0f118fd2a461de8041085120364c080f110190966141827d06720962546c4f501c21d5e1d58e0088db1d5c2db4393808a11b216bc2d7072519f633e8e24951717c46994a738e16188c37786a714e52a1e2cc86eb0d3e29ce646850c94df0fec2ee879e94db35f42c94a6b97b22fac1728b888c73112c2f786388b9b13b42f985cc87f30b1c5bc421588a2107c10a847484eb13d41fd82751d2207ac01f826f07f116ee29c85ba8deb0eac28f46c78be61b5c37a86c68d1f0084012868f0779268e26289a294cf01046c94a5b8616395252cc34712f50126025804894af0cf467b4a5587260f62524c87f0ace26c2349c5990d25095e012825104ae0a9404b4a3f944a0b7a51ec50307f528e65dd8adf04562ee251bcd7f0a1908c62cf82309463168c6cc4a2f876e11d2515c59f1a612896738850e8e8707646d8405780f6015c1548742944701ec21e8e3e943f0cdc1bd4a1d8bb21784181446985760de20f1c05703c50f1e26280f1078e11a23d3c56711151d666f48a008e0f06d426746838496164a29fc0270833140c12783fb883e164a1fcc09501423314129439599420b021c6cd21194234e21abc41903550bce189860f027d0886050822083c707a40f1422399fe088a14fc3fd0a7e38441ed4237887e0a7c11b427589ea1472095c387025509ae2a1839484cf0c5c0798334847f32cc21440ad845602b20d8c1b1022908de02980cf016d078e1c68e2e834f14d472d412b87f2041a08fcc6f07ca2c5a08ecb29164102ee4c88975068e24fa03ac93b131e0d1c4b94031817600c403a8a1f023a04ac09c811f143628bc50e801908fa11ec5158a3100b2069a08ec0bb00ea289208bc57f0b5d01d601885e5057601d41898a6b022e04dc55641178576179403a8313006229ac08e8a5b022e2924029801908fa11ec54f8aa5034f06a40f14075822e014c01885cf0baa069c09a813b024628fc5388a5500ea006423e847b061229b453981b503c5069e0188a6b034e04dc55141a7822e29240188a6b00a6006408e803114d6173c2ea8a5b060611f423d81a7153e) (ReplayFast.packedGroup 6 0x2cc0ef41f38b5e18d41d041cb80ce01ca0d1c4a919d5004e009817f82fe22842b08a0c82ff15642b388a4827f226c0fa889b135a21e201ac6ad0b21004e01a855700260d4418040138aae00d46b185b7057e004c0ed84e5099a21ea009c5fd006a0c2c2ab813f0b6e0afc15b84730c02358c0d18d3d016e072c089837b0c7a0c0c17f862503e60b4400980df02fd0b4608986011001068e01a813f1a7a0c2c6b185570b6e228c0e587c102260bfc2a485fd06060b3c168837b0c4a18f423981a300262b1406f840a8347155c01a8d3d0616358c2db88a30396044c63584730802068c09e429d982e220a09fc03506160a7404f83510396044c50e813f027a050423a84a313810c0669d8d630aae228c2db429d9ac600d42ab85b71a76228a10fc631134d04fe2ab85af0b4a16dc15f813f06a231ac6b1821f085a33e4686421f8bd217f4022846b07462dd46d4826b060104fe6b185571146251405b40dd8b2a2142033c09f1a3100d65248d63006a019c0da813f1a61019e033803501ba06b41a540dd9492019c01a8d310b3e169c1ae80851bd500d652480670946358c2ab87c1043e044c01a80dd080e30e41cf821d0a8606da10fca4900ce1f042d285a70946358c2ab80b700d20ea4207403587a200d460285e107622dd20dbc5e908aa2f6209fc5a50539019e033821f036e131c5248d630f8216941e9813f0e863454303871d09061d6437184c109b104fe2548b7a80cf06dc5248d630aae153c03381b5027e0a762d383d2827f06dc03381b50aae29242a78d630b6a0a741e940678aae29242a781b7098e358c2d785a707a606cc0d48c0505a214dc1df83d116ea019c09f87431a221204241413f895213f47038ac5027d0f4e2678827016d06de5248d150ca6181c38f86c1036e0d142ab8c190f4d06de0db826789f6167c5ae41b784ce2924206821d043e358c1e981b71492253432984e70aae16dc15684830eb2130439641b7836e1dfa1e9c41707a51dfe5d980b719fa2be420d80268e5b345430387150da2344468f87590e5a33046e481bd0a1221020dbc113036d1cb663c8d1e84cf103410e821f1492358c166872d010a0f4c133472d8aae111e2cf85ae87a716941e9844689cf155c27341b782a606da329c5570e86139e69d84e6881b292468a85fd0aae1dfc2a784e70e8610344a686070e2a1a7c3688d1109061d6422584c10f42118c2848d2b12e5103652485570a9e139c3a1840d068a344468f872d0e3e1b0467744839112159c4ea440d8aae17f41668a490a9e139c3a18d150ca60c240f781230c0e10343e087130dae2aec2a084831a211d0e3a18cdf0ace1ba266fc881091e220a3d3c3671a3d1d0e61a848b092a1e9a273cd630aae12a43a185af09ce337a694c35306aa02da68fc8750ace263a68ac5ef1a2327bc2b388909a130874680c3b708e211bc1d18b1e876f114c22a8b1f076e11da67fc4cf035e12fa67ec4bd02a633f2133c08504ce057467ec0b719eb10a425c808717dd0c6e13d831b04fd299e2128a6708512926524856b0aca22825cacb9508e133be60c836699d7358c2ab8b7e99bf169c05b454f8b4a0f4c2a74a1f869a287a390c4c50e41120e2fe84490bba17841308309077e0414241449b8936385a667c619142132f622580f11cc920ce32d84c5106529763b78e4515ee011c52e4cbb8f1e267252cc3610e051dc62ca8770920f076c593417183e205c22aac555120e155452c89468aab254c1a38916835715540d54cb1859a06cc0d782670611321615f85b2989f130c6994c418686189a4d6c5611359304e1638b0e9703127c6f647058bde34ca287ce710a1d1a2e32882af0de61a2c382400180022e02334c0010cd12fde0008cde97df000465d420f8002083a56fc00115bd2c7e0008b1e820700040814aeb80022baa51bc001146d11b6000846c94db00045364a238002288a347c0010d1d28c60008a308eab00043aa46578002195a5ecc0011a91136e00084da973b00046f2416180020582414c00110512666000899896ff0004627468980021a220e8c00103a11676000859c96eb00046b54b1d80022dd2108c00104212a4e0008d6094ab00047204a43800238c2505c0011abd26ce0008dc2935f00046ce48a38002333a43dc001196102de00080b6804f0004013445580021152408c6d3137d155665985548f87039c25e47bf86ce08e415683b283bb13b416281dd1a011ef66958e710ca11e462558dec8ec30cfc67140bd817a31ea064c041019102f605e86f283eb159c2ac887a803f186400f8791137207d418fc5e7063e17643b0431f8002107c27a8593049e1e7c1948cc5064e0ee41d284da83eb18644dc8791003e07d416ec451198a0e8c1db853e83eb000430c89b90f22007c4ce841f0f7a174c2ee85e10b262d741278cbb03ea05742e18a3083eb18644dc841f003e0c7c0fa82dd10320e5c74880f1007a00fc521431f863e189a3dec6191372107c4ce8791003e37c43cf8e1d02be20641948a55198a080c56280f114850ca6000879f02be37c420f832914da16446ce85c3810e10a216ec01f0c3e171430e8d2905ba20620bcc24b02f21a0a16ec0f10b860b720fac33b03ea38723c7c48b13491d860008ce7079e13d4313827507f60ee4127832319bd14fe000879f02be14fa35fc0011af9))))) (q (q (q (ReplayFast.packedGroup 6 0x3f60008621107a037430080fd02061cb4087c6bd10b1040e2428103104e153a081c835121d03f631087cf021e182438a869f0c4203f408188110e661ad2087c621020b325439641038bde128449440018002171c41e861901ba18042a486090f0e1c5438986d1020a040c48d89270e4221e43f941058b2e20f400085490b8e22c44598721089633042f787d9072e1c8c33988ad117213c43174103911e040c48c8b070fe1040e44785490c121c4c36b87150da218042f789250e422c4c2258cc101d60e5c33983130fee13c431787eb020612bc3f68bf307920d2c08283f482070ce43a08101156a1d5c08181ff09ee043c198815f146d000641e85c700021214487857b06a1000641e85c708560ed430c80dd0f0e165c1b7800111690dbe06e883d0c121c7437186190b8e1e1c2cb860106de22bc55c84dd0fb10dbe06e842b076a00061b78b05000228a22e3c83d0c32037440f85c7125e16544648d328b8f123c2e385951251207e41e861901ba1e1c2ca893a8b8f186433f871716321812233c5c708cd11de3c983b506de00060ff8000876f275424589ee83030edc5c083b50626060423b481b89fa0382407c80f09bb06f426e480f9036207c1e4880e911f180443cc0e110af1d5c08084f913521f841004181830210b2241c48314b921361a382cb02ca223a1dbc42b06de0edc56a483d81ba33ea419c38f0811086e2f88810839318640e441819a1a060468e821a905313f4414482d801e0452414c60101c1209e7028e1301d60e5c3a448118b2a13bc64c480183fa14723fac3a516cd1f3e30c87870f9e153a3f0cc8301c11f3e277859511cd1bd60c88d6c820315ec37a40f9820203e45ce4177845605da3d5c22b184d1c3626187868c63037431886cb0a9e278438641c98b2e0722087c2d5021d0d561aa8cb0827f04fc3d5468f803a1a3a0bcc33902f11e3e051878e88e713dc23947c588a63762024c0c300911e9e2b78a9e8d1f004434744db9306136a3d0c61b1969195e2cc8dac86630cc432b478f815220a23c5cbd313311dfe37589e109de308c45988ad072e17bc41647779ac62dfa3b2ccbb0922125c4e24759940e13044ee474393aa1304500472d923a1304497470d8fb2130c45a41458982224a06dc14501b606c237dc0eb1c051ba63f7848b0fe118f607889be8a9f24bc26187f4873b0b1411043018bde17c449440db828e036c0a240dd81ba296c1804177851206fa06ec30102ee037457b83ad073a320c722855718d6004c6b1863d0026155c63583590a9e18041898a9d194918f61a08b1d010a12d431e46b59a563aa448146ad892a2b421d1c3a3092a1bea0bbc0dd0aae0afc0bb465b82ba196c25e85e100a1196e0ae84be890700c431341778602068c3a181770f0a120a329c085097918f60288d408a9717542a5443f986a1ba206ec0dd087e0c042ab86f509b326a4554875681bb03740bf443f81ba0c042ab85b7113a16bc0bf843f09b103a616a80e8873f00fc1cf44d98dea0eac690842681bb037426c88350601136618085710602037427e84d88c0f262c260898089b313643ac84c10905136626c830109fa03722a4c935092a249226cc0dd0e460c042b88d310b3613642f88759090612543d4860689b3253400984d90a9218c46b2893a84db09b448d84c30fdd073e0e78e988c6318c445b8595117518c62cb85991271153e00980750ace347c2a7834710cd16962cb8a108a93152426c823b0b49153e438856712e5142e619850a8a93004c42b85671205147e46b88d50b2e2742121c61910910376180857101ba0c0412185670a3e153c70b8ceb0cb620cc4e3451f80261fd426284c30a92126c497424384860c0428f854f890a1c0a28fcceb1c2e0ae628f89e31105090e18080130f8a131426185490936217206ec3010a9e18c42d285f101ba159c3f082b9090a1ddc12180eb185a235215cc30119d6385c47182b911a9037606e884e8c630c042cb859909b220f4381848519d6385c4fe82b913a1169600988b70ace21322a7c3010a9e19fc6688add090a385c75484d90a92186400985a50ace32343fa45a59ba6217a2a7c619183e333a2a4c0131baa247226cc0131272159c431430189b20c045244537898613720accb0307d63132087c159021d13662a48537133a15ac26c45498a92125c3c745498026150c2b587648a87004c38188668a6f004c38189248a3f131426087ce89cf131447644d989222202136c4c504d9128e60380f110221a92240c3b50a3d11ce1d28518881f023421441d183a2063a206c4f31d4a0e1c40a41b7874e06da205c3b50a310eee0588dca86db1864454423d995a337a10ec36d0c4d06de27983bb036d004e0098557057e004c2ab821d0b5e237c2db823d058215c40a5840189ea1d5a11ec557002608f410e43d3963e2f121e8c4451bbd0ec61ba84e4843b004c2ab821d057f179c2d785b7057e0ec421f889d1bae09cc31343b19b3e10a215fc5e718da189a10ec013057e1d2c39286730e96011c27985fd0bce358c2ab881516ea08745fb43a3939a123c4e2439f812a348435a423d8eae175c2ee83ab1b4e1bd42b885e718d616bc44e878b088608f21aec8770b5d0d461da8e1915a90d2e0a18bbb02810c066b1855705db1cf41da870d0a320b4627c8b1e857f2f2c17641f58146) (q (ReplayFast.packedGroup 6 0xe461c881f28c7b131431e470d8c6e2e72356c41f0fc90e460e786ad0b5a0a3c1bf438f9b220e3c1ec839109711bfe20f8736874f17f4339856d0e961034023878285a311447098b95074e2dd416846fd92fe341428c4565908203c44ea41e983d21592241c3411702120a37dc8ab0aba285a378c89709861f52364c9db0982281230fc0f1110d153646c80f10fcd0ae644888a50d9222a2069c08d01a5058630f86210572339c46588831116225443682c702c1132626584170f850d6e50484c113bd023e1d6808f1d210bfe3f186ff05fe13241ad854c8d93156c1a643d78ab60f5a356c4cb09c90d3622584890de10586225816080c70b341a68063143d0f461e885b28b4737c45ae83fb0f3e019c0d786688b431f3c50b41618be61bf20a9cb5d0f3e37c42d085a302a6019c0b040bd92be02f44ee469991962262341c8eb0982236a254c4a90df5159e376842c8acb3a2472785b28ab302c405985aa8a7f264c25b80b6876714fc08785070ab2024c1a0876f076635522acc031194914fe42c818b0a0e00042ab844702fd0ece0478b10848b09141d944ef827204cc39c440f8676324c277423d8d5a1f6210cc6bd0479062e08781d3021e103c049818b05761a6410c83b2812f025c2c7824f004d13be20f8e1c88c3107c0a984bc881f043c2838203067e068e5418626830700945b5410f821e00040d1859f0f82060a0d1c1830ace156420788610346280c381848f13e5103e0c185590aca26d2194c7c508a228bc29f4183821e000410d818285bb167c3a285b3006209a4313426d8afe16da0d6c24b0359086e6b1841f081e33142148041011a09dc13885b314de29b40ad8a308307060c2f883288307043c000818319ee0d0c6b182dc8307181438a869f13c2236c6c487e8821f043c06e85670aca141c43f8a2b02fd043e456889b0306086c27785950c32043c2f88b6f05722a2a087c5950c32180448d810f0fdd086e2778595043617c464c421b89de165430c826d10521fcc24a88e68307060c44d875d1249060e44d818304361ff20c1c461030504162cd8104821f043c386418383061a0a230c5f10b2a186454586c908c21cea456c5e91972216244dc859113633ec4a1489b867a350c207c41f0c4e174c2e884b9097e2d740d7840f1461216667d83288d072494421800b122d0ca64f088be839f073c6b18c850b6601cc20b88a282f3107c34181790bba0ca2280c59b08a513fe5d085b90b8a2e4218fc3cf063d114e2ae8a9a83f713fc0fd441d8a02107202ac45300a907465b981d08137026c67a485789ea2fe2251c4c509450e362628cbc81df03bc1c6431984760c62421c4970b7920f67388788906701dc03d84bc85a3179c2f182d108e1087e4f2821e8c5f112c3174475818a2bb207cc5dd01f211d2167c843106626aa0fdc2cf03f520d663f84ce906712444f443ff87fe13a22dec0f10b7a2b94301482981e22e82411c0f11b76340a40fc61b10e106964888555079202ea0a3c1cd03b228c20a1c1470286069408a4811944610a23f8cdaf0fdb3ab44e047eb99ae3ab23f0c44b0f99083e2ef820e8d1b1a344e945f78bee24ac2f9893c8bef17d42fb89f08fb32f544e447cf968226ea1adc2ab06b50f5e1e483d68f47270c4eb83c913351dfe5eb8094897701ec04d807286b7326c1ad84ba8e671ccc3d14741804e1084536455393ee122c4ee44e789ce154a399c5dd13251bee419842485970b2c37d8c888e5b13044b34721929613044a446fb8472052453743a9875210b20d6c32d06be0cb40d683328b1b1a6c6ad858c845302d411446e99c7a16ba35ac48910451a1605a8ad887af13b42948e210a19095e280825708390a1e1058554806b0f5c143869b016a00d2318ce9f0b19107620e85928b7f307425d43f1972630fc1728c0a85370a6c00343ed8b7e0fc41f983ed1619171e6328b0b07ca319a2dfc3f118e60fbc58d402380460ef21f8cc6f162e0fc464041718b3e2e5c0b887448b0713e428e454f841231620d5c59f03550cc65cc833115ad15266838e4f06f11496152825089bb163c2c8807b0d7d0fd65ef8af104562fa21e2c04507790dee144806086df0fbc1f48c4680c3030c11582b30d0a0182029c05315e9036e06d837a86a30f1463d405380a630521a5c02d00562c8a198c3e5173505660ac8c5c841731345e18b0284132c0c1f48c4c83ff15bc742418198aa30442928c62820b1bac1058c231a8a160a07ec5ef04110006000883d128500060008181107a060c58c80dd107a18640c08001020a165c07e87d911621c8445940fd907a060400080dd0c0a1c54368869f0e2603f42f38de1124a07fc3f88c0711fd07fe2f38de10916112c4df8cc10fd60e5c2168d830a3a13ac3174001800220a407e41818c02000424f818101f9060e49284c50ff903f607e80dd16322042082cd330f0e17bc2df86e912fa246207ec83d1275000607e8001107a180408281ff04da215c0c141ff890a0ed4709410581fa000441e80dd0c121c5434f81ff04da0cc4391834b098204121a5cd2b11f90cc613686010fc107fe06e83b50df631da07fc42b0f2637dc07b80ff17390416695890082070abc05e40fd8002188441e80dd01fa040c250872c81fb03f40008621107a186406e86090e2a1c4c3188723020a1a7c3bf8d2b1205) (ReplayFast.packedGroup 6 0x214079800f082e01e4126824f0532295436e8b27099d093e20f8417096216cc0d38d70849b068c19b833b011a107c0bc80f3001e106c20b824d0162027c36e8253002202541958011077a10b2126c1a30c4a023420f8179010a12c4079800f0836105c12682991591093603c8253002239245b480b70b662954065842d077a0ffc2674237898a16f20fcc3bd0aea1fac1ff4179896a0212079c00f011a107c071824d03f20084079841700f202140bc85af099a16dc6b88669046e11b445180cb09d210b46df855104c217e41af811500020c4c5198a6b10c905e6007808d083e106c04284b101c607dc00880f3082e08e42db85af113a166c0bc85bf0e0e01440d98aeb0c4a301472480010bf223bc6578d17011e1c2c3808a19184a284a0bcc2ad03f207dc00780f30472133c007888b0022027c02881b50366025419b8c05102a10b400085f90d1e23e43498a1281c7094c4d087b6811b10a4007808d19ce01cc0468627064e12fc228845908ae176419180790146032c04385b70b66009c533824f01c5023621485d31c3a12fc0af800f0bca01e403984250142028c06580870b6e02345cb824f062e009a046c5b70b6617a4129802501c60ef2007c33902f2003c32d8627006209bc141827b011a19a42d9426f801e0ce43138e6d02f21184137842888c300c42ea83391cee09fc653808d135e16ca18bca0f0afd088e17d8222848f265450481bd1095003e0bc8339096a105c0078627067217540188051062e0ccc521808d048d003e0bc841b082e12d403d83390042003c16a84db00a20ccc5218a0b011a0a0c736864082f320cc0bc80850672324c25c4247867209fc141842d048e1d521fcc3371a150d6e1098c0a85cf13cc28c8dbf0f4d0b2e2fd8ce4836320bc1e4881682831adc36e8a92806f185c2be806b001e00dc0d8814085932bcc584428f81ba1c1212bc89713122814474818712d907fe42988a70cc621ba0c0c7d5058a225c378897d196e0b9c5708886828b285c0b7814482ab1d440c04145971a310a089c445051d040e19c8ce281eb16dc655851a801b15e4691800d088a07fc44e408384b6020a05ec69719a502965298626811f1284273825b011e1c8c081408f8942096c273888b0942096c273808f083e1d0c27a8d8f0c622f742bc8a8c811f023c07a84a1083e2e5c05e8607014a0b2c35986e50ca21a62047c08f10d9029650184c113b1023e052808f0e99040e07a84a10eb2181c34c8187017b25bc260895e814b0294009835a814b128412d84e7014a038426c8100814b12841ad89e10e85023e273814502c2155c250825b111603d434c808f0eb2040c303874309820abc05e408f828a139c0b080a50942096c44580f504ae107c0aa8b970afe023c2148a6d16ea1afc04586db16ba28c42d18461022617646748308820703d4250860712de040c3a141618af603820a2c5570bca15cc2be8579059205840a242c989ce128412d888b01ea0fe439082c90d0613b432887bf11e90fe6310874318ea0fe44ec83991369195e3c086508593139c250825b111621620c5c2390cad054e15786210e2a1c7c348869f0592099207ac4e7067e128412d815301ea189c101830b14f5054e0a9818b09ce0cfc736874281eb03d427346c99d1619420a9c4e701ea054c456876109cd05160a2888482a7139c19f8ce30942096c445889b1996328c0a985571826168c364415389ce328c665815309ce0cfc67186270942096c445889b0d9208ec44a85b1175621e244ac4e70942096c445889b0d9208ec64e8879840629da42cc959098225a2396c01313c11a0e3968956894321641ad88590d0621e444a8621094122b64e984c113fd225644a835a91372574260896c912b004c2738be707661d0a0aac15508b21e7a445c40f0e45220e2fd8e4290f3139c5f3874290db2494260893490b3179431384e706821a0a3dfc6f30d4e0b2616c82df05921b044cb8d3f032a2d1426080048e7312fc3358bee868f270c1e38962831b15e443c40af868e02bc0758d2d0d3a1a7c35786bb0f7e3632057c09306821ce40c681b9015d20a622886fe89072f9c27e84828e83057c3a040f981c215ec07c44678da6119a269c16f076601d214bcc69052e2c2a21cc5390552391a148c7fb01e2248a062c0c507e901c60388290852f0fa4633428d852e10e4269828c90170cdc73645a58b4a23c2186c623101634ca031c5fb061a018c676465989e615bc2fc88150cb202d415483d516ed200610987e79d520abc5df45858b2e16120c3c2af030e35ec69547e595de3002066c0cd19511e2e6958952837f30ec6048c3d15fa309c017828907ca08ac0df476795fa30241178c428ecb2c7419a454b868607b419a453d8af614f428e8daf0b6514f665585b28a1f193c29e829a85eb0aa417a826b0a720bac2a5441d831600020b8c56d02e10c162878d2a85570ce427a83050496289c20e878b163a0aac0d641058b6e16cc2ab81048d730b1c158452d8aba13b4296447d8eca1ae2062c7e5018a2bb423e8ad2818b031411587668fcb2f9423e8b868fc7193c3ecc5bb0b650ae645082b9111107c60f8864f04f9008e00780228f9f1a9c2e647c19a4a0b7a2c5c58b0b551e0e2ba85508d9f1314367473b848e07ea07cc3af01f2146222ac4f910010dde2ee837708a9))) (q (ReplayFast.packedGroup 6 0xd6414381be800f1eac57e4005921a1d6a001c00f0006010410186370bce39b418f879d000a20cc04286530972109419285d90a2e078c206824c800b000c00780410406001421285170caa16da002c4c7008a000c0078041040639b42f38e9d063e01ec20b84b5096200142b68579000e019c26783bb0079001e000862b000e0c4c50b835b0075001600287070a95011600780030082080c18f804502f2003c001804104060114736879d0bce3a7418f87250ca6132c26683d5096200fc0f68005113a152c64b8de6807f145c2b6842d007e1dfa022c3a10a2e1092020c1570676103c31385d5197d00f6694898c800b07ac071400380060c7c00187b50e96003c002803d010a093201ec74b096a093201dc0011216250445e87fb12660abc0de81c90e9d001e0008865114e214c43986190b2e0602002c0030bce3a74002800102021ed43a58653007a0c4c50b8007008217742eb84f700761c246178527181501063a585e71d3a0004329803d142e0c4c080851b1bee14741cb83a5077230bc02085271816321c11382a7014e1d92020c05b0b7616b4605834910ca21f43ea888704120e72003c0030e9600142f38e9d0002194c01e8a17062639b4080800f000e358c3fa846d185e1f8c020851d0772033406482c90e321d9421484171ae101062f38e9d007614542b382c8807b179c74e8b3b0076348a003c6530006179c74e8005000204043da874b0626285c003838f0082000c2f38e9d000a0c4c080874b007a146c3f8851c80832b8c56d8ac71602059c0d8403d82021d2c3ca85e71d3a000450b85dd0bae00ec3848c0b02aa1454216400780061d2c2f38e9d0002285c3da800f1a3a001c56d403b8e3218fa003c00f00061ed468e8ae302021d2c1c78b01036205945668bd7069d001600187b50e96003c126800300760ee41da87f51ac6001c16685e71d3a04043da874b001e105c042869b096a108c258889d0a2a1fc42f1800502260bc417e85b318160dc45818ba7175a2ef459880d91711001618a87651ae216cc4d0814101a2008405c8067158a134414f800505ee064c01e81c30cf2199c0a78bae807b0134170829f15ce0d2c5d28ba700de011201dc0031ac61d2c212851d085a105c04284b50bae0d545eb8d29016e18fc689898c800f000c3a5800700061ed43a5800f0499001e72885e7010a12d4258898d06a6088a001c07902ba010404284b5096202340018007059a263417d83530446178c13585330b5d001e04680850962001c5ed85b70536151c2d740078a1e1f62001c00300f205740208085096a023474e84b1082e003c07984bb062a00f400382cd131a34a405c803b0b6e16bc236889d019e150413084cf09a213a403682ff02360012036c4d105c20bbc099829f0136083c5d7802901622b2c5a58099168500ee001803d001e01e40ae80f30976001c0208085083612d44c68353085a105c694808d1d3a00ec1d48af903f2133a01dc07902ba003c0798041082e106c04284b5096202340018007131a00f425d842d007634a405c82cd00da14c42bf85fd034e0be42d98daf06e2133c5d382e109a213a41c9829f000a0bbc026820f005201145928ba5168e0cbc5be4045808a020459b8b2f16560a5437a40458c92197c68d8b8a800b2ef45d68b3116a20644002403b859a15f42fd899f0ae614140088c0f1b25001e01e800300f205740208085083612d40468e9d001e03cc25d8315085a021c38c83350eca0b5401483ad008a00ec003846d10f60a7c05c809b175e2d54058c0d702a219843258081165e2cac561822f0181026e5ac8bc117622cd40a686650e61001e0008557000e026c18980b1175a2cc40b48b50813704ac2d685730296045404d87e5134a031443f4007822a001a058c847107e1d743fd40878b6601e40ae8041010a12d40468e9d001e021c70a8e36810f00f4216807902ba0104042841b096a023474e800f01e612ec19a8765075a0b0c2d7842d0b6636bc043409b89be077a043cbf10626021c2b9860f0f2a1f944d840878aae0c4c2b9860f0f2a1f9404d403d800601e40ae8041010a12d4046800f010e00f405885b3019620b432640b1811a3a7438c81a10669021e020807902ba021425a808d082e003c07984bb059a26346948bd7010e032c0fd85fd17ee16dc29785b2807b003c03c815d01e634740208003010a12d40468e9d097600f40658e370fba21ec2d6833501d20b0c00385571a3a108c0ef84df02860c4c6708cb3023e26c404dc8d1161e26e201ec00f00f205740798d1d0082108c0018085083612d40468e9d0962105c25d85b70b661c643b28087007a02dc51785a7000e077c26f84a907b21f944d280c50f922d4a003c2f30279000e03c815d0082021420d84b5011a3a742588417001e03cc25d80b1036a06cc0d486dd131a0cd42ed85df05a6001c2db85b30b5615cc18980031a3a0812001c09b175a2fac5f08be300062cc204dc11d01be0812020c00f00f203cc25d8429001e01e40ae80f300e6032c2d985b7049a14e402084b90cd6026a020c429084a010403c800f02ba03cc03980cb0b6616dc12685390e72057c29a84b303461894192821082bb107c3998a6f147a16443a0815d0b8628c2126c42917ae01ca079c15719ce023631285d5066501e60d1833706461894046841f02f2) (q (ReplayFast.packedGroup 6 0x4b465483f906fd00961ec83db004a08a20a6c46f011d04f644f8ced127e025444f8a03006e39bc35286d3027a227c0a687111c2627620a6c89f13e504f604a80370c2e155c44f8ced072e1e5c2be8579027a080c0a688dd119a12345f9414d8f2e185c2bc820319da227c2ab8037012a0e5c09e857d174626c45f9848d13d504f649889fb11ca0b143dd40db93e624fc4ec8845136a112c26284890e1d00de44f80db027a00dc0a1c84501e2276209ec61501d604f2096cdaf019a0e0206dc61501d61764238814d02c6036c09686150bb6227c30b8ced1112084c60585bb190e0a9c31582250286322c0088021067a2ee426e88db17c208ec4ee414d806e036c30a80eb0bb211c44124143854e193c1bc40db81e2050c04a80da828700dc41840db81e231642438037107102560ed8094819f084c605862b17e500de676833f03a636d406d8381019e00da09ec5d908e104b630a80eb0bb233b4238892501e21d843fe411d935e0df208dc11d025a04f408d848501ba00344fb89ef11a60e5c709414183b22c9a09ec12d0236121409e85ef01ba0a3c2e28b4f172104f6248812d023a04f42ca849b012104f608e812d0936388a096c553025a04f42458e0f02361654147412d825a0eda09ec12d023603744fb83b7138a1654469845f09fd04b6006811d823a04b421f860106c212141d585710eae15ec20384f706b904b608e823d0b2a086208ec2cf090a385a08dc11b090a37b408e8e23023a04b424280dd0c02209c23e412d823a046c00689b1025712444f7411d890a385c08e848b0236188400689d50d7a222208ec4851c2e20c426289c48237121408d8499091e04744d2411b811e121406e8e5f1c0a384c0758397023a087c3af890f0e92046c16885eb0f81047670b808e8237323c4d840fd9a5a25ba011cbcf1bf9006e010801b1a02008a079c2c5060e39ba077c59907ad03b62fc857681d3004c30240e589da3aa42ae8e7281c7157415786c881bf195c4cb40d981e2035e16f8a3f08ce1a92068c4f50815032e6d481588193255438840bd8b7602f2062c5991b45030631581f080cf17b403340b9885611da058c42b05d902a62d48356814f122c31c409b898a208a04cc3190d39025625584e8812300344d8408d9376021e4d58819160e2672042cb07129d0206169831a80f70f3c155406d811e210c4e64061842611a41538c0a800b08c4002405b867206b202bc573088d014e0b0872f01c101362288e031d2208540be879e808b384c0ba8e02808317e460d403f8ade336433987a707ee0e1c32c8b6c807b13d464f403b81e2172a014c76d0a35003602d84e909ca358c02085e7005215e46ff8d23001a16dc23988df088a18341ea85ab1d4a0a8409682e705d601ec31b81e28053206c2f386270082016c272803f0e9600ec12684b100ae2f5c04a8e990a7e0a14080834f0f2613a41dc851d09d6000c25a81f30aae00a468e8d91090a131c2f3834306c60e4415b81cf0616087409382f50b36064c01e8a1701022bec2e38053066201841728291159d00f626b86030e2a1c6c34f86d10df200f402280ed0a5214ac0f2804d134a18f44ce404d809a0f2419883c30f5e14ea01dc041007e1d2c02b8bd700fa040402d84e909ca364424284c71ac6179c268825b1972378413b809104e21bb415f85b30aae166c22285ab0ab226bc154803b072e0ed421185150e72052425980e50bc617ac03686030e2a19bc01e80450cda27144ce80fd0f5901b66188979078e277a01dc51d0bbe175c0f783130075015e01f874b00b613946b18041085210f474c805714162ca42d94057807e0404216805b09d21394020874b085210f444e87f10aae000c74c84b51b2212142638d6300da16cc756859b00ae26bc03c837f02660a7c01ec03d103100fe02d84e51ac639b401f8429085a10f428b8e99000616dc03d806d91460d0a01fce6d008209e4690803f0b6d016e2f3805b00da145c2168d0f0c4d02064a889b7119e13c42c2406d80da237c2db84df00b6179c03d83b119ad01ee1398e6c80db016c2f384e108da16dc1ba862704e6151202dc05b0af212ac704405b80b6138409c8bf080b71d2c0ea81cd03b6137c03681d90cd2010402d868908da155c2bd8445016e0aa403d80ff00f209f437688ab08fa0fd203cc5e700f101ee2f380ff00f209f4376847d07ea222411b87d680f301bc313406d83b616cc0ea85e70c4e132c036806f80060d0a036c1cd1ac6282a033c5f313f1016e05380a90b5501061e7804100b6051c2d9405b80b601042f3837509ea070466b4041808213d40e085e70c4e2d3413b80ef01960e5428e83b90129016e2f3862709ea0afc13485ad0b1d01065a685e70c4e13d40208df70eae215c2db857902c21474211807309ca13a42c980030b66149401086ff0bb211245c181f701721d6c72886ed072e166c6c885570b021344249834306c6016c4d28067024e08740c9887f08ea28e40e286790d9a01b4022881280db0f341e5841517fd019e758887e80b73644263848500b608745b28bb51792059401e405b890a07bc01e804500b60d1c2fb83c90d9e11d4443405b89ae180c38a87130d3e1b5c6788965180e2712022ca1712ea27cc25189d8807b211401e84d70c0620c43638712808316dc28b8cc4807b1f540d884748077) (ReplayFast.packedGroup 6 0x17a45308abd01be293c00c847906c22acc2ba844307ba038e0c18a8281bf046455040af99f6085c7138cf303c90266245801881230244510822b14e902460188a78811b00c40ac8a34810f32cc11f872b084900fe001803e810b10fc34640318bce00c4628404d8bce175431285e5153a2a9402884d2803f01344da80850322021400f830f009a26d46e28084803f02140438aa312f6245c4d58087010a007c162802900ae26c44dc8595011a20642618e86811b021404380571372021448b82c506c61794673855512a602bc46880990f15021e4da804d810a021c02689b9011a007c2ca80df0e150136001887f12a602444d884ed060a34ac1cb869d134a02f4026899c81bf1bbc0aa887e812300a4042408d811a02142f2809119c637841a08953103213144ce8451093a384c56a839713620c1443f4091810a26ac2618e0b1031023604888d105c20232048c91710fe188404280e5010d02360428029136221fc32886f30d4e157412d8d2b0406000c47d85fb011a251c6fa81a0811b194437986a705b20b0c04280df01c60d141068882810f00a44d8408593760214043808d0122007c20e80e90e2a06c4365408d937602340d689b0811b0034043c9bb010a037404389b1011a023c6fe80eb023631da046c9bb010a023400f81b701d21c540da86ca836f26ec04280dd19f6245a0dac9b90b2e2342046c087136200745f380b10119021e04289bb003e10740748717010e19fc0d8c5951371021e0d689ba810b02144d889bb010e0eca0b2c1650b5d06b6362887e810f26ec04280870436234207dc2dd164e051c08b40b98682024c65280b9006217443b7813d0ee6074407d8db281730ad4122408781d21c540098a87136102160d6808704b626ec07487150d3e34ac05c863701c200340018829010902e6070800d09ea37dc046408592de02143ff408791a206b44dd80e90e2a1a7c070800d0172021a0d6c9bb035a245c0068a58835b245c27a840b0aae33ea01dc4c5007501ee59f807b00b106ae58380f1125e224c3be89fa829f18740a74167892e059a0d1c1dd0c3a03920c0c20317e9056e2f885ed123e1fdc4898145892e08da096c8050b2e1f6a01fc25104aa008437f4029807e0c44014403f8af21d340d1812d0d6e15e401f889d0af21ab4096c5e70c4e04b427a85dd02b612e409684f309ea007431a8d22825b007428d8c6119c502f62f9862e80b300740eb8059017a34d42da4059967e0a041898001003a179c1ac816f17ce05142b884f3003a2cfc1898c43001a26ec0d5818115fa1d9c1f986f1112e21cc096805883570c4c6218c0b057a06b4613414586b205142ff82d71816285c1ac816f028a310c43b81aa835b08b445541ab8a4631120adc01d02b61d2c3c7889c82b7318400ece6d003a145c13c842c814f34e4213401d800615b40d880a70b062d340ad8daf0af6029c2b68579036203fc00681ad0b062d340ad8b3f09f2008400e8be70852124c20b8361055a0e5c0478a0b1cfe06e40d58a1709ae31e44c841ab96e2019c406836b18f21aec4dd89f91986277a0adc27d048216cc3168428814f06c42168579036203fc2bd800d06c206b42b6808f167e155c28a83a5077234145a681ab0a7a06d46b18429004e105c5f78a0b02b62fcc1898c4b01d61f944d289bb014e26720dac1b1169a06ac2d941b18af615b40d8851d12fe03fc0d884550af61bb42bc856d001a06dc0d6811f10fe0d840da41b78bce367a0dac3f51d1216ca0d8c1b117ce15b400684231cda09dc2d98559106a1f0a0d8c5e710ae189a0d6c0ff095d06ae2d6825883531bb413141a7854a2cf42c541a38af216da0d0c30f181e29f4047815e83273aa47148d3e829f004c0a740db8286036a0c8c4ab19b106066b789c10a3904ce099811e82f315c41d381790bce13cc2fe82cd144e1e945fb81fd0e7505e60bc857117ce0e9a0bcc17902fb03a438a869f002b34ac00a41798ae20e9c21584f31bee07f407487150d3e0ddc27985e70bfa06dc2f185e105861e620b3c499139903a60098609090a03a42f685ef0bd6180408d87b113e628ac23e8d0902cd053e18685b90b8a349a024c14f009100260a78008821b053c0864175829e18a20b4cc490a2e2fc20b3c4fb03550596006857e826704cc10540299b8a17942bc861318d632842ec85d7167600a431b82011a9e28f40018737082e22720b0c4a50049057e2cc8a7281df17cc077415d85be1884190415994ee097453c4157827a2ea20aac55d1c4902e616f80eb017100f601e811a829f000c0a7877482a3129c2be8b7e829f2d6c33b414d8e5a0eca09ecd53050504b643987d5037a225a012c3110049041e41e8ea8819f157433e406186e634141f64037820e373a012c6170af204f444f8ced004a24ec45080610c2e15e410186170af215f401289b1025a04f401b855719da24ec162821318b208d41f78bec804b18542ec80950bae168c30a85d9025a02540a686170af215f401b8557113e33b40a7802508de0ae2012cced113e185430b8557006e04f42be80950bb204b40a6814f004a250c496834d08de2492012c2c50426033c6058235004a0dba0a7c9b918f61bcc3538e6f122d04b66768617025a15f42bc81511362227c0a74151827a13b41cb80370c2e155c51f414f9a0a153a096cdaf019a)))) (q (q (ReplayFast.packedGroup 6 0x38c52d83b30a0e00640be83390496106418d410b81be038c52d83b301d21c5434f86eb002631ec6958e4b001e2d5a07ac3b301d21c5400980e5885a0e5c0e340e3876603a438a86eb0026037c57b83970215037e0a68003118639a438a80e90765034e0658c0d02f5032e310825f0ce22e7a063c46b078902be3eb809b08962242056c11f0812007a052c0e900b1006600c8d9e8133006456f40978032231203fc0191c9101ee163897880f30064620406d876a007c6638cb3026501660498601003e003404b80e100f2016406e81670c121c5434f808f00da01ec06e82430f0e01fc75487f880ff165c3f4406d81ba01b441c407b8f0a1c543d489210fde07244584079803e024c006809702ce180427a8079167e007403d851902e20c4c1ac807f0b1a310c0d28c5280f3024c03c856d0c02025c070801f001a059c2ab815b0c061c5434f80a501323aa458387fc814b3aa403687f281333aa44924079812605c400c80931b4e13d430080e1003e163403c85b701ea032a04bc093012e026427a8df70a2e18040708274812f024c04b860101c202946fe834f15d102960008093013215b40a58c8481330064049873d012e120472e8637013217742eb8adf1bf902662058092812f024c3008059003a0342049c3b3003e24ec0958702812300ac49d408d8032189a045c0191949022667d893a810f006465c40858032328203fc01f00fe157c2b188aa80ff007c50b80130ad61c0c43040658416007a028c01919cd01361cc801e808f0074058403f80323a72018c57b02021d5c2b883ab09ea0e7c216402b85c2043c015898e8043140c01080110332025c1a1402b805614843d485f102fe1812015c2e1000200ac2ab844705c2043c506402b85c2043c50682e10002366c3af80eb0be2043c30287150d6221042b2884d065225ca00cc11900562a8409d8abb154200ac09d812f024600c400c804707fa293409a84e3007e179426a8a6313cd011e026803100562a84312812f0276048c0528abf14ca297c560403180562a8431280470bce080c01c8db3025e00c409e8123018e351c09a807f0032173c2ea89af06120192023c019005600c402384050b6d011e00c802b009a011c1fe8a88808f011c0758aa10056048c553404d8aae037a023caa1005604bc520401980322d7c015401980561bb40158aa1025e04ec023801f007e18942f285e9031e29045348a35150a05b435a8018808f2a8409a802a807f2a8401581351ac600fc02380eb009a019407487150d3e2a84185802b00d2048c09d84450bd2173c2ea8625135e0c2415480b700a206bc0c4880d010a0264726408580622aac54c836514e1019601580691542048c09d80310c4a179439f8d6302390136023801f009a2a84015813b16be2a12026c4910031011e550802b0bd2011c00f813b025e29442748166808f011c550808514a217a427483a2808f00ac20280de807f2a84015813b15420214023803f009a019455d85e908be13544e64065810a17a41d18a50809b17a403284d5139a013404c8a4a810b04bc015404d805600c40264065805600c4558804d880616da023c03f0bd22a8400f8167157604ec015403f954200ac09d84e28057174c01584bf006216cc04380890ba2173c0718783010a00fc20f8112807f00ac01885b3010e02242e885cf01c61e0c0d384110b3616dc2ab80850bce18942e980470f3e00fc26f8409072e108c1d6827f1aaa0244046884f08762142023c085006216cc22280e3098e173c2ea86250bca35e441a837d03660c24189804c807f35a4043402b810a12d4023809301c6011c04380890ba2173c3c18085006216cc2228d71011229fc0188581010a06bc02385b30cd20a942228a2d137a174c01589b301a6022c01f402b81c6024404383df150200ac1c28064805700ac51a40658862019431d86c30829024e6a88428808f28b40568087011217442e780e30f0602142c98119022600c40238a79010a06bc31285d5065a0394057809281cb00b40158a351d462902057c2890062189413d80e30122021c2db8557137a052404485d10b9e1e0c1ef85e500ca18ec34080af03fd024e0718a74808f18942ea832d0062179c2e98047040619046aa80930e6d02b631285d5010e02242e885cf01c61e0c04285930232044c19681af029200c409389bd0812039454780e3010e0f7c2e785d50bca08ac1448177015a096c321863305660d8c0ff81ef0001049e016802f0056292c7518a3a823300c42d940e3806216dc2d984391505037e01885b6811300c42db85b30bce038c06f4087945a021c00f8aaf0bce17a40448a911506179c0c140898bce17a41c48779150502160448a61010a049c5504085810a2aea072c031152d022604280310b66166c2db85570bce17945418d470406190421c825b01ca04640aa859f0afe0f7c04485e50bce27b42f489c30062104c41780f11346286c5238a45073605da044c0310b66167c31285d3122a12e451881a7011105562f285e713da174c4fa8351082212e208cc5e713de0ecc07485d30e361dc46f889f681cb00c42db85b30bce2a0c0c180df157a11fc55940df88863612042ca83090a037c2f484e10bca00c42db83610aea179c04285570b66060c43b8409156e0e5c4f980190155037e24284e1006216cc2db85e70bca) (q (ReplayFast.packedGroup 6 0x289c603869d083e1abc2c98239049237340a4814f097e1164013413d98ba04f4581411b82362d820a9c13314e50396058826701c9043e087803c829f115c21084be82372b3400f8b62821f03c4015400b8016043a08cc1750c89043e4838085012a0464006811d0266043a08cc1190121043e043800d04062fc40428095120e021c087800d023a0c2c08d8107009a00f20a6c1330111004e0a68013026a217a0a6c861026624da0a5c41f0979007e1f2801e828b0fa400f405d80ba007a02fc05f003d04f61f5801e82770fbc00f413987ce007a09ac563003d04ce2b4801e825f0f8c00f412987c2007a08bc3c9003d03e6246801e81a317d466d40c78716031a059c02901f1025e0428055825e04cc24f8e8d1cbe03bc0598451012e000c4838a5b00aa12dc1ea801f01a204a427440ef893e3402059c13314b6007c0598101025e045c08e8077008a05942cd80ee822f003409740b3801e0404097813300ce296c059821b01ea041600a801f0202003408b811d113a166c2d68a95020a1bda099c03d098a00aa059c0b3099103461ac80d1052d04be01f84c3005504b604982c700460d8411040af911202bc433412b8f4225ba030c061003d01f62ca8c7105be0e5c351842d0dde1a5403e8c7b04ca155c60c408186720202018c33d167e00c40d4412794b60062091c78d008e005408e8053023f0b1c15883970309034e0de80d28003000441b411d8002284a03dc00100f5046e00082908233000430f41138002095a087c0010a99042e00082468203000450b40f580021682074c0010f45039600086fa81c3000447740df8002066a06ec00118610346000816e8163000468b40a5800224aa049c00112c5024600087d4811300044554077800223e202cc0011329014e0008978808b00044fc403f8002282201ec00113bd00d6000886e805700044254023800220ba00cc001110d00560008a188027156c00f400180020054011801902fe0222000c60100262a340004015802600043008a8d01d21c5434f8d2b003225cc02880138002004c27a87570026005400e8013001a004c00a8b3f007a007c2b58001002603440118e270e2a1b440b3808f1b4e0e5c27a802b139a00f400f856b0002004c06880231c4e1c7437187150da2059c04784f51b4e16341cb8601005612bc4c0880f18f9004e00980870029004e00c8035002600fc42089d5076e08da01fc03501d21c5434f8013007e116c01180190c0228344208973131e27bc69680eb14b61f1400f857f07b212441e48c5318fa04e432e81bd17a100fe6648014806b006404840318dda32ac0ab402b88c611242d14015804600f400c8601002a00c401a80130ac204fc49b883b139e00ac00581aa806b005401a82030c02008c2bf8c02806b00d4046800b00dd00d60188015021500c600a820314b6029438a869f0c02008c2bf813f0032000469582df000603ac3e28a5b003e00d44b88bfd0792258200ac0df01d21c5434f8003008a0052011c2670003000407487150d3e00c4011803e80870ebc70080430e1900c60188001800200fc59f805901be332c3ab4031800200fc07487150d3e024c04786011a56053c0298b3f01d21c540478031003e000c06e86ca800300fc03b80e1000603d400e80b101260384001800112de201c583895e8003039400040f5800203a438a869f0062007c07a8d2b01bb037409681451182165c4ad40f5800203a438a869f0045038601f818d0c02038441580f502022d24239863709f226a401340f597ce00fa03bc00101d21c5403b86cb0006253203bc09300ee023a049c00d007d01de01f804594b611442c383b50ace01b201fc01901ea210401f810f01ba044c049820301d21c5434f80770232114425f82df008a05cc0b58423164904660878113012603a438b8019199e169433f407781ea01dc001874680ef00fc2288113012603a438a80f5021e00643008077142223c40e48a0080ef01dc1e980970afe07ca089ca5b007f043c07a80dd007a046c089803f0a1608dc28f403f81d21c5434f811b0032333c06e8787007e08dc6958003100500fe00c87150d3e23540a98d2b130200fc4ab4113821e03d406e811b00320c043018717199e210450888f113aa165c262867e821f03d406e80191082043c4ea811b046d043e07a810f093e33dc00c80dd067225cc08d8b4f0f35043e08d80191082042c5008a5b0126043c0dc81bd131e0c2c3b5410f8032037450086090e3a1b8c29b410b80322c8207dca1111e225cc0c3898e81eb014408d801901ba39644b9403d821603d4268803d01f61c8c06e836d115221543eb85970392313c38a85f101d2219a07dc10f01ea007c24c80fb0b0200f418a860101c201643eb82e1002603a4405871b0e3a1c7c43a817911221be437186c1178e1a8445284d7166617241e4828d0a51043e20080fa821700f414080fa807b03ec01e805901d21c5434f8d2b10e100f601e888f14b6042c2a18e58821703d43e38b0710d100f607a8499003e00f407a8495111103ee00c88a081eb0064450800d1131037e01880588033037c007801881cb39ac0744019876603a438a869f1a560ecc00980e90e2a00643758c7b12ed038e6b180fa80330ecc07487150026037c00c808d04ee039200cc01901be141c30082dd04d9006608580df01ea) (ReplayFast.packedGroup 6 0x107c45440118002050452d876301de004403584ab0d461bbc228846f072e144c015c5570019006600085991c16215200bc0010052280400b81331131005e00080291402005c00c8397094a303c66c846f113224d4501844903450066000801713d200a450084a5181e336444c89351406071c6de811704261bdc2964017800200a4500808f139a013400b80d900a220e200bc001005228044e6804d12de2264000802914020c145bc8a0300ae281a001c0010016260400b89cd037a000c49282c5003222240c988db0052275475481330d3e04443ae86bb068a272c4ee836b186e092c15680808033002c0008003124a260400b89cd037a12b4444800b000226040dd86bb0dee0dac15680290afa33644ea89d90a0216c200bc8890002002c00189251302005c4e58029032227544ec868b001e236a00bc001124a005c068819113b1005e0dd86aa8027064400040038002000c61089cc8007002c00089c5002e03e44c081bd002617ec1878d4b0e9a18542ab800316661b7c37086e70d3e1b643608369068a00641668303004b04845e4401981f234ac16c8959022e2e12001c0010052131c4ea8ccd13ba000c20f814b09723244073401785960002009c0011842023a005c0010622004c448801300562224000800b002600ac04a808f118e021400b80290061005e00c8013010a1b543538d030fad002e0008019002600ac04a808f004a1214005801680330004009802b012a023c0128485005a00d400589cd10ba112c0318018806b00b40098867000200d40098063010a00dc3eb8c0710e100de009802b111100d60008085002600ac04a808f118e1a943698005111200c60008025090a00fa016c001002600ac4638085004a12143e6888110b6018c43583c7009a001444640178f662732009c0010052000404a88c7006a0214015802d00621da40228135002627cc41d89cf002e27ea018c02d17e2000401588c7010a080c3208cdd030600c420980370aca046a016c001118e00d4042802b06c604cc022804717e2080c3208cdd067a00c415d841316c22bfc2a48c29005a0dec6054047872e2fc400088c70406060c018803700c9011663581808087013406b400b80160214015829c807f330458a804d0fa100f616382c5120900d66e280008057058400040278a1225aa011c0010ae60f6a010c06911be1dea00eccd9000100562be8000801b000430885f900c100160148001800a00340238000800b0034000842b000a02cc0018078801b007400080151992008401a80e1083e072c006401d806a0014000801519921144010805514b60474022803f00ee042c07c87530a2202c4370809d00190056000804514b6008401f80f9006a0014015805901be047400e80150b2a0a4a00ec021006a0014085800114b6007420f8b97004e04fc1c781f50afe2f42010c0210002127c0a08b2709c200f4011808c807b000424f8b7b0282296c01080e31ac600741e885b3016e169c08080670209008e15a8277102100866b180770002127c01a811d0042005403e84e1028201cc07584b11789008600080ef006a001401180210119008e000849f004500d60288001023a014c01a811f002900d601e805100a602e40008a5b023a01dc2cc8d2b0d4600d437780430239007600e806d000202e4091406d803a0144029800114b60b1c08e806d002a0ac4097864680db03d40028059023a01dc69586a30d2a1d140c580888087040409f8e24803b00740008a5b0162099c07a401d8086007402a811d02be01da00ec01d008704740008a5b029900760008a5b023a007407a8b7905ba005201ecb81000100d60548026800b001401a8267002900d6000800511c2047452d8097011204cc666402788a2107c67f800d883e378a002c087000a00041da80271cba0034021856700da0002013c00501fe0002006c0011bfa001608e81010002116c002855d024e04fa002c00d0002295c002400d801a000452b8a5b02020474276850d0de61a9c101857f02021ba45fe81171d520292006c00114ae0c2c52d857f027e0602000c00d000200d2006c00d010a009a000c08f000201443d08052801b0034048807b007a023c000861b0e4e1b4c0228cc1090e00fa048c09100a2014a048c07b000200f401d802a801b00f403d800101261a8c35386ef0122186c31180550906003408e80770d721e2406280150aae111c08040939a5601ec000809180a600ec028802a80f700f401a807b072e2bda03dc03500a20e5c000807b0122047402684fd0002023c095409180a200340c68da7022501ee02880df098201ec74340358002015401e8027007e043c3dc85c5008a00ac243838c804f003408e8055021e00043dc85c101ca2f32011c14709d1001608e859900ed0006000811d0b3201dc007800500a500760078052800b000408e8595002a187416e808d02020374022803d058e112c3e78c068003001400a859700022f9c03b4001807a003401f800d003a01143108487000200f200ec005002a165c0078076800b0c7c01e8005001a2a34200836109ea00740498023078e107c1cb8bb70a39007631080018896000408780c88003000400cc4651cc203f2002c4f5079e2f9c006801d0802001428c82810dfa0d842578101072e006409a8c7d01d2045c096401997ce00d4048801909ea))) (q (q (ReplayFast.packedGroup 5 0xfe6728000807333540004037861e000201ac4ad000100ce2538000806312ac000402f8bf60002016c5f9000100ae00588088053002c4c3402580162422011c00b131d007e02080008037000c40e401980061f2a00bc00b1309003600082a3001a007c626400d801600040068cb30036005c6058bf1094a008c05a80a3085e11046b78c5b16061d345c78c49005e006402480a718550066006819f032e006200dc00b002e302c0278bf1004602d40518d6f1606007c6268cb30886315c62f82950d0a30fc00d80110b12017c02e8c2b086634e4160864501062ce200fc00117e2008c0518d6f1606003425283bf027a007c032816919b9008e00080290002005c605804f17e200342528cdd0306080c62483d504b631340328383024a04c4376813700722e4c5b28b391792081c06a80330e6a078408c401b801a06740ca8019804a2e4a00bc00117e237140f4400d8002336462c80170032003458140198002005c30b802307b2028c596401798b231340a28b030dda00040058c59027231740a28b03025231246d78c2b017e00a430a801b195203342fd80a1013e028c5e484e91c2a089c2678115187e316c5c983f1051610d423d810c801b04ec6828c48800f0004016810300020044002802b14b600346078006801b000409a813319b22832003c01108a2264c00c802d000a00ac7028a5b08de03dc39b838908462e542ce8417083e003407b846f16f6282c003400d8022006401680050056381422880f70e6e11bc52d841f172a16742118389072e264c00382ad01d60034005801701d600f416d869f0d7633dc1398031122203e460040318002002c66c83670cf50036005803d05b628fc34f898f00ea361a003c001072e03ac01885f901821fb4003800c806301fc04c827c800f00042fc800100160d642ab860b1816001c03a80ab017500b600c8001001601bc671402b894a000200cc02b0001004600080110fae0064444802b88a2365a008c001003222242528b4f001600644448875002222640158855037a130c06580d30cea0db418e845102921e7a015c02b003222243b18001094a3404281824907f500ae0008019111200ac55687d68057002c00088a9005222842ca836d00322224008889910ea1ca40078c0f1d69006600c80f100222264064889080331f5c002801900a2207a00cc8a10032004444c84c10cfe3344695805110e10046000802b095600442168cd9084a1bb434d80ac805700043b1815080230004610839700221e4405740118002002c1cb88751842219c52d8141076a2704450802b020e215400788711c0a03ac0638e6f17f600440a48595097e) (ReplayFast.packedGroup 4 0x4cc06c8ccd1091000e002800300122104045800a8007001c0b1800301e200440058009000a00dc49d85f5042603cc007804480170044004800511e200240168005006e008c00a8035001624ec00382af000a006c42083c10eee2802005c0070046005401680370012001400d80250056005c078844b0fbe026c01483970016381a011c037001204d40028023100224ea016c0370022002400288f1004624ec75482130fce1a742ab81350d52010406885db068a34dc0224009801200b401c802f00a2001c46d87bd12bd00e60038888805f001c02880110172257c2ae8b7913b9002601b802f01e200243fe80110aba0024028803d120a191c63a89430b3202e445f402f80220024067815d0c3a16642ca804305be1a7435286a70da600bc01b892c805f0054276844b017a173423282c3090a00e401785d7128622fc48282e3008d002600884ed0aba00fc0d1844b089a113c109855d0bea0b14276839b08ba39bc11a8e4b0d3a012c34386ab0dee08cc068810905d20024229852d0186197c0ce81e7086e01c2016c0070059014e00389f302861f7a021c1330085013e0018820807f2894754400d89de003201bc037001900b60018824804300b401f400b80160082024c00b01f500060768000808f002c02d4045801601d2020cc1b0001)) (q (ReplayFast.packedGroup 3 0x3400440078012022c00340138026003a003c00f003a00241338017003200c40034019802204cc0af8ccd11ed005e028894c801f000c0058009000600dc506893f0022013416281330c8e041c50a80b911e5001e003808e8017001c4ec40098012210401b80070012006c07884c50006002c49d8d030d4a1b4c232844b13dd002e242801d141900260048007000600dc06d4009803a00c40038267011e00240278e0f0b2a054c00c4009800e023c00e848504ce0134004800b001e1f4c07880270075003e003804d011e007424286190b2a00ec3f08e528017001c04788d30fa60884162803710c50026003804d011e) (ReplayFast.packedGroup 2 0x1c01080030002001c5018033002a1dda000c001000e00140018021141900060038003001200dc01a8001127d00260038015003e000c005800900a5002e00380030042002a004c00b0982022c47985990f4201444ba4007800a00240078267000e0034009872300920042006c00f003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22819 : (runProg 6 (evenMask 217) (s22819,get4 s22819 0) p22819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h40 h63 h64 h76 h84 h90 h102 h104 h107 h109 h110 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22819 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4972,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5842 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1859,(R (R (R Z7557 u18 18) u40 40) u104 104),Z1859,Z1859⟩,Z3071⟩,⟨⟨(R Z269 u38 38),(R (R Z5148 u84 84) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1127 u118 118),(R Z6378 u18 18),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2210,(R (R Z7844 u40 40) u104 104),Z2210,Z2210⟩,Z3498⟩,⟨⟨Z484,Z5424,Z484,Z484⟩,⟨Z1389,(R Z6841 u28 28),Z1389,Z1389⟩,(R u121 Z2550 121),Z3806⟩,⟨⟨Z689,(R (R Z5616 u63 63) u127 127),Z689,Z689⟩,⟨(R Z1658 u128 128),Z7193,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2719,Z4474⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5017,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z5974 u18 18),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u109 Z1914 109),Z7669,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2282,Z3566⟩,⟨⟨(R u76 Z579 76),Z5469,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1476,(R Z6891 u28 28),Z1476,Z1476⟩,Z2613,Z3866⟩,⟨⟨(R u7 Z725 7),(R Z5676 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,(R (R Z7285 u40 40) u104 104),Z1741,Z1741⟩,(R u120 Z2854 120),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5046 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R Z6114 u18 18),Z1050,Z1050⟩,⟨(R u71 Z2021 71),(R Z7737 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3355⟩,⟨⟨(R u7 Z339 7),Z5225,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z6702,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 Z2360 62),Z3619⟩,⟨⟨(R u76 Z595 76),Z5504,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1546 126),Z7032,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2651,Z4064⟩,⟨⟨(R Z779 u12 12),(R Z5757 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1767,(R Z7409 u18 18),Z1767,Z1767⟩,(R u57 Z2942 57),(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5097 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R Z6214 u40 40) u104 104),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2154,(R Z7763 u28 28),Z2154,Z2154⟩,Z3427⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z6780,Z1341,Z1341⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3760⟩,⟨⟨Z646,(R Z5553 u107 107),Z646,Z646⟩,⟨(R Z1605 u127 127),(R Z7129 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2675,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z811,(R Z5796 u107 107),Z811,Z811⟩,⟨Z1820,(R (R Z7502 u18 18) u28 28),Z1820,Z1820⟩,(R u121 Z2963 121),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4985,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R (R Z5852 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1866 u104 104),(R Z7588 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z287,(R (R (R Z5156 u63 63) u84 84) u127 127),Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z6394 u18 18),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2244,Z3512⟩,⟨⟨(R Z515 u12 12),Z5437,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1393,(R Z6847 u28 28),Z1393,Z1393⟩,Z2572,Z3830⟩,⟨⟨(R Z701 u110 110),Z5636,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1692 65),(R (R Z7205 u18 18) u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2744,Z4494⟩⟩,⟨⟨⟨Z35,(R Z5023 u107 107),Z35,Z35⟩,⟨Z969,Z5998,Z969,Z969⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z7689 u28 28),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,Z3317⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z6582 u40 40) u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u76 Z2286 76),Z3572⟩,⟨⟨(R u76 Z583 76),(R Z5475 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1487,(R Z6922 u28 28),Z1487,Z1487⟩,Z2634,Z3875⟩,⟨⟨(R u71 Z740 71),Z5691,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1749 102),Z7298,(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2863,(R Z4602 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5053 u63 63) u127 127),Z88,Z88⟩,⟨Z1056,(R Z6130 u28 28),Z1056,Z1056⟩,⟨Z2083,(R (R (R Z7743 u28 28) u40 40) u104 104),Z2083,Z2083⟩,Z3375⟩,⟨⟨(R u71 Z362 71),Z5243,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z6726 u40 40) u104 104),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2406,Z3656⟩,⟨⟨Z599,Z5511,Z599,Z599⟩,⟨Z1558,(R Z7058 u28 28),Z1558,Z1558⟩,Z2658,(R Z4088 u107 107)⟩,⟨⟨Z788,Z5770,Z788,Z788⟩,⟨Z1773,(R (R (R Z7448 u28 28) u40 40) u104 104),Z1773,Z1773⟩,(R u57 Z2946 57),(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5105 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1104,(R Z6294 u18 18),Z1104,Z1104⟩,⟨(R Z2162 u58 58),(R (R Z7787 u40 40) u104 104),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3446⟩,⟨⟨Z436,Z5296,Z436,Z436⟩,⟨(R Z1365 u28 28),Z6791,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z3775⟩,⟨⟨Z657,Z5567,Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7147 u40 40) u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2682,Z4330⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z7518 u18 18),Z1827,Z1827⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4993 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R Z5859 u63 63) u127 127),Z922,Z922⟩,⟨Z1871,(R Z7596 u28 28),Z1871,Z1871⟩,(R Z3118 u128 128)⟩,⟨⟨(R u102 Z292 102),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1145 7),Z6434,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2250,Z3528⟩,⟨⟨(R u76 Z522 76),Z5447,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),Z6865,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2585 u18 18) u58 58),Z3854⟩,⟨⟨(R u7 Z707 7),(R (R Z5646 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z7225,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z6018,Z989,Z989⟩,⟨(R u7 Z1990 7),(R (R Z7713 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3324⟩,⟨⟨(R u71 Z330 71),Z5212,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),Z6614,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u109 Z2332 109),Z3591⟩,⟨⟨(R u76 Z587 76),Z5489,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1497 u125 125),(R (R Z6949 u18 18) u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2642,Z3879⟩,⟨⟨(R u71 Z748 71),(R (R Z5697 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,(R Z7318 u18 18),Z1753,Z1753⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R (R Z4620 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5069 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z6154,Z1070,Z1070⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7751 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3384⟩,⟨⟨(R u71 Z368 71),(R (R Z5257 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z6745,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2454,Z3708⟩,⟨⟨(R Z624 u45 45),Z5530,(R Z624 u45 45),(R Z624 u45 45)⟩,⟨Z1585,(R (R Z7085 u18 18) u28 28),Z1585,Z1585⟩,Z2663,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u76 Z795 76),Z5775,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1794,Z7472,Z1794,Z1794⟩,(R u121 Z2951 121),(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,Z6334,Z1110,Z1110⟩,⟨(R Z2185 u110 110),(R (R Z7809 u40 40) u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3454⟩,⟨⟨(R u26 Z459 26),(R (R Z5302 u63 63) u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1374,(R Z6802 u18 18),Z1374,Z1374⟩,(R u57 Z2518 57),Z3782⟩,⟨⟨Z667,Z5572,Z667,Z667⟩,⟨Z1640,(R (R Z7163 u40 40) u104 104),Z1640,Z1640⟩,Z2695,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5809 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R (R (R (R Z7526 u18 18) u28 28) u40 40) u104 104),Z1834,Z1834⟩,(R u57 Z3022 57),(R Z4957 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5001 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R Z5871 u63 63) u127 127),Z940,Z940⟩,⟨(R u102 Z1900 102),Z7616,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z6518,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2259,Z3547⟩,⟨⟨(R u76 Z575 76),(R Z5464 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1469 u30 30),(R (R Z6875 u40 40) u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2607 u118 118),Z3861⟩,⟨⟨(R u7 Z716 7),Z5665,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R (R Z7267 u40 40) u104 104),Z1726,Z1726⟩,(R u62 Z2790 62),Z4566⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5041 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z6062 u28 28),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z7728,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337⟩,⟨⟨Z334,Z5217,Z334,Z334⟩,⟨Z1222,(R (R Z6654 u40 40) u104 104),Z1222,Z1222⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3613⟩,⟨⟨(R u76 Z591 76),Z5495,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1535 126),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2646,(R Z3939 u107 107)⟩,⟨⟨Z758,(R (R Z5704 u63 63) u127 127),Z758,Z758⟩,⟨(R u102 Z1757 102),(R Z7398 u18 18),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u57 Z2938 57),Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5092 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,Z6182,Z1075,Z1075⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3415⟩,⟨⟨(R u1 Z398 1),Z5275,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z6761,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,(R (R Z2475 u40 40) u64 64),Z3719⟩,⟨⟨Z637,Z5546,Z637,Z637⟩,⟨(R Z1601 u127 127),(R Z7093 u18 18),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2668,(R (R Z4156 u84 84) u107 107)⟩,⟨⟨(R u76 Z802 76),(R (R Z5782 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1815 u107 107),(R (R Z7491 u18 18) u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2956 121),Z4922⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R Z6358 u18 18),Z1119,Z1119⟩,⟨Z2194,(R (R Z7825 u40 40) u104 104),Z2194,Z2194⟩,Z3470⟩,⟨⟨Z473,(R (R Z5312 u63 63) u127 127),Z473,Z473⟩,⟨Z1378,(R (R Z6824 u40 40) u104 104),Z1378,Z1378⟩,(R u121 Z2542 121),Z3789⟩,⟨⟨(R Z677 u30 30),(R (R Z5586 u63 63) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1654 u128 128),Z7170,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u120 Z2703 120),Z4430⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R (R (R Z7547 u18 18) u40 40) u104 104),Z1847,Z1847⟩,(R u121 Z3046 121),Z4962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4973,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5846 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1860,(R (R (R Z7559 u18 18) u40 40) u104 104),Z1860,Z1860⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z270 u38 38),(R Z5150 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1128 u118 118),(R (R (R Z6382 u18 18) u40 40) u104 104),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2213,Z7849,Z2213,Z2213⟩,Z3501⟩,⟨⟨(R Z491 u90 90),Z5425,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,(R (R (R Z6843 u28 28) u40 40) u104 104),Z1390,Z1390⟩,(R u121 Z2551 121),Z3809⟩,⟨⟨Z692,(R Z5623 u107 107),Z692,Z692⟩,⟨(R u1 Z1663 1),Z7195,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2740,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5019,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z5978,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1957 102),(R (R Z7678 u40 40) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z5185 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z6554 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2283 76),Z3568⟩,⟨⟨(R u76 Z580 76),Z5471,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1478,(R (R Z6896 u40 40) u104 104),Z1478,Z1478⟩,Z2620,Z3868⟩,⟨⟨(R u71 Z733 71),(R Z5678 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1743 102),Z7290,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u120 Z2855 120),(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5047,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R Z6115 u18 18),Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R Z7739 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3357⟩,⟨⟨(R u7 Z340 7),(R (R Z5234 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z6717 u18 18),Z1235,Z1235⟩,(R u62 Z2364 62),Z3620⟩,⟨⟨(R u76 Z596 76),(R (R Z5505 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1547 u90 90),(R Z7039 u18 18),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2652,Z4074⟩,⟨⟨(R Z780 u12 12),(R Z5759 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1768,Z7412,Z1768,Z1768⟩,(R u57 Z2943 57),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5098 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1101 u18 18) u30 30),Z6222,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R Z2157 u58 58),(R Z7768 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3428⟩,⟨⟨(R u65 Z424 65),Z5292,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z6783 u28 28),Z1355,Z1355⟩,(R (R Z2503 u110 110) u128 128),Z3762⟩,⟨⟨Z652,(R Z5557 u107 107),Z652,Z652⟩,⟨Z1606,(R Z7130 u28 28),Z1606,Z1606⟩,Z2676,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5797 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R (R Z7512 u18 18) u28 28),Z1821,Z1821⟩,(R (R u121 Z2964 121) u125 125),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4987,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5855,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1867 u104 104),(R (R (R Z7592 u28 28) u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3106⟩,⟨⟨(R u102 Z288 102),(R (R Z5158 u84 84) u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1137 7),(R Z6410 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2245,Z3515⟩,⟨⟨(R Z517 u12 12),Z5441,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z6851 u40 40) u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2581 u58 58),Z3833⟩,⟨⟨(R Z702 u110 110),(R (R Z5637 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1694 65),(R (R (R Z7210 u18 18) u40 40) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761,Z4498⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5024 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,Z6002,Z976,Z976⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R Z7692 u28 28) u40 40) u104 104),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3319⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z6586,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u76 Z2287 76),Z3574⟩,⟨⟨(R u76 Z584 76),(R Z5479 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1490,(R Z6932 u18 18),Z1490,Z1490⟩,Z2635,Z3876⟩,⟨⟨(R u71 Z742 71),(R (R Z5692 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1750 102),Z7303,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2877 u127 127),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5056 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,Z6138,Z1058,Z1058⟩,⟨(R u57 Z2086 57),(R Z7746 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3376⟩,⟨⟨(R u71 Z363 71),(R (R Z5246 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z6734 u18 18),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u109 Z2429 109),Z3661⟩,⟨⟨Z620,Z5514,Z620,Z620⟩,⟨(R Z1579 u63 63),(R Z7068 u18 18),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2660,Z4094⟩,⟨⟨(R u76 Z790 76),Z5772,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1779,(R Z7449 u28 28),Z1779,Z1779⟩,(R u57 Z2947 57),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5106 u84 84) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1105,(R Z6310 u28 28),Z1105,Z1105⟩,⟨Z2171,Z7791,Z2171,Z2171⟩,Z3447⟩,⟨⟨Z440,(R (R Z5297 u63 63) u127 127),Z440,Z440⟩,⟨Z1369,(R (R Z6796 u18 18) u28 28),Z1369,Z1369⟩,Z2507,Z3776⟩,⟨⟨Z659,Z5568,Z659,Z659⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7153 u40 40) u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2686,(R Z4334 u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5802 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R (R Z7522 u18 18) u28 28),Z1828,Z1828⟩,Z3018,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4997,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R Z5862 u63 63) u127 127),Z926,Z926⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z7607 u40 40) u104 104),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u102 Z293 102),(R Z5172 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1146 7),Z6438,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2253,Z3530⟩,⟨⟨(R u76 Z525 76),Z5449,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6866,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2586 u18 18) u58 58),Z3858⟩,⟨⟨(R u7 Z710 7),(R (R Z5649 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2770 u118 118) u125 125),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5036,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z992 u18 18) u28 28),Z6022,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1993 7),(R (R Z7723 u40 40) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326⟩,⟨⟨(R u71 Z331 71),(R Z5213 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),(R (R Z6634 u40 40) u104 104),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u109 Z2334 109),Z3593⟩,⟨⟨(R u76 Z588 76),Z5492,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1498 u125 125),(R (R (R Z6954 u18 18) u40 40) u104 104),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2643,Z3881⟩,⟨⟨(R u71 Z749 71),Z5700,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z7349,Z1754,Z1754⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z4650⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5071 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,Z6162,Z1072,Z1072⟩,⟨(R u121 Z2117 121),(R Z7752 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨(R Z386 u104 104),Z5270,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1279 121),(R Z6750 u18 18),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2455,Z3713⟩,⟨⟨(R u109 Z629 109),(R (R Z5531 u63 63) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1590,(R Z7088 u18 18),Z1590,Z1590⟩,Z2664,(R Z4142 u84 84)⟩,⟨⟨(R u76 Z796 76),Z5777,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1797,(R (R Z7480 u40 40) u104 104),Z1797,Z1797⟩,(R u121 Z2952 121),(R Z4917 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5125 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,Z6338,Z1113,Z1113⟩,⟨Z2186,(R (R Z7810 u40 40) u104 104),Z2186,Z2186⟩,Z3456⟩,⟨⟨(R Z462 u12 12),(R (R Z5306 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1375,(R Z6808 u28 28),Z1375,Z1375⟩,(R u121 Z2535 121),Z3783⟩,⟨⟨Z670,(R (R Z5576 u63 63) u127 127),Z670,Z670⟩,⟨Z1643,(R (R Z7164 u40 40) u104 104),Z1643,Z1643⟩,(R u120 Z2697 120),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,(R (R Z7527 u18 18) u28 28),Z1838,Z1838⟩,(R u57 Z3032 57),Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5012 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,Z5958,Z943,Z943⟩,⟨(R u109 (R u102 Z1902 102) 109),(R (R Z7623 u40 40) u104 104),(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z318 71),(R Z5178 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z6526,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2279,Z3550⟩,⟨⟨(R u76 Z576 76),Z5466,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1470 u30 30),(R (R Z6876 u40 40) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2608 u118 118),Z3862⟩,⟨⟨(R u7 Z719 7),Z5670,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,(R (R Z7273 u40 40) u104 104),Z1732,Z1732⟩,Z2825,Z4570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5042,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z6070,Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z7733 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3351⟩,⟨⟨(R u7 Z335 7),Z5218,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),(R (R Z6674 u40 40) u104 104),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3615⟩,⟨⟨(R u76 Z592 76),(R (R Z5498 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1536 126),(R (R Z7011 u40 40) u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2647,(R Z4050 u84 84)⟩,⟨⟨Z768,(R (R Z5707 u63 63) u127 127),Z768,Z768⟩,⟨Z1758,(R Z7400 u18 18),Z1758,Z1758⟩,(R u57 Z2939 57),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5093 u84 84) u107 107),Z141,Z141⟩,⟨Z1076,(R Z6194 u28 28),Z1076,Z1076⟩,⟨Z2136,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2136,Z2136⟩,Z3422⟩,⟨⟨(R u65 Z415 65),(R (R Z5276 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6769 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R Z2477 u64 64),Z3722⟩,⟨⟨(R u109 Z638 109),Z5547,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1602 u127 127),(R (R Z7102 u40 40) u104 104),(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2669,(R Z4162 u84 84)⟩,⟨⟨(R u76 Z803 76),Z5784,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1816 u107 107),(R Z7494 u18 18),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z2957 121),Z4923⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5133 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z6362 u18 18) u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2196,Z7827,Z2196,Z2196⟩,Z3471⟩,⟨⟨(R u76 Z477 76),Z5419,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1385,(R (R Z6834 u40 40) u104 104),Z1385,Z1385⟩,(R u121 Z2544 121),Z3801⟩,⟨⟨(R Z678 u30 30),(R (R Z5597 u63 63) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1655 u128 128),Z7173,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u120 Z2704 120),(R Z4434 u107 107)⟩,⟨⟨Z859,Z5838,Z859,Z859⟩,⟨Z1853,(R Z7548 u18 18),Z1853,Z1853⟩,(R u121 Z3048 121),Z4964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4975,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),Z5848,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1864,(R (R (R Z7560 u18 18) u40 40) u104 104),Z1864,Z1864⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z272 u38 38),(R Z5151 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1129,(R Z6386 u18 18),Z1129,Z1129⟩,Z2242,Z3505⟩,⟨⟨Z493,(R (R Z5430 u63 63) u127 127),Z493,Z493⟩,⟨Z1391,(R Z6844 u28 28),Z1391,Z1391⟩,Z2556,Z3823⟩,⟨⟨Z695,(R (R (R Z5624 u63 63) u107 107) u127 127),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z7202 u18 18),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2741,Z4486⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5020 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z5990 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z7683,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z6558 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u76 Z2284 76),Z3569⟩,⟨⟨(R u76 Z581 76),(R (R Z5472 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1479,(R Z6918 u18 18),Z1479,Z1479⟩,Z2623,Z3873⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1744 102),(R Z7293 u18 18),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u120 Z2857 120),(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5050 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,Z6118,Z1053,Z1053⟩,⟨(R u71 Z2023 71),(R Z7740 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372⟩,⟨⟨(R u7 Z342 7),Z5235,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6719,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u62 Z2367 62),Z3642⟩,⟨⟨(R u76 Z597 76),(R (R Z5508 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1553,(R (R Z7048 u40 40) u104 104),Z1553,Z1553⟩,Z2656,Z4082⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1770,Z7421,Z1770,Z1770⟩,(R u57 Z2944 57),(R Z4906 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5100 u84 84),Z164,Z164⟩,⟨(R (R Z1102 u18 18) u30 30),Z6226,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R Z2159 u58 58),(R (R Z7771 u40 40) u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3441⟩,⟨⟨(R u65 Z430 65),Z5293,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z6786,Z1358,Z1358⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3763⟩,⟨⟨Z653,(R (R (R Z5558 u63 63) u107 107) u127 127),Z653,Z653⟩,⟨Z1614,(R (R (R Z7132 u28 28) u40 40) u104 104),Z1614,Z1614⟩,Z2680,Z4206⟩,⟨⟨(R u1 Z825 1),(R Z5798 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,(R Z7515 u18 18),Z1822,Z1822⟩,(R u126 (R u121 Z2992 121) 126),Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4990 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5856 u63 63) u127 127),Z917,Z917⟩,⟨(R Z1869 u104 104),(R Z7593 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3107⟩,⟨⟨(R u102 Z289 102),(R (R Z5159 u84 84) u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1141 7),Z6422,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2247,Z3524⟩,⟨⟨(R Z518 u12 12),Z5444,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1427,(R (R Z6858 u40 40) u104 104),Z1427,Z1427⟩,(R (R Z2582 u18 18) u58 58),Z3835⟩,⟨⟨(R Z703 u110 110),Z5639,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1695 65),Z7223,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2766 u118 118) u125 125),Z4506⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5025 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z977,(R (R Z6010 u40 40) u104 104),Z977,Z977⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z7693 u28 28),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,Z3321⟩,⟨⟨(R u71 Z328 71),Z5208,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z6594,Z1182,Z1182⟩,(R u76 Z2288 76),Z3575⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1495 u125 125),(R Z6936 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2637,Z3877⟩,⟨⟨(R u71 Z745 71),Z5693,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1751 102),(R (R Z7310 u18 18) u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u120 Z2911 120),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z6142,Z1060,Z1060⟩,⟨(R u57 Z2091 57),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3378⟩,⟨⟨(R u71 Z365 71),Z5253,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R Z6738 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u109 Z2431 109),Z3663⟩,⟨⟨(R Z621 u45 45),(R (R Z5520 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1580,(R Z7072 u28 28),Z1580,Z1580⟩,Z2661,Z4098⟩,⟨⟨(R u76 Z791 76),(R (R Z5773 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1782,(R (R Z7463 u40 40) u104 104),Z1782,Z1782⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5108 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,Z6322,Z1107,Z1107⟩,⟨Z2177,(R (R Z7798 u40 40) u104 104),Z2177,Z2177⟩,Z3451⟩,⟨⟨(R u26 Z446 26),Z5299,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1370,(R Z6799 u18 18),Z1370,Z1370⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨Z663,Z5570,Z663,Z663⟩,⟨Z1633,Z7155,Z1633,Z1633⟩,(R u120 Z2693 120),Z4342⟩,⟨⟨(R u65 Z845 65),(R Z5805 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,(R (R Z7523 u18 18) u28 28),Z1832,Z1832⟩,(R u57 Z3020 57),Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4998,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R (R Z5865 u63 63) u127 127),Z928,Z928⟩,⟨(R Z1897 u45 45),(R (R Z7613 u40 40) u104 104),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R Z3120 u128 128)⟩,⟨⟨Z294,(R Z5173 u84 84),Z294,Z294⟩,⟨(R u7 Z1148 7),(R Z6454 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2254,Z3531⟩,⟨⟨(R Z545 u107 107),Z5452,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1447,(R (R Z6869 u40 40) u104 104),Z1447,Z1447⟩,Z2589,Z3859⟩,⟨⟨(R u7 Z713 7),(R (R Z5652 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z7253 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2777 62),(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5038,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z6046 u18 18),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1995 7),(R (R Z7725 u40 40) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3331⟩,⟨⟨(R u71 Z332 71),Z5215,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),Z6638,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u109 Z2336 109),Z3611⟩,⟨⟨(R u76 Z589 76),(R (R Z5493 u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1499 u125 125),(R Z6957 u18 18),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2644,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R Z5701 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1755 102),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,Z6174,Z1073,Z1073⟩,⟨(R u121 Z2119 121),(R Z7753 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386⟩,⟨⟨(R u1 Z389 1),Z5271,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z6757,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2461,Z3715⟩,⟨⟨(R u109 Z632 109),Z5544,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1591,(R (R (R Z7090 u18 18) u40 40) u104 104),Z1591,Z1591⟩,Z2665,(R Z4150 u84 84)⟩,⟨⟨(R u76 Z797 76),(R (R Z5778 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1813 u107 107),(R (R Z7481 u40 40) u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2953 121),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z6350 u18 18),Z1114,Z1114⟩,⟨(R Z2187 u110 110),(R (R Z7823 u40 40) u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3458⟩,⟨⟨(R u76 Z467 76),Z5308,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1376,(R (R Z6813 u40 40) u104 104),Z1376,Z1376⟩,(R u121 Z2538 121),Z3784⟩,⟨⟨(R Z675 u30 30),(R (R Z5580 u63 63) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1646,(R (R Z7165 u40 40) u104 104),Z1646,Z1646⟩,(R u120 Z2698 120),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5812 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1839 u40 40),(R (R Z7529 u18 18) u28 28),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u57 Z3033 57),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5015,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z5962,Z958,Z958⟩,⟨(R u102 Z1903 102),(R (R Z7625 u40 40) u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z319 71),(R Z5179 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z6534 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2280,Z3563⟩,⟨⟨(R u76 Z577 76),Z5467,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1472 u30 30),Z6878,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2611 u118 118),Z3863⟩,⟨⟨(R u7 Z722 7),(R (R Z5671 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1739 102),Z7275,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R (R Z2849 u56 56) u63 63),Z4574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5043,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R (R Z6082 u40 40) u104 104),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z7734 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3352⟩,⟨⟨(R u7 Z336 7),Z5220,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),(R (R Z6678 u40 40) u104 104),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3616⟩,⟨⟨(R u76 Z593 76),Z5501,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1541 126),(R (R Z7017 u40 40) u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2648,Z4054⟩,⟨⟨Z774,(R Z5754 u107 107),Z774,Z774⟩,⟨Z1762,(R (R Z7401 u18 18) u28 28),Z1762,Z1762⟩,(R u57 Z2940 57),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨Z157,(R Z5095 u84 84),Z157,Z157⟩,⟨Z1079,Z6202,Z1079,Z1079⟩,⟨Z2145,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2145,Z2145⟩,Z3424⟩,⟨⟨(R u65 Z418 65),(R Z5280 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R Z6774 u40 40) u104 104),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,(R (R Z2480 u40 40) u64 64),Z3756⟩,⟨⟨(R u109 Z641 109),Z5549,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1603 u127 127),Z7105,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2670,(R Z4166 u84 84)⟩,⟨⟨Z804,(R (R Z5785 u63 63) u127 127),Z804,Z804⟩,⟨(R Z1817 u107 107),(R (R (R Z7496 u18 18) u40 40) u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2961 121),Z4924⟩⟩,⟨⟨⟨Z247,(R Z5136 u84 84),Z247,Z247⟩,⟨(R Z1125 u118 118),(R (R Z6363 u18 18) u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2198,Z7828,Z2198,Z2198⟩,Z3472⟩,⟨⟨(R u76 Z479 76),Z5421,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1386,(R Z6839 u28 28),Z1386,Z1386⟩,(R u121 Z2547 121),Z3803⟩,⟨⟨Z683,(R Z5608 u107 107),Z683,Z683⟩,⟨(R Z1656 u128 128),(R Z7174 u18 18),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u120 Z2709 120),Z4446⟩,⟨⟨Z897,Z5839,Z897,Z897⟩,⟨Z1854,(R Z7550 u18 18),Z1854,Z1854⟩,(R u121 Z3059 121),(R (R Z4965 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4978 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5849 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1865 u104 104),(R Z7562 u18 18),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u102 Z286 102),(R Z5155 u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1132 7),(R Z6390 u18 18),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2243,Z3509⟩,⟨⟨(R Z514 u12 12),Z5431,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1392,(R Z6845 u28 28),Z1392,Z1392⟩,Z2560,Z3825⟩,⟨⟨(R Z700 u110 110),Z5632,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1689 65),(R Z7204 u18 18),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2743,Z4490⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5022 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),Z5994,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z7688 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z325 71),(R Z5188 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z6570,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2285,Z3570⟩,⟨⟨(R u76 Z582 76),(R Z5474 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1481,Z6920,Z1481,Z1481⟩,Z2632,Z3874⟩,⟨⟨(R u71 Z739 71),Z5689,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R Z7297 u28 28),Z1746,Z1746⟩,(R u120 Z2858 120),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5052,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z6126,Z1054,Z1054⟩,⟨(R Z2024 u104 104),(R Z7741 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3373⟩,⟨⟨(R u71 Z361 71),Z5242,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6721 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2401,Z3653⟩,⟨⟨(R u76 Z598 76),Z5509,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1554,(R Z7054 u18 18),Z1554,Z1554⟩,Z2657,(R Z4086 u107 107)⟩,⟨⟨(R u76 Z785 76),Z5768,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1771,Z7442,Z1771,Z1771⟩,(R u57 Z2945 57),(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1103,(R (R Z6274 u40 40) u104 104),Z1103,Z1103⟩,⟨(R Z2161 u58 58),(R (R Z7777 u40 40) u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3443⟩,⟨⟨(R u65 Z431 65),Z5294,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R (R Z6788 u40 40) u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2505 u104 104) u128 128),Z3764⟩,⟨⟨Z654,Z5566,Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7133 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2681,Z4322⟩,⟨⟨(R Z833 u18 18),(R Z5800 u107 107),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨Z1826,(R (R (R Z7517 u18 18) u40 40) u104 104),Z1826,Z1826⟩,(R u126 (R u121 Z2996 121) 126),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z5858,Z919,Z919⟩,⟨(R Z1870 u104 104),(R Z7594 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3117⟩,⟨⟨(R u102 Z291 102),(R (R Z5163 u84 84) u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1143 7),(R (R Z6430 u40 40) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2248,Z3527⟩,⟨⟨(R u76 Z520 76),(R Z5445 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1430 76),(R (R Z6864 u40 40) u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2584 u18 18) u58 58),Z3841⟩,⟨⟨(R Z704 u110 110),(R (R Z5642 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1698 65),Z7224,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5027 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z6014,Z980,Z980⟩,⟨Z1977,(R (R Z7707 u40 40) u104 104),Z1977,Z1977⟩,Z3323⟩,⟨⟨(R u71 Z329 71),Z5209,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R (R Z6610 u40 40) u104 104),Z1193,Z1193⟩,(R Z2289 u107 107),Z3589⟩,⟨⟨(R u76 Z586 76),Z5488,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1496 u125 125),(R Z6946 u18 18),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2640,Z3878⟩,⟨⟨(R u71 Z746 71),Z5696,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R (R (R Z7315 u18 18) u40 40) u104 104),Z1752,Z1752⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5067 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R (R Z6150 u40 40) u104 104),Z1067,Z1067⟩,⟨(R u57 Z2093 57),(R Z7750 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3382⟩,⟨⟨(R u71 Z366 71),Z5256,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R (R Z6743 u40 40) u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2452 u107 107) u127 127),Z3707⟩,⟨⟨(R Z623 u45 45),Z5522,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1581,(R (R Z7077 u40 40) u104 104),Z1581,Z1581⟩,Z2662,Z4106⟩,⟨⟨Z794,Z5774,Z794,Z794⟩,⟨Z1787,(R (R Z7469 u40 40) u104 104),Z1787,Z1787⟩,(R u121 Z2949 121),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5113 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z6330 u40 40) u104 104),Z1108,Z1108⟩,⟨(R Z2183 u110 110),(R (R Z7808 u40 40) u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3452⟩,⟨⟨(R u26 Z450 26),Z5301,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1373,(R (R (R Z6801 u18 18) u40 40) u104 104),Z1373,Z1373⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨Z665,(R (R Z5571 u63 63) u127 127),Z665,Z665⟩,⟨Z1638,(R (R Z7158 u40 40) u104 104),Z1638,Z1638⟩,Z2694,Z4350⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R (R Z7524 u18 18) u28 28),Z1833,Z1833⟩,(R u57 Z3021 57),Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5000,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R (R Z5868 u63 63) u127 127),Z938,Z938⟩,⟨(R u109 (R u102 Z1899 102) 109),Z7614,(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,(R Z3123 u128 128)⟩,⟨⟨(R u7 Z316 7),(R Z5176 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z6514 u40 40) u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2256,Z3534⟩,⟨⟨(R u76 Z574 76),(R (R Z5453 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1461,(R (R Z6874 u40 40) u104 104),Z1461,Z1461⟩,Z2602,Z3860⟩,⟨⟨(R u7 Z714 7),(R Z5663 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z7254 u28 28),Z1712,Z1712⟩,(R u62 Z2781 62),Z4562⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5040,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z996 u18 18) u28 28),Z6050,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u7 Z1996 7),Z7727,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3333⟩,⟨⟨(R u71 Z333 71),Z5216,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1217 120),Z6642,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u109 Z2339 109),Z3612⟩,⟨⟨(R u76 Z590 76),Z5494,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1530 126),(R Z6958 u18 18),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2645,Z3923⟩,⟨⟨Z754,Z5703,Z754,Z754⟩,⟨(R u102 Z1756 102),(R Z7358 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z4658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5088 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,(R Z6178 u18 18),Z1074,Z1074⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3413⟩,⟨⟨(R u1 Z392 1),Z5273,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u90 90),(R (R Z6759 u40 40) u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2467,Z3716⟩,⟨⟨(R u109 Z635 109),Z5545,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1600,(R Z7091 u18 18),Z1600,Z1600⟩,Z2666,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z799,Z5781,Z799,Z799⟩,⟨Z1814,Z7483,Z1814,Z1814⟩,(R u121 Z2955 121),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5128 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R Z6354 u18 18),Z1116,Z1116⟩,⟨(R Z2188 u110 110),(R (R Z7824 u40 40) u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3469⟩,⟨⟨(R u76 Z470 76),(R (R Z5309 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1377,Z6816,Z1377,Z1377⟩,(R u121 Z2541 121),Z3786⟩,⟨⟨(R Z676 u30 30),(R (R Z5583 u63 63) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1649,(R (R Z7166 u40 40) u104 104),Z1649,Z1649⟩,Z2700,Z4422⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R (R Z7530 u18 18) u28 28),Z1846,Z1846⟩,(R u57 Z3034 57),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5016,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,Z5970,Z961,Z961⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7668 u40 40) u104 104),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z320 71),(R Z5181 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z6542 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u76 Z2281 76),Z3564⟩,⟨⟨(R u76 Z578 76),Z5468,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1475,(R Z6887 u18 18),Z1475,Z1475⟩,(R Z2612 u118 118),Z3864⟩,⟨⟨(R u7 Z723 7),(R Z5673 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,(R (R Z7283 u40 40) u104 104),Z1740,Z1740⟩,(R u120 Z2852 120),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5045,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z6110,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353⟩,⟨⟨(R u7 Z337 7),(R (R Z5221 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),Z6694,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3618⟩,⟨⟨(R u76 Z594 76),(R (R Z5502 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1542 126),(R (R Z7029 u40 40) u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2649,Z4062⟩,⟨⟨Z778,(R Z5755 u107 107),Z778,Z778⟩,⟨Z1765,(R (R (R Z7406 u18 18) u40 40) u104 104),Z1765,Z1765⟩,(R u57 Z2941 57),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z160,(R Z5096 u84 84),Z160,Z160⟩,⟨Z1092,Z6206,Z1092,Z1092⟩,⟨Z2151,(R (R (R Z7762 u28 28) u40 40) u104 104),Z2151,Z2151⟩,Z3425⟩,⟨⟨(R u65 Z421 65),(R Z5281 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z6779 u18 18),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,Z2487,Z3759⟩,⟨⟨(R u109 Z644 109),(R (R Z5550 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1604 u127 127),(R (R Z7123 u40 40) u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2674,(R Z4170 u84 84)⟩,⟨⟨Z808,(R (R Z5788 u63 63) u127 127),Z808,Z808⟩,⟨Z1818,(R Z7497 u18 18),Z1818,Z1818⟩,(R u121 Z2962 121),Z4925⟩⟩,⟨⟨⟨Z268,(R (R (R Z5137 u63 63) u84 84) u127 127),Z268,Z268⟩,⟨(R Z1126 u118 118),(R Z6374 u18 18),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2207,(R (R Z7843 u40 40) u104 104),Z2207,Z2207⟩,Z3477⟩,⟨⟨(R u76 Z481 76),(R Z5422 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1388,(R Z6840 u28 28),Z1388,Z1388⟩,(R u121 Z2548 121),Z3805⟩,⟨⟨Z686,Z5611,Z686,Z686⟩,⟨(R Z1657 u128 128),Z7179,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2716 u84 84),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z909,Z5841,Z909,Z909⟩,⟨Z1858,(R (R (R Z7552 u18 18) u40 40) u104 104),Z1858,Z1858⟩,(R (R Z3069 u107 107) u127 127),Z4967⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22819 ok22819)
