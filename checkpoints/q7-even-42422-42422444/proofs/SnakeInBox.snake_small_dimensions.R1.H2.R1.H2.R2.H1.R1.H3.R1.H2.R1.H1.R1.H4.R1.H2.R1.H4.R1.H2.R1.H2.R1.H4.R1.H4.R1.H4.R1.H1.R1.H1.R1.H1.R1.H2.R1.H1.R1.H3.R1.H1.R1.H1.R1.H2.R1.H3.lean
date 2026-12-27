import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38492 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 327691) (lf 8781343810401557757964) (lf 90117)) (node (lf 58827831894059) (lf 9371810766343270563868) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 139646433312820) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 138002265882632) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 14228217940) (lf 855785095276511268) (lf 112711552868493)) (node (lf 3959873587) (lf 139646432870440) (lf 3959873587) (lf 3959873587)) (node (lf 2040009) (lf 1026937269984591930) (lf 2040009) (lf 2040009)) (node (lf 3293443) (lf 134702523777060) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 11543085080) (lf 1071984262045827142) (lf 954848892909928580)) (node (lf 139650863194270) (lf 139646433312808) (lf 139650863194270) (lf 139650863194270)) (node (lf 15369789603) (lf 8265123239698251857992) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 16443179078) (lf 3506491) (lf 3506491))) (node (node (lf 10625612833327407104016) (lf 774704900767809564) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 98531217785703672605851654) (lf 100059450884148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 1008926170412744794) (lf 128108541542600) (lf 128108541542600)) (node (lf 3285391) (lf 747687700647411720) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 112159514787892) (lf 828747003763834900) (lf 1335435)) (node (lf 11068532859376786292772) (lf 8486457122796149047324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 109963377180726) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 1103473177566429196) (lf 1007707) (lf 1007707))) (node (node (lf 1187979) (lf 15301959780) (lf 101166210400294) (lf 1187979)) (node (lf 105015777091763) (lf 7114014760) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 1144039658134208570) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326221) (lf 1103478676869480486) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 1026920777309929496) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231119024) (lf 7822239236948668891180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307497681093) (lf 116561923440716) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293511) (lf 1130514569895690302) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 7822194192156302082076) (lf 12013854883) (lf 12013854883)) (node (lf 12101532530700077006856) (lf 475188) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742821) (lf 126458870415456) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 101166478606344) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630814725) (lf 105562444922938) (lf 855785094202769428) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 125354795368476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556881) (lf 8412724203990356328502) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007277) (lf 1044912087619141644) (lf 2007277) (lf 2007277))) (node (node (lf 663569) (lf 17046683659) (lf 1071950177185087530) (lf 663569)) (node (lf 16644571321) (lf 954875276826345512) (lf 16644571321) (lf 16644571321)) (node (lf 105180088500219139439820828) (lf 8043735284817523802176) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3277089) (lf 1130534359494672422) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186381) (lf 1116998268757737496) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734143692867) (lf 9150449846254446313516) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808365607) (lf 125358016593996) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 134706147213382) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 1026906483658752028) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416439491) (lf 13422362676) (lf 120410416439491) (lf 120410416439491)) (node (lf 139654017630414) (lf 1144050653250650218) (lf 139654017630414) (lf 139654017630414)) (node (lf 9328607256) (lf 1071961172301299720) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 106507) (lf 1035933476740448320) (lf 101165405093914) (lf 106507)) (node (lf 35737416622121) (lf 1008900880973791272) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 1008911876090232890) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153061709118554302) (lf 1130496975293464602) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12013756563) (lf 1116978477548142616) (lf 114361557975110) (lf 12013756563)) (node (lf 34638576148527) (lf 119853881704488) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424664121374) (lf 126456722931776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 1103489672657010736) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 1117012562409111576) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 8265123224305089069100) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 123159530176596) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 738667307118723080) (lf 3318163) (lf 3318163))) (node (node (lf 126456052375714) (lf 918820090991296540) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114947140) (lf 1117009263874179124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111830139851395718072385586) (lf 134701180551176) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 954848888546885643) (lf 828743704692031500) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 548871) (lf 139647305891880) (lf 747674508655378444) (lf 548871)) (node (lf 90068884532267569981440010) (lf 109961632350236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132620) (lf 954863182198292534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798647) (lf 16845094920) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552966797) (lf 1008926172627337306) (lf 1044936279626416164) (lf 112711552966797)) (node (lf 12282388627) (lf 954863182198259752) (lf 12282388627) (lf 12282388627)) (node (lf 136354475966664) (lf 1144030862041055290) (lf 136354475966664) (lf 136354475966664)) (node (lf 3449251) (lf 134701180829732) (lf 3449251) (lf 3449251))) (node (node (lf 1499295) (lf 109955995041816) (lf 1499295) (lf 1499295)) (node (lf 4362592305) (lf 864785690750517292) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 8486529204579442917448) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 134704134553680) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 918820090991149084) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 954863182198259764) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 1026940568922259546) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473779) (lf 855774093314916360) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597603) (lf 125351036878859) (lf 6125057704176870785044) (lf 1597603)) (node (lf 97318390292621) (lf 9371900838335818137628) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 112162400469046) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 1103478675124649996) (lf 1007725) (lf 1007725))) (node (node (lf 1695883) (lf 15435874315) (lf 1044936279760633894) (lf 1695883)) (node (lf 12416639143) (lf 900825483422728232) (lf 12416639143) (lf 12416639143)) (node (lf 137453651968154) (lf 136347495776314) (lf 137453651968154) (lf 137453651968154)) (node (lf 3260687) (lf 1130507971215212582) (lf 3260687) (lf 3260687))) (node (node (lf 981871590655615114) (lf 116553870163992) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 100067101294636) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 8412697194487219961932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 1130531062570352702) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 8486276978811053899804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 918839882200645684) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 136354475212896) (lf 7315693613) (lf 7315693613)) (node (lf 3506557) (lf 855780690384781320) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074183301) (lf 123154631229498) (lf 101165002637332) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 9371981903129110954012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 941365585509941392) (lf 8486529194683838267446) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941693) (lf 1130496974890811412) (lf 1941693) (lf 1941693))) (node (node (lf 14027202705) (lf 85765396856856) (lf 936849889374634032) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 13690830888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853149) (lf 9150539929242110165056) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 1130507971483648042) (lf 3162407) (lf 3162407))) (node (node (lf 846763051944411276) (lf 1026932871938015256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505183301) (lf 8265060173910305767468) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 9371981929517390020684) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539285) (lf 1103509465611436106) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642884) (lf 1116978477548339228) (lf 125355869642884) (lf 125355869642884)) (node (lf 981896882577490058) (lf 1008918473160097844) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 139654017630414) (lf 138000118751274) (lf 139654017630414) (lf 139654017630414)) (node (lf 116557561364504) (lf 114354578571272) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1155211) (lf 1116998270033264704) (lf 6494001601647080685604) (lf 1155211)) (node (lf 11215841098488869093392) (lf 11543085096) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308434414017740820) (lf 1144019866924613690) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249067233) (lf 1130511268944838682) (lf 17249067233) (lf 17249067233))) (node (node (lf 29139004497941) (lf 3892641816) (lf 936859785516154954) (lf 29139004497941)) (node (lf 69823216672815) (lf 123152416636968) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338129) (lf 1144019866924957760) (lf 6510338129) (lf 6510338129)) (node (lf 3375413) (lf 1103492971191943216) (lf 3375413) (lf 3375413))) (node (node (lf 2080612377) (lf 125351439925272) (lf 2080612377) (lf 2080612377)) (node (lf 125907571875973) (lf 8412724198492798189612) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273269289) (lf 125358553464916) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375461) (lf 855760899175186440) (lf 3375461) (lf 3375461))) (node (node (lf 57727112241189) (lf 1026906483658801180) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 119853881704500) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056419) (lf 134701583253512) (lf 2056419) (lf 2056419)) (node (lf 10469212171) (lf 7453151215494289850380) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 548883) (lf 11543085067) (lf 828759097855049740) (lf 548883)) (node (lf 11476942986) (lf 8412634117704157593628) (lf 11476942986) (lf 11476942986)) (node (lf 5436465227) (lf 1035927976698921014) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 138004682096648) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7527046286980976582794) (lf 1144034160575987723) (lf 828755801064947750) (lf 7527046286980976582794)) (node (lf 11363716796102272647188) (lf 12214255656) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133398278171) (lf 14630469690) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211529) (lf 1130517866685792292) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 123151745187864) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197744825) (lf 1008900880973856812) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280644) (lf 13422641224) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178821) (lf 134705745166440) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 1026906483658653724) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 1144014369366392884) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076801067) (lf 9371981937213971415130) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424633) (lf 765703198936973320) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 425995) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 130303739125925) (lf 119857237147676) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 8412670160794827784246) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105595) (lf 1130507969470382092) (lf 2105595) (lf 2105595))) (node (node (lf 1140957193) (lf 1144040758518464614) (lf 1071947978161831974) (lf 1140957193)) (node (lf 12819292327) (lf 1008911876090232872) (lf 12819292327) (lf 12819292327)) (node (lf 6241869901) (lf 1144050653250650170) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 137999849930790) (lf 3162395) (lf 3162395))) (node (node (lf 1946378261) (lf 475160) (lf 1946378261) (lf 1946378261)) (node (lf 6644359235) (lf 918828887084318764) (lf 6644359235) (lf 6644359235)) (node (lf 9003056068993060733092) (lf 9150566957436944203852) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391821) (lf 138001863393348) (lf 3391821) (lf 3391821))) (node (node (lf 55528357437477) (lf 819740897712701468) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 1026926274868150324) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 1144039658134257764) (lf 15906480301) (lf 15906480301)) (node (lf 3408255) (lf 104465953177608) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 475147) (lf 7674755343157132083220) (lf 319495)) (node (lf 7449485359) (lf 136349911810076) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 126456051843126) (lf 6107603027) (lf 6107603027)) (node (lf 69826975227999) (lf 134700107087892) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5570207763) (lf 900805692213133336) (lf 104465953243198) (lf 5570207763)) (node (lf 12953559213) (lf 1008922871206674472) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 9150566950839874437184) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 1130517867088445482) (lf 3326247) (lf 3326247))) (node (node (lf 8117414155484147122316) (lf 1026937269984591896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 9150503889449974857772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 136353133035596) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 1130534362313244752) (lf 3473755) (lf 3473755))) (node (node (lf 88858040197222780681601030) (lf 7527091322972686172188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140427) (lf 1117004865827602484) (lf 51132727140427) (lf 51132727140427)) (node (lf 974931) (lf 138002668888144) (lf 974931) (lf 974931)) (node (lf 85771235426332) (lf 1044949469739221000) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 1155085) (lf 981896878281670732) (lf 6494019616045590200356) (lf 1155085)) (node (lf 105564995944592) (lf 3892740136) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832803989) (lf 981896874993221690) (lf 14832803989) (lf 14832803989)) (node (lf 17248821441) (lf 137999044821018) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801122309) (lf 123151745089560) (lf 1071971072872398928) (lf 46732801122309)) (node (lf 96114251527134608588390430) (lf 1035953265466703912) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140752589652176) (lf 7822338331533634011208) (lf 140752589652176) (lf 140752589652176)) (node (lf 3506485) (lf 138000521216048) (lf 3506485) (lf 3506485))) (node (node (lf 1946361873) (lf 1117019159478976536) (lf 1946361873) (lf 1946361873)) (node (lf 125908377182341) (lf 125355869110316) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500509225) (lf 9371981933915436531796) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506533) (lf 792714901499052040) (lf 3506533) (lf 3506533))) (node (node (lf 26940786647049) (lf 1144000075715264540) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 15033172020) (lf 130305886871749) (lf 130305886871749)) (node (lf 991349) (lf 16443179016) (lf 991349) (lf 991349)) (node (lf 9328607272) (lf 8781316788803793485836) (lf 9328607272) (lf 9328607272))))) (node (node (node (node (lf 1204357) (lf 105557411659787) (lf 909828289194442764) (lf 1204357)) (node (lf 24741897609229) (lf 9371864809538799108124) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8265006136212335362102) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410180968632) (lf 1130484879725854732) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 253959) (lf 15033524320) (lf 792724798580326438) (lf 253959)) (node (lf 65425170161703) (lf 119852807700520) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033349713947) (lf 1117015860944044090) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 1044925281758674980) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 426008) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 869299194305118384) (lf 1144008871808237612) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304034852) (lf 8043735291414593568844) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162439) (lf 1103489673596534846) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 774704901304713244) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 116553870164020) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 139652607492186) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539321) (lf 936839987327189000) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 139647305891892) (lf 828755799856988180) (lf 2483134469)) (node (lf 130304007577741) (lf 1008892085552283676) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502259728) (lf 8265123229802647207990) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105589) (lf 936825696159399948) (lf 2105589) (lf 2105589))) (node (node (lf 139273) (lf 139646433312775) (lf 828759099868315690) (lf 139273)) (node (lf 136352328261814) (lf 918844280247222312) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 8043699256020504772672) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 1130517866820010022) (lf 3522845) (lf 3522845))) (node (node (lf 1946329101) (lf 981890277923356696) (lf 1946329101) (lf 1946329101)) (node (lf 15235326147) (lf 1116987273641410604) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 1008918473831350348) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 138002265882694) (lf 3244369) (lf 3244369))) (node (node (lf 88255274378863047984037892) (lf 918820090991247388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385855918090) (lf 918844280247222324) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833839) (lf 136354877866086) (lf 61030076833839) (lf 61030076833839)) (node (lf 94560952975371) (lf 114361557975048) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 40134926082057) (lf 139647305891898) (lf 7453250302382673575962) (lf 40134926082057)) (node (lf 4228243495) (lf 819749693805658152) (lf 4228243495) (lf 4228243495)) (node (lf 12470404363979179180050) (lf 139650191573046) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 14093884496544902529118) (lf 1130531059751780372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403094675) (lf 1026906483658555416) (lf 107764488323140) (lf 10403094675)) (node (lf 1564735) (lf 1117009263874179112) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1008911876761583680) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 1130534359763107882) (lf 3195179) (lf 3195179))) (node (node (lf 516127) (lf 1117009263874179096) (lf 516127) (lf 516127)) (node (lf 117111747289283) (lf 8412670155297269645356) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857454854310) (lf 981901274113589332) (lf 130857454854310) (lf 130857454854310)) (node (lf 3162463) (lf 1103512766159634536) (lf 3162463) (lf 3162463))) (node (node (lf 88859811120685952352403462) (lf 8412535038512355262492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710733) (lf 1026937269984591924) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007667) (lf 134699569741832) (lf 1007667) (lf 1007667)) (node (lf 85771235573788) (lf 6051198665889813790732) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 81000834017446539126980612) (lf 13691347020) (lf 828759099465662500) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 123151745187880) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 13690830906) (lf 1745097) (lf 1745097)) (node (lf 3195139) (lf 1103475378200330276) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 94561490010136) (lf 1044942872669372484) (lf 85771907383428)) (node (lf 140200686117023) (lf 126450951569448) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778806339) (lf 8265096218100487585864) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 1130534360165761072) (lf 3359035) (lf 3359035))) (node (node (lf 6510092317) (lf 139646433312792) (lf 6510092317) (lf 6510092317)) (node (lf 8412670170696942895236) (lf 11543593004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 139652204838996) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359083) (lf 1044916484389896200) (lf 3359083) (lf 3359083))) (node (node (lf 10920940892388331929636) (lf 8265006121918684200988) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724033677) (lf 1117018059967332404) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 134703328296968) (lf 2040053) (lf 2040053)) (node (lf 126450682626059) (lf 693631313126834188) (lf 126450682626059) (lf 126450682626059)))))) (node (node (node (node (node (lf 155653) (lf 1138728) (lf 828752500785184780) (lf 155653)) (node (lf 90067113590792198824411146) (lf 7527172387765978988572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 16643981364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147447) (lf 134704133701640) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 1144030862041055239) (lf 882806693040783396) (lf 95118293049477)) (node (lf 3959840803) (lf 100059450884136) (lf 3959840803) (lf 3959840803)) (node (lf 15101239497) (lf 116555346772026) (lf 15101239497) (lf 15101239497)) (node (lf 3318163) (lf 1103486373316771876) (lf 3318163) (lf 3318163))) (node (node (lf 116558702747780) (lf 100059182432280) (lf 8560226109981379395658) (lf 116558702747780)) (node (lf 1144019871287656606) (lf 16643981352) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504007363) (lf 119860189937736) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 16845832262) (lf 3522875) (lf 3522875))) (node (node (lf 10625756948515482959888) (lf 85765396955164) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 12027736542807803314182) (lf 864791188308672564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129425608) (lf 123159932829786) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3482023) (lf 765702099425329160) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 116557561364532) (lf 693635711173345300) (lf 1597579)) (node (lf 11068532857727317475340) (lf 954848890023739420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 8043699250522946633782) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 1130494775330652172) (lf 1007675) (lf 1007675))) (node (node (lf 1302673) (lf 1117018061242564708) (lf 909828290939273254) (lf 1302673)) (node (lf 12416639155) (lf 475176) (lf 12416639155) (lf 12416639155)) (node (lf 137453719216330) (lf 15435874362) (lf 137453719216330) (lf 137453719216330)) (node (lf 3162383) (lf 1130500274633703462) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 100062672109592) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620096901296) (lf 8264961094718503436332) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 125909316706469) (lf 9150539935839179931724) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 1103496270666399806) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 8043555121041219354652) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 136347495383092) (lf 14027399365) (lf 14027399365)) (node (lf 7315742797) (lf 15033253984) (lf 7315742797) (lf 7315742797)) (node (lf 3416479) (lf 855777391849848840) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 109960491499578) (lf 882806691967041556) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 9150611967044938924060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085524113) (lf 1008906379203444790) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007261) (lf 1130534357749841932) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 17046790270) (lf 8560226092389193351210) (lf 5436219409)) (node (lf 34638576115739) (lf 981896874993221672) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 8265096213702441074752) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 1103478677137915946) (lf 3326241) (lf 3326241))) (node (node (lf 121506572230797) (lf 1144019866924613656) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530236715075) (lf 109962706092076) (lf 55530236715075) (lf 55530236715075)) (node (lf 65428391780423) (lf 9150611993433217990732) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424597) (lf 138004682096710) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 1035913683047710748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 1144024264971190324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17047609574) (lf 139654620758136) (lf 17047609574) (lf 17047609574)) (node (lf 105557411430407) (lf 107756837699592) (lf 105557411430407) (lf 105557411430407)))) (node (node (node (lf 221195) (lf 12885426187) (lf 936849887898239002) (lf 221195)) (node (lf 35737416605737) (lf 1026915279751708712) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995510293) (lf 1035933474257109050) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754603163838) (lf 1130500273828397082) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 1220629) (lf 1144000075715018776) (lf 12348801094) (lf 1220629)) (node (lf 69823216705591) (lf 14630469672) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668928030) (lf 9371981922920320254016) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178801) (lf 1130511270421233712) (lf 3178801) (lf 3178801))) (node (node (lf 1302683) (lf 1026943867054456856) (lf 1302683) (lf 1302683)) (node (lf 112713432342661) (lf 8486484153190006341676) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498665) (lf 9150593983432754987092) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440993) (lf 747674506507681800) (lf 3440993) (lf 3440993))) (node (node (lf 15436529831) (lf 954848888547131420) (lf 15436529831) (lf 15436529831)) (node (lf 100344827939109294114947084) (lf 1144030862041055284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056437) (lf 137999715434504) (lf 2056437) (lf 2056437)) (node (lf 954848892238331932) (lf 7010429357724455305228) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 286731) (lf 864785690750451723) (lf 828755799320117260) (lf 286731)) (node (lf 94569476931722) (lf 7822338307344378200092) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 981884780365168694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 134705744510984) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 1035947770391609434) (lf 1071957877390688292) (lf 6346382602072256233604)) (node (lf 100067571941522) (lf 981884780365135912) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794139) (lf 1008926169741606970) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 137999715713060) (lf 3514795) (lf 3514795))) (node (node (lf 12215107730) (lf 112155286732824) (lf 12215107730) (lf 12215107730)) (node (lf 175926223028272) (lf 900814488306352172) (lf 175926223028272) (lf 175926223028272)) (node (lf 55531981545509) (lf 125357748158536) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 138002669437008) (lf 3440961) (lf 3440961))) (node (node (lf 2617548835) (lf 954848888546983964) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 1008906378532012084) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084331) (lf 125358956118106) (lf 61030211084331) (lf 61030211084331)) (node (lf 3252619) (lf 90164651393032) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950750852) (lf 125353654517812) (lf 6493992585651732906004) (lf 873787397950750852)) (node (lf 130304007577771) (lf 8265123215508996046876) (lf 130304007577771) (lf 130304007577771)) (node (lf 130855844045002) (lf 9371864823832450269238) (lf 130855844045002) (lf 130855844045002)) (node (lf 1007709) (lf 134702523580428) (lf 1007709) (lf 1007709))) (node (node (lf 1695903) (lf 15436177510) (lf 1071957877524906022) (lf 1695903)) (node (lf 105015642841255) (lf 918839882200645672) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810525) (lf 139646433312826) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 1103489671985922086) (lf 3293455) (lf 3293455))) (node (node (lf 981870491076804746) (lf 123151745237016) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5570601027) (lf 9150404810258172526636) (lf 5570601027) (lf 5570601027)) (node (lf 130307497435301) (lf 8486484170782192386124) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 1130534361105285182) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 774704904928591900) (lf 1351717) (lf 1351717)) (node (lf 127557309112516) (lf 954868679756480564) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315497005) (lf 139653010145376) (lf 7315497005) (lf 7315497005)) (node (lf 3539325) (lf 96761721257992) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221666949) (lf 125353654517818) (lf 1044936278552674324) (lf 13221666949)) (node (lf 3288719403) (lf 10469851164) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 1026920777712959542) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1810621) (lf 134702523645972) (lf 1810621) (lf 1810621))) (node (node (lf 114361021636748) (lf 819740897712504856) (lf 1044936280431722544) (lf 114361021636748)) (node (lf 11585104751532957909018) (lf 1117004865827602472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305045) (lf 9371900858127027437632) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 1130511270018580522) (lf 3211559) (lf 3211559))) (node (node (lf 990878240020267148) (lf 13690830872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 8412634126500250615852) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 13691076684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 1130534361910591562) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 1144000075715215388) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1026932871938015284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139654017630414) (lf 138001460928574) (lf 139654017630414) (lf 139654017630414)) (node (lf 119852807421963) (lf 127550328717320) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 1269899) (lf 1144019866924613643) (lf 828753601907441700) (lf 1269899)) (node (lf 11215908654132681342992) (lf 1116987273641295912) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726246480931749908) (lf 981894675969933370) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249067201) (lf 137999044624410) (lf 17249067201) (lf 17249067201))) (node (node (lf 46731190542357) (lf 105557411561496) (lf 1044946176573243466) (lf 46731190542357)) (node (lf 69823216672799) (lf 15033172008) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348688) (lf 136352327729216) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391797) (lf 1130514568956166192) (lf 3391797) (lf 3391797))) (node (node (lf 4362330137) (lf 15301640216) (lf 4362330137) (lf 4362330137)) (node (lf 125908377247941) (lf 123156845821996) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 9150611997831264501844) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 76970511663112) (lf 3391845) (lf 3391845))) (node (node (lf 26940786663433) (lf 85769020981276) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301387) (lf 14630469684) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056371) (lf 138000118136840) (lf 2056371) (lf 2056371)) (node (lf 10470121500) (lf 7674512144379207122956) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 548899) (lf 11543863340) (lf 8560081960708442816524) (lf 548899)) (node (lf 1417261) (lf 918820093004709916) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 12214288438) (lf 5436465223) (lf 5436465223)) (node (lf 206716307144808) (lf 666609718516678668) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 7527046286980775231620) (lf 1144034161448697946) (lf 765703200816054310) (lf 7527046286980775231620)) (node (lf 1387172460461588500) (lf 1144014369366392872) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 51133398212635) (lf 1144034160575987770) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 134701181026340) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 125351036878872) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744817) (lf 94565113954348) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280612) (lf 1144024264971468872) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195205) (lf 127555697860712) (lf 3195205) (lf 3195205))) (node (node (lf 3422904355) (lf 85769020833820) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453641) (lf 105557411708980) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 14630600794) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 792724797103849480) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 1138740) (lf 6494001592850987663380) (lf 2483101701)) (node (lf 103915728511141) (lf 9150566931048665137180) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 954863183674900534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056429) (lf 1130511268005314572) (lf 2056429) (lf 2056429))) (node (node (lf 139277) (lf 868363) (lf 8781559997477323096102) (lf 139277)) (node (lf 855785096552530086) (lf 1026926274868150312) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6241869853) (lf 8265042170506912530496) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 1103492970520854566) (lf 3195163) (lf 3195163))) (node (node (lf 1946378253) (lf 136347495383064) (lf 1946378253) (lf 1946378253)) (node (lf 5570650179) (lf 1008900880973905964) (lf 5570650179) (lf 5570650179)) (node (lf 9003074083391570215076) (lf 9371927886321861476428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 1103509465208782916) (lf 3457357) (lf 3457357))) (node (node (lf 55528894308389) (lf 85765799706652) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979607107) (lf 12885426228) (lf 58829979607107) (lf 58829979607107)) (node (lf 130307430383788) (lf 136354743648356) (lf 130307430383788) (lf 130307430383788)) (node (lf 85763786211335) (lf 107764488110088) (lf 85763786211335) (lf 85763786211335)))) (node (node (node (lf 581639) (lf 1138746) (lf 6493992588950267789338) (lf 581639)) (node (lf 3154468903) (lf 139648446742556) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 9371981917422762115126) (lf 5704933443) (lf 5704933443)) (node (lf 69826975227967) (lf 1130517865612050452) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3422773267) (lf 918820090991050776) (lf 107764488126532) (lf 3422773267)) (node (lf 12953559197) (lf 1026937269984591912) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 9371927879724791709760) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 138000118562858) (lf 3457321) (lf 3457321))) (node (node (lf 990895282651824268) (lf 1035944469373550616) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130857454854370) (lf 139651667968076) (lf 130857454854370) (lf 130857454854370)) (node (lf 3490139) (lf 134705744511070) (lf 3490139) (lf 3490139))) (node (node (lf 88859811084653856798556166) (lf 7822239228152575868956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 1144026463994478644) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 16845283422) (lf 974899) (lf 974899)) (node (lf 774704907143184412) (lf 127550328913928) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 42334217805837) (lf 1008918476045942860) (lf 828755800930730020) (lf 42334217805837)) (node (lf 12886352044) (lf 105557411659816) (lf 12886352044) (lf 12886352044)) (node (lf 14295802005) (lf 1008918473160097850) (lf 14295802005) (lf 14295802005)) (node (lf 1157564758855778496) (lf 1130534358689366042) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 83418980732527781374738436) (lf 125351036780568) (lf 127555697705054) (lf 83418980732527781374738436)) (node (lf 96114251522628260181950494) (lf 15301640232) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 8265060189303468556360) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 1103509463866605616) (lf 3522869) (lf 3522869))) (node (node (lf 4362313753) (lf 1144040757645852696) (lf 4362313753) (lf 4362313753)) (node (lf 8412670172896167502018) (lf 9150611975841031946284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196222757367775272) (lf 14227947604) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539301) (lf 101165002031112) (lf 3539301) (lf 3539301))) (node (node (lf 57727649128485) (lf 7527136358968959959068) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 1117015860944044084) (lf 112713566560397) (lf 112713566560397)) (node (lf 958565) (lf 16845832200) (lf 958565) (lf 958565)) (node (lf 105557411561483) (lf 6272586616372495335436) (lf 105557411561483) (lf 105557411561483))))) (node (node (node (node (lf 1335429) (lf 105562444922932) (lf 936849886958714892) (lf 1335429)) (node (lf 59926403964965) (lf 8043735265026314502172) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 8486367065097252634678) (lf 6375989323) (lf 6375989323)) (node (lf 2056315) (lf 1130488178260787212) (lf 2056315) (lf 2056315))) (node (node (lf 385055) (lf 1117015860944044043) (lf 8560081975002093977638) (lf 385055)) (node (lf 11437512784544503578662) (lf 123151745237032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 1144037459110920250) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 1103512761596231716) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 136347495333912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 819749694074175532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307766132963) (lf 8265096220299510841420) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211591) (lf 1130511271360757822) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 6715389547731715719196) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 123151745237044) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288167125515646877738) (lf 1026943867457142880) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3187075) (lf 1044926379994693640) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 1026920779927552054) (lf 8560054943508725055508) (lf 4630618117)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 8412697182392592056374) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105581) (lf 1130517865075179532) (lf 2105581) (lf 2105581))) (node (node (lf 3288473609) (lf 139646433312779) (lf 8560081977201117233194) (lf 3288473609)) (node (lf 136352328261814) (lf 954873077803057192) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820749) (lf 8265060184905422045248) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 134701315244070) (lf 3178785) (lf 3178785))) (node (node (lf 10478164980977407000588) (lf 1026926274868150296) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 1144008871808286764) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 123158993305676) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 138002668585030) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 954848888547082268) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 981894675969933364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 139653412798566) (lf 69826438324303) (lf 69826438324303)) (node (lf 3489857543) (lf 12348801032) (lf 3489857543) (lf 3489857543)))) (node (node (node (lf 79790579942186610048679940) (lf 1008911876090232839) (lf 7674611231267590848538) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 864785690750451752) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 9372062982216054931510) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529086) (lf 1130534358286712852) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013707411) (lf 1035913683047514136) (lf 1044942878038360132) (lf 12013707411)) (node (lf 35738356244535) (lf 1144030862041055272) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 123158187999296) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 101166881873968) (lf 3244331) (lf 3244331))) (node (node (lf 778271) (lf 1144030862041055256) (lf 778271) (lf 778271)) (node (lf 125907840311491) (lf 954857686116761644) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857387704486) (lf 119860995244116) (lf 130857387704486) (lf 130857387704486)) (node (lf 3211615) (lf 1130534363923857512) (lf 3211615) (lf 3211615))) (node (node (lf 127005875298467) (lf 100066027552796) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140421) (lf 1035944469373550644) (lf 51132727140421) (lf 51132727140421)) (node (lf 811091) (lf 137998104625160) (lf 811091) (lf 811091)) (node (lf 864776899690758172) (lf 6124985642184786214924) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 81000834017453136398098442) (lf 981901273039798283) (lf 7010555471708161441828) (lf 81000834017453136398098442)) (node (lf 3691421747) (lf 125351036878888) (lf 3691421747) (lf 3691421747)) (node (lf 2040021) (lf 1117004865827602490) (lf 2040021) (lf 2040021)) (node (lf 3227907) (lf 1130496975964553252) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 864785690750451736) (lf 8560226106682844512324) (lf 954848892909928580)) (node (lf 140200551833759) (lf 15435874344) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 8412670170690432434248) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 134702926594110) (lf 3391803) (lf 3391803))) (node (node (lf 4362280977) (lf 16643981336) (lf 4362280977) (lf 4362280977)) (node (lf 8412670172895966150788) (lf 1144008871808679980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899593) (lf 9372062998708729348180) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391851) (lf 738675003700232200) (lf 3391851) (lf 3391851))) (node (node (lf 10920940892388331913224) (lf 864776897476165660) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 121510062301325) (lf 1144039658134208564) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 138001863180296) (lf 2007269) (lf 2007269)) (node (lf 126453166161960) (lf 7453178237092054122508) (lf 126453166161960) (lf 126453166161960)))))) (node (node (node (node (node (lf 286725) (lf 136348770959400) (lf 8560027917512914272268) (lf 286725)) (node (lf 90068884478223274941366282) (lf 7822320292945868685340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 17046683700) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800679) (lf 138002668584968) (lf 8523800679) (lf 8523800679))) (node (node (lf 112710479093893) (lf 1144030862041055243) (lf 101166076182564) (lf 112710479093893)) (node (lf 3959840787) (lf 900819985864507432) (lf 3959840787) (lf 3959840787)) (node (lf 16711950549) (lf 14227767354) (lf 16711950549) (lf 16711950549)) (node (lf 3326211) (lf 1130507971080994852) (lf 3326211) (lf 3326211))) (node (node (lf 1302675) (lf 3892740120) (lf 8781695128555888640080) (lf 1302675)) (node (lf 139650796011678) (lf 17046683688) (lf 139650796011678) (lf 139650796011678)) (node (lf 15504007331) (lf 123158724870216) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 134703731900490) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207314882576) (lf 819740897712603164) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 12027736546106405347334) (lf 900819985864507444) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136355080093896) (lf 9150593986731289870426) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359091) (lf 792723697592205320) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 119852807651339) (lf 7453178241490100633620) (lf 1335443)) (node (lf 11068532859376786243596) (lf 116558702215196) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448523) (lf 8265060179407863906358) (lf 14027448523) (lf 14027448523)) (node (lf 2089211) (lf 1103475376589717516) (lf 2089211) (lf 2089211))) (node (node (lf 1695889) (lf 1144039659006836836) (lf 936849888703545382) (lf 1695889)) (node (lf 105015777091751) (lf 136347495383080) (lf 105015777091751) (lf 105015777091751)) (node (lf 137453719216282) (lf 1144040757645852730) (lf 137453719216282) (lf 137453719216282)) (node (lf 3211535) (lf 134702523793446) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 12214255640) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 8412535047308448284716) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 9371900864724097204300) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457353) (lf 1130517868430622782) (lf 3457353) (lf 3457353))) (node (node (lf 12013887651) (lf 8264916049926136627228) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035269) (lf 139646432919604) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742765) (lf 1117015860944126048) (lf 7315742765) (lf 7315742765)) (node (lf 3441021) (lf 93463186325512) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074117765) (lf 119852807700491) (lf 101165002440724) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 9371972895929856196636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322191048) (lf 123157516910646) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007229) (lf 1130488178797658132) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 85764591550488) (lf 882806693846089776) (lf 11879456909)) (node (lf 34638576050203) (lf 1008918473160097832) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 8412670166292385923136) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 1130500274902138922) (lf 3178789) (lf 3178789))) (node (node (lf 103914386137229) (lf 13422362648) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042021443) (lf 7822338316140471222316) (lf 55531042021443) (lf 55531042021443)) (node (lf 65428391780391) (lf 9371972922318135263308) (lf 65428391780391) (lf 65428391780391)) (node (lf 3473749) (lf 1130517869235929162) (lf 3473749) (lf 3473749))) (node (node (lf 125355399856260) (lf 85769020932124) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 954875276826345524) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902862) (lf 16845283336) (lf 16040902862) (lf 16040902862)) (node (lf 105562444922904) (lf 936856480001851400) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 352267) (lf 12886040640) (lf 1044936278955327514) (lf 352267)) (node (lf 35737416572945) (lf 1035922479140667432) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544308438262509879364) (lf 12885426234) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204511707326) (lf 138001058578458) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 29139004465171) (lf 94560953106456) (lf 127555697705030) (lf 29139004465171)) (node (lf 69823216705583) (lf 1144034160575987752) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382577569822) (lf 12885770304) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 134701986136112) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 123152416636952) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 981879283881033772) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 9371954912317672259668) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 765688905285599240) (lf 3490145) (lf 3490145))) (node (node (lf 26940786663461) (lf 981870486714007580) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939107644646129676) (lf 1008926169741606964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 134701314785288) (lf 2007267) (lf 2007267)) (node (lf 1035913685531148316) (lf 7231790286609372577804) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 548875) (lf 1008900880973791243) (lf 7453250294686092181516) (lf 548875)) (node (lf 11544125578) (lf 8043699236229295472668) (lf 11544125578) (lf 11544125578)) (node (lf 8707854109071898083468) (lf 1008906378532044854) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264583272) (lf 138004279394312) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7526974222789667537028) (lf 119856096428122) (lf 8560226089090658467876) (lf 7526974222789667537028)) (node (lf 1387172460461703204) (lf 1026920777309929512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52233044189211) (lf 1035947767908483130) (lf 52233044189211) (lf 52233044189211)) (node (lf 3547567) (lf 1130514568150859812) (lf 3547567) (lf 3547567))) (node (node (lf 1677893641) (lf 116553870114840) (lf 1677893641) (lf 1677893641)) (node (lf 106115691421881) (lf 918828887084269612) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 9150611991234194735176) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 16443179102) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 981870486713860124) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 1026920777309929524) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930565173291) (lf 1035947768177016922) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375481) (lf 1044925280483049480) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 9329000500) (lf 828752501322055700) (lf 1089541)) (node (lf 103915460059301) (lf 8412697168098940895260) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 8043735279319965663286) (lf 1712209) (lf 1712209)) (node (lf 893021) (lf 138001058463756) (lf 893021) (lf 893021))) (node (node (lf 113260302041226) (lf 1117019160754192486) (lf 909818389160575014) (lf 113260302041226)) (node (lf 12819292339) (lf 954868679756480552) (lf 12819292339) (lf 12819292339)) (node (lf 6510321755) (lf 16643981370) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 1130511269750145062) (lf 3326223) (lf 3326223))) (node (node (lf 981871590588432522) (lf 125351036928024) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 9371765739143089799212) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 981896876067078220) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293515) (lf 134703328313412) (lf 3293515) (lf 3293515))) (node (node (lf 55528894275619) (lf 94568469331996) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 981890277923356724) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 126459138850916) (lf 15906676941) (lf 15906676941)) (node (lf 3359103) (lf 1044931877552914440) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 126453166161978) (lf 1071957876316946452) (lf 13221798021)) (node (lf 3288719399) (lf 1116978477548781596) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 125356540198966) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445858999802391134396) (lf 138001058529300) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1204243) (lf 85765799510040) (lf 8781695110963702595632) (lf 1204243)) (node (lf 11585104751532957843482) (lf 1144026463994478632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305037) (lf 8265123235300205346880) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 138000118366250) (lf 3227943) (lf 3227943))) (node (node (lf 990895282651873428) (lf 1117004865827602456) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042086981) (lf 918828889097732140) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 1117004865827848268) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 138002668699728) (lf 3391835) (lf 3391835))) (node (node (lf 56628540153895) (lf 819740897981153308) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 112157300195380) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 16845283398) (lf 1007735) (lf 1007735)) (node (lf 123151744958475) (lf 130849266253832) (lf 123151744958475) (lf 123151744958475)))) (node (node (node (lf 1400971) (lf 918844284475113544) (lf 8560036937906308562980) (lf 1400971)) (node (lf 11215908654132681310224) (lf 1144008871808172072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544308438262509764628) (lf 109958276907066) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018081) (lf 1130514567479771162) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801155093) (lf 109955994943512) (lf 114361558089808) (lf 46732801155093)) (node (lf 96111964126363120197550110) (lf 1117015860944044072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305041) (lf 139650862661696) (lf 15101305041) (lf 15101305041)) (node (lf 3424565) (lf 1103496269726875696) (lf 3424565) (lf 3424565))) (node (node (lf 6509813785) (lf 1144039658134208536) (lf 6509813785) (lf 6509813785)) (node (lf 117111747289221) (lf 9371954890327439704108) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738601) (lf 9371972926716181774420) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424613) (lf 738671705165299720) (lf 3424613) (lf 3424613))) (node (node (lf 57727649128487) (lf 10469457948) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 1117012562409111604) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 134701985955848) (lf 1859763) (lf 1859763)) (node (lf 94567328481320) (lf 666609716973174796) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 882806691430170636) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 112160655638556) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1116992771199549494) (lf 6376005711) (lf 6376005711)) (node (lf 17249018089) (lf 1103463281961631756) (lf 17249018089) (lf 17249018089))) (node (node (lf 253969) (lf 1035951068926492768) (lf 8781415882289246978086) (lf 253969)) (node (lf 1499191) (lf 112155286781992) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 1026943867054456890) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 137999715909668) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 126450682724376) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557171377) (lf 11543150636) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678058756990325784612) (lf 136352864600136) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227973) (lf 134706147819630) (lf 3227973) (lf 3227973))) (node (node (lf 6644129827) (lf 10469310492) (lf 6644129827) (lf 6644129827)) (node (lf 57729259986953) (lf 109955995090996) (lf 57729259986953) (lf 57729259986953)) (node (lf 58830516477995) (lf 1144034160576118874) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473785) (lf 101166210138120) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 136348770959412) (lf 828753600833699860) (lf 4630585349)) (node (lf 97318390243469) (lf 9371927859933582409756) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 116560447045686) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056413) (lf 137998105100300) (lf 2056413) (lf 2056413))) (node (node (lf 3288473613) (lf 1138794) (lf 8560226090190170095654) (lf 3288473613)) (node (lf 136902151184567) (lf 12885426216) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 109964048269376) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 1130514568285077542) (lf 3277083) (lf 3277083))) (node (node (lf 6241361947) (lf 139646432919576) (lf 6241361947) (lf 6241361947)) (node (lf 6644392003) (lf 94565114003500) (lf 6644392003) (lf 6644392003)) (node (lf 9003074085041038983332) (lf 8412724216084984234060) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490125) (lf 1103512763743715396) (lf 3490125) (lf 3490125))) (node (node (lf 55528894341157) (lf 864776894657495068) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1116998268757737524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 139653278580836) (lf 1957999) (lf 1957999)) (node (lf 85763786211339) (lf 12348604424) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 40134925950981) (lf 136348770959418) (lf 828753601236353050) (lf 40134925950981)) (node (lf 4228243499) (lf 9372062967922403770396) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 12214681654) (lf 5704933395) (lf 5704933395)) (node (lf 69826975096895) (lf 137998642167828) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5570256915) (lf 954848888546885656) (lf 909834889216999492) (lf 5570256915)) (node (lf 12684992669) (lf 116555346772008) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 8412724209487914467392) (lf 14832738461) (lf 14832738461)) (node (lf 3522857) (lf 1103509463463952426) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 116555346771992) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 8043735273822407524396) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071984270166999206) (lf 8265123246295321624660) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539291) (lf 138004279394398) (lf 3539291) (lf 3539291))) (node (node (lf 88859811120682653817520134) (lf 8043600157037493141532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 981901273039798324) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007715) (lf 134705744666728) (lf 1007715) (lf 1007715)) (node (lf 85765396856843) (lf 1071984262045827080) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 80999653353768227677749252) (lf 13690830855) (lf 7674611236765148987428) (lf 80999653353768227677749252)) (node (lf 11879678096) (lf 112155286732840) (lf 11879678096) (lf 11879678096)) (node (lf 1098999269653250196) (lf 1026932871938015290) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 1103473179177041956) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670547) (lf 7113867288) (lf 1071984267011932264) (lf 117108525670547)) (node (lf 106115691372703) (lf 1117018059967332392) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 112163608428616) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 1130531061630828592) (lf 3359031) (lf 3359031))) (node (node (lf 6509797401) (lf 868376) (lf 6509797401) (lf 6509797401)) (node (lf 7822338331541218279556) (lf 9371972904725949218860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835916005) (lf 1144030862041235540) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457383) (lf 855765297221763080) (lf 3457383) (lf 3457383))) (node (node (lf 57727112224777) (lf 7822284264148849655836) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301381) (lf 1144037459110920244) (lf 121510062301381) (lf 121510062301381)) (node (lf 958549) (lf 134702925594632) (lf 958549) (lf 958549)) (node (lf 105562444922920) (lf 828747003226963980) (lf 105562444922920) (lf 105562444922920))))) (node (node (node (node (lf 1597573) (lf 109955995041803) (lf 1044936278015803404) (lf 1597573)) (node (lf 26941055082509) (lf 8265096193911231774748) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 105565330604086) (lf 7449731147) (lf 7449731147)) (node (lf 1040507) (lf 1103472078054785036) (lf 1040507) (lf 1040507))) (node (node (lf 647199) (lf 125353654567012) (lf 855785095410728998) (lf 647199)) (node (lf 1396180759832092722) (lf 125351036928040) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 104576584825608357357895706) (lf 125351439925306) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 1130534359360454692) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 139646432870424) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620231151800) (lf 7379517379178834346028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474425541) (lf 8412670172889455689804) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227975) (lf 134702925660222) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 774704901707366428) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 125351036928052) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176132714901618730) (lf 125359358771296) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3219847) (lf 1071947978161569800) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 12214951990) (lf 828759098391920660) (lf 2483200005)) (node (lf 130303739076749) (lf 9371954881531346681884) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 119858981978166) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105565) (lf 137998105296908) (lf 2105565) (lf 2105565))) (node (node (lf 5435957257) (lf 16643981323) (lf 101166478835754) (lf 5435957257)) (node (lf 16644513974) (lf 13422362664) (lf 16644513974) (lf 16644513974)) (node (lf 6241820701) (lf 112163071557696) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 137999850127398) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 105560230330392) (lf 86322065875085) (lf 86322065875085)) (node (lf 124258371535043) (lf 8412580083304722071596) (lf 124258371535043) (lf 124258371535043)) (node (lf 57731273252903) (lf 9371954907919625748556) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277139) (lf 16845094982) (lf 3277139) (lf 3277139))) (node (node (lf 125905692565637) (lf 981870486713958428) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1008916274136809524) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324271) (lf 16643981418) (lf 69826438324271) (lf 69826438324271)) (node (lf 9328558104) (lf 127555697704968) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 79791760533807327459983364) (lf 1008911878976176192) (lf 765696605356900378) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 918828887084204072) (lf 7449600047) (lf 7449600047)) (node (lf 51132995625029) (lf 954868679756480570) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902398014) (lf 1130493676758532122) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269907) (lf 85769020735512) (lf 1071964475802632260) (lf 1269907)) (node (lf 69823350956091) (lf 1008926169741606952) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 9150593972437638709312) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309867) (lf 134702523875376) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 1008926169741606936) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 116559775957036) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 9150566961834990714964) (lf 1908841) (lf 1908841)) (node (lf 3244383) (lf 666609712007053320) (lf 3244383) (lf 3244383))) (node (node (lf 12215181474) (lf 9371765730346996776988) (lf 12215181474) (lf 12215181474)) (node (lf 59928820162629) (lf 116555346772020) (lf 59928820162629) (lf 59928820162629)) (node (lf 811059) (lf 137998641561608) (lf 811059) (lf 811059)) (node (lf 900805696709787676) (lf 6272559594774731063308) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 95118293082253) (lf 116557561544788) (lf 8560081973902582349860) (lf 95118293082253)) (node (lf 3959857203) (lf 426024) (lf 3959857203) (lf 3959857203)) (node (lf 1843401) (lf 1144026463994478650) (lf 1843401) (lf 1843401)) (node (lf 3252619) (lf 1103478676735262756) (lf 3252619) (lf 3252619))) (node (node (lf 116558702747794) (lf 954857684640038936) (lf 1071967769371164742) (lf 116558702747794)) (node (lf 105565935550622) (lf 1144040757645852712) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504023779) (lf 116561655005256) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 138001461477438) (lf 3440955) (lf 3440955))) (node (node (lf 6509764625) (lf 17046683672) (lf 6509764625) (lf 6509764625)) (node (lf 8412670172896167501956) (lf 136350985551916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1117020816129425608) (lf 8412724223781565628506) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441003) (lf 101165404733448) (lf 3441003) (lf 3441003))) (node (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 15435874356) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 16442245128) (lf 2007253) (lf 2007253)) (node (lf 9329000488) (lf 7674539165976971395084) (lf 9329000488) (lf 9329000488)))))) (node (node (node (node (node (lf 548869) (lf 139646432772107) (lf 828753600296828940) (lf 548869)) (node (lf 90068884532267570048622602) (lf 8265042150715703230492) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707800064226900869260) (lf 1144050653250650164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800631) (lf 16442441736) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552835717) (lf 1008926169741606923) (lf 936849888569327652) (lf 112711552835717)) (node (lf 12282388643) (lf 918834384642424872) (lf 12282388643) (lf 12282388643)) (node (lf 16711950537) (lf 1117009263874179130) (lf 16711950537) (lf 16711950537)) (node (lf 3350935) (lf 1103489671851704356) (lf 3350935) (lf 3350935))) (node (node (lf 1499283) (lf 105557411659800) (lf 1499283) (lf 1499283)) (node (lf 1581121) (lf 819749693805723692) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 9371954905720602493000) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 138002266783818) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207314849808) (lf 864776894657396764) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12027736546106338197510) (lf 918834384642424884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080077512) (lf 9371954915616207143002) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391859) (lf 101166075904008) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597587) (lf 119856096297012) (lf 7674539170375017906196) (lf 1597587)) (node (lf 97318390292645) (lf 9150539909450900865052) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 8412634131997808754742) (lf 16040730831) (lf 16040730831)) (node (lf 2056411) (lf 1130496974353940492) (lf 2056411) (lf 2056411))) (node (node (lf 1302667) (lf 126453166194790) (lf 101166210596902) (lf 1302667)) (node (lf 12819308727) (lf 139646432919592) (lf 12819308727) (lf 12819308727)) (node (lf 1126020867820175514) (lf 868410) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3244303) (lf 138001058676774) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 105557411708952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 819749697295401004) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 8265123241897275113548) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490121) (lf 138001460740158) (lf 3490121) (lf 3490121))) (node (node (lf 15235113123) (lf 8412490002516081475612) (lf 15235113123) (lf 15235113123)) (node (lf 15638012101) (lf 900825483422728244) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 1144037459111002208) (lf 7315693645) (lf 7315693645)) (node (lf 3473789) (lf 101166881308680) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221601413) (lf 119856096297018) (lf 936849887495585812) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 126454307012636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8265082710607389065360) (lf 9371954895824997842998) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941725) (lf 1103473178103300116) (lf 1941725) (lf 1941725))) (node (node (lf 14026940557) (lf 774704900767711256) (lf 101166881488944) (lf 14026940557)) (node (lf 32439015923739) (lf 1026932871938015272) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 116561118134336) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 138001058709546) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 1117002666804314136) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 8043699245025388494892) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 126457528238156) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 138002266046538) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 10469408796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 981896874993221684) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17047609550) (lf 137999045009434) (lf 17047609550) (lf 17047609550)) (node (lf 109960491499544) (lf 1044942872669356040) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 614411) (lf 1116998268757737479) (lf 855768597904474138) (lf 614411)) (node (lf 91880723694654925561987088) (lf 94565113888808) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308438262509879316) (lf 1116998268757737530) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249067257) (lf 1130507970409906202) (lf 17249067257) (lf 17249067257))) (node (node (lf 46732801122323) (lf 3489988632) (lf 130854232637510) (lf 46732801122323)) (node (lf 69823216705567) (lf 1026943867054456872) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 1116998268758081600) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 138000521019440) (lf 3309873) (lf 3309873))) (node (node (lf 1564831) (lf 15033171992) (lf 1564831) (lf 1564831)) (node (lf 117111478853765) (lf 119858310889516) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500754985) (lf 1026937270387376212) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 792710503452475400) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 1008892084880883740) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 1026940568519524404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007219) (lf 137999849668616) (lf 2007219) (lf 2007219)) (node (lf 10469212167) (lf 666609715362562060) (lf 10469212167) (lf 10469212167))))) (node (node (node (node (lf 286739) (lf 1035922481624170540) (lf 8560054939110678544396) (lf 286739)) (node (lf 94569476931722) (lf 8265060165114212745244) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 1026920777309962294) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 134706147213320) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046280383705464964) (lf 14630871130) (lf 8781695104366632828964) (lf 7527046280383705464964)) (node (lf 1387172460461703188) (lf 1035927976698888232) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398278219) (lf 119853881704506) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178761) (lf 1103496268921569316) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 119852807651352) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 954857684640104492) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162274341) (lf 126457259802696) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 16845832286) (lf 3547567) (lf 3547567))) (node (node (lf 3422855203) (lf 1008892084880736284) (lf 3422855203) (lf 3422855203)) (node (lf 40136939708425) (lf 12214255668) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564976683) (lf 126458467762266) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 1071946878649925640) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 425991) (lf 7231862348601457147924) (lf 872488965)) (node (lf 95119232770189) (lf 981870487788011548) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 8265096208204882935862) (lf 53331750395977) (lf 53331750395977)) (node (lf 1711434936395595868) (lf 1103486371706159116) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187857) (lf 1144040757645852683) (lf 936839987327451174) (lf 1187857)) (node (lf 12282388647) (lf 981890277923356712) (lf 12282388647) (lf 12282388647)) (node (lf 6241869909) (lf 17046683706) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 134701315047462) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 7114014744) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 864785690750566444) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229092) (lf 119860458373196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342667) (lf 138001863196740) (lf 3342667) (lf 3342667))) (node (node (lf 29140078370853) (lf 9371720694350722990108) (lf 29140078370853) (lf 29140078370853)) (node (lf 50032947060803) (lf 1008911876090232884) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 15301689444) (lf 15906676909) (lf 15906676909)) (node (lf 3383707) (lf 1071953475719790600) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 9329000506) (lf 8560145015501272629268) (lf 73735)) (node (lf 4228259887) (lf 1144000075715657756) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 9371972910223507357750) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089087) (lf 1130511268542185492) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 864776894657298456) (lf 882809992917844030) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 981901273039798312) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101304989) (lf 119859653066816) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 1130514568553513002) (lf 3309863) (lf 3309863))) (node (node (lf 990895282651873420) (lf 981901273039798296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042021381) (lf 112161729380396) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643239) (lf 1144026463994724428) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 1103509466014089296) (lf 3440987) (lf 3440987))) (node (node (lf 56628540203047) (lf 7379517370382741323804) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 13690830900) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 138002266234954) (lf 974947) (lf 974947)) (node (lf 1138712) (lf 1044946171204288520) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1663115) (lf 13422911560) (lf 8781397866791225835556) (lf 1663115)) (node (lf 106114751766673) (lf 100059182432296) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 13422362682) (lf 14832804037) (lf 14832804037)) (node (lf 17249018049) (lf 1130517866014703642) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801187861) (lf 116553870016536) (lf 1044949475108126800) (lf 46732801187861)) (node (lf 96114251527134608856825886) (lf 1144037459110920232) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17248821457) (lf 9372062987713613070400) (lf 17248821457) (lf 17248821457)) (node (lf 3473717) (lf 1130517867491098672) (lf 3473717) (lf 3473717))) (node (node (lf 6510092319) (lf 15435874328) (lf 6510092319) (lf 6510092319)) (node (lf 125907840311429) (lf 1026915280154820652) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139051561) (lf 126458065109076) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457381) (lf 747678904554258440) (lf 3457381) (lf 3457381))) (node (node (lf 57727112241161) (lf 1116978477548388380) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 1026943867054456884) (lf 114912724082829) (lf 114912724082829)) (node (lf 137455329886386) (lf 138000520839176) (lf 137455329886386) (lf 137455329886386)) (node (lf 9328558120) (lf 8559955859918876213260) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 1138821) (lf 1144008871808172043) (lf 101164465569804) (lf 1138821)) (node (lf 26941055131661) (lf 9150503880653881835548) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 8043645207327418089526) (lf 7449747535) (lf 7449747535)) (node (lf 16712016057) (lf 666609718919331852) (lf 16712016057) (lf 16712016057))) (node (node (lf 385041) (lf 15033171979) (lf 828759099599880230) (lf 385041)) (node (lf 34638307680295) (lf 116553870164008) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 15033172026) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 1103509463061299236) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 7113965592) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197695665) (lf 1116987273641361452) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076771388835266596) (lf 139651399532616) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342661) (lf 138004682702958) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 1116978477548240924) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 112155286782004) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609034) (lf 136354072559706) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506553) (lf 855775192826560520) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 139646432870411) (lf 8560036929110215540756) (lf 1409392645)) (node (lf 130304007577765) (lf 8412724189696705167388) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502292496) (lf 9371900852629469298742) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056381) (lf 1130514566540247052) (lf 2056381) (lf 2056381))) (node (node (lf 5435957261) (lf 136348770959466) (lf 8781695105466144456742) (lf 5435957261)) (node (lf 12886417590) (lf 1116998268757737512) (lf 12886417590) (lf 12886417590)) (node (lf 6510321741) (lf 7822338327135587500096) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 1103496269055787046) (lf 3490077) (lf 3490077))) (node (node (lf 51129237069845) (lf 954868679756480536) (lf 51129237069845) (lf 51129237069845)) (node (lf 13624713411) (lf 11543199788) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8486511192379956658252) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 1130534361507938372) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275589) (lf 900805692213329948) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 1144019866924613684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 15435907174) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235328024) (lf 111063023042568) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 22541666230281) (lf 139646432919563) (lf 747682205236772890) (lf 22541666230281)) (node (lf 7449468971) (lf 94561490010152) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 136351656640566) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 1103509461987557396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220755) (lf 981870486713761816) (lf 936856486981271620) (lf 1220755)) (node (lf 105565801250972) (lf 14227767336) (lf 105565801250972) (lf 105565801250972)) (node (lf 69825498701915) (lf 8486511185782886891584) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 1130531061228175402) (lf 3162411) (lf 3162411))) (node (node (lf 253979) (lf 14227767320) (lf 253979) (lf 253979)) (node (lf 125907571876035) (lf 8265096202707324796972) (lf 125907571876035) (lf 125907571876035)) (node (lf 127558852821158) (lf 8412697198885266473044) (lf 127558852821158) (lf 127558852821158)) (node (lf 3342685) (lf 138004682096734) (lf 3342685) (lf 3342685))) (node (node (lf 88859811120685952419553286) (lf 8264961085922410414108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 1008922871206674484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 138004682154094) (lf 1007699) (lf 1007699)) (node (lf 85771235524636) (lf 5682263784414951669772) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 81000833945388945089052676) (lf 13690830859) (lf 8560054952304818077732) (lf 81000833945388945089052676)) (node (lf 12886352016) (lf 116553870114856) (lf 12886352016) (lf 12886352016)) (node (lf 1843413) (lf 112157300195386) (lf 1843413) (lf 1843413)) (node (lf 3187075) (lf 1130494776941264932) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 327704) (lf 936856480001867844) (lf 117108525670533)) (node (lf 140200686117047) (lf 1144039658134208552) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181475939) (lf 9150503904843137646664) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 1103512762401538096) (lf 3522871) (lf 3522871))) (node (node (lf 4362313745) (lf 136347495776280) (lf 4362313745) (lf 4362313745)) (node (lf 8412634141899923931268) (lf 126455380754476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659657) (lf 136353669906516) (lf 128108608659657) (lf 128108608659657)) (node (lf 3309929) (lf 81368558239752) (lf 3309929) (lf 3309929))) (node (node (lf 57727649128457) (lf 8043645193033766928412) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 15301640244) (lf 130306155323589) (lf 130306155323589)) (node (lf 958517) (lf 138001460477960) (lf 958517) (lf 958517)) (node (lf 125353654517800) (lf 7010456379322219577356) (lf 125353654517800) (lf 125353654517800))))) (node (node (node (node (lf 1204363) (lf 112155286732811) (lf 6125012668180596998164) (lf 1204363)) (node (lf 59926672416805) (lf 8412670146501176623132) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 9150449851752004452406) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 1130493675819008012) (lf 1007723) (lf 1007723))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 882806693175001126) (lf 81605370723245044590002182)) (node (lf 1396180759362289702) (lf 126450682773544) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 104576584816600607743361050) (lf 15301640250) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 1130496976098770982) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 954863182198259736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231151792) (lf 7527091331768779194412) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108474425509) (lf 954875278302806092) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 138001460543550) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 7527046286976412385308) (lf 11476983971) (lf 11476983971)) (node (lf 12101532530700077023300) (lf 7114014772) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1941613) (lf 9371972933313251541088) (lf 1941613) (lf 1941613)) (node (lf 3375485) (lf 792726996127137800) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630683653) (lf 105557411708939) (lf 8560081965106489327636) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 1026906484061798428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 9371927874227233570870) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 1103509461450686476) (lf 2105533) (lf 2105533))) (node (node (lf 401425) (lf 16644137080) (lf 1044936280029069354) (lf 401425)) (node (lf 136352328261814) (lf 1117002666804314152) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241755165) (lf 9150503900445091135552) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 1103509463195516966) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186389) (lf 12885426200) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 1026932872340865100) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 134705744511046) (lf 3375445) (lf 3375445))) (node (node (lf 94569074278532) (lf 1008892084880834588) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1026930672914726964) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773452495) (lf 17046683754) (lf 140203773452495) (lf 140203773452495)) (node (lf 3892510731) (lf 130854232637448) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 79791760605864921497911300) (lf 1026926277485690944) (lf 882806692369694746) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 954857684640038952) (lf 1450033) (lf 1450033)) (node (lf 51132995624981) (lf 981890277923356730) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754603163886) (lf 1130494776270176282) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 1466515) (lf 10469212184) (lf 111063023042630) (lf 1466515)) (node (lf 69823350956087) (lf 1035947767908483112) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 125357211287616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391789) (lf 1130507971886301232) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 14630469656) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 9371900847131911159852) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 8412724220483030745172) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 693631310173929480) (lf 3277151) (lf 3277151))) (node (node (lf 15436406946) (lf 864776894657544220) (lf 15436406946) (lf 15436406946)) (node (lf 44535388872717) (lf 14227767348) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 137999044263944) (lf 679987) (lf 679987)) (node (lf 954848888546885639) (lf 6493920523659648335884) (lf 954848888546885639) (lf 954848888546885639)))) (node (node (node (lf 112710479126669) (lf 14227767307) (lf 8781442902787499622436) (lf 112710479126669)) (node (lf 3557187603) (lf 136347495333928) (lf 3557187603) (lf 3557187603)) (node (lf 2040033) (lf 981901273039798330) (lf 2040033) (lf 2040033)) (node (lf 3260675) (lf 1130500274499485732) (lf 3260675) (lf 3260675))) (node (node (lf 116558232961156) (lf 1026915279751708696) (lf 1044949469739221062) (lf 116558232961156)) (node (lf 139650863194294) (lf 868392) (lf 139650863194294) (lf 139650863194294)) (node (lf 15369789635) (lf 9150539933640156676168) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 134703329247300) (lf 3473723) (lf 3473723))) (node (node (lf 6510092313) (lf 1144050653250650136) (lf 6510092313) (lf 6510092313)) (node (lf 12027628456416746422278) (lf 139649520484396) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080093924) (lf 8486511200076538052698) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457387) (lf 1044919782924828680) (lf 3457387) (lf 3457387))) (node (node (lf 58827831877675) (lf 9150449837458353291292) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 868404) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 16844898312) (lf 8523817079) (lf 8523817079)) (node (lf 327687) (lf 693631314737446924) (lf 327687) (lf 327687)))))))
set_option maxRecDepth 524288 in
private def p38492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7240be8e45194e22e40868dde9a2708d413a460f8c1e248e317878f0f461e82369c7830da505f60e4817c9177185c15e48b98c4a248c171897882fb494c31280d7021602ac0aa8e711a2605f42e38e7282fb2bfc31b86350c4a097432b8423117622e44bc8da709d205d40be8e6f149e027c0a786a71cd6462c3c58e6d0e3a377c196805906fd344e738925315fe189492c847d1ce6195c6ef897900b2344a92cc6350c4a18c491d84f08c2317c422884af0c211a2e3458746a4af189418782fea4ab17fc30752538c4a493c1828167249d1d363d1874c8f231e4c3c852518d56027a927c1c91ccd49360e48e648e831e8c3a0524b8bee09f4147524984223b22923c30f1cc917068f185370b81491613e828ca487482c79052418312083a0e4c163039148fe14082e3059548f6312923b884e171a3d6c7af0f5a457291bd23714d148e673085931cd948de12f91b5232e3a9c0f58df2a25344a46ef5235822a13747385233884e02b2918c24b049a3a7a917c32d002948b69108304a45718942e3522981b24652913c197037d48969128e190262386a912c13902663912907c5f7241d461e0b39186a44718942e152218156171a907c27d241d1b5e102809f233e1b6233ec79b0dad19de0288251013e1a9c33e86cd0d4619dc3719220a36f01b41068211042606248db52218c4a460414a82ff060e09b290fc627078e482c1e6802f00ed48760c8854703b1486e028918103ae151c7665219a39e460290bc78b0d9948560f281eb1bc51a4e3c58692a427164c75a521188423ac2907c28d22a60b2a37cc7af0df1471e05d80b5238e462c6ed520d81560c12905c62700de0f1c71a83ef1e7548262fb828d22b6183a903ceb50a8e3ce234ec79d0d3945ee8bd8268a40b0a548c052039cbe48062a38e6aa23f1784317911f0f09463e28985e1231e1da28ffc0c723fb011404546cb80ca01440c891e3040a1b2c8fdc79d0db1473e8e786cca3f3055c099809f00ee47de351879b0d3547d63138d8f1946044c523518b884a462a8e5c41d08423ce2343c723013e1a1c35646838d921b3c33b86830d1e1c848e551f38d4e027a8f8d1c704a2189c8e48e611d9a37ac2108d8f194604548f7c09f0d461a9c33b867d0d1e1c748e5d1cb00bd47b604f83810d4e47ae3c5871ca3d31b3c3b08720a3cf01440298eb0a3cb062410851e38322074a8efc54723bd462e0348627231547860ff8ca2a3bf0cb41c351dd804a08428edc05103a246040c482111d8947662108ee6a3af164c19684970775072603581c8a3ab25bc4be85b712e9474e57f81ff1545474603784250159473e3c586a6a39b027c355826b0dcf1a0c37351cb800e0e028e4c06300ca39828e3c0c3017638128dac6370c6218940b391b4a38b06cc58a517980b6027c8bc868ea3870a940ee46b58f021ad28e0c167237f0ac4182516b8c6e18c431280a322d52a7e31281ff154e16dc54f51bd833e08428ddc625061e0a9417f51b9852a0c1c89d51b7849a0144312809f22fa1a9c183867d05fe1b3414a81d0a36b0c1418082a5064546468c886c8a277099c89d81d0a3671e6c36451b18f3a1aca8d7c6370c6609148d6c249235701b40cc8210a3530fcc1f78f431e6e3d44193838b234a3d5a8d3c79b0e314696209805302be468e04f86a70cfa1c741bf51a18d66467e3ce86a4a33b465c78b519b8d76060a8ccc627025301ac0945177a2ee04cc0348e42a32f059c31282a7060946560b29164a327035c08551918f361a3a8c7c7af0f094636036820ca3170fbc1e351898d061b3a3bdc7a30ef5461e153810aa30b031413a517f8d9e027c34186aa8393189c8bf41c18382006c0e4518380d645fa04cc09b013246060c881d0a2ff0374096517d84ce45ee04f86e322f31e6c3515177825e04c40998e5b1c86010c0455175883e3d0a8b9c167060945c60518304a2df065c0ee516d832e077a8b5c323060145a62ff865b222218328b3c01d005206fa3cfc79f0c5d4596313911380d604b237bc5ff22251a3634686f6a2a7454c37c51638342068c2f7514385a613548a1461188ce1d1c308868b8d161e5a8b0c07f0819457e30085650c1945762ff9154a297452c37c515b8f1e1bae3d186ea8d131e44344870b061545660ce802aa2af01140e1465d8c0e197237ac7af0de9455630e865ca2a71ebc3745131851e1bb631791310dd945462f886108e871e4c3a146618c4a19828a7c0490385453639f874b8f5e1d2a8a5c7af0f194526267814ea28f1e4c3765145804a009c283514380fe053a890c5e90bca44823b1c2d30c99113e27587910f261d8a222c445014a113a8a0c6670c3144fe00c802706e944f606d80f8a2771b243cd86e2a2731894335913785a2193289ac0a9005544ce317876d22631e4c3d2419d833606742f7512f882210da3acc79b0eb144b6266840ca25710cc38c879b0e6d44a670084971c11449e037833707d210941e151258c5e0c2c3d087a30e11448e26a82d50c99448616984d50c99447e3d7879e8417067c105511d8be2183c289911b8f1e1dae3d1876aa233133432644a18c42136c250841d0cb1445e31084b10762127a88ac43d088602b2889c60f0cb644463c6910f8f5e1eb2886c5f10ae2184a885c5f10c061842884c5a515fd441e311828105b60b22306c5f10c19) (ReplayFast.packedGroup 6 0x49f294bc0ab0c4a14dc29c9296a50b1aa43c08705039216ec731813502aa02ac05392851df23bc49358ec504aa0b1431386250cae324c1798497052a3bac1e5928d80520772921c1f7072a47be02791eea2eb1a1c1c248b9864a0cdc45c837e8b7718c431b8135015618942e391b5063e49ac2dd917519da319467281ff1db23b248e9c6571da545d6935830904c6474c76445bb826a49ac05586250b8e46d478b86310c6e0c7c0e48155009e18d431985bb061245d473380710266053c12289ac8b77472431291cd19da319467285bb24fe3caa8bac0ab06123cac8ba8417083a108492151758612072409a926b23920554027917b03e245d28e5d1cb1e8610647a552498d46027a90fd18b1e412cbe18482c5165d45d67428efd1eb70aa48b74f17a52a093c7644135815618942e3813498c30b142748c60917747247308191066521ae1628c8a826b059c09a86518ca2096c12e8ea88ca33b0412c8f2a826b02e40b381c902aa029c02781351d8239cc7958f5722ea018c04f86a30d4e1e6c3c5868f0d8a1b343288ed9042208340c4819904263a740f380330666074402f81b9052a158478b88bb1eb519460e48e7300c605540279175013e1a943ce86d90d6602ac05180a70c4e0b140c88203042645dc08c811d0022000c24b8f4b078e0f2c7a183cd066e47e479b8e43071e462c8d28f50826b02e40b381c9026a3af47938e710ca23b4c162886b2403108479e486b8ca23b4c0c881c91ce2018c0aa80ab014e013c313809f0d4a1a9c3ce878b0db21c7410485931e8e0f2c79e8325066e151c9468f308ca30724738806302aa02ac053804f0c4e0844014818903320f2c74a8f4703ce107419985471e7904d605c816702aa013c31b86270c4a18c42119201063e04d44358063013e1a9c3c5871d0ca2487c7548eb51d46195c94d521fa492487c0f581e71cfd4926318863702ce0c7c05386270c4a06240c59249042239fc32b8ecf25370c2424b8cd2a43f108c0aa804f00c6027c353878b0d9a1a8c3cd86e30c6218dc0b3831f03a20a5490f80a71d923b7c106821304d1487e32b929b0612487c605529b80c6108c313862519a64a8c90fc4971dd521ae318863702ce0c7c21181c902aa189472f8e671cc6195c0f5830910d64a8a09ac1672402108c0e4815500ca04d472f8e671cc607ac18492a2a403108c05c81c902aa02ac053804f0c4e487c0be8e5f2402472491c809f07961a9c9018e6b064a0cdc3c58e690e3a4a32900c1c902aa029c027821124e649a40c48e1b1cba01840f392010665487e21180b902aa013c031809f0d4e1e2c38e81350ca21aa43c0875f0d461e6c34d8167014e4aa432b921f092e3b3c106927304264a6c71b52a980c6029c764820d24e6084c94d8e30a43f0554272517f8cae125c2724dcb8c4e18947648ecf0cae125c6c846518156029c0278627079600a4192833704223b2c74f8dcb1d9904d621180b902aa013c031809f0d521e0438286a70f161b3438e86a50f3a1cac36c86b30d461e6c34d81670156029c31385e9026a0f1c1e5855b079a0c943288337085a462c953917f1c6a04cc90f52a780c63ab47118035026601da8bfc063009e151c8f1838100aa0e3c8fc8e329b97151c94646518c6218d427880a70c4e02ac0b3842302aa013c031809f0d4a1e7435986d90e561aa43c08705026a0f1c1e686a30f361cdc34d86250ca2195c16282ef194a326c0bc84e9243e151c75c46519e4a3c7c2748393086504d6031842302aa189c30d862522fe3aa49248dcb1e42125c2c98c8f040a36541dc83bb058e194409a517f8c4e186c3128657058a324c1798cab092e125424685910b163ad46e7833585320a5c88f4333a2fe074a09ac5ab00220ccc19a911f026a046a952c5931d914a8e12d804f0176027c351879b0dc609b23c3c7a30f0e1782950c191058a084c1014c0b8c4e189460582db05be324a60bc6270c4a305c66982e318bd4a7e02480f8a53b02ac9155249814e06240c89248a53700bc0998074a5333b649348e9ca52f172c77c529584aa092c76f529384ba3b62948c0b9013d4a3e184826ca51b0e3c1c0528b8a6e077a944c4e908714a1e1838276a50b02ac31285510b95473e2119174987f473c0eb4c0b8c4e189461f82dd18150bc632b82f0a5071e043825281860e084c138519f802a027c8cf86788dbb1d8436e4e7f9cfe46ac762527fa4fe39ca934c19924d149fe1628ed8a4fb0f2c77547158f161c5293dc199048949e606b9186a4ef0c7c16052758e0e1c8a939c069045208328fbd1f7013d49c6022822f033206fa937c6a5013d4686162809f23420462936cec5058a3b7a935c06d237949a60368227041d499e152831ea387065c8e152658092489a931c6930d3d49861628202a4bf019410141f983f21b4c3ca52558be2495292ed16501b2054a92dc06b0c6e18d43138019009201140a9812a9ccb0b74185417d839205f237dc7a30df539160b2830097bb028c13b417d82fa2bfc5ee8e631bbe07ac73282a91cbd2f766ef8bdd1c8a035c57f86370c6a496c72f81e71cba012407c814f1a270314689525b82fa0aa473252598e76494e38386a0a3fb01a4062823523f92f766ef810d12e927164aa891717ba03ac4e2495592aa03a40768a2292ab255407788dc91730e3c734417da4a6)) (q (ReplayFast.packedGroup 6 0x31f479e8393065a02a420880bd00c6013c312815d243e3b4c12a809f0d4e1e2c38e8381252f14dc2e1521f809e46f41088ebd0332096490f8e949d5b013c38e86cd07020e3c7568ee3032207ac0e951d7a3ae027a917c737086931f631285c718fa125c214929c98fb189491d8c7c965f3bac76782d90c6e18c431980c7063e38dc1228217165d469631b863300da083410880ad03324a5a63ed22f0c4a469412a92ad092e057c031804f0c4a3d1405e8415013e1a9c3c5871d18fa172c29b8f39256f1054945c04f07260e1263ec063092e3d1405e815f009e105404f86a70f161c74352879d0db21acc351879b0e6e02a40528f3907264a2c1018c7d023200441bf528b809e0624009819107024a2c75a4c7d825e18d4319821318fa022c0488047080531f67a284150c6a189431984091c6e01cc63e84d70865469624b815f00c64adc94391a51d994ade7a28415244a3ce293ec215246d48be08b811524fa48bc95acf27232e3c3a917c0630c4a0b14769806d237a4a1c1088ebd1e8e06240cc82591d2a00cc91792b1a4763d32917c04f017a104404f86a50f3a19e49178f3ca55b10a42e3527da4fa125c94e92ab885248aa8b5c0c522d54a7679091971e0d49f624b82c524fa3b349438f38a52f031c124528780da0844014862708520f2a93ec2c5022a4696312923b083e125c03181350c6a189c319922500de10a41e383cb00520c9419b840d00e249f48d2821105d9469603180bd0726469293ec24f015a08440628ec4a44b013c7678f45017201b48de821107263ad40cc82591d1a487e04f81e70066475e353869300bd45de71e918b1e993c6e721918b1ea1389e7938f251c62125c90f42ed9da6389c768849723163b3a09ac0b903920bb409a8e6a8d5b3cac8bb82c50426047c00782028ca71ab404f419389660b1430d86250b26125c24c83b31956081c10483b71ba6194c0c94e339c66095478f4e33a4d63b320cad2931e3504d609a82ed23ae49ac76681c92392055402781671e3e0b1412a809f1c661a943ce86b30db24a7408c800f0406084c79e81c9026a49ac8e48155009e027c35487810e0a0bb40ca80a31e86195c95682eea3af02ac8bfd22b239e3cf2719c13524d60bb476681671e3e09540e491c902aa013c04f86a90f021c1494e8f3d1e3e09541628f430cae0bbc312817312690bb60e4813524d647240aa804f253a49f41768e731cc238cc12b809e9e373b2412b8f2a85db0bb493e929d039204d493591c902aa013c0b38f271d923cac12b809f0d4a1e743958f1b23ae3c8278dc1c9026a49ac8e4927d02aa013c176929d1e563b2412b809f0156029c3138e7b87964a1419b8f1a9c9f195c27242ed826a4a740e4926b239249f40aa804f2526027c1768e33a4fa4a7409a81c90156029c31392ab07964a1419b8e6885db0bb40e4813524d6472493e8155009e4a74949809f0d521e043af8e331db23b447278ed31cab195c27484e09c6738cc0e4813524d6472493e8155009e4a74949809f0d4a1e7436c86b3032a028c1628119001e080c10982749c9f0bb40e4813524d6472493e8155009e4a74949809f0d461e6c39b80ab014e189c76883931da6125c2748ecf086639261e683c69c67072409a926b239249f40aa804f253a4a4c04f86a50f3a1b6435981950146029c0978e551c66489472482c52502047c00780cf0406393c1098047011539260988e489c67395409782ed039204d493591c924fa0554027929d2526027c352879d0db21acc05180a71cf60b1408f81330022003c71982030426022c95883931c7539ee09782ed039204d493591c924fa0554027929d2526027c351879b0e6e1a3c0ca80a3014e3b441c981331c4e47f4021808d1cf60f34019843302ea017272ac2ed0c6a18c4278929d05da044c0978131026645fc3128e531cb639542748657193545fe06b80f91c6704d4935929d252649f40ca81c923920554051804b0086389c9408e3285db072409a926b239249f40aa804f253a4a4c04f86a90f021d7c94b92ab05da3b648bf8ece85db4a7494b92ab039204d493591c924fa05540279293013e1a943ce86d9058a0bb4101821325690bb694e929725560b140e4813524d6472493e8155009e4a4c04f86a90f021c140ca80a3031249ac94981dd052a4a1c17652b5832a4ace0518274a563072409a926b239249f40aa804f253a4a4c04f86a90f021c14353878b0e3a065405183810a6e4abe0f18271052a0c1c1765281809e027c35487810e0a1a9c3c5871d0d4a1e7436c838f064e0e0429b81df03c6062414a820325020bb2956c30704e14aae09a926b03924aa60be92391ce54a8e2c983baa537189c3128657092e28d28bfd17f1da54a4e12a9292a52f49f494e81c9026a49ac8e481550156029c0278627078e0f2c1f4918b079a4a5c76c8ecb04ba4a1404f5297a4fa072409a926b239205540278255013e4a147348e33005e47e2942c6a70f161c741928029009e0e3c9458380a4fb4a74210841f1ead3bd68dd8f0e8b771a4c39c41958b7606540b38ede832b16ec0558625032a47642e38ef8832b16ec77a8ee6832706540c985ab223d0ece12a82c50022004c08f83b304113bd60e4813524d647242dd8ec504aa0554027809f0d4e1e2c38e80ab014e189c9428ef5072a4a5c1c08325065a) (q (ReplayFast.packedGroup 6 0x15c7ab841d00c60574027825d013e1a943ce86d91d7a01ec7698593058a0644104407b80ae3af463e8f57083a018c0ae804f04ba027c249849900f63bc40f58110866b027c353878b0e3a477a10fc547070d0446036825d013e1a9c3c586cd1ba6186c8bd8213041e06240cc833303a23a542a28541052e087c88f407b80da1a943ce86790d461e6c34d805700c6013c939820d042238f41098189005e3a7403a83af0222005202bc0b900f631f419a853f00ae1e2412b806f239e057c031804f0c4e027c35186a70f361e2c34d87370e3a24d48da8edf1e3e0bbc7928e371c4d150e10b8542926b31f48e7806302be01ec19a853f00ae1e2412b804f013e1a9c3c5871d0d461e6c39b81351d9624d455381351d9618d431286312352326a177c06f009e0bba49ac1351d96018c0af8257022624d4553cf2523763c2a49ac04f013e1a8c3cd86bb026a373c0278437813e1a8c3cd87370d4e1e2c38e806f05df189c1c98435079a0dfc19283c880af057c03182c505de02c405e8f1b0cae1894553805712690bbe12a81fd05de4afc8e78255009e027c353878b0e3a1a8c3cd87370d3618947a18ef91c9210dc6574e4980de189c78d8f511c6f085c21285439c923a72177d1cf009e027c35487810e0a150c32b82f305de0a5418386370c6609dc062916f048e09ca2a1c1351d96473c027809f0d521e0438286a70f161c74351879b0e6e3d0c7a8843705e60a542a1853703c5150e027809f0d4e1e2c38e92b68a7f02e403d8c7d0a861e2412b8627066a01bc8e7815f00c6013c04f86a30d4e1e6c3c5869b0d9a14fc76791f51c6e462c8938425078e0f2c1e683251d5a151c95351f5a39e018c0af878904ae013c04f86a70f161c748fa8547256d47d67548f2ba32e3a9a767c7891e3e3ac49628ee68a7f31f48e7806302be01ec2a1878904ae013c04f86a70f161b3438e86a30f361cdc19a81350c6a18943188ecb1e5646a429f8c9b89e2326a29fc06302be095c027809f02263b3c29f51a9826a189421b8f1f06020c3c7814f2b9c6e3cea767c6a30f361aec09a8ecf1b9f13a46e7453f826a1894754853f06013b3e353878b0e3a151c9454ecb80de372271bc257026a013c3128eb91e4a06442a38305052a07626e7c6251e3e0c0418381848a8731f419a807b02be018c31282c51b9e150a70fc337018a10322a1c543016202f478d45439d82064412a86270bd2156c03791cf009e027c35186a50d4e1aa43cd879d0f161e0434787370db21c7438282030a863be41618217066e390c1f983c88a873d0c03791cf026a150c21b8f511b931094597c0c9015910de0278393086d150e3128ca505e60734553443780de189c26b837f08660c941e683c880f704d4312807b086e49ac8df8ec8886f150c63e807b0f120cd409a862505da10dc328825104b60c04751853f861e3a9a21bc62700de084401483c9079a0f2c2128199041a084c2f4855b239e057c031804f013e1a8c3cd869b0e6e3a7470f83f3011214fc26b91f5086e3ae42a38f3a8f134674795454380f63b248cb8ec68a7f18d43128633081a0224767862514a50b0e0278ec11e863be479b81eb006a0e3c02f407b866a01bc63e91cf02be018c027862705da01ec9358ecd2526027c1619127084a3b2c94283ca8587125424b926b1db2195c3128caf24d63b441c991cf00c6057c0279293013e1a9c3c5871d0d461e6c39b8ed90cae372430d862505864a2c29f85430bc21e243c1877f1b7e10d42d1859a85db01bc09a80af017602c405e82ed015a109477792731c7501ee63e82d90ca2189c19a806f239e057c031804f0c4a027c351879b0d362cbc32b8e37041a0844014819907960f24212807b1d9f044c6574e9d805e01e203dc3cd0426013c04f86a30f361a6c312807b1c3e02245294e1f9c76388c71a8e1f0726151c0f391ee9c6f195c63e91cf00c6057c16c8651009e027c353878b0e3a1a8c3cd869b0c4e0cd42f4855b00de18947668e9f0a8e3294089928b1da20bb4212802f1c9201da597c06f00c6189c76c820d0422084c014819907923a741e691a9006601e47214335a58231f424b8f4b091a12548e7815f00c604d402786251c6e3b3c12b9291165e3c8418280b9013e1a9435386a90f3a1e2c3c086d90d9a1c141588334965f3b3c31282c50cae216405680c9165d4a4663e84971e9638dc7678257239e057c031804f252231f424b8f4b1c6e3b3c12b81350c4a1a9c3c586cd258e3c841828301052a4b0c1588eb4a58f1aa43c087051e96095c0af82c50cae0bbc1838e8d06123baa746c0a504ed38de63e84971e96473c0af80631d1a02ec0588eeb24e638da962c1eb0ced4b0624b8f45017a31f47a5848d092a473c0af8063026a013c3128e8d1d9e095c04f86a50d4e1aa43ce878b0f021b643668705066a4b048df8f209b9f195c6574c9b89d2326a19ac257026a189475a83351e420c14180829525850cd675a819104ae373c0af80630c360b1432b820304120bcc2d2859106693a36027806d237a084475a81890332096c74681e7240e0cca961c04f230207ac783830f1dd54b067a582c5257f195c3128caea57b0a540854c7da55648f43128c7d0b8d4a76208804f065a4a7295dc04f253b0e4c1c04c7d98fa3d1c7a6929d25694ae68c092970d053c3e1878f0ea53b) (ReplayFast.packedGroup 6 0x189c0c981870d5a3ae40648ecb245602b475a919d00da22342c98e9e8d5b01ec09a862506020c3c7818187032601ec09a862506020c3c02b86270bd248ac8ce855b0a8e3c2c4458b2e830f064c03d80570c6a189c318842d09e2061c75e84e91b05061e0ab862505b2061c2e38788832701ec09a862506020c3c781807b026a1894180830f1d4e1ab42f4855b00f6467402b86271ea9061e21681350c4a0c1414a8301060e18d431884f10326018c027825b013e1a8c3cd87370d76015c313862509d2361c6c081870b6e30fc02c92888d5b04d4312807b06020c3c21386ad1e1530fe61f809e8d5b01ec0ab81350c4a0c041878f0300f604d43128301061e1ab47534e2d84a64602356c07b085204d43128301061e018c35682531e963c1c196929d026a1894180830f00ae018c38d879d0e560ed41e98ec724e638b2356c1350c4a0c1414a804f013e1a9c3c5871d0d9a3d2c95d801303b101ee356805700f648ac7458f1e9deb3c8477a80aca3cb12fc88f4ef58c4e01b4952888c9d171e2475486270bd23a2a03dc07b0d5a3c9475480570c4e17a42138f1f0ab63d543c446ad80ae1ab48ef91cf1eae108477a51df881e48aa745c55b1ea91ab603d8057026a189c3128e8b24561ab475e8eb91d82224e32b80c9112602b2356c15d00c6013c745922b0ca21ab404f51bb81923c3a8d4c13325351ab6328807b00ae189c2f4855b1dea1ab47aac5471b1d1ab6352879d0db21acc0ae805700c63d4424c80c9058a1ab408e4e8b80f63d543288e8b02ba018c027809f0d521e043af80570bd2156c74a815d00c6013c04f86a70f161b3405480570c4e18948d48547191a364416282e30cae3b4c8f281d8a3530574031804f013e1a943ce872b0db21acc02b86270c3618947ab8dd71ea2126421292c7058a0ecc64791779926047408f83b50b1e165432a9175897e0354069911e9eab057403d8063009e10a42138f451d723cec1968259013e1a9c3c5871d070e3d2e31292969e631c6c797c79d0e553c6e2078413082e48ac7a14f0f80da02b271ac06f078d1c8e02783930e4501ee03d8f1f1c6a01ec02b922b1deb189c3128f3d1e863b3e32b8d989d5b013c04f86a30f361a3c02f8005066538d603d8e351e3d0f461e8911e9c6b01ec02780571c6a3a2a74acebd1c9e3b02745c0570c4e189479e8eb11e86195c64982c51d9a49a474581e715c938d60ae840f0152018c2148f391d62096404f86a30d4a1e6c3ce869b0d661b643958e95076a001c1d98ecd24e6083471a821300f13a5612c80a50152018c1e683cf07a63cbc71a9273008e3b34950808e80f7018c0278413072601ec91586511d5a3c9c0af8e949d5b01ec91586510726104c031804f02ba3a5604f86a70f161c74391486b885a18c431a84f100ae189c7ab849909d221aa391c37f070a0c941968dd3240e3d2a03dc3930826018c027807b1e4e3aa40af87230f1219442a391748e47104c02b8063009e18942148f21065a1c8c724d29725391c8e38d871d0f3a1e2c39586a7076a027c1e982531c6249cc764407b882610b4031804f02ba01ec328842b013e1a9c3c5871d0d4a1e7435986a30f361cdc347815d01520e4c209805700c6013c313837f064a001c00883c900ba046c1e68175086501ee214815d01520e4c2098063009e38f404f825504b201ec74f832d24e608341bf8e2304261c8c1e992531d3938f602786a50d4e1e743c586b30e3a0dfc71bc15d00ae018c008832d023e0b1403d4e27a4561e2264dc5e90c4a3ac464d8ee69ba7189c6e7c06f0795326e2ad81eb18fb2bec57f85b716092c0604f86a70f161c741c9832d06fd2a9e128825b1d4524d60278ec51d3e07ac2a391f08cef0e642194545814a09d210fc32d009e027c353878b0e3a087a2a0c04f0a8e079c19944998d4e1e2c3668ed900da46f476082d90ca204d4027929903ce062c10881d1004a4af2249c4931e72104491e8f3a89271064209923d1e890bce12782591d4504460278eb11d9a3b9c036821103d606240e9407ba47a489202bcc7d00ae01ec08892b505db0bcc031815d058a0bb2179c0b1017a45da176cf5704ae124c79e8421009e027c353878b0e3a0bb41798ef1093214fe3128caf0b6e329a24cc04f013e1a9c3c5871d0d4a1e7436c91ef0702490c0f88013064e3d5474a82031e62065c294804d0426070a179c4931eae3cf42108257009e027c351879b0d4e1e2c38e82ed0d521e0438286a50f3a1b6439b81351d963d3424c92bb0a6e077c0f18189052a08242db82f2893301bc3138325075f0f241e6843485db3d5c79e8421009e3af42a38384822331f402b8f5700f63cf4210806f00c63b4c8de8ebd04b6151c17681111e4e05741d742ed85da01ea1d7c06f237a3af42498f3d075e47bc0f58ef08927189c79e838f07263cc48938f4c875f3cf40378135243e3b2c1c98f4c80f702e463e80571eae3d1c20e807b1e4e04447698593075e3af477a91b4875f31f402b8f5702223b4c031810f0c4a064c77881eb160219dc91a8aa0832704d43128f0f060104460318135009e189403691bd1d7a0844182825b0312066414a8e9503ce074436787610d56055c04f407b98fa015c7ab841d00c6013c0ae825d013e1a943ce86b30db21cac03d926b1da6164c16281930412003c08c407b98fa)))) (q (q (ReplayFast.packedGroup 6 0xa54031804f1d623cf40f5824d02be46dc04f92191d99034e001807b00ae018c02786270c3618940c3811124d648ac78b84290d5a373479c8f3d1e3e3b3404f82c50d4a323c649879d0b1e165432a86b30db21cac1d9811f076a035406983d08223000c0c3807b00c6013c31286ad1d623c7c12c81eb013e1a9c3c586cd252e3ac402791e30221061e03d8ee6800701ec02b85e9030e000c8da919d0327156c1d740038d5a061c001926b032a015c0c94723858a375a001c1870006015c031804f0bd219442ad8723154e027a391c6a70f161c743914e378bd2156c31386251dbe3a8c77c8ef11c67195c2a38d90830f48ac001c07b000646d4356805700f6000c9358187236a06540c9c39300c6013c3138625013e1a9c3c5871d0326375c16287891b32364c2db83849baf015c24cc6271921064e31386251d923b648e98d98830f000c09a8625030e46fc3564187800604d431291bf085201ec031804f030e10a4001926b07261262001c0570bd2064c2ad8003154f05743c483af8c4e18946cc8d930b6e363a001c07b032624d40318135009e189404f83af0d4e1e2c3668003060a467414a921d1e55000e03d8193126a0ebc0fe839300ae2a9c6eb80031d79375e2f4855b0c4e3a8c9368ef90a8e3232553c1fd00f624d402b8a9900063aa46e88ec08007018c027809f0d4a1e7435986a30f361a3c02b810f03d63ab402f854700061e2493f811e95333b7c6e88ef8926b1944553919c875f01ec054810f085a0e4c0c98935042200a4031804f013e1a8c3cd873708560e4c31383ae926b17a42ad89351db1064e1c9807b026a013c31281930136057c3568ebd1de20c0418281eb060e0a5444992b91da5224e0548211041a0624109913a832701ec44981fd032648c41298ea28327224c09a862503260c1414a83010852018c027809f0d4e1e2c3668a9925863ad254cc063009e2c02449c625032610a4054839300f6018c02788930422066454c8dd7049a3ad473b803303e2017c347879b0e3239226ebc07b009e3a8c7758e7f065a00cc0f3805f0d1e1e6c38c837e953302a41c981350c4a0c041838893041a084c214804f013e1a9c3c5871d0d9a2a64911917d0a6e07ac94e8eb4953304d43128305052a02a47518e7f03ce476a449c6251d8a3a7c12681eb252e3ab2445c2c51531064e21480a9072601ec031804f1126222c108819903263aa476f8e85049a07ac01991d683270e4c03d8063009e0bcc0c94893885201ec031804f030f189494a8187013d222e214849980f6018c0278ec51d92093c0c9ce3d013d01ee09a807b081e45fc78d840f083e3d34765922b239501ee0ab807b026a18948df8499032601ec9358057026a31ac9158dd71e7a222c4494dd79e4a1e240648ecb1de9222e31382c51ba2211c44548938c4e189476c8ec911263b42635cecd18d63c7c79e8dd18c4e18941628657192531ae7a184271e75126603d81350c4a46fc24c486b813e3cbc3524499832601ec935805700c604d4027886b2456065404f86a50f3a1cac6358e5500c6013c03d926b032621ac9158195013e015c09a86270c4a12641628c93108e195c445c0ad01923d42435c19300f649ac031804f10d6222c0ca809f1e4e1a943ce872b032638dc445c4271e9921ae0c9807b24d6015c0318135009e21ac0ca809f0d4a1e74395888b18d73b2479287891d960d7c790488b80c6013c04f86a50f3a1cac36c86b3014a064c03d80570c4e186c3128499058a323c6499281023e047432b86551e6e004400780d501a6375c7a8912704064b1c2d2859523ca0ed2435c0630c4e186c3128429084e3d147928dd11da20cb412a82c5013e323c64986a50b1e165432a879d0d661cac08f888b0239064e0ab819300f61c1609a8625237d064e0c98f3d00c6013c03d81931c66027c382886b1e3d064e0c9807b24d6018c0278c6b2456065404f8f271cab1a943ce872b1c6f01ec93582ed80ae018c7ab8ed305da0d7c7a34c6b832601ec935805700c6013c3138705032a027c352879d0e5621ac764878906be3c840378e7a90d71aa43c0875f00ae39544354705a456064e03d81350c4a46fc0c9435f865a4a8a0c9c6ad06be3c7c03d926b03260654031804f013e1aa43c0875f06be015c3138f431c9e3b4c1628c9086bf1ab403d926b032606541af8f2700f649ac0c9819500c6013c04f86a90f021c14353878b0e3a1a943ce86d90d660d7c052805718d60b1408f8011001e4aec101853704264aba635d26b1da50d7e1c9819300f6018c027809f0d4e1e2c38e835f1c6e3bf21afc063009e027c352879d0d6610b42158393014a02a403d80570c4e189424c82c519264a04635811d023e195c79b812f019a033c19b8e5b0792012c1af80fa89331aa43c0875f00ae393c24c4e378552078c29b8384832701ec935805700c6013c313861b0c4a10a435681931e3e37347668f3d1e720b1412a8c8f1926027c2c785950caa1a943ce86b30db21cac08e811f0766222e8ba83b48d5b05740af8f26832710a4216807b24d6015c031804f0c6a18c42788193013e1ab42748f2704aa3b4a356c6270c4a322c6c38d8104020b9476441938c4a061e94b86a70f161c74352879d0d664a7495d8e371e4101ee09a807b030e103c78d922b233a108479d8ecb2395061e03d813500ae) (q (ReplayFast.packedGroup 6 0x39bc735824f00ce2c020c9c32d234501ee001924f00f604d431a86270c66080c1d7926b03260f44176842d00de0f1c1e58e1f01590ebe21b8203026a064c1d7443780f619441018003026a013c313843700de0f1c1e583cd0052009c192833722ca39a47398e5f240600d41c78421070e1c6438d87210f361e743b087110cf21b3c1a983510422000c0be85a109ee371c027861b239239840c891e3243a00540f781e705320a5c22a918e886f080c09a807b0ca2064c8e58003009e39cc72f8e6d05da151c1969269070e3974390818b03ce1d8436781d2832718dc31a862703250bb600192a884070bb4101807b24d607241e8c00302fa04d47378e731d9648e2101c00301a60bb4001813507a23b2c10143d18006035403d86510392103c054800302fa39cc72f8e6d2472019c93492730422397470d818901621502176c2ed02590ebe0018e6a85db01ec0e480bd081e000c0be804f1ce60974161926b239248e406a84368587000c7398e5f0a8e17a42ad825d017a103c027862501aa39c432b88af04db027c353878b0e3a4a2a03dc07b0006493a03dc6250b8e48f4001812d00f6080e0e48e6e825b000c069c1c91cd501ee0018429025a072403d926b0006035420780b91cc20954069407b800610a403d812d839239b203dc00301aa103c05481350c4e01ec09680250422080c12a826784b23a7a101c32d00ce0e4c05c804f234501ee00180d5081e02e43128e5f04b201ea0c9c06b233204b406c80ad018a054a0c3d1a70d1d044603591dd025903560b081c91ce1034e312807ba52e015e02780670d0e4a72001c0b900ae01ec001811101a646748da80d5242207ac0c34111800601ec02b86370c4e18c408880d301aa064c162831f032b0c2462f41938006034c8e78f268223000c03d805701a6473c06a92010c6e189c31887891db201b48de8ec1063e07ac1848aae81ab476477c40d3a3be000e03d805702220354001919d236a034c0c3c6270bd218945728ae10b6e156c56f411d809e07ac44940038c4a03540018135060a047491d82b11d710476088811d049604d431280d5060a0a540018063009e07ac8c086cf0ec21aac04f815f25610476088800301aa48f409a8625060a0a541808307009e3b4403691bd231a084475c8213031207ac126913a81ab015c0c380d503263c7a06ac187023a000c0ab8063009e044403d80d524d63c5c04f86a50f3a1cac351879b0d36015c31381951e4a1e241af8f2100de462c21285431c610656391818683270b1424c418781aa49ac76380d524d63b2403d80570c6e18c41548c0b063e305a08ec00302ae018c027811100f603549358f17013e1a943ce86d90d6618940c3811d1e4a109c2e585370aa23c7c9218f28823b000c02b80630c4e0b14423811f023a003c067812f0406084c10b8215247a394c71d8e9124560124052808a830f49ac3128ed1084e172c29b85511d9a490c76b40d582ae0444031804f01aa194404f86a50d4e1e743c586b30db21b340c381931e3e015c00181fd18d619440ab80630c4e0b14647811f001e080c10b920b032a484c760419582ae018c02b82c5023e033409a804f03d64af48c04193830e3c7c0ab8063009e0354328809f0d521e043af80571d2a061c0ab8063009e0354328809f0d461e6c371811100ae189c31281eb032a064c7a18ae50c4e16dc64782dd04d906560c38ecc832701b404f86a30f361b8c61f8333052a0624605820f0426099a0c3c00302ae018c02780d50ca2027c353878b0d9a1a943ce86d90d661a8c3cd868f0222015c0c98187032a0b14754878903d6151c8f141958bd2156c03d805700c6189c3128c8f1926211c08f811d191a003c067812f0b6e080c72d82c30426085c0258e43018e022a0c3c0d50ca2055c0888063009e061c7548ec90f1207ac03685470329061e02b80d502ae018c0278651013e1aa43c0875f1d2a015c03d800301aa064c2f4855b02ae018c0278651013e1a9c3c586cd022204d40f58187234a189c3128ed92436151c64682e31b21061e02b800301aa064c2f4855b02ae018c0278651013e1a943ce872b022202a421282ed0422061c10642ed9db20bb42a38dca832717a42ad86271d723d547a840d582ae064c06a807b252a044402b8063009e189c04f86a50f3a1acc36c83af1d520b14423811f023a003c09782030426085c10a8e2323fe39da1d7c6a70f161b34213804f0c4a07ac2e040d58222000c02b86271d72035479241938c4a48ec08880031d723b44792825900da0844106815d030f062410981928223000c03d80571dde04440c38ee7236a3a8c77c86370c4e17a431985470ab636346468adf03ce39fc0fe859303fe3bac5b1918b0489061e08882d9000601ec77785b5084e389a088c07b1dce01ec76f815d00c6013c0888ef904ba027c352879d0e56015c71b926b1d8a2a64176411180f6000c91e8eee80073c6c00140d583d6222a069c1eb1e55000e001807b01a603548da8c9b2339035600180571e3e03540888f3c81ab034c06a926b00063c7c087818681ab034c001805701a906568bd8333042649020c9c063009e027c353878b0d9a015c0f5917d03a20a546054187a4fe375a088c6270c4a3b3a06ac5e903263d0a069c003026a1894069830501aa0a9478140d580f63b9c09a8625060a) (ReplayFast.packedGroup 6 0x74a0ebc05103ad0ed603383b48773019c1dc407780c201da148c5f705210a3e2fb828e852717dc14944698bea11a2236c5f508d911ae2fa846a88cf17d4233428d8bee0a32104c06504110eee03383ba8cb3187432c42c98c460b2224fc621093d126e310849a859f188c16742cd8c460b32165c6230595184e2f8861288cb17d4232465b8c3a196a103c065040d14662f985188a2317cc28845138be6144a394c7930ed91a9e3d186a68e4f1e8c39846df8f461b7a33dc78b0cf51abe3c586ae8e4b1e6c92446758f3619d2387c79b0e511c36387870c8e071c3c38146f38e1e1bca36ac70f0da91ae638786b88e471d9c3b2471d8ece1d4a38cc7670e8d1c5e3b387348e271d9c39346b78ece1ada383c7830efd1c163c187748dc31e0c39946d98f061c92367c7830edd17863d785e08d9b1ebc3bc44c18e0e1302364c7070e751b1e38387168d831d843bb46b38ec21b1a22cc78108b11ac63c0875e8d5b1e0436046798f3a19e2355c79d0e2518be3d5862e8d531ea431746a78f4218ba352c7a70c5d1a163d2862e8bc31e142f044c18eae130222cc73d08b1005634280148d031a0400a467f8cfe005233dc67b002919e633c80148ceb19d400a46a380a238b208cc15702311a1e2fb92448ccb17e48a04663809244f21e1c06f0785024e0348092811f01a4047452f8bf614ba1e2c06f07890f2603783c8841701b4105420f80da083a32fc6250cc91956312865e8ca3189433144a58c4e1292253c627094d128e31384a2811b01a4046408b80d2022a048c069012114b62fd852c8a6b17ec29a45318bf614c2299c5fb0a6511d62fe84748c3317e430c412780d6049a092c06b024904ae035812a8953189c254421180da084206ac15d01a917060018e088b2b000c7024543800637fa2a0c0031bf512660018de68927000c6f144558006377221bc0031bb50f460018e0c879719a432643c78b5a193208cc063019e04c408c43b38dde0ebe3c186e0829725545cf41498296192c0a443218b62090218cc13302623fa2179c3210c7e0c62177c7070e5d0bb60be807b0c4a0c3c5ee830085cf1e6c35842c380c202d410e803900e9099e123820d818a09da0cac02706f505f60018df280f7072403d41358366447203dc11d000637dc03d81350c6218dc18f817c8313065c0e2417da4d6062209ac003026a37da04fc09f0d521e043af84de826b026c0be807b24d648f409a407b823a027403d821f0c6218dc03d831f032a000c31386251c2244a470483090cae334a0cac07b032a01b410682110332084c8ef82f302ba018c10f80031bce02fc90a8051061245f210fc0031bdd080e354809e832b18c431b807b063e062600186271bd637bc89482c5032904d60018deb058a04d20bec0030c6e18d470891291c1237446f59273029e46a46ed41358c6218d427880030c4e44a47048e0509d2322a096c0031c2104760018dde80f701ec04ec0031bed01ee03d85e90ab6000c31386251bce38446ff91291c66382203dc0031bbe000c6fb8063013a48f403d806d041a084c939926923ce124c0018e010006379c7028de31bb6096401c83d3016e034e8fb807880f701ec04ec6ad01aa399a03dc09500f64aa400186271bee380470882c50b2644a4647407ba456000c6ef8003013601ec704409b8006380203dd1e7081e025403d91c9013a1e74352871b0eb6027c24b91e7081e48f40018e051bfe0cb404d84de813b103c39586d90d66125c00186270c3618946f38df71b8a064416283b322ee082204dc43106fd026600180c11c0902560018dea80f701ec12a82531d5101ee1338ec88007189409a807b237e072404c806f01a604b404a809b00f6000c09a86270c4a397c731809d1cc20c041828211060e0a54014811d0795027606980031cc6397c0f580991cd604b404e8095013601ec0be804f0bd24aac8ce855b24062a7c53291e3235e1a0c8c583931cdd02660e480d3025a025404d807b000604d402786251cbe398c0f5809900da4634108821306020c140c491b8813307ac0018e6d025a01ec09a862505da3984182829501321b3c2e385c30ec2109c29b87211cde4a74735412d80f602e438281c9025a034c03d8003009e17a472f8e6b1cc607ac1268203233a156c210854711761fe48db412d80f61c1405c812d039201ec09a86250602000c72f824d248e398a096c1c901a601ec16c80031cc639b472f812d081e1074713412d83d6000c736806700f604d40278625013e46dc3538e610f161b34902830481a701ec00181350c4a0c04187924c80f7000c927807b025a087c93583af2556056400180d30006013c0e48e63239239cc05d8421013e1a8c353879b0f161cdc38e82c31172374a161c0031ce6108473180bb084a0bbc737421f82b2000c069807b025a072417982030006013c7398e631cbe480c21080bb03d6087c6e983371cd20e3c75686830016074a10fc003084a0b0c7374203800604d4027862508524a1c6e98027066e45947348e631cd6397c7308035071e02ec0f5805f0d1e1e6c36485c0825b04b4101821f24d60724176421f80f6080c32881c90bd2156c8e580030c4a39cc7368e5f0a8e087c65182e71b75087e03380031cc602ec10f4203840648aa1d7d2951e2e3b12101c07b0392000c06a84270172103c0278e631cda))) (q (ReplayFast.packedGroup 6 0x912902c35706d200aa0cac0190329480e0238092a30317dc8c052019f2a427c1c790a0a3ff13f42ab51f98cde18628fbc0e3052147d63429147051947c62bb852ca3cb0b6433051e3896a17d414082e31e85477e10e900aa3bb06c428c511f89ea17cc88f51db80de01ac26484a6a3b300840ee51d7868e399a8e9c3050639473e38c8464a39701a400f801700d603fc0a851c989aa10228dfc1130595408681081331fc146f62618f2aa3731e3c375924aa36f469414751a980d2005c0368021038a091a8d2c6f30f3245428d1c06900da091411f85af1ea1468636786eea33709ec074828ea33309ec147518f85a601a403591488def17c417186f6a3031bb434348238f1e1fde37586868fdf1fbc0d781b50fed1fbe3f781b110551f8e27b85128f9301bc03584c5094d1ef63f188230f7a03bc3e4482381d603a441147e38f6e1f5c07687e2a2ff11442335177896e1a128bac46722d30a3c8b2c6f30e912abe034801f002e01ac5578148a2ab005c01081bea28300bc02d513d8cd6194289dc277047d44a62a685eea24f0b44034801700da008489c8dcd048d3ff635286cf0a213f061228f57814209da7aac4fd0bdd3d4600b802103893d360ff8e110b313d2e037806b09513d1e31186a69e8b22d42d288129e87188c78148a19142168445a4f3b8c063cea79ec68d05393c6e3798f1a9e770a748a8868d8d1a1e6279cc44d08113cde13e91309e5701bc03584a69e53007c053810a8d171a2c2334f27827204c47fe4f25814209d2718ce310d09399e73384649e43192c1914f1f8be218343c7876b0d4e17542894f1b8f32183278bc19f03bd3c1e023808e9e0716940ff879f0df20b2277ec1a5034e17ba1ddc419065a0e1c79883ba9df30324225467580a2062c33a4ef5883a0cb42a383869de3151c1c24eeb878a373c26384a49dbf07dc8544ed984b205848f94ed782ca0492769c6050cb50b1e31182c70f0d3b4680e803720953b3e2b58d0e9d9b15942af8d0a8f5b1eb43c64ecba2361832764c4f70a2d3b1e2f8892322153b1617780149d83104c1c98dd79bae0e126f5c4970769082602480fe801310742c98257016e0f4c03b869b0cfa1c3c1db83b90012004c6f5811504113af6026852903893ae6026802a9d6b140c2f74eb184de0b442d8808104893ab629985ad0b5e024a754c47708fa0dd274fc0c5011d1c2e8a3870a9d3b0b8c885911122a93a5626a8e918112054a745cc031d0b29f42b68bf69cff13d42894e7b8cde193273bc5ff0c21040e06c812481fb040c00c80fc9ce3031c225437d8522177428b437386e600741be4e6f818e023a734c04707e60cdc1ba4e678e321aa272ec5a11bfd396e3a0876b0a22176c2324e5585ba0b32729c36b08e9393e13d82df0539392635287070b35390e1b585329c7b1bf48a3924a9c771d0c37e4e378a0200aa24ec4d7093938ce03180671bde11443a78e318e86119a716c5ff22a1389e3c791509c47140427f802a9c3f174c8a84def895e37ba70dc0ef0275384638386a49c1b18bc2e691509c131e7c13e86f9059d381613e82ce9c0306641074dff80ce01946f94dfb924645426fbc79122a137ce27b859a9bdf114424f400b80a21c848f5918923e6002c0e94deb80ce10743924de7803206fa35ec1810d7a01d26f1c0470119377e02481c49bbb1a7438d4ddb8702375e0c3805e9b8f371c7d4825d1f5d374609c80749b9b17ec0e24dcb87ae00ec0694dc784a2093c7e04dc5899e054a6c6c035071e0e040c3805c99a7109c2e24c9b82c603740924c8f8b62102a646c0a50b8d31ae26184a298bf02dc01d83df00f130fe2518128982f1a3c02f476187521d82605c0c904e92d8e28385ee9603134c3264ae5a4ea0dfa570c06504aa468256fc33906e92abe07f84d3029d1dde11c8776954f11cc1bc4a9f819209da54cc4150e491cbe3978a65804a03e245dc3150c9922e63348650915f00bc1cc83df00ba224e93180768eff059c187877e911712b434247f98cd619823d7c4d10c991eae0c186ad0cfd1ea6193837e8f4f059c91947a5830601dc35ec69d0d791e8e15685ee8d5f1abc34f47a184fa0b223cec68722a60b223cdc3df00ed1e4e01481c487f7059c056423d833a071211dc23d047619320a3c0c7028e0fec0464311862219323c5c02906ed1e2639286530d1e49d402f800706fd1e16392919a8f071c949174781a3221a8a3bfc2a705f91de619383808eef0ff4047424382ce464a11fc2430c9208fa3bad1330a2d1dbe01281c68edb031c1fc808e86730ce42f747678cd219523b2c0d7253d1d8630b85848ebf47a41c040d380c2034a199c05106651d6e05991f880af106402b468380a61a0a3abc06524c119de05e86768ea7093c947435f80ce0d7a3a3c4231c9d1cf6029921c8def187437b473b80c23a72365c2530d951cd6311920e8e67188c91f4731800644a2397c049037d1cae30e91688cbb187432e405f809e017a02dc04f00b50176027805c8b3b187c2ce459b8c3e166a2ccc61f0b31165e30f8596893b188424e45158be6145228bc5f30a2d074602881d080f3018403c420580ca081208dc0630235047e031811e8707014c1c1438180a60e0203ac06100e90ede03383b686ff014c1bf438780a60e1a1c2c0530709075602881d483b301440ec41d380a2) (q (ReplayFast.packedGroup 6 0x1192985c32707054c260638090a60f10a42e246839bb61a0a8ebc19123ad4c160248100a5fb12bc97e5303a1d643d42c990bea6034bfc6d785a71a954bfe2d185a11a814bf625e84bb14194bee4b5894b069a255a97cc39321ed3b3627e85529a1334347668d08a5ef06640e152f5816e105c06949a78bde0ce4118c505005508b6294804d0386161c11682310c2a13b432683f50889260e06e9186930326044c189990366269a4c1c1af036227024c0c981132206d44c152f382ce0c0a978c5e50bd24bbe8b181dea5db0c9c2098c5f0d3e4bae8f5837ea5d3169c28852e78c0213d4905860ca5cb13540a952df82724b7a971c4af08a21192970c4af08a24b8296cc03725b149260c5924889df22ec16044ed89da13ba35ec0b30d794b863a08464a5bf087403a50f989a611d287bd0f707320e6c87f50f7a1ee0e7487c4f2d87363cb2277c4ef0c994b6e09c92daa5bb01940c88678a5b702cc03b52d982721e92079c037016603ca96bc4d108e94aee1c892baa5ab087403c52d389fa14b2968c7950c2522ee18b88baa59f07fc88352cd8de60a4a965c60d22b60a3a964c19106654b1e3d69254a58b00e40694315862a2a7a924c1e524913c6e78d9198a4fb49f404a517f895e45fa8d2d1a524954b0e2e9828ea5831e3c3759198a57f18342f0878ca5770e347e252b989ee168428952b789fa14ba7d6cfad1f354ad62c3858509fa14ca3adc0630eb54ac63758292a55f0e3c86b40f3827203ca7fcc13902623fe2729c4d11ca54aa62ff8658a54f16c4044840ca54b0b748ae43b5865a0ed2951c78f25431bac146529f83661a1a8dcd1b90c253d7e09c81311ebd1abe0da85a90a3103ce03b86af01e54a6e8698fb49bb7004c0028ddaa5330d4c3558690a3bb16a48ee50d387260e6486952978d1e469c1bf4ddd9bba01da94ac5af22714a4e15a91f8a52316bc326528f81da11b26c6c3271b194a268d0828c8ab3171c2ac4fad83ca3eb274ac2d51d294a16375828ea50314f47b7527fa05640c40fb8f6ca4db13243265261a07e3dc40f79032a4a74594925524f83d6079c83c524d8666004c1c35249849a0cca341c68303a5491e2648152a48b0fcc921c337078548ee12880b523e548e68b181dca45f125c08f5225867617ba8ebc25303b146fe025847306f53c0e09e810290cb131c41ec3bd09451c761b880490a651bfe09f810287ab180430185f10cd222e43b383d50dfe11dc6518853182632142df82fb015a329c23e8c6f0e3a48ac63c471d8ba2173425d85a323ad1bfe25584cd098616d463c8c91245e329a1eac601107a36dc45c86030ece20f462a82fb0dfe489416c85d30ba217342f885bf1b262194525811305961bf438087030e861c74317849f1e06132c2668d7307aa352a781c8b5015a19a42e884771ae60f549158d4a87ab0f5423248658ece16fc45a80ad0cd217442e684cf08ee13c46b9847d0882491c6888d4b16f20d1c2d58e66907b1bfc91288b90ece16d416c86690c02180c2e985cd0be23c0c4328c51107a30f459485bf245e30a426691bf05f2059460e892502e6276c04482d5029d46fe266923890cb1bfc91287670b6a17c48df84cb099a133c4329242a37f1d9c33491bf084e13c28dfc47711720bec2e985f10b9a0b649128f030dfe1d9c2da86690c4a174491d9245002e008c0348813111e2204917887909e2323c2d8843f067e0de42fd864d08ca0b5439f87eb0df246fa922c66911721d9c37f82fb0ba617c42e682d9244a3c0c2da9239248a13c43b385f10b6a11dc9218865248f02b40639240a48b2d9c9178b4ea487356c9178d20a4830b540a78dc5247f036488948658be21d9c2da92410c02180c2e985d1247e03ac0b984671c762192920c95f245e252a91fca31245e285291dc06f1c6a48e6056922b888213c237fd22511721d9c2da82d90cd2180c2e985cd0b9e17c42618f2b094a31ac0878165075a10a416586ff0e061c1c317922b1e0616742d181fd24720bf45948c291d6202b2915c603245633949078c54a45722e426184a502ca19a4183923905f948963b388b905b219a430086030ba6173c31684ab08ee48ac24584a5021e0b2c37f8707244a48e62788f2b094a31ac23b8767085222e431280dd19360ab41fd8441018e48d42f786451b8a03fc00e83c4a46b10a4918c33b078948ae334922b096212bc2598d21186a22046b78a2505f616fc9088441015948ae3348c3d1b1e356c44782fb0b7e12f425d80ad146248ac697522f8b9a173c1d885a322931a94383859690cb22e416c88652292483c61e8c130986129408782caa29322e416c8ccf0986129408782cb18c9219645c876705b248bc6708865183a16fc17d80ad19ca319416482cb03fe043c0898b3f229227f2917c8b90ece0b6490782f918a220f460985bf05920b2c0568c5503fe043c0898b2913b6452616a807d229148ae2209210a44b1d9c2da8c3d18d631541d68596a447488c91288d901da287a912c0e901de2542911c913138203ac5ec521f83be0084056520b8f1e1dac28851378b4e482a234c671226d0df61a5837d08d2176c2ef851723420a3a1bec7450e921b3c379837ca43b1774148521b8696486627b8510a42717442e99174a423133c278520f85ee44f2905c3490ad614428f8c4fd23e1481e16a85b10112) (ReplayFast.packedGroup 6 0x6bc9e354418c064ec29fac62127e950fe6a585ab16f150f625c84b7142550ee19b83c8a873199c32a54379b5e16a45bc4d3d9a7a17342ec91b6a86b4954a19d11d0f1e177495054318ba64a229acd3590c2550be25b84ad1a5950b625b93b0a83b06bca0e542b836a06cc530465989ae1962a14c5050bdd509e0da81b314d52f965e484b117c9509609e847497cf2f9c2568beea67b4cf44df84b317c94cf625684b9137934f62f8933c9a6734f425684b71a65508e13d91b6987731042568c3aa84317c46fd4d3d9a7a12c46c34cbb885e13aa65cccb9197612c46664cb9895a12dc65c541f93ee12b44fc460f8be2183aa0ec5ff2749506e0258376a833038c8cc533da7621a142e9933ca82f45440d593589a9317fc3008d48a82b06bc573541384f64d9a924c0bf2491503ea0784b709722842a08c4bf131d503e69a84bf146d5036a068d3d097e28f2a06c4b709722862a05d40b179212fc4df540b896e12e44dc5409898a01340248474a80f17dc3535405a80a12b42598a1ca80b355425c8a1a8d131a2430653f78b464fdaa01c5a11d9648628e7c5a90d4d1dc68e7877094b706d40d98a5aa7f712f49fd516189aa4582a00c4af097634a2899d13324314ffe25784bb178d4ff60768466a7db1bcc9f653fb895e12d451553f983ba155a9fbc601276119662db86050cb14fd62288e66a7e709ec3c38e26a7e30d3472d53ef836244729f6c5d305194fae25784b517c94fa625784bb096a349a9f3c0ed26d54f9625e93c0a7c703ac48e53e18bee47d29efc1af15a54f768b4846c8d831b0439053db8bbe0a429ecc1b314d94f5e15a82b2a7ab12d44eb53d384f618242f04e378a6a14bc1b78e36a7a306cc52f53cf8c3a17fc9d84e678bea399a8a4d14922153bc62b58ef0a79b05e40b98910a76718049d953cb808a024a9e4c1b5278f09ec14652cda59a18ba9e2c6a50e0e34fa9e1c5a1278534fe27d85b70b2d2dbe2d285a316190f9603983e4969b2dbc2d485a716992dbe5b785ab1a7d4f0e2d285a316954f06077936aa77f4efc9e08a0b096e28729e0c4b9097e346a9dfc4bb096a12f450753bd808a023265bccb7097e27d29dcc7710ee61bcc38c93b905214eee12f8240a6d7484c9b553b98bbe11aa9dbc33b0a0d39fe0d98e7ea76b10941e253b38abe183298fd31f08d54ec62fb8dfa9da716dc76953af8b421a9a9d6d1330a25452613d92a29c93187c27b85a12291227e4188e49113d4eae31285eea753109422653a7a4960a3c13d8c0e95e315c42b28af092c705e40b98962a74b4d648a8515ba2b6184a9d1c56b17814e862b58a08a73f373c212840c9bef05e446e46fd8dfa17fc6fb539d85a239ea3bec77d0e5248629cdc6670ca14e6695a8534a72f02ac0855395804a08429b7c0ab26dd4e4e0878e04a723009c00e80fea71f038c147538d84f60a429c5c0ed051d4e262ff93868cdb17e4336864ca70f03b43084df38b4237ca9c2c60705be196a9c1c0e3021e05429c0c33b1b9d4dfe3358654a57f187c27d8601257d4df63118f378bee3cda9bdc2dd24aa452c3d053798e321dc29bbd24b22b649529bac42926dd4dce19d83370a594dc60d381990a5d4dbe10880291b9d4db61b091f0a6d74544990c78f0dd61d0499053698bbe119a9b3d2a30c254d963c78612a5871a9c342878f228e4b0c30652d38aea4b4a9b1c5b71a1d4d862db8da0a6bf16dc6b7535d81de03b4471535b8b6e2ff29acd2b10f1d45362288def229a11929abc0ef145d4d562db872a8f07030c3c1535389ee04d62b68134a6a300740e2534f84de092273dc5f91cf54d3670291530d0d1eb63d69150a69713ec2db859ca6930d842995347809a10321b1c36308194b06960910aa68b1d243799198a6870dbc9a0c1bd0a654cfe52880ef1aed4cf68a3828ea67717c42fa8be0a6730dbc206473585ba1cd299bc61d0d4e1e3c92a53358f1e1832824d04709d24122999c0ef266311b4997d165052539262fb8e48a65b05fc464532b814608440128124a65305e467553279496168452053258b4235a2724c61f0b423922991cbfd0b6e3012990c467263f177c1474e098c463822724c4f71c914be630e85ff1bf5248e4918612a5cf17fc3018b90973f188c30f8b9e9803187430f8c00a5bf2fdc2d08bfea483133c9204e9d8c0e3a72570c15d15c14b762148eeaa5b7157c97352d9817e4b7a96ac0b325b148ee030923a9db3014476c4ec1817a3b0202bc0bd00ad4aee21692f8a54f00e496a528780a24b72917c3952575486e0af922e9de3168490d4ecf8bfa17ba764c4211de139ce2af8ece8f3702dc3cd4dd1806e374224ec4ad093922be05b88ae8eaf09543ab4753817e1d4a1afc41906bd1d1e0b087468e7b095c39e4e6d806e4b6a735c4d5254d39862d08ec89cbf0b7c32e4e33895e38ca3bbc0c70eed1cee058873a9c23018c0338e6d1cd60194730926b1cbe4a1c73985e91c214c76313812b004e04a40558dcf02ca01ea98ac66b26294bc62a792f0828f010c0a3531b878a0cdc23a53198a8e1a0a98bc06300ca38126ffc8b31bfe20c2708c5470ab622a26ffc5f71bfe187c2cf88110d4a018403283af044606bc4004dff8c3e167c2d7889f1c2237fa98ac2f70cc14c4e012801903894c46006837e9bb7376c0ea530f8bda155a986c28d0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x14b2abac5350a5e13fc1ba53f5895e4fd28d8d1b10d2155ce1698dc4a5c31e3c9708b4499f333e425a84bb19e555c61e4807aaadf14040dd852ea6e34dc4108556d82a6053c06c820898b7316c677556ba13a079c7d85569815638d403d422183fe08829ffd3ff17aa12c45e25237843e48dc21b556784fa555aa9fc1af2a7d559610a830aaac7188c30f8caa992718843118c92aac30d7423a4c8baac2322c2588c72aac312b425b8c70aabf07f43d0555d8c7e054a8efc2dd28f942e685c91df20e555260379548aab712d456d55598c4e545aaabc2dd059549f610f807b24fa124a54aca9509762a5aaaac0a104e1554e16082b2aaa3048c252525d8c9a49740a7554f83fe0b22a55c0a3295548de8c69237042e02523cdc03b0f3552b62f6819b295955360b180dd0215552e0b291129bcf00946f35229829e054c035954101b248a4025807b2a930cdc01555478be24cdaaa2c3c909fe0cdc299527da31a49f2aa1c5930409550601480250c4e444c8ca80ab1ba7374c03d44958df61e1c24a82caa67717dc99d4ab7976a2adc0d78b409c9f181c7274c5b99620b6c62d553fa8fa1c2c343553d8992543c25283c5024644d2a9dc12109493cf62ff8f3d1c5954e60198ec0aa2f54c42f74c1faa2e307aa9bc03100b9546e0d7934ca49f546c7c3924f20d53d0e13e8f42aa6b06bc343553387220e747da5531850e54c23b6c0470ed954b615185eea57f17c495f551baa5a546aa98c2890055196e2ff865aaa5f0b040be4c1f98ce0b8c60f552d83e207947ca552b885e0e82a94cfbd2a4f432c0f590a8aa4b4814a91c2890bdd548613e9366aa3f32243438be2a39302248e44e098bee3822a8ec2dd0591546e84b924f1f4d546602580feaa2f0b7c16e8c148cdb133c336551581b617baa89c28905655426a84909703de3e9aa88c4d5191d543e26484a2a92b208c92a5491a92a12d4a48550d8c2e435aa85c07d029d4906056807d248154260f681f71f29541e5e7842f1781541616a807d04de09121f6c3ed0c992e9e5d3913789ee44daa81c5ff0c063162a1ac1b5286954060fe83ad0b35165e27b8596a9ff10a4a6a54fd8ac236e2a7dc56b0ada2af2a7cc5ff1b3153de2da87669aeb187430f8d74a9eb356c2588d2099ef0d3467b53d1836a4f42a79cb7d036a300aa6cd4d925c553c62578b669abb15bc5714d319a6212bc2588d229a63357425d8d3099ef0d2c67b54ef869215bc8ee4441888210ec05651f58be647d2a76c4b11a7150c6a1885128a0717bc118c503046153ae1ac8474a9d3177c24d53ef89ee16849f747ad8bfe1eb2968d2d10a254a2625a8ace9cc34a24730511b8b42446aa73c56d16094fbe2b693eea9cb0eb425354e38bda154aa70c70f0d354b4636792d0a9bf4fc43c7442b8b7e10aa3bec77d29991f8e3f18612a7e7180c9f9511b8c1a1f8e88d87e2a9bb459423554db869a0d2c67a54d9a6f23982a6bcac509622b72a6ac06f01594d869b08daaa71709ec9c553d9836a4f62a69c4b517bd5346087814c8edf01243b753d9a7b22c629b4c0ed0d0a44c43a19368a99f12d407692cca86f50dc2d285a116e1533627b8598a98306cca6051338c3e44caa4dc4b52935532e25a84ad1aad53260d888e6a98f06cc53454c586964b8aa61c47b1ab553069e391a10fc552fe23d8cc6a97b06d4a5dd2890fc53626310861f1b1152e6310861f1b2552de0e6854aa787006c01280fea3eb06d48fa4b4da7862d32a5ac14d029e52ce02180fea96309eca5054af81da4f72a56c52d009a06fa32dd1512222196aa55c0ab088d4be62f892f8a953109471a54a7962a2ecc1318a7ca94b10bc67e54a3808e0542a50c0ed22d345a48bf549fa40a14b2a4ec33f25c5526e2568d5aa9330da42985495a92a3582a4bc4b7096a2f12a4ac4bb1a75370630e861f1b81524e30f86a6a92312dc690548f8b6a1952a46c0ed22fd514e13d9130a7d313f42984d1ba7d2346a370c6e10e892f3630f944096df136435e444f889e45425a2cb450b56168c5ad4b459a3e16945a24b1396de2f34589511788a2445a6aac01b00520dd268dcd1b096e12b468c4d1b9a3612c46aa52e1a5c2514a7aac5d11ccd38362fd8f5499f333c425b8cf89b2b187c6ca4dfb9c1a1bcc14685d90ba637eaa45d43f28d717dca355489a8ae1a9aa43cd730b4a2d726acc6210c3e356299cc4d50b5a021499c548595d615c4682548389aa16b400e808506de4e7aa40d2e317d551fe13d86030535361625a84af1b0951f6131830a9e7301a403780a101523ce28a6c4af229951ee2568d5ca8f317fc301860118a551de2f886a6a8eb10a4a1c4be98c42187c5f4547394fa15c45e054718ace2ff2a37c5f112452f362d58bcca8db12dc2568bc6a26317dc8985397a72e38d2706c7991c1951ae309879126ce17643425469896e12b4611539fa73e102aa33c40b018e1132a32c36b28c70cdc1e254618bfe46daa2fd45f0b4616945a9545f96f616ac6a7545d9b7e16945bf545b8ba2127aa1fd43f0b4616945a75459885e340aa2bcd930b4a2d9aa2acdbd0b4a2df2a29d43f0b4634baa28c5a516514e3e2ef938ea1e3170c878544f835e0a32a26c5a516d54db62d6936ca71f4e3c23a544b987212c4612544983564822a23c19d037d5116087849e9b2b18743108d94a887) (ReplayFast.packedGroup 6 0x15a43ee45598fda3ca42ac80a70aba1fbc45688b1109a4a4c180886105ba005c01081df0ff607147cb81e91f111fbe79485591f56157429e88130ac62014053802125260c040ef88090fe21fbc7cb4813814e008445188a510964a4c180885f05ba077c7cb47f5815217222acc55d0fda1fd4053830501520ac42ac47f58fda22fc2ae87f5015247642ac47f58aba4a4c40988390fde212c3f887c1108215bc421848702fe21223f7c01700420714036806b05ba217c40d87ef0fe920e600b8021038a01b403588a510b2202441c87ef83661fba409c0170042071403680691ed23e8c7c4821910263e2405081f304ee3ea2409c0a104ee56ca3f7cf7b058a3e0a3f6c8bf0aba1994b1880a100d2005c0368021038a09dc11f88131f063e7c3f781f30fd958ce37c959eac630ad4794481380d201b411f88128ffb1ff4ad981ff0fe1204e40988b503fe214a7b2cf651f0608747cf555586f60eaa7d5c8bf00d2028400b806d004215747949293038a3e2c89d80691ed601b47d282192aaa1fb40f98faa9c6f16b471b562f8052009c145562d8b5a14b2b15c61f0b4612fc35354c18b425302a76cf0f048d3b2e2b58ecaa13318b46c3c56d213131fe63f84b3095e278a63fc9e5097a31fa1e5c625079528d651a84b91b0d507ea0f84b909663332a17c4b7097e279a6c0d42f29da36029a0c5af06e24d02b14c2472c4f031404640e584fe0394147562589721a9ab11c34d2431498e70596211e9d1cee931873a923f240c48f80ef119558861c98f3ea5431dac95085dd0a29587e2d39430ac3b02f405d8eec83ab062c0f381d4a85729e45f781b116211e4e026879306f15056a15941516d1586e2ee828cac3317ec2fc8586ac2f061cad8561587de031c2128448a15f16a4857561381020922388d1a70e2158461f9837aac1f0fe46f15593817a564a899c5a12265583651380ed1391582e076897aac1317ec2fc855eac0f09f40ff82ceac0b06cca4a54b78c1252da9ddc2db220e0c2c0fe93baac0712f48984b018bfa0b54580550d993612a28f2c0e3237142c62da91e4a15f06d4a18509baa1a43ea72dce5b26691e2e00d878aa13306cca18506d8b5e459a804c5af0a5d1a3617186030ace0a6c34692548537073414d4fada0123eb47c65009a01207ac0f3907ca01341b40f8909a801342bc858909900124022b00c6370c66090493e418589d20612affc04f0176092c10155fd8c8e19240a755fb832e377aa1ac5ff0b5250d2954c4d7255157e6323864b048957de0228e6eabeb374c19b807a9d973b2c77855f385c60a0416450678b5a14d27fac0d90949338e0ab815b02b2419a631c1391fe9306e6718c6305c6306a98cc42126314a6601a832907ae4a64af8c0b100bd57be0ac80c10ca557b632885c2abd757ac84490cb03ca42a2af5d5eb03e607a484b55eba0f207b483555e98cd6578eac18650a1fb0d2497450b38bea12f435350ada1fa42b429c90b2a1fb14f429d90fca047408c7f3501fa03e3f6a811c1332045407e099901e9feb04c47fa455f8abe578c58155e595ea29fc0da8a6a97f306bc0d88bf88abf57942af8af2abcf579c5c681af1649579e0d981b1160d157e2af8afaabcb159c2b68dacabc736cc2b18db8abc315bc6d955dfa3b202b2ae8c0332ba157760178074abb712c451855d985a6053aaebcefd041d575629493acaba7182c2c355d183e2016aae7d31d0239573612c8724ab9700bc02e55c9814602ac22446c7824a006436355c785020b2aae2cb1524962cda8a9d1530595570e026802b06ba4eb27f9c06500c63fca363c02706ed1a8636386a0ab8316bc29655bf89fa15d4297419f833e07721c0c00b070256f60068013066556ee0fa8f6ea5e34bc48b6853289d7108c20b84eaab73014414f5433897a5082a18d4330b9e50c2a19d4330c1956de25e936aa7e717dc9f953ad809a071a78fc5f31e3e173c2e693acaa4f12cc35353378be212fc99b49238be212fc4914e71809a5522396c3ef1ce11a6ea8495268cfb151c29d90e487732bfc103c5a3159108162d882728013164c128841d07a6002410b8007000a0edc10286dd0e5900261e982170b260944061841d001201e434d867d0e1e081c08983b8ab6b458c0f055b380da01a411f87ecab631064196837e8237033c0ab811aab5f131425255ad85ee0af2ad5c2d90ca156a605d805e8ceb079c33a4e6183663982ad3c3650b5e47c2ad2c4b526d5518613e9460ab4712dc35341cf839e152aad0c0ef2331567e13e82ca85370a0414d559d871e43eaacdc4d30ec5566625e846cab2f1bac311827d0bc21a9c255938e982f3e542a38fb48ceb00cc33a8c168d171a2c30655959dfa084296cc03725b1544604495108b2f16842cb54cd8b425332a02c67124214fee9fd9404a68716c49a152198b424862721c5ad1c854a9e05a92a69ba302cc6e8556f89861292aa8c4c92aa1558e2d7956e880f1874ab1422d874a08b2202c4070c8e10128f4c5471dea47a40eb5593873200d402e51cf8be6473aac8c26f0159563e33484f0ab1b12c4342558b8cd2130c278558999a61982ac3c0ef2495561607491b6ab070be405655818ae22bfaabfcdbd0b463542abec211048d55ee26b865ca69f01f49a7557980d201bc205546d8836125c1da4be5a8da2f92abbc4ff06ba)) (q (ReplayFast.packedGroup 6 0x193c182501fa30e009c1538983203e3f7c18792f325ba50e415f501f84a24b747f84f938afe157c7f74f778caa18f431f81530249230e90782768ea709547ee465383d656a2271c315085a3fa446184110865137e24584de84db056c1c983150842014c12b80650e4a1a3c271826d0a8e3f6c8b68fd900663ddc02f426d80ca095c2108053062a09b2271c053062a194c93a8f928703095caa14315817a3d720aacfe71f4a3f6c0b38fe304b205540b18fd700c60c547f580c11fda01447ae83930826080c35891f323d613a4055838109c51b8e1c587a887030e14764864f20410c567ae901f0172058c7eb80631fda3e947ed825907023fbc02881551c3238547f08fe7083e1c9437183151fbe07ac3a943158752572405580a3089a0c5413a85b109d9408629b85c91fe10e0605c8fcd1f4a3f6c0f781551fce14f41ca838104b2407e0b38fe29ff30fa42244fcd9fda107c7f34fad81763d727d5c0bb2ba13e9670c8e151f4a3f827d4c6b10e3d3e9615492389f47132c23a4f9f8a8e3f9a7afc0091f3e3f8c7d18f5f1fb93e7e127825d1f3d3e8e12582571f3f3f7c7f88f97819248ca6edc39503de14f46ed4f938a6e4a2a7bbd16d03c63ddc7ec4f5b9ed207d4360cfd91eb63f822b9c6c10ae53e461588fe284d33d747f385511fde02bc019839503ea017c34b8f910dce3f7c125821504d13e460648feb006614dc7608fe69f17464402f4f899fc2470c7ec4f85825e04927c1c159049e1c927c0c06504aa47ca7bdc24d04a63f7c8dd8fdc9eef079c7b7cfe105523f6a75cc3391d713dae1878fe0915b0954092926f115a3f5a7b4c0bd00bd3d9e06184389ecb0e4c7ae4f6385523f827b0c42107093d7e0cf82a51fc13ce603292c89c933d74061825b03d632961c9931898c710847f34c5b82ae55347eb4c538a8e0c9c2108386983f38f4acf4c1b846a1db2608c2d500fa054a576c5a90b4e2d4a539cc632041288660d8ca505b6314a4e1cc1b05be0b746084987983e316a4add10b189d23f666489ff01de2ed2478c84312b5231e46388f1134203b44cc48f181d203ac58748c791fa231c07788f891d71324a9d48c3918641441eb8fea91870f7c1e78fe89163190c31c85f90bfa13c424441898bf60622456d1fb0ead22ae026837a914b17e41608e2a8ebf011c2fd85fd0ebd228e02581008ebf0cdcb08473d88421cf42a3875e913306cc462488f8bf20b047254675865a19d2444c1b315d921ce92c843490e317e41608df090bf0cdc1bc4859909a422485481e71f79213642681ef03d23e1a426d06b03ea3e52425c8db144203b44e14847aa1254a2421d35d27c6272a420d4ad038120b60f481ef1f1d209e413882d02fe05d44c3482d956205cc4c7482791e223ac0bc88c48fb349843ec8f7903d640da070c0e102491f663ec81ed1edd1f467d6882d0fa2209c7d6882d0fa23e1241cca7314b62aca416cfad03e607d40f48f92904f07b47c0482187260e2c7e3481b86f200a49d64813803600a41bc480f89764ec2404c6230c3e213a401c0ef2c05002600488328f9f16b43e747f188a203ac23347d7a216452c8834319904e1f5c410882d076201bc034806b06321fc409c8ffa8fe301bc034806b063240923f5c0e91a791f3e268836b2af100263f8800910121fac3e747f180d201ac07181490fe11fae3e4888f00d201ac25584b309621fac43c95fd029211ccabc47cf8012202440186e90de61be43cc8e2d1186214c13e87cf10863d1469e47cf8f92223c3e787eb02260b2c0ba82d911722262404c7cf00d2007c00b806b01fe22040a480ed2b6e1faa401d24b10a51fee26783ca8fe31f3c07487ea8fdf188431188468fbb1f7443984ad10e11f7625884b711111f6e13e94a08fb307bc0fb90328f8f0bdc45c47c58be639223e0c5b122451a6e2ae839521ed002600480a1117e1fbc3e0869b04ee468a34dc8030d361fbc050827103ea07dc00b8021037e1fc415490788f83200c0fa81f70d361fbc050801700da0084035855d0c7e18643e087c504e206fc3f8905320e20a94162907a8f8b157431f861903de0b543e38017003e03e4034806b10361f6c3e280e90552407a3e3c7c70f6e016424087dc8f8f005c00f80f900d201ac3fd839502e612043e347c190120b5442087c102e61f62404c2a90fe11a6e34d87ef056d1fc60508017004209c40df87d08d37029c05480a12bbe1fbc2ae80a104ee1a6c40147ef8aba4a4c79447d183de07dc0fa90688ab347acad84009901200840ef88130ab201a400f801700d622fc0048487090a03fc455814910721f42004c0a90b8a00840ef8069003e005c0368009109257e426a84d1037e04043f787f1101d21262d6884a801300840ef80a90142112c455800910923e72425cf3906c255e2004c06d109601bc856806900d614ec29c800920ad212e425853b0a72424a425d0c10a7a4252424c53d1f99204e4098f2890870b54557483980d201ac7af92810ff5204e050855d04ee4a4c45f48099e5215642ae84fd1d9a155c45f80a90b8e15743328667054a19423f8c06900da01ac3f888130a7a3e947c588091eed204e034806d00d63e447c08f6f101308647af87d28ff73fe481147f19ed614f47b147ef80d201b47b287ef1ec208547b347ef842e08647c247ed89fa4fe23e8c7d10fca) (q (ReplayFast.packedGroup 6 0x10cc7f283cd2462138a000c005001a03247f58f5d1fce3fb4209815b000209647f0901f1fc500367f38fdf1f4a3f6c1268f5d03d6015c34791a723660034065815d03a6004c1c140cb81960012006c0570d1e3f7c7d28fdb049a3d741c98feb02ba00347f640579fbe3e947ed8fed049a3d740f5841f02b6000600280af1eba013c0ec815d1fd60e4c3c4800109c9003620f91a7000a02bc7ae804f070e00340ad8724800f00d41cc8f68800b3f9c003811f02aa4af40028feb1eba015c7d68fa51fb609340f5815d0ea60cbc7f88683071e3f947f791e91fd21094115415d8a8e0572003c419000e3fa20aec53d065e3fc2003c0051fd605548e8400580ae3e947ed8f5d03d6055400282271f4a3f6c0c8806508263d741c98057049a07ac7d6804f0f12104c7ae839300ae3e947ed824d03d609b40e886d123661a3c329800715c9015e7ef815d1fde386470a8193052e015a134c44904d211342d8846884570e947fc40578326055402b82279e1e3f7202bcfe706663d747f582271fd24a74390918904563f6c12991d700ae09b614a8c5a84573f9c1998f5d1fd6089c7f4929d0e363cbc0c9815d1fde055414c80ad1fe201ac12b859306be3f5c02b8115109d089e0c9815529a9064e7f3822b04ee09d4207833302ba3d743598fdb01720cd47f582271fe210a40c98fed1fd247ac0338ed91ed63f8a113cf5d04b60c540f38fd9044e09b47ee43359eba02e4207804f065e10947bd8ff11fda3fa40ad806706690c567ae83151949064e7ae832f0852064c7f546b384ea192c3238f630d2f067c8b78246845709d42078f5d009e047c0aa82130d2e192413b822b046e3f747ec8065031a3f8418781531fc602e40ac88ac8d2f09dc70c8e1511763f82272c3931ed10cce13b82751fce1b040ae83331fb6139429b85471fe23fb434b86b31f251a5e7f5841307120c54109815d1fde3d7428486971fb214a41138fe51fba0c9c0328f6b1fc64bac76c46c182ba0ccc7ed85371fde16147f385471fe21ace7b5939b0b851a5e0f3818b00663da40dc86b30d2d13961978f9f1fe10cce29b815d1fde45b478b83331fd62a7c13a82d1048e16bc1d48580866714dc78b8fdd06663fc47f38f5d04db09b47f6433383c6230c2e1415d82ba14dc199815d0a7a3f9a0eac1d500663e2a0aecf5d02ba07bc0fa86c11fb505763a38ff1001205540ae8fdb0ef202b20aec15d0e8e00242ae8f5d02aa02b42078fe729c625c47f584251ebe3fa47f684e522de3f6405c877e89cb3d74033839509ca02e48f749719eba0e54004811f1c32385418a877f1fb2065c75c8fe50d6200d493a86991ed105760ae833386663f6a3bfcf5d072a00cc2078dd682bb1d1c7f88f5d04b605747f384210ea51de612d8f5d081e05747f38753872a1a0a3a3c00902aa02b40aa80091f2e3fac7ae84291fd23f9c94e92750d321c848c4840f073a0c543a38fdb1eb63d7408f8e191c2a00d40198fe51fb245bc0cb82af1d711d1e7ae811f02aa4af46ed46b188260e2c3bc40059fce3f6c12683151c923fc42148fe91eca047c0aa8f5d2b621c8493a91890d324af400244e582c23e42199cf6303c50cbe7f78fe1023e055470c8e15065e1534198d52d02150cbe7f787611fc10a662a8921e852f0ea422482691fc2032454f88bb0b6209d2134c449099a11320ecc00b2b7a0e1a0c9d29d1fd1001602f800503a1047e7f381d91fe2047c00f8155032602b405787531fb603747eb806304d2151c2108157001649320ecc1d90326171a0ecc01f02aa064c05680af0ea63f6c02880dd1fae018c13480270c9e3fb40af8eeb1fd2106c24b82030d6213920c9c193023f1d4c7ed811f1fc63d740f58fe10efe3f7a0c9cfe7052e3fac3a98fdb02ba4e547ee840f00a203747eb806304d207647f884291fda3fa40af8f650325076620780dd1fae09a40ec429782ba4e547ee840f014a047c7f187531fb603747eb8269003e1e9c7f38ff103b33fb42a3815f1e71057605c8f5c823f03747eb80cd004a076419786b5023e10a41988fec823f0cbc35a81d9052e03747eb87531fb6037c0128e191c2a0ccc29b91291fce3fbc3a3829902ba09a40668027058a3ce408f84190916373c7f4474783de3d72199c5c503b10cc67f4921b058a0a62197c1d9052e03747eb815d0ea63f6c028806304d23f341014297803e05540578315015a109c7f541d981ba3f5c3a98fdb003e05547f881d9015e0c540568feb084a3f9c7f68fe9092e0a5a14cc2111fb90a5e77a8fa90e8d07667f880dd1fae05743a98fdb00a2018c1348e131c2e3e24631925123e646248f58fe70a8e3b241c3801306620cbc19981d905320a5c7f085e11eba1e341ca80590c1a3fbc30b89709f1314dc7f880dd1fae057416c87531fb6014406f82690032009470c8e150bde13f41088fdd03220b147c487570426318c79c81c31fb206c47f6865f0cae32827c4c06304d247ec631926e8ea73d8c01281dc84d3408401281dd204209a47f8825d1f2109a6012902104d2078470c8e1505623f8caca875284d309a42df9021004a08447ee825523823f8a134d021003e00940aa80ad04223f7412a8fe303be09a47c450219fb6094c9ca8fdc9ef7096c7f88155084e3dea80fc41502aa260c1538fd71fce0e4c80f8fe9092e56c438f86b109ca) (ReplayFast.packedGroup 6 0x1f0c49b8927095e044c22880ef08ce38c439f8749221e1d2c37c86b90de6127c24d84a12b3e386c7bd84dd05ca0f6401c80b301a51fae07487eb234a18b49b58c5c91fb27dc4fa89ff136a4e2446747eb8fd623f425e89371756317466480e928c123f630e933b0d0a451c97c88fc8fd7332c52a8943176e12f43f553a391c6232437e88cc923b247448684bd25f135ee64d956e91c32384b0680eb01d22f82470c95911c203bc48d4cdd99ba27fc0ba894091fb23f46334cb182fe2332603c5ff284123f647e924b1769295652a8c07196235ec3118f3698e731cc25c89e0a743188ca374383870625ea9b4c4b7097e28ea9aed14b22154d3e16d95c6a66712e4a375329a746300a979c179120d4bb60bf89b4a5b712d44df52c981d212f43a985df22614af60bf928aa53709f40d990249e6f12f40778f36a52335e425a8daaa517336c0b98a3aa5030b548ac52618b021862926ca1927ca3492922c9c7123205cc5d946fd8dfa559a91bcbef138205e45d84cd999b2252a919c173123948c60bc8b9aa45748749b5522982e6241290ed21d13c603b4466521d81de03a4494521b990a27b40778ba0a41736fc2d08db4a41331342d08c54a3df25ac2d08974a3d305946f54cd99a7605d450a49fb88f6161a12ac25904aa42424b2c9fb19b228e40b98964a3b3192c16a912ca393259c49f817911bd470e6d4932914a147060bf88de8e6b06ac39a51bba78227b28d7d235094546466b993e51495460e8b28290a2f7168c5ff47ad85ba1eb2070c16501c14576ae48124a2b329045fb8d69278236ca896cc9b0949258e520896319bd448e64d95aea23b4e845204fe197b6129a32ec2e30cb93e762d38fe085e3058417847f1895e1fc2302c6051f390cee19d92dc90430e4441042218b4a088287bc56d2c09430603295fea047009481150bb85a64d3a70dc4bd1c353b7e0f58ede876b10641da50b781923e7a371c4130dc542b6273874684e30324138509589a253aa849d1af246d41f6261883ca0f702c4ae55077805e57c2396c4250e59046e098811aa00b133480250718cd23862837c4c509453fce0308ff2a0d3058c8c150578c4a17a42ab85c2a0a7031cb0744958c461252116c199045941461c592eca0670b44abe50258b4252ea6fdc5f71bf5408e00c953ca04318dc914501f8b4a52f2809c6270bdd1df62d0877ca01f0a1ca1450058ce248aa7fcc04922b13fc610b95dc8eb3011c19b83f306ed0bc612e82f089c313843ac86ba9bef4a6c87049fb9bee05d40bf89fa9bef37dc49e4e5b896e0d3472d4fef8a1215fa14dc60905353fb62f896249fd7077c8b685010a5d3fa68ff916f256d1756307860d0baa482a0d4c1db03513f9e26683ca9fcb038ca684fe389fa390a7f0c4bb27e13f7e25d92f88ea717d43a94fdd81d61a2a7edc5fb25213f66087956e9faf15d49494fcd81de56627d6d2db067e4ecc3c795970f193ea66dc85b71b793e9626385ad077e0d6c2054f9f884e11327cec4fb0b6e152a7c9c1af03622fda67dc5f30bea33ea282c50504213e4606f828a92a711cc4a946d780ca1b5a553c04b154d3e2e6f393049f13012c239913f01fd3dee13e82909edf14942c048c389ea230a7b5c5f51c613da6301860e9ecb0b6432f4f6383663d727afc62305021e1a21ac41308691a8601d83510d4201da7aec5f70d4a18bc36786f31e713d6e2d481b50ed61bac79cd61b0a253bd62fb94ce9047208c7164ed9896a17dc9b44ec9821e581a75ed4db19fa0d246904e3b9c76567a65dc4b7197539ce1d484449cc31a1c14980e901da278a724c55103c538662df86549c2f0d848334e158cd60c723d8d15d0f621bec3a694e905952f6e251812a92a7012c9c88378922b01c410b90b89097212c4a980eb01de24524a9c95301d22f6a709c4bd266537ae17e8650878710941e14ddb883637aa6ebc14f008605326c2c52d09fe4e7a684d4591a5d32962149244801b00346528af18ad62bc2652d4fd1b6514560d985150525318e311942098b7388c2984ae586760f2254cc76b0dd648742894971836609f490449558bee4492416c82d216e423c0f38fd4905b20b47ce81f520dd245e1a68e6091870d34974436d86da4b5a456c5d522391e2627e857729311dfe2e885cd097a38c23bcc2d5029914568d085148e8f1d1ca7c4753897a03ac718474787aa360a392c027003a03e2376c0eb01da26fa360c6c101d603b44e346c1944a03a45ef46b38d06286c0748bd48d0703ac07689bc89c710941f78e34874b255448b411f823e404c8028215201d0e0e52880e918050c6e31d864906350d7e21f912c866b19c4169831c866717fc23a833f28050cbe13d9584862b12f4077925308d90a661d9828c852f16bc299426d8dda510a115c0bf22f5089e0ff95f283b33614a3d8d6283a7031c04541d18b6247220c9c5ed056505761f9943a82ab0b4c18f411f823e42ec10c907c823f087410b9076819718f4aae405782ca0522009c0c1153100366848e731a290016023954880033e947ed8fe70002469c002800d01923fac7ae839308263b24ad883851fe23fa429b93068003386470a80011fb6458c0ee8f6f00031cdc3478f5d000207bc0f38fef1fb23f84002800d01923fac05780a51eba047c0aa8e191c2a0cc47f3819d1fda0e4c2098ebd09d2)))) (q (q (ReplayFast.packedGroup 6 0x4ec1ec838905aa4434309915f02c205fc46d41618012157416a911d05aa191431b86492aee4adc27e81bd2a2e261209dc2d502760584170817908f205fc46842e189ba1acc09d816123b2034c16a93fb26d60b821ecd24b0de61e6488542e182f228920b0c6b309ba034c8ec82d505a2507c9b58cb508f2331a09dc6b30f6209f426e80d323b20b5416882130f860f64a0f8cb3199a27e442d84790226330c22887b51832492c37486f10e961be435b87191bde126c165813b08d6106c0b082e10166372a3dac2d101a61ec442e86b309ba1ed466b860104fa0b44965856715610f6635987b104fa13748ec83d91086044c3a391b690871acc26e80d323b20b54503847927f64dac50e43d98d6613743d8924b0dd21be413e80d305aa18fc165956705b2210c1ec86511479210e06991d91b050f6635984dd0f62492c37486f904fa0b2c16c95670de21adc3a587c30c46034c31f84b3226204ec038886708f2210c1ec8def0ca23592433c6511a0d210e35984dd0f62492c37486f904fa0b2c16c95670e96476416a863f08f2210c328924c9087192c32483611b0a323c2ae83ad28b64b2a3e1c6b30f6209f426e80d323b20b54168863f0f86335451b8d7d0226492c37486f90596559c16c86511b3d1f0e3e185a101a6368a3e1c6b30f6209f431184dd01a6476416a913127f611e450384b31a011ef62f892c28f63034c64b82d118ca0b5406981790f611bb62e992848d671acc06982d10dda4bcc48846ed81a62fc40ba86b385aa271a26ec7bd05aa034c35984dd0dda0b445d5817f12191ef616a80d30d66137437682d10f7a241c0bc88c88f7b1acc16a80d309ba1bb416880eb25d91bb65eb86ed1221137631b864b05a20b548ec80d30c16038c26e86b30f7a11e423a833f267a17c43e18bff177e4ca489947c38c9611d419f933d17fe48dc2f8856b22651ef623a95611ca60dc43e183190f791f0e5c589b102f22e0a3ded5311d9e1eee0838e228d670b4416a86b30b191eae2bb92b68d671acc07480ef0f5611e44ab47b79ae6168c69046b385aa1eac23c8a2501a61acc3db47b58aee1ed23dbc2d514751ace3d586b304fa13748ec82d508b612d407688d70f6e232c46287bd10961eec3c786130aba15b43da88d88f77116c30586eb0e821a1c97181b3067e1eea3dec4510ace1ef23ddc64923e24a023dac6450c6e1924ab191f109fa54923d9c571131d1eae3d5817f05aa1ecc3d586b304fa188c26e80e323b2192c31b88d71196234425687b511b21eec46a87c3109613f4462910d0ae21e3c9b3874103561fae971833f052d1f0e22885650f7b4afc46e47bb8f6e11d4ab08e5306e2234ca988e0d11b64fdc46e47b585aa23442b5889926cd1ece0bc87ab81a6259c06982d501d228ea359c2d5174224c407489ec89bb0b4416a84dd0d66034c3d587b19962279a3d5c2d105aa137435980d324620b4416a84dd0d66034c074817912551bf627d94b68d67277c5c980e9124d137616882d509ba16364fe8bb301d224fa26ec2db05023cea26dc5a3179d128642188f1145203a45f143a5994e168c63c4341804e0074080428398f2169c64f4177aac6527a0b4c0b12281034e27391d905aa084c23f847d08ee4cec06983a50c9e05dc4e384a10bfe4544141878f0f32235c46a88cd0f6a1ecc46893a30df61d0438686b925c603c413e82dd1046399408b8341017e05a2250ca3311c2289c35c89ee850717fc8a8878f0dd639841418c7f2456278a141c5ff22a21e64386878f0df61bac13e82dd24961bf43d68e650592196c07686b3022a05ec26d848d04a206343ef8495279e163436b4177874a034c23f847723b20b5410984a102e6243c4868905123612bc16e81130f62137426d85ff05ba1eec327891d22a2196c0bb878f0df6555c166828304ae162c36b44a182e6128447080ef243a1bf4089894e894312844ac94611251128625e936b12c224cc8bf827d02261cfc37c9556874b034c23b847d08fe476416a864b0c7e12841d28683097a03bc9b587ab0ca20b640b98961126645fc0898e3a8f5705cc4bf468382e6255a1d2cbdf097a1a0c470884301d61ef4328890f120a242416c8113074a1eac17d890326ba571a1d2c4510c42399c232914d0e7e1be4166858f07491eae1a3890b0ea711042784683a45248cc32882d90d0605cc48d46838d0605cc4874683a2fe044c39f87190df21e5c70f82ca89430b544e3847f05aa11dc8ec84a11452278c51386830d822352341c3d52349128627384a11466235c4f287470d064692250c4af094248ac4f744a18d72128447046b9a4a645fa250c4af02e34dac07688de82d30b2c1648115031a1eaa069c47708fe476416a82d101a605a44fb89f513fe26d446784af27cd05a623b863f02e205a49f28cc1126e332c62e80e905cb194413e811324960b648a9417188ee2eb45db8bab1726241c31084af08a2194408987f10ea60b6439f874b0df2127c166858f17fd05a623b847f0c7e334466488e119de319c8bf865102261cfc16c963281a70b4416a88fd0426034c5d68bab176a241c0758e7681a723f430e933b01a6334466488e118ce219c4a084af022611443f88e310e7e1d240b481710e961be435c86f3093e126cacf8e1b1ef6106c17283d92589034e47e864f0c3a4cec2ff87eb1272) (q (ReplayFast.packedGroup 6 0x13f4b16804d037e31747cfcc8d1f3d424e849807aa50b03d487c5281801215749028e230a590bee17d8650a4b3168c1d893c4a4a703bc7b5524d896e5082923cefd048148de2d395a2a467130c32641c3805200740e15231897e3472915c019011d32763118c9ca45312ec6af521d85a613240908dd79bae023caec46c797261b1cad751ed8bfa404a849c2ed212547662fe9516a37f46fc1d551c181a6091a8d8c24111b609128c1d62b151e286a227c5ff095a135c227516589764f9a8afcff908e9456625e92da8eff03ac3bf51418c16450423e8938a0af415c62e51418c1645042b6893915d611e456b8e8b223a23da8a0c60b127211f48a05153897a12bc516470b8d0e1c2c732507d894641f4a0283c1276945066ce860b17ee24e44b5911d08f235a2899c5bf0159447625a93e6a22312dc25a8d1ca21b0b7432d4cf18c3a187c6d84c9d8c3e327242fc60b22b1216e0e88e6b009a217a3edc7db10b633c2883c27b289143fe257845129ba492a87ec2d52117022426a814ea0330b8c37c95c7021e56ba80ac67102a93cf61408d14950b03bc965428198de405454282e305023cf2365c6cb28fd2a166858c6f202a2e1487b8a84a02b045c68b4cf3896233ca801c5fd2b353fee25c860e9f5b13d430085f11f593f360ff94cc8ed357b433046cd8ed21b34a664fa989a244e208bc11708f624e46858c6f1a2a184c3c786eb17824a7c55e4f7b892e1ada7b1cf631ef60f4c1e790149ef743541ef90189ec7406c87483d721ad3cee17b8f292b053cc6aa588b89cc30554ad683229cb7552c3284e3ba2265762718d1991c3f038c74a4e1b867e38169c793f29b970a3c5de84b717711f8e3f18bfe99ab0b5466a4057819637ac02b865084cf099c1204cffaa9a0532661d211015a031c6e24a0382ca1f1490883fd2bf9226684c8f628123031404847db897a12ec50142fd917223ac17e411799fa1f6c66184c7225a33fc3128cc318de045c33385f90f82342c6828b430b5212d465888991781369e9cd82f9241e3436aa8810a99ff11fc08b4cfb987e129a67cd4051f2e2efa661c117196233f467a8cc308fe34144a28ed917811f16ae49210822f045c68a45d38b6244e208bc11719f21f6c2638cfe822f31bc67e87db19f2131c6858cfb1962343468284b51b4e174c25284a31a22043c1d685a10f8a1e7c2da86f9022d369e49c8cfd0fb631bc6858cf91a1a341425a8cb10c1e16846884d85861607f412f92069a1b32d44378d0d184222e417d8d658882562a686d10b0f1e1bec7ec934e99ff483c6594cf999fa342c6588cff19f233d468a8ebd1986341e73385d1284133fe6588cf51a2a0f5466184bb284133de83895e899df16c49ce477189760d3450e85cf0ba21dc49744ced9f3a4cd266bc2d5011254440a883ad28891f6e67e8c6f1a062f043ed894499ab16c404482468597385417c95910645045e7b282ca822b045408b919e999b3e749b24cc985a20c8a661c5a71a151c761b8871d08e9024e0499203008611d2660ccff19ee3432659d54d094932c63118c6e8593194432a82d90b6a0b242ee859898bb076c2aa4c19a2ca4e321a8c32706a11a2e2e685d70d152efe33882d306452ede07691a4976b07946f24bad9f7613a47dc4b93898a11d25c1c41306fd2ac616d9565220d2a3e310958c85c309ec1704a5585aa02242d882488cdb0b542d7866c943b169c72d4a0782b6060a502c4732a3127fe8428547211527e602594a293ef560c70a482190423f44ace90fe93eb18043018a8e93df17b42f592390aad208695d88211f95279e637842f18f1277e8bf81ab265d26d63169330931f07844bfc501032e14ba4aed4152855253e0998131000124e649c8943a9f6342c4a0c57115e524e668a95e1160524de10a900292570bf49bf830492533f340779182924f0e2c481491d87be00ec1c583270d621c441a9491b80c2019c7fd490f96fe098c676490784c62df2482c41107a610cc92c807892070c9c029842123d923f652585a3142923c620b843891bb4c14451853291b701140e248d9896e504246bc11b2362016a469d3611b4523469b48a15097234ea467c4290789233605180ab08991ebe2fe87ae918b442c8889384913306d48c04867a7b22a0442ec1b103662c6242dc4bf09762812421c6c111be03bc48c4783882e1e0a3d9c7b302911f0e0a481530992552a02dc0310172043402d47b584e643223d9d24720d11ec6032824b23e51d2e064844c8e8f3ea46e146b7876a3cc4ad846b38b52169c5a7456183561a1a26ec56109ea43f224fd16522fd0f660fe82cc82c317cc89940d385a204ec069849f19d5034e3d886b302c20f6406982d1093e137407794be89bb336c35c817508f624da24fc16101a605e40b9896687b347641688ccf02c205cc06991d902c205e44ae416181a60b5451d82d505a247044fe413b82c204ec35987b109ba46e42b882d115690b8630192ca82c31acc3d8827d0c46137406991d90c7e492c374874b0df205840bc82e126ee4b2c2e887470966044c89882cb1c0a127c16c858f0ca2369a170c13b02c205e4069857115d5058635984dd0f62492c37987990276034c8ec82d502c24fec886936b1315058635984dd0f62492c37987990276034c16a81610f66184a0b0c6b309ba1ec492586f30f32) (ReplayFast.packedGroup 6 0x12c450849cf896634a24a1cc95096e31d2295c94309fa14ac2ae94731bd6049c27e90090356273a6f5c55d201206ac093857122922a42295c52b19fa14ac2b88ad69a0f17ec2d68fe692533cc40908dea8a5751cc4a1852b1a0e049c6108b43125206bc8a44d078a5651cc2b889431253049c2ae8d07125212d425d8bc307aa45443c787990df61c34548914903564adc2d68cbd169e2ac463c4bc39b46336c6228b6b0fae325a494ce671786180c62a8b290b4a24a46fd4e678c46187c6534d07824e1574a818407178618b46839149284606ac23192b70b5a4f62683c12715212f0e8a8878f0e821bac27e94210b3e14b495b833f03564c32295c52b178214ac5a1812718424524501c1af157924a60d58d07067e4fa2295c52b28e5174602395728a5714ac4a184fd024e157449481ab22924fc462a8b290c3e169497685d107aa399c25a8c44925324a4169852b0cd6250c09380090aba4fa495b833f0b3e16b4962907107aa45443c78741177612ec614942301c619445018cc297772c7468349299286049c2ae8928970b22e48029582925324a45ff8b8f138e2c5430f91b6925313f449481ab256e167c5c24929a2924fc44948b958c3e31525c2d2b70b5a4f549f389251617180ca2094230c3e03bc52547db9a2216945a14763824e3082295d3e30356250c27e85fb024e15749fb8b0b0fb64f6c5ff8bc3170a16947ef833f0a564fd45dd862709921d8c5f891e317293f7eb168fdf17714f6e0d59253824e273e8a48c208fb7049c0d5855d0fb60cfca398cb112511f6eb16943f0fb6273c97c8bc2939f32c42f8862f0de645244e780ef27b6494a9fbc1272a0615c49f181ab14fa4bb6976914912494fc619f83472c5a30a48a48bce925324a48a485df18aa2ca44ed85a5097a494a9f1c9430aba049c95b85ad0b3e4fa419f93d9880e540c683915109761e3c6148d53169e352c37d822718f124a68a4892913b54f5625e84bb14292c762eb846496172c748a48b0aa5ff12f49ea51b78b4a12f476347d783fe1f5a407c27b0c06187c9f291b71482038c74a8d4125fe203a979c60304f603b48db52c388be4fca8a5d14b044d4a06311861f166946be8d78766a4cb0b547ed520586b658b28acd51501f5450656b85671add10f6ac882d1063d0c4626d8bfe827701140248152824f450421e8625024e0c4409d8ef8862317ec00484fd2a460c4288ed159137612e45eb41278276049c77cd47114f9049e88e813b087a18948a085fb0c1600242ae84fd26da11f4a918ecd23fe16fc0ed920527d247c41d5863b0c8e19242d795f71df2112c940926501460f14ab684a30582049c53989c6a23b51cc09dc13b08f204ec23e92c325e6447456b93cfa7ce23da961c13b087a18948a085fb0012157427e936d08fa548c8ff81db240a4fa48f883ab03564a042cf8647276a128c96153c59b6e168c6a353c1896e12b4697523581ea03dc62d506d894648d432a413b8aca10f431291410bf6002427e952302760c4695d84fd0aba4fa4296906d06214ece1b5962c8277002421e914127824ecc07695a526d6521425d86690f8e0bec1ea8bb7027631e29e0cad70ae233f29d9c8f70ae2251209dc6690bf616b47f384410276484416b53ad8c3e560465853a3974230148868bb2a71317ec80985012a794da626787638ce21d8a9b2c5af08d14ba64b384b512ad44264ba85a512012bf65e78bff07622faa21ecafd08ee10f26ddc4bb1a5d10f68848567087a35bc6dd85ff0ace2ff44b78bb7194510f6884857115fa450497485af26ca15c457e9141087a33f44a28d17168603b4a0e52e9a21245042b88afd25d24d9621e8bc0a5d345042ae84fd221215c457e9365087b15749748ecd087a171a9b2ccfd128a345c07685ff282e14ba976c0ed27494426884856508fa2bf2884d2ed03564422976d1410012157495b93e90c664bb43c483572a6238329b0cac1097e262a997c4bb13114bb68a0855d256e16b42cf947315922c1456b84bb279d3176014928082ef16bc0bb4afd98ba159423c8afca21329f4582882315452bf662e911d18ba2bfc2b2914115fa0d84103932f18ba4bcc0d592ec95fb317457f861f265e06ac97991410012157457e852d22124d760de87baa65f45042ae8c5d0aca4bcc004840715fa14bc29a850125b52bf62cf932f15f94a06013801d22ce16bc940532f8ace4be46dd53298c0236ea57ed2f92842180457e52f3a60a159c6b784b51b4144269799108a23b159c4b78bfd1ade44746d0530595d612d456b52f38ace328c5fe88231b7544269769057a21229a2687cdb70b4a2dda2b2c565157a159c68745658ae2159457d4dbf9b7e168c6a94c5da28231749749056a5db37ec97c8a80a5d300242ae91ff03b60eac96dc1072409415e82b9141258a157427e9009037a00242d795772ac6457e083802aa0af450427e85fb0012157496d8de722ce4b14188852b009a570ca8b897f20ad0c462fd80090aba14b4319864722bd0c361868310a5b7450427e80090aba14bc9f48633258a4aee1ae92baa58b182c24452c39a3637ea95dc4fd06e2476262ed1410c1615749618c5d2576157427e85af0a5a11141b5848898bb15748a092c318ba4aee9b6844b191a3b3277ccef924ce4aea961c4271d994aee77c832298bb157422285ad256e))) (q (ReplayFast.packedGroup 6 0x2ec2584d2b914b7296c41c81b1161131466098c5118b20b7476953f9924a304c61a80ed23714fce4ba919b14954e16a058f689087210c36089568b1b2ecc2c69198a69f187c301852b17864fe4a16817f2211393e5ef8e4f1af1319669a938518092cfe49f8bb3176e319249dc5a5167d1a062d18cbc8cff14ac301860d0f1e1bac5fb938b12d5165e2d0910b0f1a187c301827b08ba4ec2248c52b0c0618343c786eb12764e2c5d8448f8fae05fc5b444598c3e14ac7b486030c1a1e3437a878f0ef61bec375876b24324ae422c8b0f259e2e6222cd3c901a10cae47f92cf125903460208e5d09ee187c301827b233206b49f995b906560344340867f0dba116424784910b2e37cc9a7825724bd51c61c78fbca237168488d54618b5612ec1a38bbaa8b7168c4a554598b4630a288dd11b09ee500c9e6c1ab067e13e2996c4b71ed14b0e9e6932c8b731694b12450b9ed212ac28541cf89f616e40e74a0da5862832a24c9fd02fe28ea702c975065e292a285d149067e142c702544585a2542a478c0c311e13fc60588ff0915b173445641858182061271bd2051c6d50f62bb91fea047009c81150218c6a408217dc66905f5481627f92049237018c48d4e6382ae072473154338bee565a8bcc04f22f125c62b68970a85b12d4307478384a21e0a7f4c5751fd122b631488ac865f180c197491584be24527c1c0bf1f05004e0ad801283ab079c0ea542b873a588298cc25b26314f4e2fb93d2830b056c0c251818c46460227cccd52a0254421a1c34309f21442a14c2db16694cb699689be9c37184c3c786eb0ed6187c27b8e1b2431248649080e913b12f1e2598bc69967131c6595423803a021c025939e8d1714aca37868b1ab1040e83783c50156040cad7541f8a5652e4a0ecd1b28dd34e669c946e81c30384ab7541780960deaa0ad4b928dd1b1e05586c693ef16fc4fb54118fba51ba2f0c33f243111762f884f7280611742f05401988a12d461a53fb92be12b44b353f9998e30d46b98b5d0fae32127eec6271e56140a51ecd6d096a367a4bcc5d70c3e35d45278fdd12f128d651a84ad096628f29fbc40728dd10162268404a7ab01fc9724a2d895a12e45164c2d985a12f425789d4985b30b425989d2a78330c425a8c409647266c25c8b229abf532c6af532f93d612f46414d398a56188c2e685d70c3e27ac6418fdd125d28be69c8a2f0962284a69cc4b3097e34b251cd43d147212fc69c4e418c46187c9408e4113d601cc63b5323899e55cc06c95d8a5d318cc2f7480f9b5e35a44078bf68eff17c43bf9432a43b12d45734dbb81464872679c4af1b7514ae295847919e53b365e692e9096a3b325e6d32323de25d45e68918a64717c488592f30f1e2ffc96f9492a34b108c04f4ef98cd24842766d2f317e1048e091956e9a6b4c8c5ff4cf38c1633cc694923127aa4bcc7454cf3824e14ac2ae8d3526da4694a488d25265e399ca108e67024e15742f885cf0c0631545948c1319e63b3274fc2351d3d34d68a08d3527824bcc77c53f1896630f29f1ce670d4d4f662cf87af26014f5647b856d12d534a66b4856d15ad273e69484bf139d4f064b7856711ed4eb669785a31b254d863799442a65f4db4692943ea61b571c5ce52ff9b46168c69d52ed81c62e4a68cc4b31a314b0e2568a0e978b2f144dd84bb13712f1625e84bf1789288e9618a230976284a961c4bd097e347a624d3d5189126464c884bf158d4a1661384bf13b134d60938d351521494e25f8a40a463049c626856d1521110e2218cf69257109c495522faa9a12a2914c63d0ed146be8d78a25097235828d7c4b5097a28ea8d2c47d0a5544462e287669f9309ec3ed4f4d971e4f944ed4d358ace3142692d5630fd9347613d8c129893348425f8a249443059c32849ef8c06180462449c3938628822f3c5e713dd3436311861f154131d6a008d1d0962355a619cc81097631d2508ca11186532de9428e22988744449148d34986748c450f4c2f96a612dc5b64bd7a92e2f5c25d8bc8984b310c25a8c32958b23ac68649d793ae12e425f8c2494332b1451484bb14312b1625e84bf1a4927ce65b84bd097627ca4c4d2ff185e12e44e948d991b22b1425c8988942312f425d8a109aff16946d849d793a212dc4eb4a39a87a28e2680d361097a4cba295c52b0ac933ce2da8f4c977312c425b8d7e9283130c8d747db897a03bc9ee4763a5864b022b8c27b100514ae2958571024e182c2ae8f3d09fa40240d5925328e514ae8d285710c16049c3b1855d0a563cf44a087db1772189c3058f3d128213f42fe8ecf2c5e408c1459163261d2ee69e08cf31a0126de67a84bf14111d8e2ae852b0ae2049c3058f3d12821f6c3b18bb9097e26da3b1c5710a561f6c3b1855d024e182c79e89411f9228223edc7630ae22f042b88cb10fb651023b1c5710ec546de2d887aea34b11dc2955151a2a2576c50a5151897e12cc6974fe797fe2c545d987d7174115c629584770ae13f7e1ea95029d9346948a880e30f1e053437d8ec881c3038445c4fc98c0612fc197894a928313f49d945718ae214ac093855d128213f49d98a9115fe4eb4a428ac928e6180c103942c9f8712dca204f3197fe2c545d08227180925062b589408d371a6c9178fc3072e3f226f5d5331f720e548704c23897e12cc6114d29945a) (q (ReplayFast.packedGroup 6 0x2d1a4f2cab3097e12c44f24ab398e212cc4f04aab85f6130c3b38cfb08520f14ab78aa9804e04924decaa9137a12bc4dd4aa9897a12cc5ea498d939612f45f1498b931a12bc4c54a1fa2a6355c2598a1e941f12cc2588a0e95173ad41189516950b565466a4a7b8c5a34fc1d6950e8263559c098924a94e3276c61a93e5171d27560d78a8a93a3308c4e884b113a9299e61b84bd13b928de25e89d8933742bc4cd4a1d8c3e5164a3749b9a8d2512a4b1c5a10b46309a49ec99301de2b52494c06d00d23f02488c6231ed1176e2ed846a8b73038c2dc490d868e32c2485c06d00d2091a47ad613015923be37b858b2be5239e27b9403279a4ae23f6c5770fd9232627d85b7296d23162d19182905f09ec54247298e52588a407c4b70c1d1fee33489288fd7357ca6584af1af91f763e487dc8eff35f42598a368da7182c2c246818b4a2c5233fc9b9096226f2308cb99096a2e6a2dec9c709662faa2dcc33f1725163607085ee8a17187c2dc44918c3e17c49d7448f8b5a4ad483342658c06187c30741e58b462a3a04fc09f18aa027c132893d11ea14ac301860d0f1a1bd43c786eb125e0b6c0f28bfe84cb099404f852b0c0618343c786eb27e62ffa132c48f04ca14ac301860d0f321c343c686f50f1e1bec375809f17fe4f1c295849103ca510ca14449194ce2ac4550448f813e2ffc29586030c1a1e3c375809f271635cc29586030c1a1e3c375848e84cb027c67240d183664f1a04fc09f124a034404f852b183a2a445c78b290c261e543698263035e07ec086935881a30994068809f02e6276a068c09f0a5603449fc8b8e81a303442d785fb0a560994309878d221e1e3c37582d5013e12443fd8b8f0a16168c2c6450b81a217ec2d782d50ff614ac13286130f1a443c3c786eb013e142c2c6cc291826314434381ab1fc5142e1e6852b0c261e4404f85f1151e30f481188eb021512460bf8c4481a314ac04f8a91171e03446264265813e3072068c4f70b4206cc968409f84ca027c068852b0c0618343c786eb0be2237cb15894b0922255cad08918892324648cc83cb81c6394a195c4fd1d9d099604f852b0c0618343c786eb0b1a099423b8843233205cc4e342658c0618343c786eb257a163204fc09f01a214ac301860d0f1e1bac47b82651202510c48c4265927e23dc2fd86030c1a1e3437a878f0dd60b542d78265099e0f2c4be82df1232079630193c70d120794a3f426592ce187c48c8e311296168c7e1409f865614ac301860d0f1e1bac04f8fe727162b5ca218b5c813f1244285832b01a214ac301860d0f1e1bac33f85fb099e0b542d783cb09ce14ac301860d0f1a1bd488787950da61e3c3a687410dd61dfc6328bdf106220bc60284fd1cbe231421185bd0d022f0402c87eb04ca18440b5809e8c2312bc228861125c6038c19f834719ae2f3a3f5c1fb02f605ac0d587eb013d1dfe9c58e4e8cff2b5c9c58a7c89230cac248450b8cfe142c33f8bb28d0315dc692467f865614ac301860d0f1e1bac30f849127164d3c71887b729224ec2248c603167e331a195c4770655123e8cc80e3091d0cae19584910a1705fc5f844918a56180c306878f0dd64664071848f02fe2f0a247c4d305aa33fa195c47709a6034429586030c1a1e3c3758bb306561a048cc836b01c611d2195cbb319b6034429586030c1a1e3c375861f2882466425b80e31ca632f2068c32b01a214ac4b586030c1a1e3c3758a4123362fda195c0d10a56180c306878f0dd61dac30f85a125720cac2478ed3119242cc486448f865614ac06886030c1a1e3c375876b25723b4c2d0861f17be1dfc4e344598752161a068c32b01a219fc6b440d18a56180c306878f0ed64ae42d080d10362361c195860d0f1e1dec58a8bcd17bd0cae23b832a81a31164195852b0c0618343c786fb0dd611dc0688a7b091d0346301860d0f1e1dec3b59219257216843c686f50df61bac30f80d128e5116666f852b0656180c306878f0ed6486419f92b9035613dc2d0877b0dd62c2427c845903662ea47ce8ba708f22eaa22cc6030c1a1e3c3b58aab09062aa2195c52b065611644b188270b42361c96144598c0618343c786eb0b190cae30582bf0a56116419582810b0e2874305852b0912134c53844598a56180c306878f0ef6187c8f784591ed225ac9f78d8711f2361c88d8911096e242a22cc6030c1a1e3c375876b0c3e23cc47392190b2e142c477432b892214ac301860d0f1e1dac30f8ab308f2203ca1b832b1ed24ae422c84b512b9203e766880f17be4c946c34bcd99da446c5e74ab388f22aca53dc6030c1a1e3c3bd86eb1c62446c53d4ab3a60a2f3456b4a7195e6386c53e44918a56182c15f8a71127e12441408587143b01647de449188f214ac301860d0f1e1dac3758b090ef628742488cc494e3180c306878f0ed61bac584877b1566287688d8a1c891f123c538938b14be4b3c54b4a7194ae4b3c53848e99ca6390c3ebc0f701ea388a247c8e90fae2392195c52b0c0618343c786fb0656123c0bf8c94a8f739acaa481d0a8e729dc6768a749da706cc2cb88ef2336262a068d3b12792165c0684baf8c3e51ba556c0592a55287627b85a10c062e9c23c8aab026a2ebc5d48a1d17552aae5568ced15552e9e27b85a1155204d45d38ba895532aac89b8aa896132c245598b3d2886) (ReplayFast.packedGroup 6 0x2ffc26d8307025e14ac301860d0f2e1c8c3ca87050db21e3c393821317e230147af84b709fa569c14b8bc1067e32ec21783a107ce136402c80550d7949369268bcea9030d949f4524d8c0652045ff84db17fe187c9268bf0a903099404f860b057a2efc990cc0b2809445ea408bde9ebf30144648bfc9c0b16bc16985fb26d243d4aa28afd013529c62958a709617562c60582bd177d29c65ff84db0c3e180c5e78bdf0976183a4ebd1171fca45fa417c2e32af51bf60778443a4264c8430643e58bae51ba132c9d714e2275c624852b07ca35cc3db826487cb180c29583e50c1a1e3c37588fd2b420c421f2c60313ae31242958b0b179e0f945e0860d068e1e3c3a0884308d90f965858bff105e180c04f852b0bf617c41f282d10b5e43d43d58beb17fa114427d860d1ebe1e3a1f2cb0b14fa2ffc04f89d7189220bc70286030a56551c602860d0f2a1c141f28bfd29ee1bf21f2d3e908860cfc1f24b0b93ae31245854e059c0a292a417c9d70a5652143708603105d5216301852b149628ec30f942ca85303bc3de4e058a5609925cccf47173128765ae95a11359275e23b852b1c0a275c50e8c549c0b180ca428e050c3e50a4468c8d128dd5216a05947397fe187c26d946ea7d315dc9f4547185b20a72a34c47717e1512e5cf946e82071c94081542f8cfe51baa14d4590b4609ec50a958512954fe66228c97203236aa9f9c9c727e32fc49e6c17512311b865ff8bdf17e22e3c30f90d287cb2f3c5f583e50dc24b8a7afcf5f17410f96a1f8b1515fa0f929d7c5f10d4e551c30f8d4e8e771cec0b452f584b64bd2567cacf275d4ec60d79412a75f34045dd8cc4968b17c49d78b451a422a3c6ad53afa5c634bc681946116cd11962328b452a8e35e258ecb1d0d4d487e58a89ad1652466c48042679e2e099a6b8c2111a852d565aa8cc69a5b147490f8e2296cb35c46968b4525c62d1c2d18b648a63161429850f58ce243d258fd45118a9298e2d385a9163d1ace3598a62a39f17fc30e92550c1e1e3c53191cf0b4e2972531ca630b562b1a840d56b210131cea178c72a6b34d6459b53a98c4a44a49cfc69b0756045a9cbcb6b096a2d72483c9071605487e053806d014202a490f93969cbf397c57f5397801201a49cb513b80da01a4050913aa72f047c3e895b2a70314ac69c4cd1a86e51ba4b0c4a51fc2049405583c4929b25841d8894c9597109c3304a6b932e2b2c0398a6a920f241c67546cd8d9a4ae265fccbf19ce0ec4668536386b6123a5b1c19d16c53b161968ec507693a7e0228e9e95872b0ca6b535fa87e14aca5c8d1b0c1d4d662d58c78a59f4b3c579534f861e1da2992c6550b8a10a4a864443a37a110cac5531b8b4e348297ec5a718514b3e2d38ac8959f29a42d58ac8958712b425b8ac29317262c25984bd159d443605581249a5b2d142d585a525c634b26f5cdeb16f928b648085ab12951dfe516877e9a4736f42d08db299834394a3890da9953348c66047758be61dd23c5c6230c3e32a219cc78b0672141a0b0c34d02c104a609481650ca137ae2d58d509b234b8c69041d39bd62512045d39f0086074c0458403014a4e026b8c5f10c1e1834462ca2325fa1e3c3c888c49a8b50fca3744e580661392576d3bf28dd29265768d4492e7049ca3747f18be2551c342860f0e8618046c889731ae21fc45244b559af2454c8868c849347268c25e84b316a94b0e9f889daa57b327c2d48b36a56b30c425d8c26a55f31e425d8c849347268425789a2992b12d464a526d992e12d46425233a936360c2578d608457108c11551f98b4e18ba6a2cd450b562dd28f0c60d0f1e473c5bf5183a752102a363d43b0d8e4c6a469d153096a234a8a9cd7926be35ca88dc62724d935ae05285c89a8758a41204d239a4635ac1a3834b1a85348e1a4834b1a45440640a81ff10a943d631392329a4f12e469343c191d60f04a87423fab2a08fa436c06f00d23d8c4364cf38c6a189c319807b2bea33ca769c5871da51016034806f014202a420250e78a8a1d2a65bd101196e3f52869c60328593f9e2e18c1d21e935f62c38d7c9f8708c42ad4fc1a32e40527cec15703920472769c93907a13b369cb80270791238e17188e28ecf1d9c21391109cbf16845794e4f804e0de2718c4d309aa0dca70dd5832b1137de22283969bd737ac4b343c1878202b269fcd3f1f29307660e8d109bd710bc4a54d7d872e3cf26afc4cb08d1355e6ab853b0a7a439a6abd0a10a7242aa69fd0a10726429269bc4450d3534ae02583789a4b0dcc5e6481b8a52206a68cd06b200e08648484cfba18e43141c78fa699e7103471a4cd7919a0c12662d54715b5208627684410b650006018802f00011a6e34d8820996f0e4c8824bb98b2a15041c58542872f2ee465b839d072e3eca65bcfbd0732436a628cdeb18a12f366fb8bcd255e3ee2632c36b08891ebe2d687ae98a33ef4877839321c930de8f08b76984715d48fc4c1da6c6345a5eac42f1aa12f36869838b1f652f1e87390ab0a7a43d25e1d0871f72079c8524bb9a1de3ee41cd90d697570c8c18e92b306092ea631384c91fb52e9e67994f4967f388c8ec4b0986e203dc5c94ab38f9e0dac65b4a2b977234ac2568d36941712dc25884bf145523164628d19141519fe33f84bf178d267e4cf84bf0962268a4cfc99f0966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c51586251e4a2b7c95d93990c8e184c3c786eb08ee4eac23a827901c60a3c9f94adf95be4b1246ed51511b92b7e02a87c7145750fc295840711a211dc203943f0a561742048c5210c1602442d782d104de4e642c28de31455024602a9165012214ac8ae409188ee182c04885af05a22e542c28a2ba6e2091a4cfc5330a6a4bc40c94091a87e1484048852b0c16161472085d1989251ba290c0550bf6148427e899f05a617442d7824104920a5c8d1808316ca0d74935953123da50ec51584450a6e3b3c10f8493013612642ca80671f3a10449244a2b89a6357c1088f892a821de22e8c99f05a6182c56f85d1273218ec19145d180aa14844cf85d1145614ac6c08aec95bf267c02a85210ba228ac305852b1b022bb49cc86330c760b4c56f4d81a87e3812576c37106ba13f4a9891ed287649f495d4a2b89a60b4c27e85fb177e405415092e915d917464cf860b00aa14842e89399091218cc5df8a2b202917464cf85fb00aa4b1489f85d0933f015429084fd133e16bc168824104920a5c8d18de3008e02945b2835d28ca54c4767807b232e45aa5b2cd550421267e5b280550a4213f46c08625133e50fc295860b0c261e3c3758e0525764e64696864729723b3c23a827901c60a3ca174e058f922024a084d818a56101c5b2943f11a134b60818b9296cb11dc4cf4aed8ce217ec32690f52a8a49f24cfc055241e50fc295840715da2d94338899f0c920c8a5b2c0550c162d943e3848896cb50fc5b293bf27012d9602a85210ce2267c319864915bf0c7c515c2a11c1906a614381a8933f19c429084fd080e50fc2958533067e44fc7028b6514324e02290c60b15be0b4c29085af133d148602a91650a411fc66c08d3326aa28aa290cadf0c1601543f88e3b080e0b4ca1f84d30a5617c430985850f1e1e4435387dd22ee0dc4290852f1a5a408c6c08be51a66322c5a385ff1d911486319835d06e214848ec4e3b85a6134c3388bbf231e405415085851ebe38ec8bbd23521f138ee31985fb0a4217ba56fc60b15be015471d91658cd60bdc3b44e3b8a5638ec8aed43f080e23427afc5fb0a5e17a43264e3b88ee1fc26a2d54500f52e562c29399008e55d256fc5af05a2267e12085852ac608423f8d2c500aa1fc45df82a72029258626793231c751fc6305805512c2267ca5c85fb0c6616bcaeb85850c8e167c33887c70fe24c2427847f18a56047c3f8499f92c2191c89647f1933e1fc24b0c9610da614d24b0c0550bf644fc4b085d185a6133c5df9015296a0a84a8c91950ba22b7a4b0cd5512c216bc168821104812586901913f1aaa19c402a852b12c2191c2928b95041e047c4cf87c71b2a3512702c4c31729258602a87c7227e182c2c29575003a25846ca92031aaa0cfc295820f16ca047c5bf4961898625825b2c5ff24aa1e3c3a08b649a130bdc70a4b95aade457427849b9ab4629d21d0cb9f16262fc4ad18bce84cb29e4a168a7680ab01545a4852b07422e5413289b928dd09965628264977726e43534bab8cd6400a5b0c4b72a8d0e8623b83a09693516462a43a180aa30d45c78c2922ca249202ac05507422d84301852b29722d225b0cb6104ca027c1d084c90bf616bc89c84070a56180c02a8b4996160ee43074b47969212dc2568b4696c30e8402a852b0c0650fc686860f16172bac25b8ac893af16acaa3482f8f1e1d0488b43a184ca133c301852b0bf618343c686f5074216bc417809f2a8a11a403d82d91c0a09ec14e482f93ae0e86132809f0a56180c306878f0dd6015453e8aff28320b4c37d84cf029a043c5349607154507965898bcf17be12ec5dd40559a122d84132809f0742134c02a852b0bf62eac2d791390a56180c306878d221e1e4426981e5161634bc6a9882f18f1364626982970fae11d20f2c5f11b46360c0f28d3a9a130e841328b61013e134c02a852b0bf62eac2d791390c0618343c684d327f22c2c6a9901918f12c2e301860d0f1e1bec25b8b0a9757180c306879127622dbe940943f0be22dac8bb8b4e96c311dc1d04b4996c22a3c5a443e79c3257a21d0c265013e0e842d785fb00aa2eacaa2852b0c0618343c686f5242a4da43c78741060e09ec09783e70cd62dbc19f829709fa51c43b44b6fa49a507a1f3d4b90a56180c306878f0b5e084c13d85f107ce0cfc14b84f309fa34243c343e78a56180c306878f0e820f9c5b74d098a56180c30687950e0a34242288d7924ae3482684cd991b2623246c74b6f9b2234ba1f3c52b0c0618343c787411ebe493468d87970e461e54382872724ae4a3c23692e301e2360c6c988c91b1e1eac6818d0919762dbc1f352578a56180c30687950e0a35cc6b08d5b1192113c6b787ab294949363db92e32759485603d82d928fe05f490a9257043d3d7e6cc92e31af136fe2d785011c46020c8194bab80aa09941d084c913ae17ec2d7809f2272524429586030c1a1e3c37d8b0b880e180c78d944101c61de408783a50e6636fa4ebc2650992189c2d785fb08d2027a1d0c9d70742180c9af43a193ae09941d0809e93af015429593b113ae50fc301852b250229c65ae942d16d5275e3058265013e2c2c04f86bd8ce20b4c30584d9857a2eaa1d0c4cf05a60154301852b0c1a4ec43c787410e9a2de45a78b5d13ae2d9a02acbcf04ca29c426985fb013e49342d791391c0a) (ReplayFast.packedGroup 6 0x23ac182409197fe06cc57c408385a6446a02ac60b00aa020c1d0809103ca13f49a0829706ba44eca98952f065507961d084fd01220a5c2d787ab0106034c6aa957d008e2d9413b8d4282e30b545d44091812214aca1f8171297207921f2cbcd10d905c61f283a10122520429586130f1e1bac041805509fa182c160943f04e647b45c9827901c60a3c5cf817128dd0f961d080910a56020c02a943f04e62bb423b8e0483cb184c3c786eb0f2211dc3f84171895613f43e491ed15da09e423b8475088a038c5e68dca8123182c04182c10a560e84048857700aa1eac8c690bf09fa09cc865908927d21e247de81f10ffa1482048c1710c160e8402a84fd03ca14cc32486470c76189429585fb2a46024424483a100aa13f42fd88b9174e0ab480940919c3250fc1f282fb0122472c6619391296a0f142518e5a83cb05c42958465258a0cfc0f244658a560cfc2324171874205c43d587890aee4fa4041860b00aa14ac13982c12112432c30582c10c92191c19f857709fa184c3c787411f7a07c43db8ace82e3020c30583a10a5613f402a85fb04e60b040b88ba70ba252448098c6b055e156c646842908922f349278ab909762aea2e8c52b074201540b885fb09fa2e9c96285d120251eee157930e8ba331ac19b83c5055e10a42ad453189760d1c4cf4465a87e11921f2d43f0ba251bc6fd8531250105c6a1f817107c90796309878f0e821e445a286130f1e1d0437d88b92ade0b6408792af2b3e0792232c99f0ce50f96309878f0e820f94232467392f251ba1d0c8c50ce60b542d7808307420a5c2808211048e09de120807d04ed0e86041867300aa0e841b4913b0f760e8456f8673874211e43394965835e41e2339c9650a56184c3c885d1287e2dbca48946f1bf614c60d78d0c8743231402a860b07420b542988aaf1b220dc42c287bb201114c61d085af0c164e6446283a10c16355416a85af172a55f21d0c60b0b0a0e844b288c5287e015429586131b021e3c3c891770dd60dc41ae95310a6252e43f84531a046388c8f643a18ce62594a1f860b07424e64298863b0c8e41b4a0f4673810609cc305858512ca23146aa820f067e14ac30986730f222dbc08f8e692a1d1fc62f8946f19162f945a39535158519ce30992e1283d17465eb8b1328950e864b288c50106182c3398a4f163a020c4b2852b0ba20e8464587f119720b7469943a18a5623144b28055149e408c6c08b091c46189c309878f0dd617c476781a904f22e4c071828f07412c7626985af05aa16147af4a4f8c162594041852b118a19cc71d82d51752346c309878f0e8236542d7946f249a0cfc9cc4965918a133c4b287672b1d259623b847d12c9241605b890492cb2314041852b0c1625942d793990b5e0b54267913f2a322e540a9496596aa101ca1f946f0976352463c915d179d23f663c84b1192123460218d70918b14ac462808311fa11dc468896491fb231423b8083149e23f469d81791979234630f88d0949f168c4b2499f8be2267c3c7860d0b9a3d524cfc741163925e6311861f1905231602a852b118a24363168978918b23149df8d38918b3124048c46108fa2aac04847d78be2184c46284618d1651bc310861f17d24d5c6ac4091aa8e51bc2e685d90c3e30046ba80910fb6293a0b8d46f0b9a0246306878f0c1e4ebc4868d7481070154048817101064fa43c484610f551ede8e5852186ae17eca9892e888c3191c319835706ca13f416985fb2396545a041c09108f2020a221c7d721f1020e0b88e4100aa020c17b809108c214841698313175214ac22145218b5e17ec9b485e915bd11860b88e410b5e0b4c04882410a420e9c9b84083810619ac3b44083812201540418e410b5e14ac0b88dbf08c2267c22184c91e56357a230c2d3062e2ea4221c6130f1e1d04a48840728de1edc18893c5088649341d293e704fa118495f89749b7f0b4c2fd936921ea3512041c09102e239042d782d32346092404180550bf636fc14b83571abe50eca98807b0bdd36fe0838dbe9c8301548b28e40a2bb12ec5db894a9c830244295847d1c7752442e84d5f86d20d5c71d45d1a87e4fda290c5af05a2148412043318c1a49549944171812211e46af93bf012205c43d5859f270105c602a91651abe14ac19893bf0f6e0c449f2817086630cc42e685d09abf11f40484adf852e0e9c80449798f6e0c4422180ef11f9148614b850104210cc662485d12a8e25e20d4c37106ba2cfa048c055241e0244169852100aa182c56f83310b5e4e641b8835d1abe01a411481071b7e00ac80481a90b09357e2d782471abe16149b843318c16024456f852100aa0cc472080c51e0e023c764c0f721f1390695984d305a657640a98dbb81ea444a198cf251b7639041ae90231612388c9cc863b0c4e0b4c2fd83310f460c72720cb091c7754c49c44331a0462c2471186270bf60cc26ebd22b12c12b7e3058adf012216bc9cc913f1bae1222221c7b708860c426ebc5af05a617ec267936921ea40840ae807b232a52d256fd43f0a562b7ca4893f695bf148499080909457133c1698dd68123148402a809109fa28ac13782971bc62b7c6afc5af05a2091c03684fd052e17ec9a0835d2a6240cc8f6954505da3bf256fca2b0b5e0b4404884fd052e14841378de316ca091a515c09109fa148402a852b0bf6)) (q (ReplayFast.packedGroup 6 0x6144eb830f05f23ca467c89b8830b0c3c13782f905a604bc32783070916476c4fa8f9713ee103c2bf90f321de056c27484e10309217614b82830ee214ac0b082d30cd6182c8d1885d0b7e0b2e15e82ca90bb015414b852b02c20b4c3b8860b2346250c141857f03c629244cf95e9084e4c04a5c940510ba182c15e4a498b8a10a4a8749f585f20b4cac1806b00d257f4a7649d789a62c0411c8991029d26e6980852b0c1615fc789941c90bb57ac42e499f85a642ec03e86472bfa26460a980d92a95250e14b852b1222058244cc2bd06691dc602a82970a5605843128b4d113216cc5d5891105f2507c4b0877128092446169860b118b0af470a48998a562b140b0485d958627d43074771818e39bc51580192a950a0e9bf829682c3015414192cf02c223643b8428380aa0a0c9808d8702c24fca36cd3cd138d058614b87c702c10a0e14b816100aa1f1c141416180aa058436c88d9259e1dc6686946e8db3058436c8771036622b484c885d25fa3d7242ec1610db21dc40d994128ee32e3c0b086d9173e21b49c247298be2502c3c788990ee2502ca6f8bc88db30154141d40f26023274a37416180aa058496782831a1a11dc2f88d011ed21a1462a8a870e522a22141d2cf13221b620b0c29700aa21740b083d50c1a1e3c0d986eb0d0e0a0c6c3416190ba2e7c5ff847702c122667a38b9682c3293c44c8603170e05845c448998c1e21b62d38bce90bb01545fb84771422203e9808c9d193e3da413e89d9100630c23fed0af14d11fc60ff8b9a8f6f09ec13e8a828b331dec2cc4773835e2dc236cca9d12222a3214bc52b052d174627b85a125a11376a01839f8f1e1e3419f9432852f137414b839f0ba2361c58245d18b4e354a26ec29700aa36d214bc39f00aa49543c7876b052e4c042e884dd16c21b622e8d3011b3a2d846a044dd992e43dc575429789ba49543c786fb0dd61dac1cf829700aa182c3b993010f6e327c55181b30ba21dac95c85190692120c63647b7899e19c4168924b01c655cc0a6810f2b3e0b6480a82391602120c7694773a4aa1e3c3b5861d073e1dcc3db85770db11ede56b90f703664ae4641477380aa4c046a09547097635a22bbc4bb0aed1c9e9df85a7142a1bf469046d99592174687b81b3257231da26ec39f00aa4c0426e85d11b0e2b22359c5ff132a4d4c52545d19b0e551c25f899489bb350492984dc8aef169ca0344dd8bfe1874980860e88cb361c680954687770d345f1439f980a01543058e8b179e11941dd857724aa1e5c39187950db21e3c393876b17e20e7c26e446587762f3c23b85ff08c915de5f8877117bd11966768bde87c30d1c55643bb80aa2fda14bc055052e0eec1f084651492049c8578d8714d9119660283e187760a5c09383e108ca50d42bb8a5d21ee2cc22bbc05508ee049ca1a85770fe229822bbc0550aee2d3409392550f1e1dac0d98a990a32038c19f90f88aef11dc093943510da43dc59881270b4e1eda232c3e1052e0eec58a8465179e16a409392550f1e18742f8899f024e49543c7876b29de137623c8bc088cb0eec14b83e1179e29f458a812724aa1e3c3b594ef09062f021cfc5a709ba0e7a1f0c297024e49543c7861d077601541f0943508ca1acc52b4465824e50d45a68aba87c30f840938a5f24aa1e3c3b58ade87c3049c2ff8b0d19da2c3a1ddc0551b6a0a5c09380550c3a17fc92a878f0dd62dc45a68bf70c1e0eec3fe953512850eee02a8477024e49543c786eb158e2d34aa38c332a6a2f2c25d8bd8852f14ac14b4305a9ce36d214bc46500aa17c42bb82970d66231430e92550f1e26e430e8a6114ba4cb452c429780aa11942bb82971492217418290af18090c164568c2f1eba2c6214bc05508ca0c142bb83bb286a2f3c2ff857724aa1e3c37582970ed650d430e94ef101e11e45de43bb80aa11942bb92550f1e1bac14b861d0776226458643bb80aa11942bb92550f1e1bac14b85ff0c3a203c2e8439f896e32ec2178349226e135c1f083bb073d17464ae9431162115de2bb87fd118915de56792550f1e1bac2bb85d1169515de92a878f0dd617fc30e85770b56203c4ae8bef278e31022bbcb69096e298a182c46500aa0c1435988c50c3a4954563878f14ae3d6c53a8a790ee229da182c46500aa0c14567857715ce1dcc61593b117a51dce1a6877123ba2fd462393610ee515de5b68b530ee22d7a182c05508ca0c1492a878f0dd615dc92a878f0dd60c145b889d70ba1119655c805508ee297c56d8a6d15ee2b345498a81069a1194357d1a10d5d297e359861d24aa1e3c5638a57286a29f252bca5d14ae297c25d9406958f2b1c56984bb239d2ae623b8ab8959f2fec62793b116e92ae655c80551b6a2dfc56791dd15ce0d348578bd295cf42bc5f14acf8d9e1e5430690af25cd2ae623b805524aa1e3c3b58ab9159e50d456fd1dd17be0d345e74acfa4aa1e3c37585d10b56551c2e884bb256a510c5ec4ab9a4aa1e3c3758ab9052e2aee6c39547161e12ec5864ab996b22d2c25d8a63969a551a527d099178926e6a1a899f937229e2462ca6d15ee42bc540486d91b2473a3fecae7158e1fc625b91ce8f6f551c6c3940a8ba32f2ca218c268aef0a5caa3452183c62162232ca6d15ee4f245404305988642645eb42978b52298c2d380d1161909deb17922483cb) (q (ReplayFast.packedGroup 6 0x6cabe46cb874e0ea473545d18ba21424a1b84072a061b848578a708d7b4fac5ef45d18a1e174409b843ba31e19c4a02900519ee10ec70d45d1826e143c30585090ba219c4a02843f0b0e3b4c3e08689857a3c422e8c6bd026d136633882d309b1143e309878f0dd605840d585d10ed6143c79c45d182c206ac2e88bfe8ce700a49a845e1a4963f94acf44dda4aa1e3437a878f0df617fc17184dd1f5a1b2c3d045bd847655b22dcd279130605322cbca2b1bae444a2c6c5bd172115c60e081608777271c25e8bde826f027c295813707761c9c30f85a10ae217f426885970b1a16c489c85b90c0617822dcc597077616342d8857109a217f489c81370e4e16e427b85a10c3e500c19f860d0f1e1bac1dd84d10be64e3c3c3827b0bc3311c99989dc8b730eec2c685b10ae213442fe91390e5116362c685970e4e168430f90af0b72180c591946e8b731c9c2c68597215e15c42d0861f09ba2ccc7fd899c8b1b165c39385a10c3e16e4301858c8b731c9c2d085970ae20eec2dc84d10b42187c307860d267a1e3c3bd8df3075a128a2dcc61f0b723fec3f88b108b7326cc0ff899889bb13dc2d084dd0c19165e23b85718e4e168430f85710bc219cc30185b91ff653042cb8ad08ce715c439385a10c3e1ef22f0c5710e4e168430f911d1ed216364d89333171515c639385710b1a17842cb94c115ad17862d0861f0bc2361c54445e1897a50a22c6c5710e4e16342dcc597144916364e6827d204a06cc4c245718ae20eec26685b10e52449c2f045718e4e168430f85710b1a16e485786730c0609ec7fd880316ad19ce9f28b208b73168430f899b0c0609ec80f89a5285a26822c6c7270ae2168430f858d223a3da42dc45719e520eec33885710ce642bc344900519ee4c92339c3bb1e5215c42f0cb8510ca19ca2b8c727026e17842d0861f215e2d7c5968571135d1c9e09b87270fae17f41dd85b109a244e46028c59282606cc58247d797fe315430194131e3606cc49e47bd931251ba394c13718091c9e5ff90af1652531ca0946b3a15e2dea344c9a316ba1bf44d64673937a184c5ef8beb0f1e11443a0884308cd17864c692e7174a188c8f045bda15e2cb22dccb0717022e2c2d48623266516364cc89b3136226ec4df85a90c46434a09bc6730bfe1784a01833f0b1a49541dd85a10f1e1bec375878d0c9e1874aa390b3097204dc2de93f90b7116f62fe82d10b623e8c87a80e325864b042de4137990a2f7c61a8733026e492a339c5e10b421acc4e345e197fe49543c786eb18aa034457f45d58366264a2c6c5d524aa16343c745d58bfe50d45ff93ef14f9173692a878f0df6193ca1a8f31171d16e62dc84ad096628ea2dccd83097228c22c6c6eb243d143ea0992fc897f180c8838102877712fc2b683bb159112fe25f81030356504c08181ab25fa50c225fcbcf077714ac1dd44b184fa34721ddc3bb097e169c08181ab1e3d0eee29589c7020606acb0f410382060eec02a8d4088c31e3c37586fb02610eee081805508c214ac25883bb08ee503c3de850f01d2163430f89688b1b11841dd847700aa14ac081940f28dd143e0818055281e14ac5d78a3e8963040c02a89c110da2ffc30f852b124511ae074896c88cb14aca25446182060154508885e873f034c16b429791a255f2115c34d08d5040e0818297045617541dd812708c2361c1cf862311b251ba1cfcc73073e17342dc87bc88c3049c5cb940b27410eee02a9300873f2794a37862118e10a5e23b822b852e4efc08185d5024e0e7c11584610e52184a1cfc2970baa049c02a872710b90a5e2ea8127052e0e7c3168a1915561f5a1cfc5d502060a5c1cf812700aa0eec98084619b0e1ef40778ac08777284c2d0822a873f049c5e98bff1556168423042978206175409382970c5a11945e24297a4aa1e3c3a086eb2a8e16845ff8d1f0402284a115d3a113c1080607782930a1e4c7a081c5a70baa049c14b81030c4a080411584b10b1a0e7c5058a390c2646e43c780e30ed617821cfc127155642b4517860d280613dc1cf422b84020a5c2d385d5024e1ef42e680e3067e2e4ca0a42018206175410084bf096212ec9df8aab143508062ea81270b4e17341a6867282070a5c2ea812702c208044cf84bf020626e411594030bfe11dca06422b88ee28e2081c9f113ca040c4f542018b4e049c1dd8d87133e42bc25f84bb144628644f187df0fc217fc9bd82dd04024b1c395868902b608aa1ddc5a713e6551c6348a01199633a4b1191a12b0d0a5e2ea8127173e0a5c1dd940b155619fa1ddc5a712e50a5e5ff85a712860eec9d084bf0cfe272c081c103052d16362fe89e518e625042c649b9867e11dca068a0b25da4dda4cfc5a71b0e049c2e687bd067e038c4cf8b931b2a51ba4cfc5a7024e17341a68cc48777169c5e29547077617324a1c9b3266e2e922eac161013d17362f885d50b9e17347fe486da2f62f2a2f0c5e117251ca69df85f10f1e1ca45cc485d90da2fda3dec7bd0b9a176496543c180460f023b8ca0b1419073e30481ce8b7f18945d544e1895a283a08ac063022910f630f92588667028421e4297898a0cca141caa92769058614b920f02c10616980946e82c30a5c29581610ee2250c141885d04de06142df89f4830b0a5c312866b00aa14ac0b082d30ee2250c42e860b0506) (ReplayFast.packedGroup 6 0x26d41be45bd8b7a070256fd2230906238256ec52906e524168778ed121d6241480e4acf82ca3592194c32907ae376ca70807694cb006c5324acd85623e5255ecc57141301fc6264a038f520e1486e8547213d14ee29d95e4936f04ec0df49718fa22c0a3b0cbcd0df914ee29d8bf9284e2c5a36bd2b3063d14ee57a8bf916e5096e6bf8b74832305f43128191245a488464694ff00f5064694686fd003a17a4013802903220bb4aa485430ab62ee42a0838d0ec106469468499025a096c02886fd0052087c29d809b0422107404a9601017e06442c991671f3a084c36b453b825a12642f4801d004e00a4aa4855b177214ec3b0c76107a12516305936300a921be16985fb0c4a19ac1e346fd8dfa2b342958d148dfb2b3468a8bc118de09f437e81ab26cd1bf66378acd128a345c5e081170dfa282468a886f00aa54844b882d513c2341c67e8d051c3e56924b8cb4314062f024a2cacd1a2a25c45e08acd1a2a49543c786eb128a06ac3438c6e928b2f045668d150bfe0154637937701c6394c67e8bb712891bf65e08abd159a345409786fd020606ac4db85f119622b3c569c62f27da183a567c6fd19ea168c6884abd959a345409786fd27b6040a37ecacd1a2a2af467e84bd0dfa2b3468a8abd024e2b3c6104abd959a34542958abd1a162b3468a8e5301c646e46374ad1897a1bf2567ccfd01de2b349608d14957b2b3428481171a2a2af468b4acd928a2f04637847f04fa17e46588d0502fe32d4337847b19fa03b425a94a12262340c2cf808302ea2822563ce8d0b892b0637587411581273615a89cc957b31bc87b8abc92e3045c68b85ff1a162f046378971157908063a086eb216612f41004ac38356058214dc2e305352b0614785df27f90ece13183b28fef06ac3fb43b3835e08841d995349427284c66f4abb96ce098c5714ab9a0e20bec05642bb85420aea556c6f30e0604c2554c1bd037600aa000c00100b92a762f7819b1f212a66032825712052a4e0298067083247ca544c3df0e2b0e2c34f871523d60c9c35883530a6e3fba29dc53b03da2bea41cc95d02fe1ca63948839176206bc59e4a87a89205d49454a8396b24f7c5ec4a81809a011cabe47e3a8621f8a53cc06900de102253bcfb71f76125c7be4a758b5a4d22538c5fb14bd24762fb92cc8cef0f7c89586b0816b02d43d843cf88220f3c33b44358d621c6c34e8c5f036224721f6c38b08690fae1f583ec91f729c447d8263120129c6131893e94db55f4106824094c748949da4a618032393a52fc5ad2231297602780531f69296e21385c887430e8452bc36b20cd293e72983a0949318f47904a39a142107c8534a2f824e1caa129c05104a528ae88088b6944f20d445b88150bee3d0a45ac8790b4622d2511c48124c128662ba861894272bcc1318b7094232a7c90342538322094c36b4a0f93e22802506c2d50b62022426a925c94171714a1c494f929e3c9c8134a018b5e55f24fac4ff22bd27ce2d781bd06e24e624f8c5af0a0206ec29949e38c4e131c67749a18c4a17ec28e89a093af17e44eb49e186d636424eec4dd1cd5275e31286670f8110f66dc8dc31b2e354421e8dbc939b0b4c68449cb86d6123a4e0c6270bfa5024a2349bf8a3a110a49dc93b19c926eeaa094b4937313542d6925c878f13541e349b38bea17dc5ef435b86b60dbca9849a186e20d74a8b499f8b0621624cecc670442339a4cdc5f3246d26666d4898d896a35da4c4c98915a212bc56e4989895a4a224c2c2d11a1125cea698bf092b3336c25a8cc69287098c58a48f991f2471453448f9836206d453e48e5a30611123dec7bd11ca06cc47c493d82262fb2497c9591ac605d451349238e4a425246cd2250791234626980f713f243e217ac2d305ea0c72462cda9096e354242fc6230c3e24ba401cbf3096a2f823f8cda917aa34523f0cefd1a851dc650587708f7b06d4a6447718ee2138469347a5aab62bba3a5cbf5096a2f8a394c50914b51c9e9ad8bfe8e231c441a846b38b6208dc08145d180da01a412245cd8a0a49ac2ab456d85f611022b5c06b00da01a4afe82468a33005c01183792af1143e37586fb0bc1021626a8085268d137604482d509aa3a54393814e86c713540428362816702cc3d2448380fe027a140c20902a501fe241807f0ad6142423e8280890701fc2b6856b0c1614241408e8b11ee11e42b685092462442c3c787410dd634a498280ed251e14349c6407f826e182c284850f00fe17f426e85b10b9a120c28c45cd8a1e04dc26e86130f1e1dac74a80e30b9a0cfc90c86eb17fe4ac40d9924b1541173609b807f0a1e13747359511084a11e43a587d68b1b0fdc1fc902126d11466769936889bb174403f8509286e1634309833f0f1e1dac90c851917fe3d6c35981b3166a1374593458d80fe143c96b80e30ba2184c2e6858d05c230122e6c78f0dd61734ae245d1826e244409b850f05a61354394440189aa1004a12407f826e143c2e8807f09aa19ac2d8912701121f5c13795d90f7a578a3ebd207235629523dec86520d101fe305813705a61744335807f0f0f0af4191472781b2546203fc7270ba20be409b850f05a609d403f914325ca036465991128e53090c67f4727826e0b4c30588c50ba11b863398ff88ba304dc28784d50ba202242d88e952bb20364169956d01fe)))) (q (q (ReplayFast.packedGroup 6 0x425c12885b51f2a013c0639007005e018405780a3247649bc349869d053245e402d8265206a041c502429987463e5406390070192425c0508edf249e14a4026827f004e3f0c2c0427f86ee2a9c1e68e6d206909967ca810d232640d20fdc97f03b9076672c8e570c9904864b981d90242256493683bd07664c12079c263035e18b43c787990dbe1bac079822483b352440fd81d90822049c14c8121042618ac316827f07b21e942ff8265215e525490e8a8284ff07ec0ec8411024e0a6421b92550f1e1bac18d897283f7104413f84fd095646bc91985fb1e560b4c090821303f6459c09d955883f748cc13f84fd26da16b425585fb08223cac0ec8533128a07ea208c1d90a56048426e8bff184a45240d7841089bb0a6409081d924da4a44a00914b24a90f1e2fd83c6853346bc09081d90c5a21bc295920f00fe14fc9e082990c0607fc99a866b0df61dec164427f84fe4c1221bca3d21321d2a18dc1210c5a361ca9a853e84ff0c6c0ec827f213225ca18dd26d235e21bc94881d902420c6c6d0856724aa1e3c375953512e50c6e8d7886f2522234c09081d90c5a12d48a08d6f24aa0ef43c781ff09f616620ecc97303b226648d792330c4e17ec169866f078e52420ecc1d904fd0a666cd84b51acd07668d7923309560b4c31381d91cf626620ecc999024206d4936827d077a07fc0ec82d90f39076609081ff246606d4255829904be0c6c0ec934d0dde043c38394e51be5104657484b515a90f6654d84b5152d0a6613e8121036a0a6411041d9824206d415a8687279207621decd73096a368a0eccc09096a3032090c411024207641ec91af29224e5c26e84370fd504868d783d929224e5c25587d7011216c4169826f211655b40908aef077a53b229fcc95190110469cb949107b2278c91943d987b252421ffc15103fa4e4a1ecc3ff082226341ec441187b210449cb44378c5a1842208c53f096a18b45ef8d8726090f661ff93970a7e10dc1ec8da50822200c13e888920490f661ec89588c231af46c3898887b34e5c29f862d07b218446c38a9a87b30ffc9cb853f235e10dc31683d90d7a50c420ec1ab08390f661ff939707b246bc29f8437095618b42a386a303561f8a351c83d11d618942d88cd514aa07f47878a9f22c22a145ff833f0c72523c3be43d9a35e10dc1ec854717e90f6616a925505ba1e3c3cc86fb0e1a422c185825f021e0f6490345479c3e46e229fd1af137209fa21bc52b1331107670f924b0dd21be413e82d519aa07f4167810f21150b6e16d87a08823321c25a8c9887ff4e5c8d7949113ae0ffa201c9f12ac615ec6aa43ffa35e0b54255895924da0ffc25a8dab0e6a2fc21ffc2d517be1cd46bc427f9ad212d46ce41fb86de5562079d44f052609fc131870d0daa51f40fd810d02b203cc25a92d486430be432841b99372295c42181b8862b20b456387d08373419c2d79563007217ec0dc82d10c9a0ffc81942c5a0623de40f39036837317ec2d78039256e419c4dc8a5701fa0cfc162829503721bf4190856915ae2a8c4ca831514f90c866b78ca317fa0c5452341b98b5e4adcab1850920623de419090311ef200cc10981df206e062c0dc86c523661a8c108903a8643079c7f59036858b56d415b809f10b218645814253950e4722123c05300ce3b1204dd531056500e62f485af00724814296836101360fe40afc59507a21bf41c885428137189c2f4862507a2424c1f48dcf0a86165421483910aa630740964039848e00e40dd82108073091c93589b9263a384431b86270bd617a41e685af042626d4ae784930932014404d8249086e0bb401c83e926ea17042ca812d02be4bd204dd26b0932014431383cd02ba0fe4114809b0b2a087c20880c3049a150c2e0832d1bb6057c43542478bd24d0c31b8627137216bc12982471d5a0c840ae82ec84a718dc31a85af0a5255e43ad8253048a323c6e4840c84a73e744dc85af0eb602041098253083a18d42948403058a4aac09642c58a521504ae78095013a2ee404c8543058a14fc54c441d8c6a14a420191fd263a3844a7f919d236a24d420e8ee71dde398c7718ea30a8e0304493441da33a3e7429491e7263a38441e68bb90f061652129d1fd231601ecae78095043e026c91e8157017e04b48da8593083a094c24c475b8b5e18d42949579014602ac3ad802707f6374a3adc5af0c6a14a4abc89b90c6e2aa43ad91fd1422283c18fc323232e0c7a508c5e923160cf2507c52923fa02ac05186352af2283c1fd95cf012a087c04e85c10b2a0c246304a0f8c6a13c23adc5290c6a26e41e685af081a48f409684370a861504ae7809500a6108401d82570eb526e62fd82d50112137474a908b01b2283c3e081711372552caa080ab19e608445084a0f9d2a0b5484580d900d613740448a0f0c6217ecaca4aef89aa128a507ccd5240e2aa45ee8fa522252786108920689bb1374577808905aa3a5484580d915523e9483444dd95de278416a808909ba283a577c06f014202a48c781d12a220d8422647a19d2a038c92586e90dd61be43848d850f411cd616e80890e6a1c2437586fb24964e0cacf47359cca097c8458a55021e1cd2576c29127721bc428b85db8e32176a573c5f71e8d12161f48445090a0dca3c2c0b90f0926d62fd92e90a6516f6989813b0b7a26ec0e2437d81da) (q (ReplayFast.packedGroup 6 0x514021812f007603647ca84e7001e3a9475380b903061afc356869301f641ac7d590970eee13b207dc76d183608bc84b90911472430206cc077200e04f482a8157025e00ec273800f214a03040c186c30d9242842098d3f087102d606c8a04816302c4007907b0d2a429c3568a0680ef01dc0588f9480ef00ec09784e7001e429c7ca815b03061afc349837720f500ee03b822d001e0e2405a812f01fe0f3407d83ef200e099484f803b1f2a051e83d80b1112503fe11681a701f7099484f822d00ee0e2407f90a301ae3e541d490a9028e03ec02180490586401a0a3c265213e3e5401a90a300ee0e24007812f028e401c83d80b107ae224a0a3d0a7214608b40078147027a4154253849712bd0b0e83588590a1a4a62132c22d074601da116d0a51f2a02d40078079213e564c34a86ad018204bc4579007027a41540ab818309d2429a03bc077016b03fc07e4077845a427c03b90a5016a1bf203bcf9501720b0c82a807704ca1a3c38784450e5a429c85190a1079a51b2132c22d213e3e5401a800f04ca017203bc22d213e3e5401a812f001e01da161c22d213e3e5401a812f001e04f403bd007058601dc34f869304ca41ea161c007079a0f5ca5591d1214509fe51c87a884cb08b4900425583a64292116c22d01fe2984850800f1d4a3a9ca8a8f950a3a148c8548859072a23b2116c0ff2a3105a6371803b07be1c4207fc47902d2429407f847b045903fe0b490a508e6427c05a845b001e3e5401a80ff2b2508b6239909f01c6003c1ed83dd1f2a0e644848d3d128d05a60b484790889070ead890a0834f001c212844a834b087439d4169879a116c239909f1f2a480405c8035001e017407fd0a10d221aac1a840b788ee03f204dd0a12b620e148518ca51aad02361e98f7a81033d44370407981ae281202dc0590df9004e1ce86fc802302dc4398076801f3e54853810d206a035c05c90a100f24154008800f01fa116c23995af213e480401a832701f21c94021900702660ca435083df21460f341e190a4801f059c09790a702b6035c05c8a052402427c84e9055147242840278ea51d4e016c8039595001d004603c8a3921420044086903501ae02e47528ea70bde004c80380690086140c71194b3140a11e423d909f240200d43d492750d32017c370899e8027415451c90a1214e02e4099802f01ae001c5028377213e1ea4194871b0026428a03cca39021a40d406b80b902c63c0c8038f852142035c0178079214628141bb909f2b620f5c6ee407982c6035c0038a0506ee427c3d4871b00271a743cd91d121490046086903501ae001c7528ea70022401c03c82ad050e281484f8377214228e4009905500d641a464d81632a1e0f048e882111ff2429468c90508027429c0ad80b90266004a03cc011200e429c0ad810d206a035c05c82432a9a41548508a3902660c6c009c01300b742740178061009e001c3d4871b23d61a748f98075049e084c13a9096802317b4853815b021a40d406b80b9009e001c7528ea70086016c0b3816320aa0424008808d0cc64564721847308f211ec9008f3c802328e48508063213a010c034812f001e0694015832500220dfc8f591f3049e425c114820e80230e2469f920107f25722007d0a100c6424412a8ae11f024944008800f23d61b743ab837f042634fc3b6920080b7010c03480d704ca0ab4143809b213a03fc19290a1147211cc900837f23d63e04108909080531a7c8f586e2800f016c85290a709d2429c8508007200e3e540ad805b214a105403c80af014a00a439c875d08660f341e983df2146427c26f9242805301e402d90a523d61a4c83d810d206a035c3718013940a427a003d0a1214e001c85390a3065a056c062909700a6016c852841500f202bc009909125d61ec2009d0a3018a016c852801324e23e5492784e520d5004e196805b214a105403c9296800f031484b805b214a105403c80af000e1a3c34c91a70d92004c21988f1064a0f3446790aa800f031484b805b214a105403c80071ecd004e03c805b214a10541bf400780a6016c852841500f21ce439b91eb000e4c440094007818a425c052824b2122001c1e280290421001e0629097049642447ca805b214a02041f98e01213e493c00340b587323e5203ccd3f00b702bc7528ea70192031c84b90071f2a0184017804f034e016c7d5805d02d241ac1c482991dbe428490081c30a5208b434e85872122121412590a3083249ba02dcf95018e401c0649097015e1a3c34886930d3a016c14c827f206a0e247ca804f005e0184850920114720e54239804b1f0602d4854909d212201e483592a705860f340978133227e3b5c82a407995ba14a41e692f7042601e213fc6910d3a04e496c8dd11fe241ac1098e012121016e850805b215628e434791a706fe1ea4ad88325213e428c1f488ce834f3e5402780c7200e00bc03080c9212e028c0508ea51d4e0434132903501ae428451c90a702b60ecc13f868f0d26469c7c180b50f520dfc84e9091213e0c943d181a7009600aa1d9cf95021a40d41bbc0d706372814900427f815e017c76f83a90df9016e853805b0192425c2da8f95009e031c803842302b648ec8f59201140642820e1c04d005e3b7c294827f0386084c03c8dd1079a40d42398adc80b7016c14cc15b214d016e85084210192) (ReplayFast.packedGroup 6 0x12dca3942219cce51ba0ebcbff0a56500a0d0c1a103ae4b7c1108223180908860eb8bf703422ffc29585fd030618943e08b151742184c3c7877b291e3f320d0c1d717ee13442fe8137024e2ffc96f822d180a06845d985d3262a2c545d085b503fe23e436641d784aa0dac29586130f1e1b7c41984431c8606ac4dc8b1517fe069c5d081d7180a21bca53822084ab11dc9f9422da8d2271c25c92f8844714ac92a878f0ef61dac2ff8bff03ae2fdc95c88e711f1075e23b883306d6110c72181ab13722c542fe852b24aa1e3c37d86df17fe2fc45d09547044e07fc2568b8f04462fac038862728123e94a8b41a1834251a20e1c127171d069e5ff92df13721a020d0c179138d060e3348bf10cd62ecc0bf89188303073400341778a4611d20abc4d505aa02241ff8cd4828f305c7df414582261cca09ec58b023f0b74517411b8bee09b207fc4130ced03ee47f8913035e23ca060c1c101822dc45fb82c101fd030608d80fb11f2047c0608b152862184c3c786eb253e4af2060c0fb0236047c47c81c104e604f45d98943018104f607d811b215d04e626684cf0205047e3fe8a7c823714ac07d40ff84e6284c4b28af281f709cc48381c10a7603061609078813751346d140778f6e0a3a01dc03b2286483caa6403b89aa3cac475883d0159003e01d943d0902001c060800f024e36e429e807701f6026c80b40fb801e00ec0038481287a049c6dc853d016307bc7da4077820e00c403b800f18ba2aa4700409b807650f400781270902001c6dc853d1f6a003c01d8007090250f40938db90a7a0a541c4809b2179003e060803b000e0a541c48fbd0162003c80e809b217d03060be803100ee041c2fd80451c4605dc8b39516801f02c47de803b287a00c403b8007052a14241c4819924e24b6c80e90db20ee49a494c868f219643ac8d9824d03ae4c1c00740b182fa00c42fd819d00ee041c01880b1037a27d40bb40b18076211c01881bf04e6011402484792096210c16987b281371e0483b4077807650f403b8007001e02a401d943d0b8901de0378009015201b445385c5260500ee2fd807709fa00c40cb87ed02fa00ea03bd16d006100ee15785ee8063385c02a8481160600c4a1e87ab0c661e242fd84fd0902385c02a803b27d20d5c03b4097a05a40f40f88f7280ef545c91c403180ee385c02a8481012e00c423c8d30812f17ec31380970136170c977882c8137189c0588273013603ec9bf40b1a5de1f4204bc5b50e8e195431d852f012e14040ef87d0806301dc70b8055090203042da8747006209cc05887f88063120470b805501821d1c2da80770fa200c433081e3054a0bdc4838fa7219607d483c40318902385c02a803b0c7614d44bf8030818317ec07f87d10182077c2e1850103424eaa07fce1700aa120403b82730a8a171441681e3262a11e44d9843c8183030407f8fd503e2423a07fc1f703e63e3a07dc66b03c60bdcaf640c1a19a3ebc0fa907e816309cc98a830f0a41025e1398feb0ff20c3c42c40778902385c02a956301a640242d784fd03be01dc04b82411606216404d85b50e8e4dfc160409b90b220b418a85c3062e4d3a04bc22912e101de2d7956300bb034cabe403b80da01a401b85af238100de004806900da3c9408f881480634b6c0f0400f8cfa2f1a003c00f000e429c0ad8031214a00dc06084e9200e00ec84f805d079a378c097818300ee1afa02ec05d00ef00c48508d3f0136428c19691eb00622e0c852405d8062429c85284e90182026c8518739225d00ee01890a7214a13a404d90a3001e01dc7ca403180624284900803b214e056c04d90a301621564549403b812e00ec81a8031213e00fc04d90a3001e3e54850920101f500c602e90550062122c8344031a142017482a811b0136428c0188f950172013c1c480ff214e106c0ad8067001e1e1493784e71e5e0ed41e68444823703740b1806b0076001c05684272156094412e8257212e42748488a9f1dae0b4c93987b280bb3e5405c803b206a013c07f809b2146429c20d815b00ce003c24b88d702361ad417382030d7606041838261153e425a018cf950136428c01d9035001e00c405c805d0d1e469c0e140ff807640d4097813920a6401a05bc18d070100de01d9035027200da058c0b91f29026e0589007007640d409c80370136427c01f800f016e0f347ca9201028d02c607f83ef016103fe05b80b18162429206cc48b1b9d02c604d909f001e02c434780d88163026c84f91a70dc6428204dc09b0162401a07dd61700b900de852803b206a00dc0078f9501f6428c1e98d3f028d03ee05890a5213e003c4578f94805300a43cd409b87e6011c19b800f1d52026cb0a82548137428402383f3000e378c7838337007640d4007838907460e9c23c8f95214a42a41bd8031017a104cab1805d000a1a3c8d39551013502c605890a507d202da058cf9501f6429c01d9035027213a405840fb885a34fa05bcf95214200ec81a80b9016e1a3c34a91a70d5a03ec0978139200e414c84f920104fd03ee21280070896003c2738299030502de05c803b206a00c4212800f000e01741c4844880ef564c2dd83ce807700ec03b80b681b3564c7ca407781b2427c03b9007027a41540ab803b025e139c0078f95006a02e40c186bf0d26480402e40d980ee401c09e905502ae))) (q (ReplayFast.packedGroup 6 0x49921dac1ab01c6394c02a43b394ae3f8c23c8584866b089c19a416b844e26540b58aeb02ea23da16dc227156a0ecc47b4227954601de0b5807716160f0c0718a7d0c4609f41dc913080ef0f0c0718a7d02d62bac1da8a9111ee01dc379879922162c0c0bf8ab5044e11ec56b422791ee05ac57583b5152229f41e180e300ee1bcc3cc910b160617e425a82db154609f4a508ae30c4e1f04534845b0dd21be41ea8aff044e2c1216dc3b515222a8c31183c301c629f43378ab505b6415ca2943b582d62bac1ec8b03076a19bc55a817f11ed0ed61ec8b030bf229f41e180e3154609f4311816b076a2b5c09086b915c6189c3e0905722610ed61da83d995460f0c0718a7d024e46e21e1c3c3076a0f64551816b1616188c53e83db024e2a44a209149259e06ac02a43db8c4651bc30992cf0f1e1fdc02a43d995460f0c53e83d907b62c0c09386130f1e1bac37d86870356394c57988f902ae0cd21edc47b07850f661e183b50786120c7298af2878729f41e18b0302d62b5c09093ce87af127c8cc43c395ae05ac57585f9024229f447b80ed02fe05d455a89950cde0f5c58283c315c61ae455143c38c3a0f0c53e43d782d62bac0bf8ab507ab27341ea43c38106167c1e143d5952229f456b94b11b4e2b8a0b4c38b02d107ee72481fa845712ec11543d3898641f21e0c0ab1255028e33880a2877b0b542b543bb8306300a1c0c7dd024108ce2f1931d0c6618dc31a86312a8226dc11a925d02ca189c92d81c5046655a2199c61f08b90b967e08bbe83cb013440d40a381460cca0bdc0ef05c905ae1de847715ae23dc0f28ab507762c141e08a9107a6139c40087ff07021e3c37d8e7715c655bc0878aa31caa1eb408f825702f605ac8d243d381da29f21ddc05715c611fc58183d514fa11dc56b938711ed081e24086fc83cb0eec1de83d303ca2bfc1698671097612bc5648ae3087611f43138b050dfa29c42ff8ecb15e507961e9852b040e551c58281e50f8e2a421e9c60b066b0cd447b43cf868e1bf2103ce5f079e081c12e9056879f13341dc420795fe415c01c8206878744c413e8aa2876705cc4ca4335932a2c0c53e80e9066a049c8dc8aa2866b26541978a9083cb0a5416984cf19fe0a54071847715ae11fc1d982bd0e320cd48bf8ae300ae07921e0c17f15d629f497983bd88fe2c0a1ddc47715ad0ed623d8b0287671e5c8858b028323189c0c89570873b17c456943998b42239a01cc63100710e06093925486ff16049494377856a26121a8c2f727ad0cde2b480591f350cb61ab91f085fb17ec94a42bb9f9a42c4aa74283921e2c12138c8fb11ed08fe30b904681c303b460c928e8103370c16e8cea80af015c3348651237a2b3cab740578cd255bc328805715560a0c8f440578cd21944141955100ae55bc15687fa80af02048de8ef9050631ac070856d07de015a070cc6b065a3be404086690ca241c48de86272ade298c0b2864519850206635832d010213f42fd84c31fea11fc3348651050646f43138a0501c23be49328271047e15b417d956f276a298c88a86ff27220aec155930f0c9a149c18d924f120e33ec55f423f85fa0386196808109fa03848f680fc8103020411f42fd85060bf211fc6690ca20a0c8f4956e810346f417d958b088202049c893b518d5020619682fb237a562cab786ff1572031c19b84c31fea189c2fe8821010208fa19bc0c92b150cb63b3958a8653382c161cf3f071e3cca141c3292b16130c16180a3200a0a0cab742c3865a0b0a194c8b918d646f4169832d0cd20be46618f3b200a25049078337065247b219bd58b27224ed2196d20f0cd202acac5892b15950ca6b1783c48637390c02a43179eb6246218acac325710a0e1418c3e85430af4150927685cf293451983b1142d0b3e4a6897685873cec45c42a580921cba14cc9a3131626f49d88c2c846708cc01c8fda84ff079c4ff426dabce29bc52c81b5151909964338af716ea06bc5fd42618a763a0207dc7bd01f5088e29d908883874ecc1b587cf0885068607580e91711060e2958bff03862e840d08bdf04aa2fac11184db034e060c4e3811304c218343c786fb0e9a37bc2c795ab059909860e183d527e1088e0d08bdf04aa09845f541c383422f7c12a8beb095e188460281c317fe1a0460341c3980a070c13682228387301429592550f1a443c3c7874d174209545f581a117be1bdc9548b8f17e2034c13283ad038637bc08384cf021e52d2111cc050a5649543c7874117fe088c2d785ff174206845ef825517d612bc39391f11782445c1a38bcf1372070c2c48c6284cb088c2d78c05174209542fd865b05b20b7403d8bb304ca4da457e81c284db0cfc12a81a1105e38b2132c2230bf6297c33893a2838730142ff8ba104aa2fac0d08bdf138e044c6f7874f0eaa1e44381860d0e66070a130c6130f1e12bc310947684bb17ec9b2425597fe187c11683110a5606845ef8bcf097651ba116c25517e208b436c425597fe068411683bb08ca1a0426382230b5a189c2fd8469248908b629586130f1e1dec37d8ba117fe187c263822303422f7c4dc81a7162a07fc25183ad0b36173c2ee942d059e3f645f8422397ee088c5f88e85045a11f437e422d83422f7c309878f0ed63bc45ff42238a5606845ef84b517fe4b7c5d741a18a5606845e7847717e2) (q (ReplayFast.packedGroup 6 0x1fc2092c0a1010e17f476783390d3503de07b85b10c66028404385fd024a3ad4a0d8477088a04ac2934125814203dc23d85b10afa1bf423b89531a6d03de23980a108f604ac07b85e902fa0f441548557001903de07b810701a617f409284d1225a05dc07c4125824a0a5a0d4c4450ab103de0958477020e034c48580a108f6021c2fe80f703520a241aa8a8b2a220034222939f0d36170c60e836886ab05f48c3807a8513021c2fe82890112138c46c8bb90df90a2626980d320d2053a0d4c0f709a6042408380a1010e17f431391ed1fba128cad793b71e063bf48e0417789a2508a095c9fb014304ac23c80a10b5e034c4858107035211ec9cc40a1810e04ac767852308ee147c0de847902ee13fc280847b01a60a243b28e53020e2aa489a80a1088e149a144c5230b5e17f4269844309de17420bbc479010e04ac76784ff0a0211ec06981770996134414489f322bd0a262d780a10152242c223852307c905de043812b020e3b3c2d780d3051211d40bb890b03510a26043812b020e3b3c28084ff08f6034c4f983ae84ab128c16790e8825705f4095825508f200e431385af08f60f242c2937284ab17a401c862702fa095471a84290552156a12ac17d02570a9c03d412580361f82043c47b08f20d540438477088a04941608760824b0d9c1aa85ed0b5e14cc23c852d0b0a4d042ae81ab010e11dc14482790bd6034c09590f9155e16fc0718b3f080e04941df82552afe0eec462913084ab184c3c786eb052209521dfce350852173a095c36706aa17b42d7853308f214b49a0855d0356021c23b828904f2034c69680f9025611d41df82a18c7a0a8452443bfac4e0efc309878f0dd615aa1dfc4450c6d0d9e23d8479010e0d5423b86fd05460cf2099c13305cd0d6649c841a867b161c6fb408786aa0a2414385ed09a216c4abc808725ae00ac07c833d21fa0efc2b6435585120a1c2f583670b1e01a401581a906b20d5423b847b054611142c38c51022e1eec2ed458f88ee0a1c14483672a92034c23c847b08e611bc0a98bdb0caa163c72990951ea254c22c7c28705120d9caa480d308e611bc0a9906f0ee217ac23c847b17b619540d5858f03520c6445a865ba302214a2c7c4450ee252e431b82790b1d1956abe85b107ee040c31b436785120a1c2f680d3268211dc043804b009a0d9c0238a810c8e11ec1fb81530d8e040c5ed86378fe2253c528408781a616c4043836d009255f2308c587072d176e006857d1fcd173e14482af1f85156649c85588b77161c3e883348b33191c0e2890a8b1f049c081946f0c2606ac951885c8adb0a2408491128ab31fc4877453f888a1d82293c69b0df9106e0b087f1088a42347e890b503ce05aa1d7c02b155e03e21c0c10323850da665b86fc86af314437e432d8d022ffa13fd46f0bb2159a110c27f028d049627f833c8063552ca878124801f12040078f4b04420b6417b87ef065a0e0445a803110d220d442a8a2701a616bc1ee432da6da16b43e7884909aa192c45f832d12523d12196c1210012183c300889510c205e43f24221801e08849b6922910910886240800f1e9622fc018c8b507021fbc004946e801f00c417b866b06ae003c9f48768842318bc89886f304fa0a4c55281af167100c61ab800f27d200c410885330c761da2108c357001e4fa424082c1006214040ef819280630d5c007848105b200c42d789f104220da2018c0310aba0b0423c8121065a0884884809b02fe24ea1b4c0d314d90cb63c58273120e3b6ca2a890706d2449455b416988362fc2007c6250bf6120423c800f02d21e8a007c479001e12040b4c1ab26ba0eec0908169065a0d8ea4393e722110cb60908dfa82d304843c58d7728aa460464b8ef51265003e1ab832d241e003a022c1270c25003e0de82730902012423c8045035618942fd82c1001e157429383a90bde0ebc4838559218a40f486390c920220d8c4bd83df02d203b45e843af8c261e3c37582790a7d0cb61d791670b5e15b4196916c8adb0ebc1ab833d287a4c1c32f456b851a0eea2b3c28d04a915664709041207a0c2466e453f851a060a1d7c6250bf6545a1abc357074e00c21b4c9070d4a44941d7899d16810d5e1b483572a6218942fd85230bdd14f6691957f1372515229ad267064514be7258e4d0c9914865448c5e8a2b065c46d450d92ba03ec0ba898083d307a4add450ba30224c2276c0fd0412379c98980390f81139635793c889bf0144ae641a1923e06844e980ed136113762558cee89b7238c46544b5897606cc2d3834d15d911960f1818088bb4c4c10443f787ee11121e2c3c51fc1112e6288904887b492c64b408b9246022a21dcb930eb2129a21cc1f1210910de2bd866486fb0d2c1be44338de6586a20dc687192d1066592807f165510565ff852b2571104623d8120862f51d41e24135862e24648f785ff12d613dc09a816a862f246420883170a562404498949526ee06ac07180551ca626e442144118bfe389a18bc5f10a16237c30f85f10b4a1a9c25b84e702421dec109841114f60c5c4b5894b12de27047f143178a560c5a208c85f0b4a17c49fd86a687ff0ad40be43f383660a4c28a85db0de10fbe1ed891887bb17dc4aa91810c5e097c0d587032abe09021edc1b302d50f662d08c0687ab0b4401c87ae8787493c0b543b9899e) (ReplayFast.packedGroup 6 0xe2c37e41a9a2ce379c1e241a3896215aa0bcca7500a9055e23b83bb1aee582c65683bb280a133c33888bf08ee35dc35c8d972a1e23ac2528425021e307c16c8b2f02a9050e0909180828319c43e2896082670224ab941118ac639fa03bc0e302ad01ce5e889c900e62c5a030c07700c203ae295861280ef21443c786fb262e060c0304065835e05aa030c0610346225a030c06102f20192033c5f323f1018603087e880cb03ac4314061917a03ac23f806080c703b46b040618222018c030807680c70444405883f00c60194099406180c2019c428413390324d340d787f280cf0b740334077901a202c0bf87b880cf018c03282cd0df61c248ef807680c30184088881710ae018c03288372a36201a030c11100c601940338061231a41747f9806300ca1cb482d84e9112d0186088918d02660184032939b1306402a033c11100c6019c0328141231a41620a0c111035204ce33386250bf205040a181330c9906a6033806100ca46348064111835206f40889069123504460d481bd022241a47f9411183524dd4a1c823106020444a1c81a9037a018c03380611ffe40047fb865708f6081a118d36f035311ec09081a9116626e40338065113d06a616a85f908f604840d486671bfe446a103c857112222146f787550e064c5c41b41a98352225a0dec089037906a60d48206837b018c032889710ee12dc45988510b46382441841a990ee10bc25b806300ce01840328863118222cc42885a31caa0f8c38b870082234dbc08840eb81d6068e23f88bc81d706a40d188bd037a03ac23d887e81d712b46ff806300ce01946f7914d1c661d4419f87070462246407587d505a608dc40f84d51cf62ffc3128e5d106e20a49a592d3115108de0338063229a0d1c240881c8463019c0318def0eaa1c0c3a78743291a4c5c3df41bd904a1f2c23d887b01da211471e93168353068c44d888708f62fc46b087cd01da38ca0d1c8bd0346018c03288970fd2214445984b9106238242d285a31022278c43b41a385a619bc2fc8133223505de2a881de826710446ff412b8c160302094c60b00fe049c85783ba824b10f45f8408da2620eea015c02b011a134c3bc402b88e611e4092847b0096011c2fe812905fe45c4906802b04d216bc095412988e611dc23c847b008e04a401585b10b5e1114095cf3d057a1842015c125011a134ca22847308ee034c23c88d101ea11ec02385fd0256111401581771d9e04cc14588bb13e235f20bbc23109fa46a2015c47908ee134c239808d288a04ac22280d311a203d423d80471e5216140158e231e7a0af41cb402b808e3ca4239847b08f200ac79e847908ee134c239808d288a04ac222847b0b0a1a6a015c12501ea11ec069808d11a211e402385fd13e214b4015828b1d6a1612099c04701a617f4767828b0336491a095c08911ca39aa094c47308f211ec0258047057e027c4c390cf1f621bf41c790d0824b02340238627048601ec87e8ecc811b011caa6404b88f60494891804b008e049404f862501a619ac8db8103035611dc3b8808d002e007c45a80f90cb60c62046c0470c4a034c025809f0cd646dc0928ecd020614ac23b8479025606f415e8129088a0c8c137962726fe27dc2c290f321ca43bc8758c51203a0234832412b808e012c04f862501a619ac8db8125020617f40ce81c508f2045c025862501a6011c04f866b236e04940818477009a0af419e41258c4a034c023804b013e19ac8db8161008e012c04f85bf046e04aa025c04700962b14025812508ee11e446684451d2a36ec87e412580960494269847708f2011c0bb87f11d9a0afc099825482ef3a542398e6a826743a465f817f1b51049602584d308ee11e402385fd05fa174c22287f112720492095c66b09a6034c0aa85b9064504962c382bd21dd012e23b862508f2034c095866b236e1114023862501a604ac33591b708f2448c7668133003600641458e5b0bfa11dc02582bd0fe2418c874904705ce0494167404ba756007400d80d3009601240218a010a0e4ea49bf4133808e0af431280d3025619ac8db847708f2011c89181291d9a1fc422283232c4e418c8748133203504ae23b91c2824b03a449e8ba281ef49ec124408785260eea023c4790bfa021c050804701ee11ec092800d0b060f42092c67316c503de02380a108f603dc23b804d00920db422285870a4d03de2fe80f7014208f402340f788f602842f4817d0552161c2ab404788f2028423d80f708ee04ac023812521f24b5c08181a905520d62092c047025611dc050847b02ee04940b089390fe2111415490ee824b04940bb81db01a603dc2d8836d212a242c8af4177824a04ac02380a108f6021c07b84770bfa0d641b680d30b62242c76981a2808f04ac23d80f708ee011c323847507ee0b041ab404788f603dc23b804721f24b5c1c0404788de034c4858125010e11ec2fe81770492011c144952f0c9905de069890b014217f40bb8759052e0bb43264297824a011c04385fd051318c40d1c107134d05de09581250b9a4702092c0a108f6160c07b8477014211ec04380d30bfa049426885b1212a05dc76791b70a0e3bf40d1824119aa0a2445d831303250a261608859104d05de050847b001a0f42092c0f708ee028423d80870bfa003422283d11d9e049419c8117183a43e42e191050206))))) (q (q (q (ReplayFast.packedGroup 6 0x614045ce53054a022a0c2d4b90a560a64295860b0c261e3c375818528de415c1dd849f035e0f920c2c52b08de51ba045c5ad1fc60c6c2688a4f06d6022a0aacb5d15a226b2051c6212a4d00868ad802080fb01f423b80a2827719fc8a489d0814701f405182f9001a00ec02a866b027650fc01d94b90a56184ca3784110f1d04ee16984cf12c204ec7379210814722e403ed20f0076003402a81ab287e52e429586130f1e060c37585f1051a09ec5dd40218c16068a006c66b064200842b8803b001a028c01084d5241e01fc6c482d300fa05540a68185024213fa0c2c4010b7d055601d800d05a6135403e815501c6483c03f80a3001a00ec6c4852b05a619ac31294b327b251bc61d92c117cd055601d800d0146008407180f5024250dc345407d829e48fc0a9402182aa483c006803b0cd619441e08021015a01f4121864721760f048d595052b0505560aa920f122200320aac2d9241e01fc00682d30cd600840aa81850a5638644f7860d0f1e060c2878c9e830b003416580890956483c03f803b0a5636240c2430b846a0582165c00d241e01fc169803b0486135426982cb02920c2c18781610ce606aca0b852b07923d8c613941317950c2e32391ad2bf10b2e006803b04861354aa5931302c1090e16989912bb10086169806b0042005c0348599029d0556ac8800d0c16111a051c00d280a182c006920f014605548c7803b0cd6095432883c12bd1055617c8898814700342b880a30cd60be495981548147463c2209404801b003423e84ee801b0b2c12186250cd60b448db8419262a01fc051860b001a29040c18ad11ad1090e01d8419262a01fc6c486250cd60b2c16882430146182c006810303560c2a20cc0a30c160b2c16895d30cd6106490787870cd6045c9a78c508833028c66942cb8306028c907811715e22824907807f0146504c13d89ef1302561407d42c980fe182c0c18abd14820cbc4b540a389de1f1c01d807f1b1214ac051943709de19ac16584190a0e0b247b48c0e8a0f14ac7b48c54859317c435287070c5e1c0c0ff82c88833182c7b4841885973ca401d807f20e22e144e740a389de41c416582d105ee0bec05180ad0042005c2cc91a30d66449a165c2d1007619ac312807f0596090e12189ce859701fc01d8d890a560b2c41d88a11ed10b2e16884ef20e2182c33582ca8a0309bcaf444ef8076483c03f877f09de060a27fc52b19a113be29586130f1e1bac01d807f1b12182c9d3946f15be167c98094370bfa3ea2185c30b28dd137e607919b13d1111e169866b1cc10c6618c9590861721748a48500807700ec27f920f00fe111c02b830b09de043cad784df024214ac40744ef861600ec27f920f00fe111c02b866b0ca24dfc16c84ef0992145c8ed85068a2f10a4251450789920b6403f84472b0630440718c1f193d13be2958103281e13bc0d594130a03258c62544ff8cd6131c79584fe861700ec907807f088e19ac415830b098e13fe43284a50ca2560c1378eb10fae4caa185d20f00fe111c5c68603193a015c5f88bcb096e21b4a10403b888e483c03f8c9d00ae17c433586250616137c087803b169a16cc80181210ca218bc16c870309de4c345c644ef993a17c431787030a563da4acf8c0e807700ec18544df89921292185c4470616131c89644b596261a1c9ac41a38346060a24fc5a5143a5142237c60b0776452458f4447888e11bc907849f0cd613f4992449f8bf6189454e446f80aa131c437912c888f483c56241a9898a379c0d4910d2b5d0bb609082ec87430e844df831a8887188444542ed836a0bb221ed1310bbe3daa20dc625288d10463758c7f134626f4a9a898a87cb26ac5688b5a87c7169465343c5899a00e412e43bf808a1e3c09385f10d4e551c649430b8382040a059c62d061608940ac80b2877b1a1c14980ed12610ebe1699369029a55044db4397a8122cfa1c5c5fb11b90e0689f8d550515018603084de86d30184481436780c257ba1acc061233d0056030801486ab018433c420380c2080a19ec06123e50cee030867a832b01848e6410580c245f206bc47901ba009c96e80d70712037c0838e0d01ba009c00c810520ca439487590f3092e1adc1e69554820b01841c480df019a00640128e492252001c7808f091be23c146e68e81017a19d206bc0df020e0414706801f004a0cf406b9133015a10a423c81dd090214ac6918dc1020a007c056897b0aba15146bb83ab032a4c4c74581d1109a4b244cb40d7867a157424080df020e041470680dd01ae007c01280a5018a07741d5847d14e605242ab8479067e0cec917852b149a28cc8e1892f14865364ac8853a867b0e24083853701ae00940ee80070a560cf48239045207a104c1c281ed0ae50cf62ae848112f6211c23c8ad901da29fa19cc9e7192d0cde6a68b5103fe31ea115c34d0366169c25a85dd0bbe145c9bc822a852303bc24f829086333d441de43138b5e00e46a242ff943218ecadf42ed8b523d72173cf9728710b3e4af847f02fe360a166c47f02410afe55d8cce852f4f946ad42899ab64f94518426997d62d9c8578d8a84ab02949204243a36e287a11ec1cd052a263c19b421d80aa520c559831a843303b45604217842e086410e8ec2842f39e410b8e7c846f08242fe8ff8846342e448a821920f1081e3b78208837b) (ReplayFast.packedGroup 6 0x154478a8efb052a0c1c29b83891ec21c7c94182f11e19035e4bd816b03f20112064c02f0552004401780910c8617ec2f286450c7217e42fe86411e22002409380c904de3a2c49c8d770aa625ec076852f01fa4e4417a94ff1f2e07448df40c98bf617e40e08260805f17ec01781c1256617e415e8e8101ae03ea017c0c9015600bc2fc82bd12f6035e6f886430c8a18e4320810d232614ba064c09104de3ca432286390bf20af41fd831c805f024400885fb0bf201fc064816101ae00bc2c38688805f044404880c902c201fc2fc82bd0d9600ba088c011012201fc064816101ae17e434440d78bf204440cf8cd5057a00ba064c09100fe032400885fb0bca06ac8b7855b0b6a044439580d7171a0b8c5ce41118bca15742ab40d780fe17eca4a9413181d03260488f2901920044137811101ae01fc2fd8db4822318e41f340d78bf2370a064c0910bf617e40e080c90a763a041878dc30c721942064c5fb0bfa03cc03f8305189e0994a098bfa8123024408886410c8a2f742fc82b9002217942f18a9f041a1a5c2ad80c901ae042a088cbdd0bf20ae42fd85fd03823a0429d872904da03cc181826505be3bea048c0110bf617e40608a9f041a084c04885370bf217f41c482c1114a3c24780841320a20e1477f871b020e1a74a8c8dd1111d03262fc85fb0123161c49c8090814b190c2fd85fd0c82032405280a90a321122052c5e51f2e156a008c5fb0bf215fc008402f8c8617ec32286390bfa190491180fd0a5d00462fd85f90abe02940088f11061e18e4328802e814b17ec2fc855f01230b04788402f8bf2170c3a38f58802317f407985fb0a56170c7ac9153002249a474b802f0122120c022878f0ed61dec46180a517fe06cc63e40a589ea07f432186410b6e16842cd9219180a354c1d6833f036a102c1148b7e812336bc2db8db4805f17ec6d6852b24d23a5c0fe85fd01e6170c7ac91530c86190424180450f1e1dac3bd80912432588c6f9833f1a8e0eb4939840a802317f4079852b0b863d648a98dd5014a3b540088db70bf636b42fe80f322a614ac2fc8483008a1e3c3b596231a8e044401783ba8223162c2958591090601143c7876b0a2606ac90c833f0ef613e461b402f8402291a008c52b1daa17f407985fb0bf200442db858b1b6a301424180450f1e1dac0888334802314ac6ea85fb17fe36bc24180450f1e15dc100802f0022352c43282a0802302b400880c51c7d00be2fd8daf0a5637545ff8483008a1e3c1008a4b11d60a82008c0ad0192382c7a7802f2856105c00842a18bf636bc6c984af0bfa03cc5ff852b1baa17ec24180450f1e08041df920b264e329c14cd0f7044d029632185fb0bf217f4036806f015200247958dd51daa3d242e288a11eb2164c45388b710fa2ffc427888d113a180413e80a4851f14dc232428d839a060430b903684ff541c5f84255a8260ed4170424385ba1782118c47701e5088e0908ec6843316140e141bb878a19c40b883b9202a3a7c18940a588a202920d3c2d50e69052e0d98aa0822f188c2ec861f173e052c14740f381e60034129811700f90616a9a816a82770f8c59b411781e6045c092c1210c160eec022878f0e82049c1b1946f0bae25e49fe885e822f03cc0908125027618a408b413b808a1e3c2f893e2824b049407980450f1e1bac0938121137201540d5813904fd049607980450f1e1bac0938121024a26e402a81ab027206ea092d4b901e6048408bc0450f1e049c30585f10d4e0eec98091ef0432151c64240f388fa0494079807d0c4a133c3349265022e049407983890c4a133c334926502760b5453083732a323a4209dc3890c4a0494267866901e6499430582d50276015c17d8255157215f43b3869a8277133c8e540f380fa01140938057001a04ec0c18185079a069c11180f3199d088e0228127095e331c079c0f302d5069ea788b5c830b04ec02b8ba6827701143c7812500ae17c409d8be90d4e069c589413b808a1e3c2f8813b0c420d8c353413b8276088c022878f024a17c417d866900ae06144049488844701143c786eb024e01540d58230830b1104908413b801a04aa092c00d024a182c09d82d71a0e030209dc183020606ac02b8223030a1bcc3cc80450275088e0928222846312d4a354223820606ac295948a837717c4353946b17d106169ff868713c904e618886870749049602b94b900fa01143c8878f024e19a42f8862501a6049408181ab030a3f6c2558138830b17c498086a70fc631d2092c0d305f619a426685b11a0e04943a94139921a1a12092c4cd0a3210fc53c40a5895e447a03ec00d013d00ee94985512629008685c8231126e404200fc1c10445003601d800d0c4a13f42fd85ef00fa003417e8021027200ec83880a503760b44305828b003e140415040a58f8e008201dc12500fa003417e80210272132c312866b07720f1427382130076182c2c28565030a0bdc12195c115ca1d9c88880a5057a03f49de844a848717ec29183812755061645c8020824b11f4010c1250a5606ac9078020824b44f4907818500fa0be400685af05a2242cac883c10cd6015443783d50a560c3c07e86130f1e1bac421904902490616305920f0cd601f4168878680fb003401d807d10de52e40c287c70116048429581a38c1651bc1b183ba830b00ec006807d10de)) (q (ReplayFast.packedGroup 6 0x14422e810d1c8d01461c4853700a23aacac9868f234e1ac475740518bf617f43af88ab1d5e3acc044929d020249d40288e46805f00b400085fb002200a400485f91dda3b0c7508edd00ea3bcc2c3802f074e3b82028c6992a6d00be29b80010bf23b94358872123120af414a91d6805b004400480010bf617e402881c1033249c41098dcd005a0134017805f1dda3a847148ee100ea317c1ef8ef30e2a3b9202fc02f00a206646e6804d005a17ec0e0821324e2004400485f900be07dc0f58eb71c423aac75f8c5f07be1c54757405f80120144938802f03323734026802d0bf6070410980110bf2380c6f28dd91bf201d462f83df1c161c546fe40518bf2004419a804f809e01446f081eb1ce901460f88bb4809f00046f68e7d03ce3a82014c011000217ec2fc857f0abe382c7798ebf03d60cd2008c0010bf619142fc8641002215fc2af8f171c163bcc014804f1d2e09040f88a68809f00042fd86450c82065c0e840298bf6084c0e080011de63a5c10a8ed4802317ec2fc8029038200446f08035877605ac019c8f90ee500460088051005200cc004804f0069014600485fb0bf20e242c39262809f17ec0e08537009e15447a78f3f1d2e07c4a9c404f8dfa17941d38552806b17ec01481c100660044004804f0aa200d4028404fa4c60eac37e4035814a0004004961d0a6e17ec2f285f90aa6161c1c480351e823cd474d86b1030e024201ac251082e05ac0f88e891d0e1ac46c6836923d61ce40b688f08053084c01980110a6e00242fd85f90052382c2a885871c1e0e9c7018251071237f40618df90d620da439091eb0dce1ce4135816f11e100a6019802902d607c478081d51d1100a60198009006a014420980010012587401985370c8617ec32286390bf219041dd816b03e2013c7408eff0a2a01846c68e2b005214ba027c5f9009d00a6074802880a317e4784804f85520af201ac0010c8a19040278241033e05ac0f882a91d0100ce0088009000219143208ef31dda3b9401a80330482067c1548edc806700040048537002237b47798ee50aa23bdc77680511c5200d473e85fb0bf2030429d8161079a00cc02f8ee10ebe3ba494e820b0e363b0c8fd80b680bf02f435891eb0e720fb2019c0011bda00cc0048eed1dca0e4c37e80bd0a6e0e9c77083270d621c6c93a86ab0d320d4c0d8805e80a300047798eed006a39f41c986fd0c8617ec32285f90c8201c412480c10a7605841d3840c806b00042fd85f9009e062428a81c11dc200b471482130a41004600480010c8617ec3228641006a3bb40288197009e14540e08ee1081a38a400891b080a3000401a8ded0bf239f40fa8334809f01340c44035806a07dc01740358012380c00086430bf61914320816b03e637840cb81890a2a0704026840d1bb246c46fc8011833e0f7c0938010805f17e419a400980a2002401a80010c8a190401780b9084e013c1248241018e02bc056404f805e082c02740af8212067a027c0b9084e171c05c842700a2002401a80010bf618e42fc85fd01e61944060853b060e560c73e8de11d1239e474980af018e092c02781f702b6107c0828001042e38a470e82151c4902e6028855d0bf617942fc85530abd00be028855d0bf617942fc802e80a300d4000805107120e8c1d480a51e66382c7798e971e7e024434791a70f52107c7a9409183e256a2028c6fd006a17ec2fc80b90b0e3a5c04880011de607c42fd85fd06e60fe402883cd034a38fa05cc5fb0bf2161c70540a5817237e40208de0806b035c01a4075800207bc0f68dec806b00d42ae80c90bca01d40ea855680eb582401ac0a50712032432186450c72190407f81111e663cfc01a832700ea076405d81d5800217ec3228641032e0aa40cf81d1a362070205dc0011de602ec79f85e50aae3afc0f593191eb2109c2fc85fd0b9603cc086897a80eb000477980bb0bf617f4afd820701fa3afc1048213025e194c0668691250e1a7476a8075045e38fa088c3a9014903fe05283a91c15029637e96190149035e02680010bf619142fe8641038219cc6e6837b07f203da064c5fb0bf237c406484591e2103260008edd03ee05aa048c091058502e601a80331d0d0296194809181223cb46fe4091871a0e546fc406180920622028c6430c8a18e43208e0b021a01e40ec402f8aae157a008c5f91aa1000600885370bf617e42fe802f052a032408380510222161c1c483a7075202e400081d500663abc75d8eab1d6e3b0420f8d8d086a043471094b31c8d000608885fb012200bc06480a50bf200442c383a9074e0e242ae8051009e041c084853704be190c32285e30bfa03fc7a88d130ce6070411b81d12ada084c2078c9b19c601840008e47021a035a030cf231e323c748288e2e800302e4027825900c20cf434791eb00020e140868e5081ff39d47498e891d063a1c747841f04b203fc98541d18bf63d44ac881c08223032400885e50aad014606480110bca155c06480a5002214dc2fd85f91c0e37946fe8df5083e014412c858707120ea41c28e0301ff49d41b340a581220c3c6f880c9002217942ab802f0212032400880ff014a22c207fc091061e3c3478080b90192001c0178295002214dc1c483a70752075477f8f091d0213a468980ff1c55032606485fb0bf2161c01782b101220aa400880c91e02) (q (ReplayFast.packedGroup 6 0x6ac30583bb2a0618343c786eb0d0e304c30583bb0a56095400840598022015402c80750636295c3e789be80eb004402a8059137214ac03a812100fa101c0d14091a90e1a9a03ac001013e01542d693690bd217ac4da858d28090166008805500b23f8c3698a56807b01f4a3c860d0f2a1c143c7877b0c160eec2038ad11496276c5238a530fce09eca0982e109f6073c2db8605257e00f407387630a921bdc0c5845308a20ceca3782470db6169492f859c80b301d47a6801100aa01d430585ad27320cfc29580590c261e3c3a08091024211b403e861f0c261e3c37d860b04460eec5688a5311de486a048c0550a56184c3c786eb013e182c1e2816b0776510c0aa407582d630d4008852b00fa182c02a80590c3e180c306878f0df61bac04f83bb1af2510c5ae83c5044623bc6424059a3222ffa028c4c7005100462418009989a002437e8059015e004403f800d00a2313c4b692f31ad9014603f800d01621e3c375874100a20b4c03a895111fe51844a484d50a5625a4048892c80eb01fc00680b10f1a1bd405c8c3104f601d464040b981da02e2028d22300a2466451b936a802311dc3058abd0dfa01fc02c80af002200a405c800d01621e5c391878d0dea443c3c7874d0f2217c4301827b2b72030c2218db509ae3a7405e40c38dd64f1c37d8d9f16d2325caf987331d3a086c2468ae6817b12b426b957b2552113c65d82eb05d213ac218836704060bbc35a8119093a126c2c48457076d004603f8059001a02c43c786eb0022492c9608c0e8023003403f80b100221e3a058ce2d12b5004602c80af00fe038c00684c50dd61bec00882d30a56184c3c680b116ea32846d89607021e10ec0a840b180fe327c30590191579004605880110f1a38b2008c0111242406405840bb9ad2568452040b98c164b0455e40b78226307a057c0af059102c66278a45065e25b2057c0af0c1600ac24440af815e02cc267867105a2003405880e31b8a30441859015241a112427840b1815e14ac05892550f1e1bac059805900fe4ddc6078ac3271902ce00084cf0ce20b442d881330f82022487e90f5284655040e2957c816301fc0068db4815f016403f800d0a5602bc6278a4504f6180c23592ca815f000429582d100b202bc05885b121ea00a4059925505c21e3c07486fb028a24c2059c00100b202bc16880b10b6243d401484b300fe00346789209180d02c603f800d19e214ac08181ab2826312c9428963073902be295807f13b228fc13d92550f1e1e3488784bf00021bec2ff82d10be216c487a89e900521bdc32e82e32be6164424a405980fe2fda028cbd9233230c2016c0b121c900a602c80af00520f3402880b70dfa11ec059842f088a00b428483491aba0dcc84d402d97d600a405b86fd01760d1c05c80af00a211ec090895f005a2d9a05dd4c300a102e6028847b00520f3405c8d8b0b5e100c7f481e102d602dc02880b91fd2257c37e8c3d1b1e060430b823c816702bc028847b0242257c01480b701721bf461c8bf11ac209ec076834727b900b605c80ed295e4cc413d89d480530144337802905a602cc69784d5005a0f1c4dc85ad290605f430b8f5f1bce26ec0df402d805202dc37e895f1b162fac113802d1ab502e6028847b0052014402c83ff05a619bc05d83c7056a0bd405c80bd1a5d02e6169866f078e2efc4b0866d017102f66c18beb017a1bc46488d5b249603b44af40bd8e2602dc02880592526157437e816b1ab60f844af40bb817614dc02880b706fe016205dc05100b24a4c2ae80bb1b26362c5f58c91253605aa05dc0510aea363a05cc0c50b2d016602c8cce816f120402840b388f60142057c47f00a102b6a9f816a814b0b741ee4059859e01466c980511b2e00a405289b900b2027c022878f0be2187c69785a30d4e00ac5d340a597d652e46cb80590be2515c04f80450f1e1a9c375852b005209a405281211922158410e40a596ce00a405281af044d02966cb8059013e01143c786eb199e2d9c14984e7297217c4a2b86a70f321c3436f8029025e11dc6ad80ed01e212ec15f80b280a301446cb84831b1501460568d8b005201446cb80450f1e1bac4dc8055035602945f5405196ce365c02280590f1e1bac16d805117d502b6056805905b606cc5f540ad97d6365c022878f0dd602963438c9080b301646cb800d1b3200a45f58299192101666c580a51b2e00346cc852b24aa1e3c375805917d502966cb8029137201540d5800d1b322fac4118c90812349543c786fb26ee3f94b0340678b4e18743ba843300cd01d630382e3053901862d491f480bf0d2c37e404f8a1204aa017c52b23ca394a014c029199e28c40b9895e80532fac027802f1b2e00a4022878f0dd601665b3833500a354d4648404f80a200a4023804e80a300bc0c18d96809f00bc1448d96805f257c01482b5090211ec07e8beb005e1bf40b580591ee500be07480ed143500a6014802f1b2e04dc6c5402f8052365c5f58c3d146214ac12a8296805311fc014402d83660df2014cd8312be05d4518401189be24c2004c295013d00062fc8335005a00a40088009009e00bc0008e031bca37c46f4824d018617ec0e082130a6e17e443882bd060e0a548eb92170dca09aa000c641000219142fd81c12362006c1228673262617e42fe961d03ee07ac75b8ebf0b0e) (ReplayFast.packedGroup 6 0x27600a8cde8107005464f407d827a5472006c0f300fa182c006804b018101f6079804b013a03cc03e80890356020c4e08029046214ac5f884e129150276079807d0112394c024804b0361022630583b3020501f6041807d01e6022404ac21d00aa3f8c3e483a0811306ac07980450f1e1bac23b8168810703cc025800d0c160304044807d008a1e4407985f1012a0154a1f89c10105025607984d30c4a182c3e781c3076616b44df91670e3a0512044c07d008a1e4407985f1011200a42219437011650fa044c0f3001a182c4e0810307660302017c687035600bc02a404f972600a200ac0f70906049c0448ccd009e005463c404f8c4602240228791002a14242f89301009e02542ff809d1a961a1409380450f1e1dac90c8345069e4ae42ff878d002a0ccc0c78285197a01143cc870d0f1a443c9528e65023e108c05f815b04a221d41ac409d808a1e3c1a6857703ad025600a80f3024e022404a8ccd1a9d025600a80f3024e01143c7876b0112142498086230dd617c490c96230d4e118c9258bd2809f00542849301008a1e3c375876b009e025404e81ab0d0e105204ec0450f1e040c0598bff02422b9a04ac0450f1e1dac09380150629022600a8d21002a4c6c07980450f1e17c46ba86a717be361c54a80450f1e1bac37d8089009e03cc6ba899b1ac202cc6638015263617c43538bdf1b0e0b54255824315b5022600a81030356049c45680450f1e00542f885a72c3e022200ac483009e011c00a8095090601143c7876b013a1bf47788c84802b025424180450f1e1dec08b862d09ee013c0c18127286206ac3b59219067e13e404e86fd1de206b40db834321320454313848b0df61bac3cc83cd2496038c5c980f30242075466380e7002a492c07280cf2ace28a2073c0ff1105005609084e7002a13042308ada812b060c08b8483024e18b4a1880450f1e426431586fb0dd6013c08e80e7090601143c786eb030604a492580e3024e1dac08b862d012a0452094c04f0906049c022878f0dd61bec0c181170c5a50c408e8047265d047603b814a822f027437e8183090601143c786fb0dd6049c027811d022e01dc015814b19060d2c9504117822e04740c18483008a1e3c37589eb0baa1a1a08bc11d0306120c022878f0dd6013c0978047022e08046b9411d89060114248878e822b03dc24180450f1e1bac0c181150d0e06cc3a0809d0dfa00a4a6280f315b6120c022878f0df6060c08a86eb023a1a1c0d9804f00ee52e41ec80e6823b060c24180450f1e1bac08a868703661bec027807701ee262a08ac04f0906011c24180450f1e1d0404e86fd00525314a5c877b0ed6049c02780f3190632242d085ff073231fc60340ff955a1f7a07bc04f008e120a073cad50402264a04ec04f08f202740c18483008a1e3c37d86eb00ee1dec3b581271262039c2ff839901ee4ac40768c8281ef120c022878f0ef6049c027809d03061bec37580770ed6039c2ff83990295039e0c18483008a1e3c37d86eb009e027403b893108f203cc3bd876b024e322407686ed073232aa04ec4791086060c24180450f1e0f6c9584083888600a203fc0830051013e04e804f00fe01143c786eb11f22cdc343818281ab128c014409d8252013a04cd5af005102563e48b93212a0db419f953103e21442044cbc50d4d01ee22d80f3091612bc1df405381e636d2020c2d3008218c418f404180f60b4c04e807b016602241148095092607242e0818d0c4e00a4312811d0e6238d4271815d255a0f242a1840f0b2a02642a0812d064a014c274804104ae045464b409d8c6a18ccabe9541029d01ee0be862705a60c1c07380ff013a01ec0a080d50dfa03dc2718759177103de0a082d30c6a18cc07b8ddf02a5050631a82d3046a08cc0a740d58a86014c3138213043e093c8e381411c6a103c06a8194828318d423c8089240e4e5414040ff8c6a0b4c2dc40e7835626e407380ff232e01ea07fc3890c4e18cca548e3528760f242148543075647c4192812d235645b42bd82bd012a126414a873c81cf02cc222859504fe0ce434386f30f32465c0c882b5008a1fc2059c4cf016609744dc847d0ce205c40a081bb02fa0c3c17240b388fa11fc26782d3016603fc33882bd02c214d476980e70b75058605982391da605ca07fc4cf177e05f411c80fe816700ac23f80b305a6133c338819f02c20dcc0a787c51272161c65490db0b7241a480a83d3063107e620e918083e313cc8f641ed81de307a042c08901a616c407b8249010a4c4ca3d41d9808e35a20eac5b1099a03fa0e8c54f0189073e86c90d5092e417a0e2c3550e3501de343924b035601da02bc0570051000600083ae8363000420d41a5800209da0d1c00109d9067e00085bc833b00041f5419b800228320ccc00125dd020e00080828313000487a418780020c320b9c00126d105be00085d282db00043d1415580023ae20a8c001225105160009516826f00043e041338002548a095c00120250466000955882230004a8a41058002403a080c001117503fe000846881e300048b140e9800248e2073c0010475035e000819c8193000432640c5800217ba061c91d28a609b205ed3d1150502e666086fc8163016430580750356122430583bb1fbe45249d28c3501da2492057c00122aa06fc2c2819b0a0501d602c852b00fa)))) (q (q (ReplayFast.packedGroup 6 0x315a008c00916f900365bb826319c100260068011007a002400a84fd063606ac02a8407014201143c786eb0a5617c44e08169005212b403d81832a8e1a1c09d4015807a00540148055001200f4017809503560044305805308f20862029c0450f1e1bac0b487910be204e4221402f80aa00f400480a1007a00bc0048089007a1f2431380550012379c8b38396805f00bc0068011146a016402a805328be0efa029c059007a022c004402f80a600346ca8055008a1e3c375803d00220024295860b011206ac0b480bb005e0f2c043405380520154022878d221e0044006816b00b2014c022878f0dd61e442f880830b4a110c0b481af17e1016602a803d0142002202ac075007b182c1dd8009002201c401e80550b5e01640d581210a5651aca098b49186a26e47a640598f56016202ac00900e200f40088055012213f403e409180b22ffc0d581210a5611bca35407d82f21fb40cb943c80ab187c0388011024214ac02a954724aa1e3c37d85a5166e23bca28405580e20044090800d0a56540ca2e860e807b0044090800d0a56101c03e803d1a1e51ba01ec055079a01c401e800880fb01541e6800d00e20044004816b012200f64dc803d00f9024629583310f2a1e3438286f5013a2de40488b2905362dfa04ec40728f20484295809d194e183ca2e868d18a90276090809c80ab00340088055001102762d2946e81232cec4648b1a80ab14ac198878f080e17c409086eb00a900f6295803c80fb14ac00683310f2a1c142e1915300e20034295816b0c1603f415e904d1096271425088c9034101c603e80450f1e01c40c186eb190a210c925407d801a004403881830a562b445298a3b002201c40c1812126d64f9c09a89c480e300340088009024201c4092407ba8ba1a9a038c407008a1e3c37585f11372015602a81ab02721a9a029c9ab135e269432c89a8805f01540d5813880230244008800d0c1600bc26c809e805f002403e85ad00a60d841af8071012210fc008802f001a05ac30580450f1e1b7c1dd807b280a0a0a03dd45d16fe06bc112405380fa00240488477001a00bc2d6860b00a6520c1b78627091e05cc0d5809f008a1e3c375951f077a3012029c07d0012024423b800d005e0044266816b0c1602c4022878f0dd61d0403d848f128a0cfc029802925c62d7c5f195351911014e795812300a501ee02287990e1a01f4004809108ee0034017801128ba16b40b5860b22aa459c6f381bf1c4654c40cb811900520274aa9807b05b22d7ca3e8cc6813b133433881a30001024623b800d005e0044a2e816b0be20244075878f0dd61a9c2ec861f16f6513c60040918a5602443c780450c1a180c53340918c56517452990b31af1004603e800900220034305802f137214ac52983bb15a235e203ec02f001a01f400480550356182c1dd80450f1e1bac3438cae80fb11f40584053aa62388c095402f80fa027429592550f1e1bac30e800902d6182c2f880532a8e04ec1dd9535005e4ddc04880ef1359014e04e807d0a5649543c786eb001205ac06080a30052014c25e8183019e57141e58b5c819f06bca9a829307963212051c62d0a5649543c786eb0be212bc05180cf03050306316852b0c3a002402a8c490352030203ec00900fa0f1402a81ab0b5e0b440c4809d0a5649543c786eb0c3a04e4060c0550356060c8a8839c80fb02740c180c10c5a03948dd809f0a5649543c786fb0dd6561c13e8a4b00fa27f2072c0090306027429592550f1e1bec37580cf01ca11dc64240c18012060c04e852b24aa1e3c37d86eb0182033c0728011190903960178131198d033e4f6802f144903062ff861d0a56183c04f92550f1e1bec2f890b3149627f44f693772ace047c9bd845f0b220b1a04ec09d08fa1bf40048055035614ac0c1949524aa1e3c37585ff0c3a04e463c85310c1e321400a88fc813b11f4004812f1372060c029802908ee16b429592550f1e1bac04e80c10a5649543c787410dd600240b5860b292a54d40d58b5d293a123a060c13b00f6321204ec183099e027c02c8001035612c48fb407588f201d2029c0090c4e14ac92a878f0dd605ac2d68053013e05cc11689ad2886276a041c9ab17fe54d44f5405388fa130c004860b00a62514247836f010614747958118810700242618f2b020e38da029c0090b5a189c3058d7b02e60b046f381ab0012189c29592550f1e1bac63580d71ce202e428f812b04f2159a00ac0090022270404a8088802311e405080748013002404180151481002606780c100a600240068479013a0042067c0090a560304a1b9546818312e4029801508ee367204ec0450f22005467885f104b61a12029c52b002a027406080cf2a8e014a067c083002a12f452040c1802a35a204ed43700130274004801500a5002600a804708f2002205dd2551fda1e3a04ec083002a182c520809d27ca0eea04ec083002a076400a80090a5649543c7860b189a0eec00a86eb08f202ea041c083013a030429580150306327c92a878f0df61baca4a80771585020e0b580c10a5649543c786eb002a020c5fb953516e1030600680151b69027630580c1013a027c022878f0df61bac00a8bf700ee020a04ec00d002a36d4980809f008a1e4404e80cf005200542f88a8f1a81033e16a809f008a1e3c37d86eb002a13245fb82430105) (q (ReplayFast.packedGroup 6 0xeea004c00f0022002403a812100720eec0759180802300e402a85f5007a01d400781211372188c00a83ba801f003c08c812d0022015201ec055011612ec008c0390776011403a400f8776003c073812d007202c2007c03900aa013c03d800f007a0eec03a81f9009e01ec1dd8055007a00e48c083bb00ca0042027c3bb0122193c02a803900ea0204027808b097601160228116809f01d43d080ad002100f609084af00ad00e6029809d077600e401e808900aa013c03a811303da02ec16c88b90101013e01c803d00a201d40448055009e02040bc81ec8073027c01c81d500fa00f40448175022d013e027811700aa01d407686b900ad013e08b812100aa013c076803d0161013e03a811700aa03b4090800f0d72011404f807104a500be27995c0801f00bc03a83bb04fa006c02a808b009e003c33580730c4a05ac48b80090b5e045ca50808702ea0222027c3bb00ea188c03984e700360484029933b002b1a148a381850021003e03980750c46014c1dd800f00aa3b6408b400f801e01cc27383bb00ea040c029862304fa44c4071804f0bee1e7c37c8099031e043ca31959f08523d92007c07309ce0eec03a810300a6188c13e85f70c5e1c343cf86f901224f84045801b00aa067c00783db0011003e030801101a601d41dd827d00a601cc31184e702064f840d585af001e4eec00a406180ea0eec13e805300e6188c273810327c201845588009001e0052039c07501160eec03e80570036015423e8073079e43fa043c2d302760322041c3cf25c501ce076811680e301440b7405983a20aac074404b85a64f52024c12f14ee0594023d0e320c2125c86f40438a72296c7df4037806e05840b88fb8806f060c7de40198032410a01ac5b100a21022015c10f0279007e0d58290803711ec01a8479127211ec01a80090036007c02583bb002206d40389025005d007e23d801f005604b41dd80350036028c00a807b04f6187404e9130803f00d423d84790036161c00f403588f6006c15e847b006a045c23c84771ca603942229047021a3ee201ac47b08f2006c01b836b006a010c15e80b8808700dc01a836b08f258b423d81a2806b00d4021866308f611e400d82bd02fa38342c24043806e11ec01a804908f2006c01580f503860af40be80ae806f11ec071801b006e030423b80cf002a040ca2983ba806f11ec01a8479003600ac33182bd02fa383407f8585031211cc05c403588f211ec4e5847708f2010c23d84710036111407280351e16421c0238e0d01fe00dc02583bb01e2024c02c80f30349011e0218a650036036c145404388ee11ec23c801b1e5223a422280e508e600d423c81a6806f0284878403588f6006c15e401d8b46339200dc47b006a011c08b801b003a11dc1b5835d06ca06340728595006e13f4082918d23b206fc04a808301ee021c0d79074806f039407f8585031205cc7e8401d803a006c01b864708ea041c07c4037806a011c00d801d006e11e49cc40379bce06fc07c80d70c6a11d200ec477008e033c01e90f901c6006c00e81ab037e035c09a83bb123a12b403e401d88ee011c0678479006a00f487c80e301ea4e6424786330116007428d80c504f201f425b808c803b00dc62d401b806a0dc47648479006a0dc400d8049091e11dc0968047013e038c021802f0c3e11140728073022a0eea00dc0470036083c23b803506e200747298475088a191c31a81390296047427e832b0a66022c9e582a31ec504762c281970239069e86b8fb902d2438201ac47b08f2045c0238035038224e42c3816b00b63e320d2c0e5088a406a0cfc3cf27e9047601780e5088a430c88183b10239007e15e801e82e7016c0b5412f833e43a2058d37d00e9023e25d83cf08d900667b981692089000623b800108fe02c2000c0e3016619c426782d3029a04bcab984f10eda031c23e847f2c2a00040b983fd011e00640d240018166133c3198ed300024e620d2c14501a9068e0c4893909fa03fa0cfd0ed092e418a0cbc189032336844b78175148d063e09c80d4831b0d94632418982ba05aa0c1c16521dd05e6087802882e30e4437e4169871e1bf20b2c3930df905861ca86fc82bb15a437e415b8ade1bf20abc38d0df9054e1cd86fc8297122c1e441458916444a014c4a5005105062538028827b12a4014413b899200a209cc4c5005104d63138028826313540d3403182ca00c2097c1650dad01ce2fb80731c7104b60978477025904be02a84bd011104b603e84b9011104ae1a486fc82533db40f7902881e3189407881e0824f18940d28316824b06d434386ef0dd21c1c37c827d057501c613e827b00e101660d7818100b1048e21786fc823f349437e4009801236ca00fc009003d0476004833680e7002403941198012055a08bc00912f5045600482108103002404041038012231201bc009006d03fe0048db881ef002451540f3801229aa075c00929e5039e004933e81cb00243f840cf80121e2a060c0091bd502ee00491c28163002447040a380120e0a050c0090e8d027e0049454813b00246914095801220d2048c00919d5022e0048d5081130024528408780122012041c009102901f60048da880f700246e14075801232b2038c009182901660048b2a80ab00246bb4053801255fa022c0ed26f900f6004853c805f00246de40158012) (ReplayFast.packedGroup 6 0xb4c0b5800f0c2e011c15a80270cde3484614894b01da01c4043917f251e04ec03b859f09023af46a08fdb02362d3a043c009004e003c15a8c291296006c69080ed2689013e028804e8103009c00d80bc809f00240078617009d01c631585d90bae45d4013406f8012003c30b866f1c2e06e2020c009001e0ad47f4400f801219bc30c84810116010400d80fd00de003c11f406f8082006c07e803e806b017c1f9400f801211fc004800f0cde233401a91d319ae0b4487382f2807314741ad80c4806b00240208445006a0fd41ff8cef25260fa41fc83f7119a463461f90e70082006c01c85290a3a00841c58a73135900e6020801b14c2204c45195d514e600844d640358082006c07e8843003100ae01c8140803f421484181691f0d003e004866502d6005400f800f08fe010400d80fd1086411c873809703ca006200fc42d0056007c01a8080807714741c54035803605d44ab401f8012009c04086650aba006c23f812101de484c00f85dd0bbe09e413e84b108ce4c541a887450b6a072c01d87050a96328a00fc02701021f6c19f8760801f00ac007801502460222007c0870102006c013807100d201bc05380a9110221e44298035001e09f400f40718012021c168866f06ee385417c808d00e230a4664816b2b220a3ca3a842b1a8d023600482d11c2a0b64046802706ee12c40459168811b022c040801b004e321469080b700e1022e00d804110850226044800905a2006c013808101de220470a82f906ee30d4043866f199205acac8828f28ea10ac6b740898012021c00d8665008203f411f40878012199423f8625075239cc67783f5080a00241688e1505f219bc1738cc881030024020801b08fe04840408009004e006c4f68a41144a09f4240805f10864f72040c0090082006c07e843702d6010400d88df1086016c7b9402b801211fc0208a3b00120204168847f0036325c0138d610cde03bc0bd8071063a0b6417b8c1f024e00aa040c00908fe2dac004847f231a368c004847f0036325c01380411ac207fc51d816b01de06bc81c8f8b20e501fe614822b189901f6a528d20809703740a240418012005402582d30cde0c7400d807d0082186403f8373227e14740b3816d021501fe03e80b3002a012c29f407d801219bc169831d0646012c00a9185003601f489f8f890f8501f600482d30cde0c8c00a8c0b0ec1012e0048481001219bc03a82d300c20c8c13a90e702fa012c1e3807b92a61d8203bc0090cde01fa03ac47f00110186004866f008204da013c0090902018401385ad17ee16c458a891902d601ce004805b02b63e4c0e08f8d0c2e3e1a013c00908fe120413f802680c30024240847f17e2009c48c801b0242541c0b58bdf00b601d45fb807300ca06f403b80fd0d8245fc09a80511cf601847b94077801219bc1698543078d01ce004801b090211fc5f880271366541c090866f0e3201cc16983c70082186c19686a880eb0024240847f02d6006c5ef812102b6017c03287450d9e48645ff40658012006c337846d25c601fc421403f9ee60594822402782d60024032891908fe120400d805b00ea00fc949954d1f963f447e98f7f088a233420f83cd0216464c01380df1ef2031403b8a611f8e0c9c03d8537070e1c6c797946d1f9e1094775407b801200fc949847f123201d4240805b00ca3f44466810b088a464c7bc80df018a451403bc0092526006c33784fd0b5a078c8908f9b109607340d0403f801211fc48c80750902016c00d866f0c2e29747dc8fb5088a233403b810b2326037c7b980c5007e308c2d681e32242212c0c081a0807f002406686170902006c3378a2314c24c4c0a881d11f663e1c7df8007064e314c01f818b038901de00489190c2e120402d8fb51f763ee403a866f241e01dc511807b1f7e01f47d88657180901f60048537052a05b456685051f422ffc8eb85930da23edc93a848518a63eca03dc0090c2e120423f90b702a20ab417940778012483c240847f0c2e3f5c03b87f51ad642dc3d382f280ef34d47df40758012011c30b817c80cb0024240855d008e4a4c0b5815b0aba01945fb85e71c1901ce004891908fe2fc40ba89c680cb06245fe406380c62fc2030c0090c2e1924325804e80af0b1402ac1e90251014e00d8842809f006c421804f192e24c40ba89ec809f002402381012526006c07e939d02d6013c0c380150ff2014c02a805700c2016c0ba8f7903e606240ad8f6d1b4236744208e0c80c30024949892505c625f202bd04f03ee3dd202ac05500b607dc26d904e80ab3dd44ed82e314a5014e3ec903f1ee207d48b7902a809f1f640fd81c10a1a49fa023c00909020f44023804102be150c0ab85410eda4082023c01b01fa210c22a4045a8ce111201cc039039d004e01b801321c900f601e8045002a06240bf8ce0808b00f4022817f17650116004855d0902056c02d86190c6218ec00d8045198e337c07684fd25a63dcc0888a04808b05fc01ec00917e2157400d84811ac2186402d815b031203b431d86311b3a368427e92d31ee60444a8c401380264382016c007005a211c54f8036807329dc0b48046802b1204004c01b001100460288028801f0b442d8890b2b2223d2004c3bb00ea015400480890c4600e479b400980ea188c0078121007a01542fa80390c5e1bcc381800900ee))) (q (ReplayFast.packedGroup 6 0x27740e9400380023dcc2e18fbf23aa00042e18fbf0036454c00180ed1809009629285ad0a7d000e2e18fbf0e4e03b48a94001800205ac00a801302ca006c3b083571ede013c84280a703ce015c01b8006800305ac04a8003002a006c0cc8007249e00040f5804f01590046002810900f203540258148801304345d68062800b006c03a80152a9a0024012817d011a1d8403c804f14c2204c1b9810b012e03a4008924f0092022c0028148811b05f4004801500ea233404a810b01d24c4c1e14025802a01d401288cd06ad0096029863f0c7a01d4aa69193029a003a004c01500ea0234466810b004a464caa681dd0012014c000863d0c7e05340454009802a01d404688cd0216037c0be80c51c1a025401281dd088a014428f924f0116066c004408d802a05f41ab876100a2017c294851d03c6031406f810b015628842e4808d02d500262c08de7001102e6024813c801300240f183c2816f111408f40b3888a541c00940b1801226e499c9226815f216c0e040ada18e05a4862408da2e60232054c1c101f6027c83c408d800e4204110808c814f10e4863403b80be47fa016c341007634aa000c00100590076000801c801b000400640a3800220e2004c2ff001102860008f56813f0004138409d8002083204cca0b0011025e0008bdc812b000454f409394320022048c0011275023e000839e811b00044e1408b8002209a044c0010409021e0008e44810750e40044081a736002203fc665001101de333800880e700046634071800232f2037c001060101960008cde80c3000449f405f8aea002202dc5790011015e000827280ab000415b40538c320022028c6150011013e2948792804f009c46a404780ea2fc201ec001176500de069800104cd004e0048481002500ce24380088027004c01b8053208d004e00481a7003600dc7858013019618640b58033026e0dcc56e8d550aea00f2009cfb9034e004c004801b006e3c2c30a8047006604dc1b98d550aea05ac01ec1df178500ce01e8032808f2b742948e951026455a01bcf0b21c200dc3b08041940a254c28e8110807b00540b98fb88067000413887b4805f000402d803d1f79009e0008683198d003e129800180121204019800900020b44017800f0c2e011c013801b0cde210c02a8fdb008201bc4ef80508083002400780550c2e00042d7804f003600bc42180fd02d60ad4013804103c6015c0d58e13079e30a46a3818905190156027802700aa018413d87db079e017c6a040618012006c017800f108605ac15a807f004d01560048027009e006c017800f1086000430b8047056a0754677805107ae31140ba8924809f002400d802f001e210c000816b0c2e011c15a802711be276c0278a41036608ac02f8a1509ba0382027c00902d6003c01788df00b6006c421800101fa185c2d78f7902ba01045234001801200bc0b5800f056a009c00d80010066013c4d689db035e237c16680e0809f00240b5800f056a009c3ed8e1304f606bc59440338012006c017803280030024017801b000200ce512895702ea11fc6b040018012006c01780011086009c01982930de21c648bf83cf08fe00bc66c802f0b5a013a019c009067e00040b5800f0c2e009c00d81ab035e419c5ae83cf169d00060b58027006601540e0801b005e03f4000884302a63db2000c009001e070400d802f01fa185c0138e992062000491182ed118d0156004800f0382006c01780fd056a185c013806100ca204c02a90310342488c27288c680ab0024007801b005e03f40b582b51086077402a4065803600bc07e8843205d0186004802f001e0ad4013826d01023f244c0402f801211fc00482d3001e185c0238027003619bc090802f078e0184a1b8065010246046424065801200bc030800f0c2e011c33782d3078e0ad4013806500e224944b5893112ea240409291e312f901c6004800f0c2e011c017866f1cce018416983c7286e009c15a801b024203b40614065801200bc030800f0c2e011c33782d3078e05ac4b38b6b1b3a1204039402f801201c403b8967005e02344b5402f80ee006c090816b004e020c37486f10e3200bc4808a2d035e142a017c009001e0ad4492801b12ae185c02380270cde49942d7813b00820194310845112de0cfc01793d281070024013800f056a01dc492801b12ae01c40b58617008e19bca21890124ca16bc09d804112de021c39f84810105021e304816b039a009c13d86f5053d01de004801b001e0ad401380770e921bcc0438c3501da492c609408780ee1d24379801b010e02246b04087801205ac01380770e921bcca218071001e0ad400d808701122d742d7804103c6022a044d38b004d021e004816b00e2006c0438481088a016c1e7812306e63f12043c16b004e01dc3a486f3003603446b44077801201c400d808900ee021c6b48d61011b1204004816b001e185c00d84450256056c091837321f5021e0048087004d0226004800f056a009c00d8087186901de0048071003605ac0078617008e0ad4013866f00ee49942d7813b0082078c240808d291a02240e68d6e811b006c6b0806322fd022e6b781cd090202260b5844500b6048c7cc4077801201c400d8027011201dc0438b5c81130024013801b190a021e0768481011d01de0b58027035e01c42d5801b028501c6004801b0242) (q (ReplayFast.packedGroup 5 0x6c003807302420014005801d00e226e4007400b8036001c039812101220012003c17f00ea002c003809a8017006c6b081210009001e00d807502d635840908015001e001c6ce800982b600d2003c07513724bfa002c43d0bae17648ba40038036009a000c00300020a9c040400380aa000600a80010006002403f8005000e268403a862500161114009804103a6012401f400b800a0004001807f000e002431280388013002c001801b06e6022404e80571026002402e400b8006006c409800b00120f0a005c00100fe00140bb82b10cbd002600080050006006c5308813000e18940aa82ad0101001e00180170046001c00d8378800f001c034806d00d6000c000807f00ea189442487cf0b5a14a405084d52bf200b40108a730fa5001e01180170006006c1ba400380360004040800100ea00140838761000e1134063800301c600240188149108500260008075000e113406388cd088a01fc03b8625000a067404781491eee02642a6816c80070064000807500fe01dc31280fd27221d840018445000e009426a83c7008a04fc06c802880074f0c07e800100ea01dc31280b7026e453c001801e800f109c041400380ea028c004400180ea003c001800502fa00040038015001a004415780c50a9e002a006c00d012a015c00981d300362772006c005001a004c222801103b60abc06284fd13c20022008c0050326156a006c42d03a6003427e805f01621552006c0850011002e017816a8013015c0544007800e00547cf40078002001c31f82d500a6024c02b81c10aa20f0a003c0030002001400480070566544c143801500761d8405c8e3113f25522003c0010aa2001a004c163000200140be800700a2017c02d854d02661d840a28e310036035406483f1016d001e00a83568007005400183570026001c000805f02fa016400d800b001200fa005c01303a602bc01b40078002017c03d4003919a01ba000c00f0006005400d80010ec20d5c025852914c100060008015088a13540038fb307d20fe400840078002005402184451d2a302c7d380bf14b63efc1288fb5084200ac001916d000e051c0438c53001a3ec40ac800a8057010c001801500360014083804b088a052426a83f90e5a00aa025c76106ae2b74294804d102651ec0e34043800a000c00d81070411000e00080151f6a000c0298fbd06ae18f431f8157088a010c7d9819107f2032c05a814e800700047c38fb514ba05f400a801b00a2000c07e93c300821d8422288cd026e083c6058a5b00de3e847d38fbf1f62371c10a80bf0842056418481948093018c22280b3002603b403e403782d6493c04a80570026) (ReplayFast.packedGroup 3 0xea00240008005123225f4001890102d6027c0d780068007006c00185af000a00044be861d024224640048975001e26e416a945b014a24c2004c00500c1000e00d8001000a24644be895712d60fbc001894b25f612ec0334003800a25ac48c800112fa0fbc0308003013e001e38589308007001448c8001000625f403081311261000e00289190006001c25e80ef12d60014001891902d60024019800e800f237c002c0750036001c00280ed00e605fc0314005800a001e01e817f008d001603a801b000e01cc090816b000a019400a8008800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38492 : (runProg 6 (evenMask 217) (s38492,get4 s38492 0) p38492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h56 h64 h68 h75 h76 h80 h84 h87 h90 h93 h107 h108 h117 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u75 Z2219 75) 107) 108)
  have u111 := (R u108 (R u107 (R u75 Z2222 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2224 75) 107) 108)
  have u123 := (R u108 (R u107 (R u75 Z2225 75) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s38492 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4179 u56 56) u84 84) u120 120),Z6931,(R u1 Z4 1)⟩,⟨Z1038,Z4990,Z1038,Z1038⟩,⟨Z1969,(R (R Z5414 u90 90) u117 117),Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R Z6008 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,(R (R Z4580 u56 56) u120 120),(R Z7522 u28 28),Z289⟩,⟨(R u57 Z1248 57),(R (R Z5087 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5545 u93 93),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3325,(R Z6362 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z7832 u99 99),(R Z491 u90 90)⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z5189 u84 84) u117 117),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u121 Z2542 121),Z5680,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R (R Z6542 u28 28) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u16 Z779 16),(R Z4904 u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1788,(R (R Z5313 u90 90) u93 93),Z1788,Z1788⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5819 u117 117),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3823,(R Z6793 u68 68),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4272 u90 90),(R Z7058 u28 28),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),Z5016,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z5451 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6050,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4684 u56 56) u120 120),(R (R Z7590 u28 28) u99 99),(R u71 Z318 71)⟩,⟨Z1368,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1368,Z1368⟩,⟨Z2321,(R Z5576 u93 93),Z2321,Z2321⟩,⟨Z3380,Z6406,Z3380,Z3380⟩⟩,⟨⟨Z629,(R Z4807 u76 76),Z629,Z629⟩,⟨(R Z1657 u80 80),Z5212,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2592,(R (R Z5714 u56 56) u120 120),Z2592,Z2592⟩,⟨Z3649,Z6580,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),Z4927,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u44 44),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 Z2777 62),(R (R Z5844 u56 56) u120 120),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,(R (R Z6819 u28 28) u68 68),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4372 u93 93),(R Z7128 u28 28),(R u1 Z45 1)⟩,⟨Z1124,(R (R Z5044 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2071,Z5488,Z2071,Z2071⟩,⟨(R u126 Z3204 126),Z6095,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4727 u56 56) u120 120),(R Z7672 u99 99),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5138 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2370,Z5609,Z2370,Z2370⟩,⟨Z3472,Z6448,Z3472,Z3472⟩⟩,⟨⟨Z686,(R Z4836 u76 76),Z686,Z686⟩,⟨Z1714,Z5245,Z1714,Z1714⟩,⟨Z2626,(R (R Z5740 u56 56) u120 120),Z2626,Z2626⟩,⟨Z3708,(R Z6650 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4946 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1908,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1908,Z1908⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z5871 u117 117),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z6855 u68 68),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4452,(R (R Z7355 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R Z5066 u84 84),Z1187,Z1187⟩,⟨Z2145,(R Z5514 u93 93),Z2145,Z2145⟩,⟨(R Z3259 u123 123),Z6248,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4749 u76 76),(R (R Z7749 u28 28) u99 99),(R u65 Z430 65)⟩,⟨Z1564,(R (R Z5168 u84 84) u117 117),Z1564,Z1564⟩,⟨Z2425,(R (R Z5644 u56 56) u120 120),Z2425,Z2425⟩,⟨Z3531,Z6502,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),(R Z4881 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z5285,Z1750,Z1750⟩,⟨Z2669,(R (R Z5771 u56 56) u120 120),Z2669,Z2669⟩,⟨Z3756,(R Z6717 u68 68),Z3756,Z3756⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4968 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1945,(R Z5380 u90 90),Z1945,Z1945⟩,⟨(R u57 Z2948 57),(R Z5974 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4083,(R Z6891 u28 28),Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4188 u84 84),(R Z6964 u99 99),(R u1 Z11 1)⟩,⟨Z1049,(R (R Z4999 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1974,(R Z5421 u93 93),Z1974,Z1974⟩,⟨(R u57 Z3033 57),(R (R Z6020 u68 68) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z293,Z4624,(R Z7529 u28 28),Z293⟩,⟨(R u121 Z1277 121),(R Z5092 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5550 u93 93),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3333,(R Z6374 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R Z4787 u76 76) u90 90),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u16 Z1614 16),(R Z5195 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2560,Z5693,Z2560,Z2560⟩,⟨Z3615,(R Z6550 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z811,(R Z4910 u84 84),Z811,Z811⟩,⟨Z1818,(R Z5317 u90 90),Z1818,Z1818⟩,⟨Z2722,(R Z5824 u117 117),Z2722,Z2722⟩,⟨Z3839,(R Z6797 u68 68),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4291 u90 90),Z7082,(R u65 Z33 65)⟩,⟨Z1105,Z5020,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R (R Z5461 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),Z6058,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4699 u56 56) u120 120),(R Z7595 u28 28),(R u71 Z326 71)⟩,⟨(R u75 Z1375 75),(R Z5115 u84 84),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R (R Z2347 u105 105) u111 111),(R (R Z5582 u93 93) u117 117),(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,⟨Z3386,Z6416,Z3386,Z3386⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4816 u76 76) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5219 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z5726,Z2602,Z2602⟩,⟨Z3661,Z6596,Z3661,Z3661⟩⟩,⟨⟨Z859,Z4932,Z859,Z859⟩,⟨(R u108 Z1861 108),(R Z5341 u90 90),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2790 62),(R (R Z5850 u56 56) u120 120),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3878,(R Z6830 u68 68),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4396 u93 93),(R (R Z7134 u28 28) u111 111),(R u65 Z69 65)⟩,⟨Z1128,Z5050,Z1128,Z1128⟩,⟨(R Z2079 u120 120),Z5494,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3208 126),Z6124,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4735 u76 76) u90 90),(R Z7692 u28 28),(R u71 Z370 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2384 126),Z5615,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z6460,Z3498,Z3498⟩⟩,⟨⟨(R Z699 u80 80),(R Z4853 u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1724,Z5261,Z1724,Z1724⟩,⟨Z2634,Z5746,Z2634,Z2634⟩,⟨Z3715,Z6666,Z3715,Z3715⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4950 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5366 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2876 u87 87) u120 120),Z5906,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,⟨(R Z4012 u76 76),(R (R Z6864 u68 68) u99 99),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,Z7490,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2160 u44 44),(R Z5520 u93 93),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3293 126),Z6264,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z452,(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z7754 u28 28),Z452⟩,⟨Z1571,(R (R Z5174 u84 84) u117 117),Z1571,Z1571⟩,⟨(R u16 Z2463 16),(R Z5649 u117 117),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3563,Z6510,Z3563,Z3563⟩⟩,⟨⟨(R u16 Z759 16),(R (R Z4890 u76 76) u117 117),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1754,Z5292,Z1754,Z1754⟩,⟨Z2676,(R (R Z5776 u56 56) u120 120),Z2676,Z2676⟩,⟨Z3775,(R Z6722 u68 68),Z3775,Z3775⟩⟩,⟨⟨Z974,(R Z4973 u93 93),Z974,Z974⟩,⟨Z1951,(R (R Z5393 u90 90) u117 117),Z1951,Z1951⟩,⟨(R u121 Z2958 121),(R Z5982 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4111 u56 56) u120 120),Z6895,(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4243 u56 56) u120 120),(R Z6982 u28 28),(R u1 Z16 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5006,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5426 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6028 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z297,Z4647,(R Z7568 u28 28),Z297⟩,⟨(R Z1312 u28 28),(R (R (R Z5099 u56 56) u84 84) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2302,(R (R (R Z5563 u56 56) u93 93) u120 120),Z2302,Z2302⟩,⟨Z3352,Z6384,Z3352,Z3352⟩⟩,⟨⟨Z606,(R (R Z4792 u76 76) u90 90),Z606,Z606⟩,⟨Z1639,(R Z5201 u90 90),Z1639,Z1639⟩,⟨Z2581,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2581,Z2581⟩,⟨Z3632,(R Z6562 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),(R Z4915 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R Z5326 u90 90),Z1824,Z1824⟩,⟨Z2732,Z5831,Z2732,Z2732⟩,⟨Z3860,(R Z6806 u68 68),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7093,(R u1 Z37 1)⟩,⟨Z1109,(R (R Z5033 u56 56) u120 120),Z1109,Z1109⟩,⟨Z2048,Z5467,Z2048,Z2048⟩,⟨(R u126 Z3195 126),Z6068,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4708,(R Z7617 u99 99),(R u7 Z335 7)⟩,⟨(R u75 Z1384 75),(R Z5120 u84 84),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u62 Z2356 62),(R Z5586 u93 93),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3441,(R Z6424 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u16 Z653 16),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u1 Z1675 1),(R Z5224 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2610,Z5730,Z2610,Z2610⟩,⟨Z3672,(R Z6620 u111 111),Z3672,Z3672⟩⟩,⟨⟨Z877,(R Z4937 u90 90),Z877,Z877⟩,⟨Z1879,(R Z5346 u90 90),Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R Z5859 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3882,(R (R Z6839 u28 28) u68 68),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4411 u56 56) u93 93) u120 120),Z7158,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5500 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3228,(R Z6142 u99 99),Z3228,Z3228⟩⟩,⟨⟨(R u1 Z396 1),(R Z4739 u76 76),(R (R Z7734 u28 28) u99 99),(R u1 Z396 1)⟩,⟨(R u126 Z1541 126),(R Z5150 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2391 126),Z5630,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3506,Z6476,Z3506,Z3506⟩⟩,⟨⟨Z703,(R Z4862 u76 76),Z703,Z703⟩,⟨Z1734,Z5266,Z1734,Z1734⟩,⟨Z2646,(R (R Z5750 u56 56) u120 120),Z2646,Z2646⟩,⟨Z3738,Z6688,Z3738,Z3738⟩⟩,⟨⟨Z938,Z4955,Z938,Z938⟩,⟨Z1926,(R Z5371 u90 90),Z1926,Z1926⟩,⟨(R u57 Z2940 57),Z5934,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4052 u84 84),(R Z6876 u68 68),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨Z247,Z4524,Z7501,Z247⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u108 Z2175 108),(R Z5534 u93 93),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3306 126),(R Z6284 u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z460,(R (R Z4761 u76 76) u84 84),(R Z7762 u28 28),Z460⟩,⟨Z1578,(R Z5178 u84 84),Z1578,Z1578⟩,⟨(R (R Z2504 u80 80) u111 111),Z5653,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3569,(R Z6524 u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u16 Z769 16),(R Z4896 u76 76),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨Z1758,(R (R Z5300 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2686,Z5782,Z2686,Z2686⟩,⟨Z3782,(R Z6737 u68 68),Z3782,Z3782⟩⟩,⟨⟨Z982,(R Z4978 u93 93),Z982,Z982⟩,⟨Z1956,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1956,Z1956⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z5990 u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4136 u84 84) u93 93),Z6900,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4263 u90 90),(R Z6995 u28 28),(R u65 Z21 65)⟩,⟨Z1082,Z5011,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5436,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3119 u123 123),Z6032,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4664 u56 56) u120 120),(R Z7581 u99 99),(R u7 Z311 7)⟩,⟨Z1359,(R (R Z5107 u84 84) u93 93),Z1359,Z1359⟩,⟨Z2313,(R Z5570 u93 93),Z2313,Z2313⟩,⟨Z3359,Z6395,Z3359,Z3359⟩⟩,⟨⟨Z620,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z620,Z620⟩,⟨(R Z1653 u80 80),(R Z5207 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2586,Z5709,Z2586,Z2586⟩,⟨Z3642,Z6570,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R Z4921 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R (R Z5330 u90 90) u93 93),Z1831,Z1831⟩,⟨Z2741,(R (R Z5836 u56 56) u120 120),Z2741,Z2741⟩,⟨Z3864,(R Z6813 u68 68),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4312 u90 90),(R Z7108 u28 28),(R u1 Z41 1)⟩,⟨Z1118,(R Z5038 u117 117),Z1118,Z1118⟩,⟨(R Z2055 u56 56),Z5481,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3200 126),Z6081,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4717 u117 117),(R Z7633 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5127 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2364 62),Z5600,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3458,Z6432,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z663 16),(R Z4830 u76 76),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1695 65),(R Z5233 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,(R Z5734 u117 117),Z2619,Z2619⟩,⟨Z3691,(R Z6632 u99 99),Z3691,Z3691⟩⟩,⟨⟨Z887,(R Z4941 u90 90),Z887,Z887⟩,⟨Z1895,(R Z5352 u90 90),Z1895,Z1895⟩,⟨Z2838,(R (R Z5866 u56 56) u120 120),Z2838,Z2838⟩,⟨(R Z3983 u76 76),(R (R Z6843 u28 28) u68 68),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨Z161,(R Z4420 u93 93),Z7337,Z161⟩,⟨(R u7 Z1146 7),(R Z5058 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2105 u43 43),(R (R Z5507 u56 56) u120 120),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z3232 u64 64),Z6164,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4745 u76 76),(R (R Z7745 u28 28) u111 111),(R u65 Z418 65)⟩,⟨Z1553,(R Z5155 u84 84),Z1553,Z1553⟩,⟨Z2411,(R Z5634 u117 117),Z2411,Z2411⟩,⟨Z3519,Z6492,Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4866 u76 76),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1743,Z5271,Z1743,Z1743⟩,⟨(R (R Z2664 u99 99) u123 123),(R Z5764 u117 117),(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,⟨Z3750,Z6710,Z3750,Z3750⟩⟩,⟨⟨Z943,Z4960,Z943,Z943⟩,⟨Z1934,(R Z5376 u90 90),Z1934,Z1934⟩,⟨(R u57 Z2944 57),(R Z5954 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4068 u93 93),Z6887,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4544 u56 56) u120 120),(R Z7512 u28 28),Z270⟩,⟨Z1235,(R (R Z5081 u84 84) u90 90),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3319,Z6354,Z3319,Z3319⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4768 u76 76) u90 90),(R Z7801 u99 99),(R (R Z487 u76 76) u90 90)⟩,⟨Z1589,(R (R Z5183 u84 84) u117 117),Z1589,Z1589⟩,⟨(R u57 Z2515 57),Z5665,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,Z6532,Z3589,Z3589⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z4900 u76 76) u117 117),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1762,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1762,Z1762⟩,⟨Z2700,(R (R Z5787 u56 56) u120 120),Z2700,Z2700⟩,⟨Z3801,(R Z6746 u68 68),Z3801,Z3801⟩⟩,⟨⟨(R Z992 u28 28),Z4984,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1963,(R Z5406 u90 90),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5998 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4171 u84 84),(R Z6925 u99 99),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z6949 u28 28),(R u1 Z5 1)⟩,⟨Z1044,Z4991,Z1044,Z1044⟩,⟨Z1971,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1971,Z1971⟩,⟨(R u57 Z3022 57),(R Z6010 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,Z4585,(R Z7523 u28 28),Z290⟩,⟨(R u57 Z1253 57),(R (R Z5088 u84 84) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2279 108),(R (R Z5547 u93 93) u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3326,Z6366,Z3326,Z3326⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4784 u76 76) u90 90),Z7835,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1604 u87 87),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u121 Z2547 121),(R (R Z5684 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R (R Z6544 u28 28) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4905 u84 84) u90 90),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1789 u43 43),(R Z5314 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2716 u84 84),(R (R Z5820 u56 56) u120 120),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3830,(R Z6794 u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4276 u90 90),(R Z7061 u99 99),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R Z5017 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z5456,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6052,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4688,(R Z7591 u28 28),(R u71 Z320 71)⟩,⟨(R u75 Z1370 75),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R (R Z2342 u105 105) u111 111),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,⟨Z3382,Z6408,Z3382,Z3382⟩⟩,⟨⟨Z632,(R (R Z4809 u76 76) u117 117),Z632,Z632⟩,⟨(R Z1658 u80 80),Z5215,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2596,Z5715,Z2596,Z2596⟩,⟨Z3651,Z6582,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),Z4929,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1855 108),(R (R Z5338 u90 90) u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2780 62),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3875,(R Z6820 u68 68),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4376 u93 93),(R Z7129 u28 28),(R u65 Z66 65)⟩,⟨Z1125,Z5045,Z1125,Z1125⟩,⟨Z2074,(R Z5490 u117 117),Z2074,Z2074⟩,⟨(R u126 Z3205 126),Z6100,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4728 u56 56) u120 120),Z7680,(R u7 Z344 7)⟩,⟨Z1459,(R Z5140 u84 84),Z1459,Z1459⟩,⟨(R u126 Z2377 126),Z5610,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,Z6450,Z3475,Z3475⟩⟩,⟨⟨Z687,(R Z4837 u76 76),Z687,Z687⟩,⟨Z1715,(R (R Z5255 u56 56) u120 120),Z1715,Z1715⟩,⟨Z2630,Z5741,Z2630,Z2630⟩,⟨Z3710,(R Z6652 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R Z913 u84 84),(R Z4947 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,(R Z5362 u90 90),Z1919,Z1919⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R Z5872 u56 56) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,⟨(R Z3997 u76 76),(R (R Z6856 u68 68) u99 99),(R Z3997 u76 76),(R Z3997 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4459 u56 56) u120 120),(R Z7357 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z5067 u84 84),Z1193,Z1193⟩,⟨Z2154,(R Z5516 u93 93),Z2154,Z2154⟩,⟨(R (R Z3260 u111 111) u123 123),Z6252,(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨Z440,(R Z4750 u76 76),(R (R (R Z7751 u28 28) u99 99) u111 111),Z440⟩,⟨Z1566,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1566,Z1566⟩,⟨(R Z2426 u43 43),Z5646,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3545,Z6504,Z3545,Z3545⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4883 u76 76),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1751,Z5287,Z1751,Z1751⟩,⟨Z2670,Z5772,Z2670,Z2670⟩,⟨Z3760,(R Z6718 u68 68),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z4969 u93 93),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1948,(R Z5381 u90 90),Z1948,Z1948⟩,⟨(R u121 Z2950 121),(R Z5976 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4084,Z6892,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4203,(R Z6972 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5002,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1975,(R Z5423 u93 93),Z1975,Z1975⟩,⟨Z3071,(R Z6022 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z294,Z4632,(R Z7530 u28 28),Z294⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5094 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2295,(R Z5559 u93 93),Z2295,Z2295⟩,⟨Z3337,(R Z6376 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R Z4788 u76 76) u90 90),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5196 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R (R Z5695 u56 56) u120 120),Z2570,Z2570⟩,⟨Z3616,(R Z6552 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z814 1),(R Z4911 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R Z5320 u90 90),Z1819,Z1819⟩,⟨Z2723,(R (R Z5825 u56 56) u120 120),Z2723,Z2723⟩,⟨Z3854,(R (R Z6799 u68 68) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4292 u90 90),Z7084,(R (R u65 Z34 65) u67 67)⟩,⟨Z1106,Z5029,Z1106,Z1106⟩,⟨(R (R Z2024 u99 99) u111 111),Z5463,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R u62 Z3182 62),(R Z6062 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4700 u56 56) u120 120),(R Z7596 u28 28),(R u71 Z331 71)⟩,⟨Z1378,(R Z5116 u84 84),Z1378,Z1378⟩,⟨Z2348,(R (R Z5583 u93 93) u117 117),Z2348,Z2348⟩,⟨Z3388,Z6418,Z3388,Z3388⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4819 u76 76) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1668 1),Z5220,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2605,Z5727,Z2605,Z2605⟩,⟨Z3663,Z6600,Z3663,Z3663⟩⟩,⟨⟨Z864,(R Z4933 u117 117),Z864,Z864⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z5342 u90 90),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u62 Z2792 62),(R (R Z5851 u56 56) u120 120),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3879,(R (R Z6832 u68 68) u99 99),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4400 u93 93),(R Z7135 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),(R Z5495 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3209 126),(R Z6130 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4736 u76 76),(R Z7695 u28 28),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1470 u30 30),(R Z5146 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2386 126),Z5616,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6464,Z3500,Z3500⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1726,Z5262,Z1726,Z1726⟩,⟨Z2635,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2635,Z2635⟩,⟨Z3733,Z6672,Z3733,Z3733⟩⟩,⟨⟨Z917,(R Z4951 u90 90),Z917,Z917⟩,⟨(R Z1923 u117 117),(R Z5367 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2877 u87 87) u117 117),Z5918,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R Z4019 u76 76),(R (R Z6867 u68 68) u99 99),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4467,(R Z7491 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5071 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2161,(R Z5524 u93 93),Z2161,Z2161⟩,⟨(R u126 Z3294 126),(R Z6268 u99 99),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z453,(R (R Z4755 u76 76) u84 84),(R Z7757 u28 28),Z453⟩,⟨Z1572,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1572,Z1572⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5650 u56 56) u120 120),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3564,Z6512,Z3564,Z3564⟩⟩,⟨⟨(R u16 Z764 16),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1755,(R (R Z5295 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2680,Z5777,Z2680,Z2680⟩,⟨Z3776,(R (R Z6724 u68 68) u99 99),Z3776,Z3776⟩⟩,⟨⟨Z976,(R (R Z4975 u93 93) u117 117),Z976,Z976⟩,⟨Z1952,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1952,Z1952⟩,⟨(R u121 Z2960 121),(R Z5984 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4112 u56 56) u120 120),Z6896,(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4244 u56 56) u120 120),Z6990,(R u1 Z17 1)⟩,⟨Z1076,(R Z5008 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6029,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z298,Z4648,(R Z7571 u99 99),Z298⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5101 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2304,(R Z5565 u93 93),Z2304,Z2304⟩,⟨Z3353,(R Z6390 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z609,(R (R Z4793 u76 76) u90 90),Z609,Z609⟩,⟨Z1641,(R (R Z5204 u90 90) u117 117),Z1641,Z1641⟩,⟨Z2582,(R Z5704 u117 117),Z2582,Z2582⟩,⟨Z3633,(R Z6563 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4917 u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1825,(R (R Z5327 u90 90) u93 93),Z1825,Z1825⟩,⟨Z2735,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2735,Z2735⟩,⟨Z3861,(R Z6807 u68 68),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7096,(R u1 Z38 1)⟩,⟨Z1113,Z5034,Z1113,Z1113⟩,⟨Z2052,(R Z5469 u117 117),Z2052,Z2052⟩,⟨(R u126 Z3197 126),Z6072,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7622,(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1389 u123 123),(R Z5121 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u62 Z2358 62),Z5591,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3443,Z6426,Z3443,Z3443⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4824 u76 76) u93 93),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u1 Z1677 1),(R Z5228 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2611,Z5731,Z2611,Z2611⟩,⟨Z3675,Z6622,Z3675,Z3675⟩⟩,⟨⟨Z879,(R (R Z4938 u90 90) u93 93),Z879,Z879⟩,⟨Z1888,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1888,Z1888⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z5860 u56 56) u120 120),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z3973 u76 76),(R (R Z6840 u28 28) u68 68),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4412 u56 56) u93 93) u120 120),Z7309,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5055 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),Z5502,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3229,Z6152,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z404 1),(R Z4740 u76 76),(R (R Z7741 u28 28) u99 99),(R u1 Z404 1)⟩,⟨(R u126 Z1542 126),(R Z5151 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2393 126),Z5631,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,(R Z6484 u111 111),Z3512,Z3512⟩⟩,⟨⟨(R Z704 u80 80),(R Z4863 u76 76),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1735,Z5267,Z1735,Z1735⟩,⟨(R (R Z2660 u99 99) u123 123),(R (R Z5751 u56 56) u120 120),(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,⟨Z3739,(R Z6702 u111 111),Z3739,Z3739⟩⟩,⟨⟨Z940,Z4956,Z940,Z940⟩,⟨Z1928,(R Z5372 u90 90),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z5942 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4056,(R (R Z6881 u68 68) u111 111),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z267,Z4528,(R Z7502 u28 28),Z267⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5075 u84 84) u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u108 Z2177 108),(R Z5535 u93 93),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3315 u120 120),Z6292,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z462,(R (R Z4762 u76 76) u84 84),(R (R Z7766 u28 28) u111 111),Z462⟩,⟨Z1579,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1579,Z1579⟩,⟨Z2507,Z5656,Z2507,Z2507⟩,⟨Z3570,Z6526,Z3570,Z3570⟩⟩,⟨⟨(R u16 Z770 16),(R Z4897 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1759,Z5301,Z1759,Z1759⟩,⟨(R Z2691 u56 56),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3783,(R (R Z6738 u28 28) u68 68),Z3783,Z3783⟩⟩,⟨⟨Z983,Z4980,Z983,Z983⟩,⟨Z1957,(R Z5401 u90 90),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z5992 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4139 u84 84),Z6920,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4264 u90 90),(R Z6996 u28 28),(R u65 Z22 65)⟩,⟨Z1083,Z5013,Z1083,Z1083⟩,⟨(R u7 Z1992 7),Z5438,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3124,Z6040,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z314 7),Z4667,Z7586,(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R (R Z5108 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,(R Z5571 u93 93),Z2318,Z2318⟩,⟨Z3372,Z6398,Z3372,Z3372⟩⟩,⟨⟨Z621,(R (R Z4797 u76 76) u90 90),Z621,Z621⟩,⟨Z1654,(R Z5208 u93 93),Z1654,Z1654⟩,⟨Z2587,Z5710,Z2587,Z2587⟩,⟨Z3644,Z6572,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),Z4922,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R (R Z5333 u90 90) u93 93),Z1834,Z1834⟩,⟨Z2744,(R Z5839 u117 117),Z2744,Z2744⟩,⟨Z3866,(R Z6816 u68 68),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4348,Z7116,(R u1 Z42 1)⟩,⟨Z1119,(R (R Z5039 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2058,Z5482,Z2058,Z2058⟩,⟨(R u126 Z3201 126),Z6084,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4719 u117 117),Z7641,(R u7 Z340 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5128 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2365 62),Z5601,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,(R Z6438 u111 111),Z3469,Z3469⟩⟩,⟨⟨(R Z677 u30 30),(R Z4832 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5234 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R (R Z5735 u56 56) u120 120),Z2620,Z2620⟩,⟨Z3696,(R Z6636 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z897,(R Z4942 u90 90),Z897,Z897⟩,⟨Z1897,(R Z5355 u90 90),Z1897,Z1897⟩,⟨Z2839,(R (R Z5867 u56 56) u120 120),Z2839,Z2839⟩,⟨(R (R Z3985 u76 76) u90 90),(R (R (R Z6845 u28 28) u68 68) u111 111),(R (R Z3985 u76 76) u90 90),(R (R Z3985 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z162,Z4441,Z7338,Z162⟩,⟨(R u7 Z1148 7),(R Z5060 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5508,Z2136,Z2136⟩,⟨(R Z3233 u64 64),Z6168,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4746 u76 76),(R Z7746 u28 28),(R u65 Z421 65)⟩,⟨Z1554,(R Z5156 u84 84),Z1554,Z1554⟩,⟨Z2415,(R (R Z5635 u56 56) u120 120),Z2415,Z2415⟩,⟨Z3521,(R Z6493 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4867 u76 76),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1744,(R Z5273 u117 117),Z1744,Z1744⟩,⟨(R (R Z2665 u99 99) u123 123),(R (R Z5765 u56 56) u120 120),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3752,Z6712,Z3752,Z3752⟩⟩,⟨⟨Z958,(R (R Z4963 u56 56) u120 120),Z958,Z958⟩,⟨Z1935,(R Z5377 u90 90),Z1935,Z1935⟩,⟨(R u57 Z2945 57),(R Z5956 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4072,Z6888,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z271,Z4559,Z7513,Z271⟩,⟨(R u57 Z1239 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5540 u93 93),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3321,Z6356,Z3321,Z3321⟩⟩,⟨⟨(R Z488 u76 76),(R Z4771 u76 76),Z7810,(R Z488 u76 76)⟩,⟨Z1598,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1598,Z1598⟩,⟨(R u57 Z2518 57),Z5666,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R Z6534 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u16 Z775 16),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1763,(R Z5309 u117 117),Z1763,Z1763⟩,⟨Z2706,Z5788,Z2706,Z2706⟩,⟨Z3803,(R Z6765 u68 68),Z3803,Z3803⟩⟩,⟨⟨(R Z996 u28 28),(R Z4987 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1965,(R Z5407 u90 90),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6000 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4172 u84 84),Z6926,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4184 u84 84),Z6957,(R u1 Z6 1)⟩,⟨Z1046,Z4992,Z1046,Z1046⟩,⟨Z1972,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1972,Z1972⟩,⟨(R u57 Z3029 57),(R Z6012 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z291,Z4587,(R (R Z7524 u28 28) u99 99),Z291⟩,⟨(R u57 Z1254 57),(R Z5090 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2280 108),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3327,Z6368,Z3327,Z3327⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R (R Z4785 u76 76) u90 90) u93 93),Z7848,(R u107 (R u75 Z532 75) 107)⟩,⟨(R (R Z1605 u87 87) u93 93),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u121 Z2548 121),(R (R Z5690 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z6546 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u16 Z782 16),(R Z4906 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1790 u43 43),(R Z5315 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),Z5821,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3833,(R Z6795 u68 68),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4283 u90 90),Z7062,(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),(R (R Z5018 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2007 71),Z5457,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6054,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4692,(R Z7592 u28 28),(R u71 Z322 71)⟩,⟨Z1372,(R (R Z5113 u84 84) u93 93),Z1372,Z1372⟩,⟨(R (R Z2344 u105 105) u111 111),(R Z5580 u93 93),(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,⟨Z3384,(R Z6410 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4810 u56 56) u76 76) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,Z5216,Z1659,Z1659⟩,⟨Z2598,Z5716,Z2598,Z2598⟩,⟨Z3656,Z6584,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z854 65),Z4930,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1856,(R (R Z5339 u90 90) u93 93),Z1856,Z1856⟩,⟨(R u62 Z2781 62),(R Z5848 u117 117),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3876,(R (R Z6822 u68 68) u99 99),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4391 u93 93),(R (R Z7130 u28 28) u99 99),(R u65 Z67 65)⟩,⟨Z1126,Z5046,Z1126,Z1126⟩,⟨(R Z2077 u120 120),(R (R Z5491 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3206 126),Z6108,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4733 u76 76) u84 84),(R Z7689 u28 28),(R u71 Z363 71)⟩,⟨Z1461,(R Z5141 u84 84),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z5611,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,Z6452,Z3488,Z3488⟩⟩,⟨⟨Z695,(R (R (R Z4846 u56 56) u76 76) u120 120),Z695,Z695⟩,⟨Z1720,Z5258,Z1720,Z1720⟩,⟨Z2631,Z5742,Z2631,Z2631⟩,⟨Z3712,Z6656,Z3712,Z3712⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4948 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5363 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z5874 u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R Z4000 u76 76),(R Z6858 u68 68),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4460 u56 56) u120 120),(R Z7360 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,(R Z5068 u84 84),Z1199,Z1199⟩,⟨(R Z2157 u44 44),(R (R (R Z5518 u56 56) u93 93) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z6256 u28 28),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z446,(R (R Z4751 u76 76) u84 84),(R (R Z7752 u28 28) u99 99),Z446⟩,⟨Z1568,(R Z5171 u84 84),Z1568,Z1568⟩,⟨(R Z2427 u43 43),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3547,(R Z6506 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4885 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z5288 u117 117),Z1752,Z1752⟩,⟨Z2674,Z5773,Z2674,Z2674⟩,⟨Z3762,(R Z6719 u68 68),Z3762,Z3762⟩⟩,⟨⟨Z971,(R Z4971 u93 93),Z971,Z971⟩,⟨Z1949,(R Z5390 u90 90),Z1949,Z1949⟩,⟨(R u121 Z2951 121),(R Z5978 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4104,Z6893,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4227,Z6976,(R u1 Z14 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5004,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1976,(R Z5424 u93 93),Z1976,Z1976⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6024 u68 68),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z295,(R Z4636 u117 117),Z7559,Z295⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5096 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2299,(R Z5561 u93 93),Z2299,Z2299⟩,⟨Z3339,Z6380,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4789 u76 76) u90 90),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1633,(R Z5197 u90 90),Z1633,Z1633⟩,⟨Z2576,Z5696,Z2576,Z2576⟩,⟨Z3619,(R (R Z6558 u28 28) u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),(R Z4913 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,(R Z5321 u90 90),Z1821,Z1821⟩,⟨Z2726,(R Z5828 u117 117),Z2726,Z2726⟩,⟨Z3858,(R Z6804 u68 68),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4300 u90 90) u117 117),(R Z7085 u28 28),Z35⟩,⟨Z1107,Z5030,Z1107,Z1107⟩,⟨Z2030,Z5465,Z2030,Z2030⟩,⟨(R u62 Z3191 62),(R Z6064 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z4704,(R Z7612 u99 99),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R u75 Z1379 75),(R Z5117 u84 84),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u62 Z2351 62),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,Z6420,Z3390,Z3390⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4820 u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),Z5221,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,(R Z5728 u117 117),Z2607,Z2607⟩,⟨Z3668,(R Z6602 u99 99),Z3668,Z3668⟩⟩,⟨⟨Z873,(R (R Z4934 u56 56) u120 120),Z873,Z873⟩,⟨Z1871,(R Z5344 u90 90),Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R (R Z5854 u56 56) u120 120),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3880,(R Z6837 u68 68),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4404 u93 93),(R Z7136 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5052 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),(R (R Z5496 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3210 126),(R Z6132 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z387,(R (R Z4737 u76 76) u93 93),Z7732,Z387⟩,⟨(R Z1471 u30 30),(R Z5147 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2388 126),Z5625,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z6468 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R Z701 u80 80),(R Z4857 u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1729,(R Z5264 u117 117),Z1729,Z1729⟩,⟨Z2640,(R Z5748 u117 117),Z2640,Z2640⟩,⟨Z3735,(R Z6680 u111 111),Z3735,Z3735⟩⟩,⟨⟨Z926,(R Z4952 u93 93),Z926,Z926⟩,⟨Z1924,(R (R Z5369 u90 90) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R Z5926 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4023 u76 76),(R (R Z6868 u68 68) u99 99),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4472,Z7499,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5072 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2162 u44 44),(R (R Z5528 u93 93) u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3302 126),Z6272,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z456,(R (R Z4756 u76 76) u84 84),(R (R Z7760 u28 28) u111 111),Z456⟩,⟨Z1574,(R Z5176 u84 84),Z1574,Z1574⟩,⟨(R u108 Z2491 108),(R (R Z5651 u56 56) u120 120),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3566,Z6514,Z3566,Z3566⟩⟩,⟨⟨(R u16 Z765 16),(R Z4893 u76 76),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1756,Z5297,Z1756,Z1756⟩,⟨Z2681,Z5778,Z2681,Z2681⟩,⟨Z3778,(R Z6734 u68 68),Z3778,Z3778⟩⟩,⟨⟨Z977,(R (R (R Z4976 u56 56) u93 93) u120 120),Z977,Z977⟩,⟨Z1953,(R Z5395 u90 90),Z1953,Z1953⟩,⟨(R u121 Z2962 121),(R Z5986 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4124 u84 84),(R Z6898 u111 111),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R Z6993 u28 28),(R u1 Z18 1)⟩,⟨Z1077,(R (R Z5009 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z5429 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3114 108),Z6030,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u7 Z304 7),Z4656,Z7577,(R u7 Z304 7)⟩,⟨Z1341,(R (R Z5104 u84 84) u93 93),Z1341,Z1341⟩,⟨Z2308,(R Z5566 u93 93),Z2308,Z2308⟩,⟨Z3355,(R Z6392 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z615,(R (R Z4794 u76 76) u90 90),Z615,Z615⟩,⟨Z1643,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1643,Z1643⟩,⟨Z2584,(R (R Z5705 u56 56) u120 120),Z2584,Z2584⟩,⟨Z3635,(R Z6566 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1828,(R (R Z5328 u90 90) u93 93),Z1828,Z1828⟩,⟨Z2738,(R Z5834 u117 117),Z2738,Z2738⟩,⟨Z3862,(R (R Z6808 u28 28) u68 68),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4308 u90 90),(R Z7097 u28 28),(R u1 Z39 1)⟩,⟨Z1114,Z5035,Z1114,Z1114⟩,⟨(R Z2053 u56 56),(R (R Z5470 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3198 126),(R Z6076 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7625,(R u7 Z337 7)⟩,⟨Z1427,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1427,Z1427⟩,⟨(R u62 Z2360 62),(R (R Z5595 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,Z6428,Z3446,Z3446⟩⟩,⟨⟨(R u16 Z656 16),(R (R Z4825 u76 76) u93 93),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u1 Z1678 1),(R (R Z5231 u93 93) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2612,Z5732,Z2612,Z2612⟩,⟨Z3677,Z6626,Z3677,Z3677⟩⟩,⟨⟨Z882,(R Z4939 u90 90),Z882,Z882⟩,⟨Z1893,(R Z5350 u90 90),Z1893,Z1893⟩,⟨Z2825,(R (R Z5861 u56 56) u120 120),Z2825,Z2825⟩,⟨(R Z3975 u76 76),(R (R (R Z6841 u28 28) u68 68) u99 99),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨Z157,(R Z4416 u93 93),(R Z7322 u28 28),Z157⟩,⟨(R u7 Z1143 7),Z5056,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3230,(R Z6160 u111 111),Z3230,Z3230⟩⟩,⟨⟨(R u1 Z405 1),(R Z4741 u76 76),(R Z7742 u28 28),(R u1 Z405 1)⟩,⟨(R u126 Z1546 126),(R (R Z5153 u84 84) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),Z5632,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3515,Z6486,Z3515,Z3515⟩⟩,⟨⟨Z705,(R (R Z4864 u76 76) u117 117),Z705,Z705⟩,⟨Z1740,Z5269,Z1740,Z1740⟩,⟨(R Z2661 u123 123),Z5761,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3741,(R Z6704 u111 111),Z3741,Z3741⟩⟩,⟨⟨Z941,Z4958,Z941,Z941⟩,⟨Z1930,(R Z5374 u90 90),Z1930,Z1930⟩,⟨(R u57 Z2942 57),Z5947,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4059 u90 90),(R Z6883 u68 68),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4541 u56 56) u120 120),Z7507,Z268⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5077 u84 84) u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2187 u105 105),(R Z5536 u93 93),(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3317,Z6350,Z3317,Z3317⟩⟩,⟨⟨Z473,(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z7768 u28 28),Z473⟩,⟨Z1585,(R Z5181 u84 84),Z1585,Z1585⟩,⟨(R u57 Z2509 57),(R (R Z5660 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z6528,Z3572,Z3572⟩⟩,⟨⟨(R u16 Z771 16),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1760,Z5302,Z1760,Z1760⟩,⟨Z2694,(R Z5785 u117 117),Z2694,Z2694⟩,⟨Z3789,(R Z6739 u68 68),Z3789,Z3789⟩⟩,⟨⟨Z986,Z4981,Z986,Z986⟩,⟨Z1961,(R Z5402 u90 90),Z1961,Z1961⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5994 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4140 u84 84),(R Z6922 u28 28),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4267 u90 90),(R Z6999 u28 28),(R u65 Z23 65)⟩,⟨Z1088,Z5014,Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R (R Z5440 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6046,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4680 u117 117),(R Z7588 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5109 u84 84) u93 93),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2319,(R (R Z5573 u93 93) u117 117),Z2319,Z2319⟩,⟨Z3373,Z6400,Z3373,Z3373⟩⟩,⟨⟨Z623,(R (R Z4798 u76 76) u90 90),Z623,Z623⟩,⟨(R Z1655 u80 80),Z5210,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2589,Z5711,Z2589,Z2589⟩,⟨Z3645,(R Z6574 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),(R Z4923 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R (R Z5334 u90 90) u93 93),Z1837,Z1837⟩,⟨Z2745,(R (R Z5840 u56 56) u120 120),Z2745,Z2745⟩,⟨Z3868,(R Z6817 u68 68),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4360 u56 56) u120 120),(R Z7118 u28 28),(R u1 Z43 1)⟩,⟨Z1121,Z5041,Z1121,Z1121⟩,⟨Z2061,(R (R Z5485 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u126 Z3202 126),(R Z6092 u111 111),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4723 u56 56) u120 120),(R (R Z7645 u28 28) u99 99),(R u7 Z341 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),(R (R Z5605 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3470,(R Z6440 u111 111),Z3470,Z3470⟩⟩,⟨⟨Z683,(R (R Z4834 u76 76) u117 117),Z683,Z683⟩,⟨(R (R Z1706 u99 99) u105 105),Z5241,(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,⟨Z2623,Z5737,Z2623,Z2623⟩,⟨Z3703,(R (R Z6644 u99 99) u111 111),Z3703,Z3703⟩⟩,⟨⟨Z909,(R Z4944 u90 90),Z909,Z909⟩,⟨Z1899,(R Z5356 u90 90),Z1899,Z1899⟩,⟨Z2840,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2840,Z2840⟩,⟨(R (R Z3988 u76 76) u90 90),(R (R Z6846 u28 28) u68 68),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z163,Z4444,(R Z7340 u111 111),Z163⟩,⟨(R u7 Z1149 7),(R Z5062 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2141,(R Z5511 u93 93),Z2141,Z2141⟩,⟨(R Z3234 u64 64),Z6240,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4747 u76 76) u117 117),(R Z7747 u28 28),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1557,(R Z5165 u84 84),Z1557,Z1557⟩,⟨Z2417,Z5636,Z2417,Z2417⟩,⟨Z3524,(R Z6494 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R Z4876 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R (R Z5274 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2666,Z5766,Z2666,Z2666⟩,⟨Z3753,(R Z6713 u68 68),Z3753,Z3753⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z4965,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1936,(R (R Z5378 u90 90) u117 117),Z1936,Z1936⟩,⟨(R u57 Z2946 57),(R Z5960 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4076,Z6889,Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z287,(R Z4576 u117 117),Z7520,Z287⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5541 u93 93),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3322,Z6358,Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4774 u76 76),(R Z7822 u99 99),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5186 u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2535 121),(R (R Z5669 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z6536 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u16 Z776 16),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1764,(R (R Z5310 u56 56) u120 120),Z1764,Z1764⟩,⟨(R Z2713 u120 120),Z5817,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3805,(R (R Z6769 u28 28) u68 68),Z3805,Z3805⟩⟩,⟨⟨Z1023,(R (R Z4988 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1966,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6002 u68 68) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4176 u84 84) u117 117),Z6927,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4187 u84 84),(R Z6961 u28 28),(R u1 Z7 1)⟩,⟨Z1047,Z4995,Z1047,Z1047⟩,⟨Z1973,(R Z5417 u90 90),Z1973,Z1973⟩,⟨(R u57 Z3031 57),(R (R Z6018 u68 68) u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z292,Z4623,(R Z7526 u28 28),Z292⟩,⟨(R u121 Z1276 121),(R Z5091 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2285 108),(R Z5549 u93 93),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3328,Z6370,Z3328,Z3328⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R Z4786 u76 76) u90 90),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1606,(R Z5193 u90 90),Z1606,Z1606⟩,⟨(R Z2556 u117 117),Z5692,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,(R Z6548 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z783 16),(R Z4908 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1791 u43 43),(R Z5316 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),Z5822,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3835,(R (R Z6796 u28 28) u68 68),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4284 u90 90),Z7063,(R u65 Z32 65)⟩,⟨Z1103,Z5019,Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z5458,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6056,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4696 u117 117),(R (R Z7594 u28 28) u111 111),(R u71 Z324 71)⟩,⟨(R u75 Z1373 75),(R (R Z5114 u84 84) u93 93),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2346 u105 105),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3385,(R Z6412 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z647,(R (R Z4813 u76 76) u93 93),Z647,Z647⟩,⟨(R u1 Z1663 1),(R Z5218 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,Z5725,Z2599,Z2599⟩,⟨Z3658,(R Z6592 u111 111),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z856 65),Z4931,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1858 108),(R Z5340 u90 90),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2789 62),(R Z5849 u117 117),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3877,(R (R Z6829 u28 28) u68 68),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4392 u93 93),(R Z7132 u28 28),(R u65 Z68 65)⟩,⟨Z1127,(R (R Z5048 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2078,Z5493,Z2078,Z2078⟩,⟨(R u126 Z3207 126),Z6118,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4734 u76 76),(R (R Z7690 u28 28) u99 99),(R u71 Z364 71)⟩,⟨Z1464,(R Z5142 u84 84),Z1464,Z1464⟩,⟨(R u126 Z2382 126),(R (R Z5614 u56 56) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3495,(R Z6456 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z696,(R Z4847 u76 76),Z696,Z696⟩,⟨Z1723,Z5260,Z1723,Z1723⟩,⟨Z2632,(R (R Z5744 u56 56) u120 120),Z2632,Z2632⟩,⟨Z3713,(R Z6664 u111 111),Z3713,Z3713⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1921 u117 117),(R Z5365 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),Z5890,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩,⟨(R Z4004 u76 76),(R Z6861 u68 68),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4461,(R Z7367 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,(R (R Z5069 u84 84) u117 117),Z1203,Z1203⟩,⟨(R Z2159 u44 44),(R Z5519 u93 93),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3291 126),Z6260,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z450,(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z7753 u28 28) u99 99),Z450⟩,⟨Z1569,(R Z5172 u84 84),Z1569,Z1569⟩,⟨Z2454,(R Z5648 u117 117),Z2454,Z2454⟩,⟨Z3550,(R Z6508 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1753,(R (R Z5289 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2675,(R Z5775 u117 117),Z2675,Z2675⟩,⟨Z3763,(R Z6720 u68 68),Z3763,Z3763⟩⟩,⟨⟨Z973,(R Z4972 u93 93),Z973,Z973⟩,⟨Z1950,(R Z5391 u90 90),Z1950,Z1950⟩,⟨(R u121 Z2953 121),(R Z5980 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4109 u56 56) u120 120),(R Z6894 u99 99),(R (R Z4109 u56 56) u120 120),(R (R Z4109 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4236,Z6980,(R u1 Z15 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5005,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,(R Z5425 u93 93),Z1977,Z1977⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6026 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4640 u56 56) u120 120),Z7566,Z296⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5097 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2300,(R (R Z5562 u93 93) u117 117),Z2300,Z2300⟩,⟨Z3351,Z6382,Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R Z4791 u76 76) u90 90),Z599,Z599⟩,⟨Z1637,(R Z5198 u90 90),Z1637,Z1637⟩,⟨Z2579,(R (R Z5699 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3620,(R (R Z6560 u28 28) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z819 1),(R Z4914 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1822,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1822,Z1822⟩,⟨Z2729,(R (R Z5829 u56 56) u120 120),Z2729,Z2729⟩,⟨Z3859,(R Z6805 u68 68),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4301 u56 56) u90 90) u120 120),Z7087,(R u1 Z36 1)⟩,⟨Z1108,(R Z5032 u117 117),Z1108,Z1108⟩,⟨Z2041,Z5466,Z2041,Z2041⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6066,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z334,Z4707,(R Z7613 u99 99),Z334⟩,⟨(R u75 Z1381 75),(R Z5119 u84 84),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u62 Z2354 62),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,(R Z6422 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z652,(R (R (R Z4822 u76 76) u93 93) u117 117),Z652,Z652⟩,⟨(R u1 Z1674 1),(R Z5222 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2608,(R (R Z5729 u56 56) u120 120),Z2608,Z2608⟩,⟨Z3670,(R Z6604 u99 99),Z3670,Z3670⟩⟩,⟨⟨Z875,Z4936,Z875,Z875⟩,⟨Z1876,(R Z5345 u90 90),Z1876,Z1876⟩,⟨(R u126 Z2816 126),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3881,(R Z6838 u68 68),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4408 u93 93) u117 117),Z7143,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5053 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u120 120),Z5498,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3211,Z6140,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4738 u76 76),(R Z7733 u28 28),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),(R Z5149 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2390 126),(R (R Z5629 u56 56) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,Z6472,Z3505,Z3505⟩⟩,⟨⟨(R Z702 u80 80),(R Z4860 u76 76),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1732,(R (R Z5265 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2643,(R Z5749 u117 117),Z2643,Z2643⟩,⟨Z3737,Z6682,Z3737,Z3737⟩⟩,⟨⟨Z935,Z4954,Z935,Z935⟩,⟨Z1925,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z5930,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z6872 u68 68),(R (R (R Z4040 u56 56) u76 76) u120 120),(R (R (R Z4040 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4504 u56 56) u120 120),Z7500,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R (R Z5073 u84 84) u90 90),Z1222,Z1222⟩,⟨(R u108 Z2173 108),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3303 126),Z6276,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z459,(R (R Z4758 u76 76) u84 84),(R Z7761 u28 28),Z459⟩,⟨Z1577,(R Z5177 u84 84),Z1577,Z1577⟩,⟨(R u108 Z2497 108),Z5652,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3568,Z6516,Z3568,Z3568⟩⟩,⟨⟨(R u16 Z768 16),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1757,(R Z5299 u117 117),Z1757,Z1757⟩,⟨Z2682,(R (R Z5780 u56 56) u120 120),Z2682,Z2682⟩,⟨Z3780,(R Z6735 u68 68),Z3780,Z3780⟩⟩,⟨⟨Z980,(R Z4977 u93 93),Z980,Z980⟩,⟨Z1954,(R Z5397 u90 90),Z1954,Z1954⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u123 123),(R Z5988 u68 68),(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R u121 (R Z2964 u105 105) 121) u123 123)⟩,⟨(R (R Z4128 u84 84) u90 90),Z6899,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4251,(R (R Z6994 u28 28) u99 99),(R u65 Z20 65)⟩,⟨Z1079,Z5010,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5435,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3117 108),Z6031,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4663 u56 56) u120 120),(R Z7578 u28 28),(R u7 Z305 7)⟩,⟨Z1352,(R (R Z5105 u84 84) u93 93),Z1352,Z1352⟩,⟨Z2310,(R (R (R Z5569 u56 56) u93 93) u120 120),Z2310,Z2310⟩,⟨Z3357,Z6394,Z3357,Z3357⟩⟩,⟨⟨Z618,(R (R (R Z4795 u76 76) u90 90) u117 117),Z618,Z618⟩,⟨Z1650,(R Z5206 u90 90),Z1650,Z1650⟩,⟨Z2585,(R (R Z5706 u56 56) u120 120),Z2585,Z2585⟩,⟨Z3641,(R Z6568 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),(R Z4919 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,(R (R Z5329 u90 90) u93 93),Z1830,Z1830⟩,⟨Z2740,(R (R Z5835 u56 56) u120 120),Z2740,Z2740⟩,⟨Z3863,(R Z6809 u68 68),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4311 u90 90),Z7105,(R u1 Z40 1)⟩,⟨Z1115,Z5036,Z1115,Z1115⟩,⟨(R Z2054 u56 56),Z5472,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3199 126),Z6080,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4716 u117 117),Z7632,(R u7 Z338 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5125 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2362 62),Z5598,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3456,Z6430,Z3456,Z3456⟩⟩,⟨⟨Z659,(R Z4828 u76 76),Z659,Z659⟩,⟨(R u65 Z1692 65),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z5733,Z2613,Z2613⟩,⟨Z3689,Z6628,Z3689,Z3689⟩⟩,⟨⟨Z884,(R Z4940 u90 90),Z884,Z884⟩,⟨Z1894,(R Z5351 u90 90),Z1894,Z1894⟩,⟨Z2836,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2836,Z2836⟩,⟨(R Z3976 u76 76),(R (R Z6842 u28 28) u68 68),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z158,(R Z4419 u93 93),(R Z7325 u99 99),Z158⟩,⟨(R u7 Z1145 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),(R (R Z5506 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,Z6162,Z3231,Z3231⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4743 u76 76),(R Z7743 u28 28),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2404,Z5633,Z2404,Z2404⟩,⟨Z3517,Z6488,Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1741,Z5270,Z1741,Z1741⟩,⟨(R (R Z2663 u99 99) u123 123),Z5762,(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,⟨Z3749,(R Z6708 u111 111),Z3749,Z3749⟩⟩,⟨⟨Z942,Z4959,Z942,Z942⟩,⟨Z1931,(R Z5375 u90 90),Z1931,Z1931⟩,⟨(R u57 Z2943 57),Z5950,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4060 u90 90),Z6885,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4543 u56 56) u120 120),Z7510,Z269⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5078 u84 84) u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z5538 u93 93) u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3318,Z6352,Z3318,Z3318⟩⟩,⟨⟨Z484,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7798 u99 99),Z484⟩,⟨Z1586,(R Z5182 u84 84),Z1586,Z1586⟩,⟨(R u57 Z2512 57),Z5661,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z6530,Z3579,Z3579⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4899 u76 76) u117 117),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1761,(R (R Z5304 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2695,(R (R Z5786 u56 56) u120 120),Z2695,Z2695⟩,⟨Z3799,(R (R Z6741 u68 68) u99 99),Z3799,Z3799⟩⟩,⟨⟨Z989,Z4983,Z989,Z989⟩,⟨Z1962,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z5996 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4168 u84 84),Z6923,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4271 u90 90),Z7055,(R u65 Z28 65)⟩,⟨Z1089,Z5015,Z1089,Z1089⟩,⟨(R u7 Z1995 7),Z5441,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6048,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4683 u56 56) u120 120),(R Z7589 u28 28),(R u7 Z317 7)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5110 u84 84) u93 93),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2320,(R (R (R Z5574 u56 56) u93 93) u120 120),Z2320,Z2320⟩,⟨Z3375,Z6404,Z3375,Z3375⟩⟩,⟨⟨Z625,(R Z4803 u76 76),Z625,Z625⟩,⟨(R Z1656 u80 80),Z5211,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2590,(R Z5713 u117 117),Z2590,Z2590⟩,⟨Z3647,(R Z6576 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),Z4926,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u44 44),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2772,Z5842,Z2772,Z2772⟩,⟨Z3873,(R Z6818 u68 68),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4371 u93 93),Z7126,(R u1 Z44 1)⟩,⟨Z1123,(R Z5043 u117 117),Z1123,Z1123⟩,⟨Z2067,Z5487,Z2067,Z2067⟩,⟨(R u126 Z3203 126),Z6094,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4724 u56 56) u120 120),(R Z7650 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5136 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2368 62),Z5606,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,Z6442,Z3471,Z3471⟩⟩,⟨⟨Z684,(R (R (R Z4835 u56 56) u76 76) u120 120),Z684,Z684⟩,⟨Z1712,(R (R Z5244 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2625,(R Z5739 u117 117),Z2625,Z2625⟩,⟨Z3707,(R Z6646 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4945 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,(R Z5357 u90 90),Z1902,Z1902⟩,⟨Z2868,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2868,Z2868⟩,⟨(R (R Z3995 u76 76) u93 93),(R (R Z6847 u28 28) u68 68),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z164,Z4448,(R Z7354 u28 28),Z164⟩,⟨Z1182,(R Z5063 u84 84),Z1182,Z1182⟩,⟨Z2143,(R Z5513 u93 93),Z2143,Z2143⟩,⟨(R (R Z3258 u111 111) u123 123),Z6244,(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z7748 u28 28) u99 99),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1560,(R Z5167 u84 84),Z1560,Z1560⟩,⟨(R Z2423 u43 43),(R (R Z5640 u56 56) u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3528,Z6500,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,Z5276,Z1749,Z1749⟩,⟨Z2668,Z5768,Z2668,Z2668⟩,⟨Z3754,(R Z6715 u68 68),Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z4966 u93 93),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1937,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z5968 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4081,Z6890,Z4081,Z4081⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4579 u56 56) u120 120),Z7521,Z288⟩,⟨(R u57 Z1245 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5543 u93 93),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3323,Z6360,Z3323,Z3323⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4778 u76 76),(R Z7825 u99 99),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u121 Z2541 121),Z5670,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,(R Z6538 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u16 Z777 16),(R Z4903 u76 76),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R Z1787 u43 43),(R (R Z5311 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2714 u84 84) u120 120),Z5818,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3806,(R Z6777 u68 68),Z3806,Z3806⟩⟩,⟨⟨Z1032,Z4989,Z1032,Z1032⟩,⟨Z1968,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1968,Z1968⟩,⟨(R u57 Z3019 57),(R (R Z6004 u68 68) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z6929 u111 111),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38492 ok38492)
