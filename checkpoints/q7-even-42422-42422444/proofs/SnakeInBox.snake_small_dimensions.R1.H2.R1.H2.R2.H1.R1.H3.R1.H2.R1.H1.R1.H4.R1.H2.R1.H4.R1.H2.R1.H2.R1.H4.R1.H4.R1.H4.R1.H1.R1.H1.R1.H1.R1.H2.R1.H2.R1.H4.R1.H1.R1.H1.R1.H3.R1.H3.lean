import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s24533 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136351656525878) (lf 155653) (lf 155653)) (node (lf 126456052375686) (lf 1130517869235929162) (lf 126456052375686) (lf 126456052375686)) (lf 1728711) (lf 1008900883859898412)) (node (node (lf 112710479093893) (lf 16644636798) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 6493974566855176880140) (lf 106114751766673) (lf 106114751766673)) (lf 1099004218327990436) (lf 15436906635)) (node (node (lf 10256632915856673923078) (lf 138002668584968) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35738356162593) (lf 828759099599880230) (lf 35738356162593) (lf 35738356162593)) (lf 1720444884563640382) (lf 819740901202378780)) (node (node (lf 6375858207) (lf 1130500274231050272) (lf 6375858207) (lf 6375858207)) (lf 58829979607107) (lf 3522875) (lf 1008900882987483180))) (node (node (node (lf 1597575) (lf 112158642372666) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 792714901499052040) (lf 58827831861283) (lf 58827831861283)) (lf 16711852185) (lf 100062672109575)) (node (node (lf 1695883) (lf 8265123246295321624660) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 6493974571253223391252) (lf 105015777091763) (lf 105015777091763)) (lf 1957999) (lf 8264843990133075312664)) (node (node (lf 12416393365) (lf 1130517865075179532) (lf 12416393365) (lf 12416393365)) (lf 141300197695649) (lf 3178761) (lf 7822338307344378200092)) (node (node (lf 53328528744465) (lf 1130517866685792292) (lf 53328528744465) (lf 53328528744465)) (lf 114912724082885) (lf 3342663) (lf 1008922871206674484))) (node (node (node (lf 10000375941) (lf 123153758814266) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 747687700647411720) (lf 97318390292621) (lf 97318390292621)) (lf 745501) (lf 16644137018)) (node (node (lf 10805715085) (lf 1026943874973302874) (lf 10805715085) (lf 10805715085)) (node (lf 105565532897432) (lf 828753600967917590) (lf 105565532897432) (lf 105565532897432)) (lf 2056439) (lf 136349642866712)) (node (node (lf 120407060603027) (lf 1130525562193559572) (lf 120407060603027) (lf 120407060603027)) (lf 13624729795) (lf 3211543) (lf 1117015863359963164)) (node (node (lf 123708011454617) (lf 1130511270018580522) (lf 123708011454617) (lf 123708011454617)) (lf 6375989319) (lf 3416479) (lf 918834384642457654))) (node (node (node (lf 106507) (lf 1008911876761583680) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 891817184522125320) (lf 4228259887) (lf 4228259887)) (lf 15101321425) (lf 1008922874092453972)) (node (node (lf 1220629) (lf 16644882538) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 8191210137324945391642) (lf 69823350956091) (lf 69823350956091)) (lf 2023655) (lf 1117015863091527704)) (node (node (lf 88521223348365) (lf 1130491477735243802) (lf 88521223348365) (lf 88521223348365)) (lf 1630279) (lf 3309863) (lf 8265006130714777223212)) (node (node (lf 12013887651) (lf 138002266783818) (lf 12013887651) (lf 12013887651)) (lf 123709085573325) (lf 85771235524636) (lf 109963377623094)))) (node (node (node (node (lf 286739) (lf 981890277923356730) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 1130534362313244752) (lf 3288653833) (lf 3288653833)) (lf 14966907031) (lf 105562444922932)) (node (node (lf 7527046280383705464964) (lf 1035944476218654796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 828753600296828940) (lf 3691421747) (lf 3691421747)) (lf 131407143297191) (lf 16644882567)) (node (node (lf 1253401) (lf 1130485979237498892) (lf 1253401) (lf 1253401)) (node (lf 106115691421881) (lf 828759099868315690) (lf 106115691421881) (lf 106115691421881)) (lf 17248821441) (lf 954848888547131420)) (node (node (lf 14966595743) (lf 1130512368859136032) (lf 14966595743) (lf 14966595743)) (lf 99740291233317385788735498) (lf 3309887) (lf 1008906378532012084))) (node (node (node (lf 1335443) (lf 126458064961594) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 792716001010696200) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6376087627) (lf 136351656763446)) (node (node (lf 927828394321723526) (lf 981901275455766612) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107859607) (lf 6493992585651732906004) (lf 101717107859607) (lf 101717107859607)) (lf 69826438324303) (lf 900814493674995736)) (node (node (lf 32437673631771) (lf 1130488178797658132) (lf 32437673631771) (lf 32437673631771)) (lf 9445602264933595545760) (lf 3195149) (lf 8265096193911231774748)) (node (node (lf 87046201075363972919820312) (lf 1130500274633703462) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 1062963875027697860) (lf 3342667) (lf 116556688949300))) (node (node (node (lf 13221666949) (lf 8456585274) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 891802890870751240) (lf 130304007577765) (lf 130304007577765)) (lf 696397) (lf 136352327852096)) (node (node (lf 14027202705) (lf 125358956167258) (lf 14027202705) (lf 14027202705)) (node (lf 1116998273120780440) (lf 8191210135125922136086) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 2056403) (lf 918844285347528728)) (node (node (lf 981871590588432522) (lf 1130493676490096662) (lf 981871590588432522) (lf 981871590588432522)) (lf 125907571876035) (lf 3162395) (lf 136349911859228)) (node (node (lf 8265006124671624741008) (lf 1130525563669954602) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14027448519) (lf 3441023) (lf 100062672142390))) (node (node (node (lf 1155211) (lf 105561572851776) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 1071965570347876360) (lf 7449468971) (lf 7449468971)) (lf 15101206689) (lf 1008926172627337306)) (node (node (lf 46732801187861) (lf 137998641561608) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705591) (lf 6272640672762163413028) (lf 69823216705591) (lf 69823216705591)) (lf 17249018041) (lf 7822194192156302082076)) (node (node (lf 846763051944411276) (lf 1130500273828397082) (lf 846763051944411276) (lf 846763051944411276)) (lf 1468216364241534982) (lf 3309867) (lf 8265060173910305767468)) (node (node (lf 3557138469) (lf 1130512370872401982) (lf 3557138469) (lf 3557138469)) (lf 1008921229322190992) (lf 109961632899100) (lf 918834387998048310)))) (node (node (node (node (lf 1106053) (lf 105561572507706) (lf 1106053) (lf 1106053)) (node (lf 401445) (lf 720652908340805640) (lf 401445) (lf 401445)) (lf 2040021) (lf 15301959732)) (node (node (lf 385035) (lf 8265123241897275113548) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 828744804740546580) (lf 12282388627) (lf 12282388627)) (lf 1108016365720617126) (lf 16644137066)) (node (node (lf 18143619751945) (lf 1130494775330652172) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197744825) (lf 7674638261661448142890) (lf 141300197744825) (lf 141300197744825)) (lf 3219847) (lf 136349911302172)) (node (node (lf 12819095703) (lf 1130534359092019232) (lf 12819095703) (lf 12819095703)) (lf 981897982156300426) (lf 3440961) (lf 7114014772))) (node (node (node (lf 872488965) (lf 1008926169741606970) (lf 872488965) (lf 872488965)) (node (lf 11476942986) (lf 909809593067159560) (lf 11476942986) (lf 11476942986)) (lf 120410684874907) (lf 116557561364538)) (node (node (lf 3288473613) (lf 1117015867118059604) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 999900282278887444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040902862) (lf 900819991233216536)) (node (node (lf 50031738740763) (lf 1130496974890811412) (lf 50031738740763) (lf 50031738740763)) (lf 1597507) (lf 3326221) (lf 1117009266290098204)) (node (node (lf 106113677910173) (lf 1130512369261789222) (lf 106113677910173) (lf 106113677910173)) (lf 1695823) (lf 3457387) (lf 125359358738484))) (node (node (node (lf 319495) (lf 8265060184905422045248) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 855777391849848840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53332690034767) (lf 15436677255)) (node (node (lf 1812127763) (lf 119855224012890) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629402) (lf 6493974574551758274586) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9224480056518695862450) (lf 136352864862232)) (node (node (lf 2214830107) (lf 138001058545686) (lf 2214830107) (lf 2214830107)) (lf 125908377215173) (lf 3293467) (lf 918828887084318764)) (node (node (lf 2886000675) (lf 1130512369932877872) (lf 2886000675) (lf 2886000675)) (lf 14966972619) (lf 83572212269080) (lf 7822284278442500816950))) (node (node (node (lf 1155085) (lf 136354073215066) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 6493920523659648335884) (lf 1450033) (lf 1450033)) (lf 15504023779) (lf 119856096428122)) (node (node (lf 702645114753925252) (lf 137999715434504) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 96114251527134608856825886) (lf 7453250307880231714852) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2056429) (lf 1008892084880834588)) (node (node (lf 2214846487) (lf 1130512368456482842) (lf 2214846487) (lf 2214846487)) (lf 14027399367) (lf 3391797) (lf 1035944474071171116)) (node (node (lf 94569074278532) (lf 1130534361105285182) (lf 94569074278532) (lf 94569074278532)) (lf 14698586323) (lf 1008892087766876188) (lf 1035947773277192246)))) (node (node (node (node (lf 1597573) (lf 954875276826345530) (lf 1597573) (lf 1597573)) (node (lf 58827026571307) (lf 693635708220506120) (lf 58827026571307) (lf 58827026571307)) (lf 1843353) (lf 954863185889493046)) (node (node (lf 1187975) (lf 1008918473831350348) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 7010456383720266088468) (lf 1499191) (lf 1499191)) (lf 1630363545429098538) (lf 9329164394)) (node (node (lf 101715631349911) (lf 1130507969470382092) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115557171377) (lf 1071961177267748926) (lf 106115557171377) (lf 106115557171377)) (lf 3293443) (lf 8265006121918684200988)) (node (node (lf 1318945) (lf 138001058660388) (lf 1318945) (lf 1318945)) (lf 44535388921925) (lf 3162439) (lf 16644636724))) (node (node (node (lf 1409392645) (lf 125359358738490) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 891797393312530440) (lf 24741897609229) (lf 24741897609229)) (lf 1126020317460381850) (lf 15301959738)) (node (node (lf 5435957257) (lf 125358553677908) (lf 5435957257) (lf 5435957257)) (node (lf 106115288719513) (lf 8191048005539336503318) (lf 106115288719513) (lf 106115288719513)) (lf 974899) (lf 918817891968040984)) (node (node (lf 85232590957989897477251082) (lf 1130511268542185492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 13356277955) (lf 3260687) (lf 981870489130188828)) (node (node (lf 123705863938201) (lf 1130534359494672422) (lf 123705863938201) (lf 123705863938201)) (lf 7449747535) (lf 3252619) (lf 123153758814260))) (node (node (node (lf 1630343) (lf 1117009268706017344) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 891809487940616200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101321435) (lf 981896878281670732)) (node (node (lf 10403111059) (lf 136354475098208) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 6493992588950267789338) (lf 1564735) (lf 1564735)) (lf 8523800631) (lf 1117009266021662744)) (node (node (lf 2214830101) (lf 1130514567211335702) (lf 2214830101) (lf 2214830101)) (lf 125907840311429) (lf 3277089) (lf 94565114003500)) (node (node (lf 15235063971) (lf 1130534360165761072) (lf 15235063971) (lf 15235063971)) (lf 16040845519) (lf 109961364463640) (lf 1116998272918487094))) (node (node (node (lf 81000833945388945089052676) (lf 15436677226) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 401453) (lf 6272586616372495335436) (lf 401453) (lf 401453)) (lf 15504007331) (lf 126458870718560)) (node (node (lf 954848893111279748) (lf 16845832200) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12886466742) (lf 7453277329477995986980) (lf 12886466742) (lf 12886466742)) (lf 2007229) (lf 7084369465202851627036)) (node (node (lf 4228112411) (lf 1130534358689366042) (lf 4228112411) (lf 4228112411)) (lf 50032947060803) (lf 3359035) (lf 981879283881033772)) (node (node (lf 10846928735012479320070) (lf 1130514570432561222) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14698569875) (lf 819749699509993516) (lf 1008906379203444790))))) (node (node (node (node (node (lf 286725) (lf 100064014712886) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 1130525565817438282) (lf 3288653861) (lf 3288653861)) (lf 1827015) (lf 94567328989228)) (node (node (lf 112711552966797) (lf 8043735291414593568844) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995944592) (lf 7010483400919983849484) (lf 105564995944592) (lf 105564995944592)) (lf 9003074083391570215076) (lf 16644866187)) (node (node (lf 10256632915856606773254) (lf 138003608223752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028272) (lf 855785095410728998) (lf 175926223028272) (lf 175926223028272)) (lf 1720444884563509310) (lf 1116992773615435804)) (node (node (lf 10805829787) (lf 138001058627616) (lf 10805829787) (lf 10805829787)) (lf 99739700883462732043010058) (lf 3211583) (lf 136350985437228))) (node (node (node (lf 1204363) (lf 981901273039798330) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 101165002031112) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16711950537) (lf 100064618692662)) (node (node (lf 1302663) (lf 1026940576035717204) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 828750302298767380) (lf 101717107957927) (lf 101717107957927)) (lf 8523735147) (lf 1035913686402957336)) (node (node (lf 12416458905) (lf 1130525561656688652) (lf 12416458905) (lf 12416458905)) (lf 141300197630113) (lf 3227913) (lf 8265060165114212745244)) (node (node (lf 53330676293657) (lf 1130525563267301412) (lf 53330676293657) (lf 53330676293657)) (lf 114912724082829) (lf 3195211) (lf 125358553333812))) (node (node (node (lf 11074117765) (lf 15435907130) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 792723697592205320) (lf 95119232770189) (lf 95119232770189)) (lf 794709) (lf 109964048785472)) (node (node (lf 11879456909) (lf 1008926170412744794) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 828759098526138390) (lf 136352328261814) (lf 136352328261814)) (lf 2023635) (lf 83571339903000)) (node (node (lf 711654513434574986) (lf 1130534358286712852) (lf 711654513434574986) (lf 711654513434574986)) (lf 15235375299) (lf 3227927) (lf 1008892086894460956)) (node (node (lf 7084274890716363292816) (lf 1130512369530224682) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7449731143) (lf 3359103) (lf 954863182198292534))) (node (node (node (lf 221195) (lf 1117015865775882304) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 909831583300042760) (lf 7449485359) (lf 7449485359)) (lf 15101321377) (lf 126458065379412)) (node (node (lf 29139004497941) (lf 16644882558) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356211759) (lf 6272640670563140157472) (lf 35738356211759) (lf 35738356211759)) (lf 16577781943) (lf 136349643259928)) (node (node (lf 720662262378037388) (lf 1130493676758532122) (lf 720662262378037388) (lf 720662262378037388)) (lf 1468216364241534982) (lf 3195179) (lf 864785693569187884)) (node (node (lf 15235113123) (lf 138002669437008) (lf 15235113123) (lf 15235113123)) (lf 123709085556937) (lf 819740903416971292) (lf 7822338321638029361206)))) (node (node (node (node (lf 548883) (lf 1008911876090232890) (lf 548883) (lf 548883)) (node (lf 401447) (lf 1130534363252768862) (lf 401447) (lf 401447)) (lf 1108007568218308758) (lf 112159514787892)) (node (node (lf 7527046286980976582794) (lf 954875278302806092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 6494019602851450667020) (lf 3959857203) (lf 3959857203)) (lf 135805189808295) (lf 16644882571)) (node (node (lf 18143619768341) (lf 1130488178260787212) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691421873) (lf 7010555475006696325162) (lf 106115691421873) (lf 106115691421873)) (lf 141303889002688) (lf 981870486714007580)) (node (node (lf 10671579287) (lf 1130514567882424352) (lf 10671579287) (lf 10671579287)) (lf 120410282221763) (lf 3350935) (lf 100062672109620))) (node (node (node (lf 1597587) (lf 116555346772026) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 101165136265224) (lf 94569476931722) (lf 94569476931722)) (lf 6376087579) (lf 136351656796214)) (node (node (lf 1187857) (lf 1026943874570649684) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 6272640663966070390804) (lf 105015642742935) (lf 105015642742935)) (lf 13503584176538449985582) (lf 774702705905336344)) (node (node (lf 32437539397651) (lf 1130491477332590612) (lf 32437539397651) (lf 32437539397651)) (lf 9445602264933595480224) (lf 3244301) (lf 1026937273742688284)) (node (node (lf 87046201075363972919820304) (lf 138001058676774) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1062963875027697804) (lf 3178833) (lf 1008926169741606964))) (node (node (node (lf 13221798021) (lf 16644030522) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 792724797103849480) (lf 130304007577741) (lf 130304007577741)) (lf 696349) (lf 136352327884864)) (node (node (lf 1204243) (lf 126458467795034) (lf 1204243) (lf 1204243)) (node (lf 136352328261784) (lf 6051252716781923729434) (lf 136352328261784) (lf 136352328261784)) (lf 2056371) (lf 1008916277895102488)) (node (node (lf 1286173) (lf 1130494776001740822) (lf 1286173) (lf 1286173)) (lf 125907840311491) (lf 3195163) (lf 954857684640104492)) (node (node (lf 1335331) (lf 1130534359763107882) (lf 1335331) (lf 1335331)) (lf 14966989007) (lf 3539327) (lf 136351656132662))) (node (node (node (lf 1269899) (lf 136352327778368) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 6051198665889813790732) (lf 4228243495) (lf 4228243495)) (lf 17248821409) (lf 125358956437594)) (node (node (lf 86321931657363) (lf 137998775795720) (lf 86321931657363) (lf 86321931657363)) (node (lf 69823216705583) (lf 6494001601647080685604) (lf 69823216705583) (lf 69823216705583)) (lf 1153058410315284664) (lf 8043555121041219354652)) (node (node (lf 846764701413179532) (lf 138001058578458) (lf 846764701413179532) (lf 846764701413179532)) (lf 15503794375) (lf 3440941) (lf 8043735273822407524396)) (node (node (lf 3557072901) (lf 1130514569895690302) (lf 3557072901) (lf 3557072901)) (lf 1008921229322158224) (lf 954848891969896476) (lf 8265096208204882935862)))) (node (node (node (node (lf 1138821) (lf 119860189937722) (lf 1138821) (lf 1138821)) (node (lf 303113) (lf 792710503452475400) (lf 303113) (lf 303113)) (lf 1745049) (lf 9329000500)) (node (node (lf 647215) (lf 1117012568046256204) (lf 647215) (lf 647215)) (node (lf 100067571941522) (lf 6051225691885624573972) (lf 100067571941522) (lf 100067571941522)) (lf 9076870067985174806694) (lf 8456585223)) (node (node (lf 88520954929301) (lf 1130496974353940492) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 8781505956480817807402) (lf 106115691323553) (lf 106115691323553)) (lf 3227907) (lf 85770363158556)) (node (node (lf 14966579351) (lf 1130494776941264932) (lf 14966579351) (lf 14966579351)) (lf 981896882577490058) (lf 3522881) (lf 954868679756480564))) (node (node (node (lf 1409359877) (lf 126458467663930) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 936831191234035720) (lf 1417261) (lf 1417261)) (lf 1126021967331868874) (lf 119855827861562)) (node (node (lf 5435957261) (lf 1008922873220038740) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 1071957876316946452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 909393) (lf 819738702179123224)) (node (node (lf 50031738707987) (lf 1130500273425743892) (lf 50031738707987) (lf 50031738707987)) (lf 4765294659) (lf 3162383) (lf 954848891365916700)) (node (node (lf 123705863954589) (lf 1130514568285077542) (lf 123705863954589) (lf 123705863954589)) (lf 5436465227) (lf 3211631) (lf 126458870366260))) (node (node (node (lf 581639) (lf 8265096213702441074752) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 891806189405683720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 69825498701915) (lf 15436677259)) (node (node (lf 10134659219) (lf 125359358820448) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 7010483408616565243930) (lf 12953559213) (lf 12953559213)) (lf 2040053) (lf 109961364357144)) (node (node (lf 15944730714125) (lf 1130507970141470742) (lf 15944730714125) (lf 15944730714125)) (lf 125907571875973) (lf 3178785) (lf 954857684640153644)) (node (node (lf 11208532131) (lf 1130514568956166192) (lf 11208532131) (lf 11208532131)) (lf 16040714443) (lf 83572212318232) (lf 8043645207327418089526))) (node (node (node (lf 42333143932933) (lf 119860190232666) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362477615) (lf 7010429357724455305228) (lf 4362477615) (lf 4362477615)) (lf 15369789635) (lf 136354072715354)) (node (node (lf 7822122132367603810436) (lf 137999849668616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 96114251527134608588390430) (lf 828759099465662500) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 2056381) (lf 126454306603036)) (node (node (lf 4228128799) (lf 1130514567479771162) (lf 4228128799) (lf 4228128799)) (lf 1663051) (lf 3424565) (lf 1117009267363840044)) (node (node (lf 125355399856260) (lf 1130512371275055172) (lf 125355399856260) (lf 125355399856260)) (lf 1794259) (lf 136349911932956) (lf 981884781439172662)))) (node (node (node (node (lf 1138823) (lf 981896874993221690) (lf 1138823) (lf 1138823)) (node (lf 58826892337187) (lf 720657306387382280) (lf 58826892337187) (lf 58826892337187)) (lf 2040009) (lf 981884783653765174)) (node (node (lf 1302673) (lf 1117015866581188684) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 6051252713483388846100) (lf 34638307581975) (lf 34638307581975)) (lf 15906676941) (lf 16644104318)) (node (node (lf 10805780631) (lf 1130511268005314572) (lf 10805780631) (lf 10805780631)) (lf 106115557105825) (lf 3350935) (lf 864776897476165660)) (node (node (lf 35736342732825) (lf 1130507971080994852) (lf 35736342732825) (lf 35736342732825)) (lf 5436448843) (lf 3211591) (lf 954875276826345524))) (node (node (node (lf 2483134469) (lf 126458870366266) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 747685501624123400) (lf 26941055082509) (lf 26941055082509)) (lf 794715) (lf 9060565050)) (node (node (lf 3288604689) (lf 136353669791828) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 828750302432985110) (lf 136902151184567) (lf 136902151184567)) (lf 2023669) (lf 981868287690752024)) (node (node (lf 85232590957989897410068490) (lf 1130512368053829652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 13624713411) (lf 3293455) (lf 1026943870812553244)) (node (node (lf 106113677893777) (lf 1130500274902138922) (lf 106113677893777) (lf 106113677893777)) (lf 5302214727) (lf 3449251) (lf 16643866676))) (node (node (node (lf 1677860873) (lf 954868682575216704) (lf 1677860873) (lf 1677860873)) (node (lf 8707709976289488437388) (lf 936845484885409800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1008928926708908190) (lf 126457528541260)) (node (node (lf 12013756563) (lf 123153758896224) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 6272640667264605274138) (lf 35738356244535) (lf 35738356244535)) (lf 16712130791) (lf 981868288764755992)) (node (node (lf 88521223397525) (lf 1130517865746268182) (lf 88521223397525) (lf 88521223397525)) (lf 125908377182341) (lf 3293473) (lf 94566456180780)) (node (node (lf 11476983971) (lf 134702926594110) (lf 11476983971) (lf 11476983971)) (lf 1712209) (lf 954846692946640920) (lf 864791192469504054))) (node (node (node (lf 81000834017446539126980612) (lf 15436677246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 7010456379322219577356) (lf 4362477613) (lf 4362477613)) (lf 125909316706469) (lf 123154631311456)) (node (node (lf 1237015) (lf 138001460477960) (lf 1237015) (lf 1237015)) (node (lf 12886466718) (lf 855785095276511268) (lf 12886466718) (lf 12886466718)) (lf 1941693) (lf 7822239228152575868956)) (node (node (lf 6375596059) (lf 1130493677161185312) (lf 6375596059) (lf 6375596059)) (lf 58829040083011) (lf 3391803) (lf 1026943871886295084)) (node (node (lf 100066766635142) (lf 1130517868967493702) (lf 100066766635142) (lf 100066766635142)) (lf 1744981) (lf 94567328596012) (lf 1008906380545622070))))) (node (node (node (node (node (lf 548869) (lf 136351656689718) (lf 548869) (lf 548869)) (node (lf 2617548809) (lf 1130534361910591562) (lf 2617548809) (lf 2617548809)) (lf 1826967) (lf 136350985707564)) (node (node (lf 6346382602072256233604) (lf 8265096220299510841420) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879678096) (lf 6493992581253686394892) (lf 11879678096) (lf 11879678096)) (lf 1099008066820014244) (lf 15301959806)) (node (node (lf 12282159251) (lf 138004682096648) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028256) (lf 891813892429758502) (lf 175926223028256) (lf 175926223028256)) (lf 17249018081) (lf 819740902544556060)) (node (node (lf 10805829783) (lf 1130507970812559392) (lf 10805829783) (lf 10805829783)) (lf 99740291179273090748661770) (lf 3244351) (lf 94566456573996))) (node (node (node (lf 1335435) (lf 1008922871206674490) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 855765297221763080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16711753881) (lf 100062672109579)) (node (node (lf 1695879) (lf 981901274113589332) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 7010483405318030360596) (lf 105015777091751) (lf 105015777091751)) (lf 7449960527) (lf 1116978479695626264)) (node (node (lf 828750302635278484) (lf 1130534357749841932) (lf 828750302635278484) (lf 828750302635278484)) (lf 7121298999747529801888) (lf 3260681) (lf 1117004868243521564)) (node (node (lf 87045020344130017658339344) (lf 1130534359360454692) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 112713566560397) (lf 3244363) (lf 116555346772020))) (node (node (node (lf 13221601413) (lf 15436070970) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 101166075904008) (lf 103915728511141) (lf 103915728511141)) (lf 794701) (lf 125357211607104)) (node (node (lf 11879587985) (lf 1117015867520712794) (lf 11879587985) (lf 11879587985)) (node (lf 1116998273120780440) (lf 855785094336987158) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 2023603) (lf 900825488791437336)) (node (node (lf 981871590655615114) (lf 1130488178931875862) (lf 981871590655615114) (lf 981871590655615114)) (lf 11953868503918561476612) (lf 3277079) (lf 136354878160924)) (node (node (lf 8264866511433774596240) (lf 1130514568553513002) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7449862223) (lf 3383707) (lf 981884780365168694))) (node (node (node (lf 352267) (lf 1008911878103760960) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 1071961172301299720) (lf 3154468903) (lf 3154468903)) (lf 123710025113761) (lf 136353670029396)) (node (node (lf 46731190542357) (lf 16644030570) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956087) (lf 6494001599448057430048) (lf 69823350956087) (lf 69823350956087)) (lf 2023607) (lf 83571340296216)) (node (node (lf 846764701413228692) (lf 1130494776270176282) (lf 846764701413228692) (lf 846764701413228692)) (lf 1468216364241534982) (lf 3244331) (lf 136352865026092)) (node (node (lf 1351717) (lf 138003608961118) (lf 1351717) (lf 1351717)) (lf 1008921229322191048) (lf 85771235573788) (lf 8265060179407863906358)))) (node (node (node (node (lf 548899) (lf 105560230330426) (lf 548899) (lf 548899)) (node (lf 319497) (lf 666609712007053320) (lf 319497) (lf 319497)) (lf 1843413) (lf 116557561364532)) (node (node (lf 385041) (lf 1117009269511323724) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 5903633724897170210836) (lf 3959873587) (lf 3959873587)) (lf 1108016365720846534) (lf 15436070923)) (node (node (lf 13745439023113) (lf 1130491476795719692) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 7305703380186586021930) (lf 106115691389105) (lf 106115691389105)) (lf 3187075) (lf 1008892084880883740)) (node (node (lf 12819095707) (lf 1130517866417356832) (lf 12819095707) (lf 12819095707)) (lf 8043708269824413548682) (lf 3375425) (lf 116553870164020))) (node (node (node (lf 1597603) (lf 136353669611578) (lf 1597603) (lf 1597603)) (node (lf 11544125578) (lf 855766396733407240) (lf 11544125578) (lf 11544125578)) (lf 6107521051) (lf 100064014286859)) (node (node (lf 1140957193) (lf 1035951073825390676) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 6494001592850987663380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1958118) (lf 83569997676568)) (node (node (lf 50029725442067) (lf 1130493676355878932) (lf 50029725442067) (lf 50029725442067)) (lf 9445602264933327044768) (lf 3260685) (lf 1035944472997429276)) (node (node (lf 87046201075363972919787536) (lf 1130507971215212582) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1062962225558880396) (lf 3277151) (lf 119853881704500))) (node (node (node (lf 73735) (lf 136352865189952) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 101166210138120) (lf 103915460010125) (lf 103915460010125)) (lf 630813) (lf 123158725189728)) (node (node (lf 1543675923) (lf 126458467958874) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 6125039693076896153626) (lf 34638576050203) (lf 34638576050203)) (lf 1859795) (lf 126457260212248)) (node (node (lf 18143888236565) (lf 1130496975025029142) (lf 18143888236565) (lf 18143888236565)) (lf 125908377182403) (lf 3244315) (lf 1008900880973856812)) (node (node (lf 2617548835) (lf 138001058758704) (lf 2617548835) (lf 2617548835)) (lf 16040730831) (lf 16644136967) (lf 100064014319670))) (node (node (node (lf 1400971) (lf 136353133690956) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 6124985642184786214924) (lf 7449468967) (lf 7449468967)) (lf 141302345375905) (lf 126458468032602)) (node (node (lf 117108525670547) (lf 137999044263944) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216705567) (lf 828753601907441700) (lf 69823216705567) (lf 69823216705567)) (lf 2056411) (lf 8264916049926136627228)) (node (node (lf 1302559) (lf 1130507970409906202) (lf 1302559) (lf 1302559)) (lf 8486430125394151096454) (lf 3457325) (lf 8265096202707324796972)) (node (node (lf 125905692565667) (lf 1130517868430622782) (lf 125905692565667) (lf 125905692565667)) (lf 1008921229187940496) (lf 954848892238331932) (lf 1026937275487518774)))) (node (node (node (node (lf 1204357) (lf 13422641210) (lf 1204357) (lf 1204357)) (node (lf 401417) (lf 855760899175186440) (lf 401417) (lf 401417)) (lf 1843401) (lf 16644104244)) (node (node (lf 81605370723245044590002182) (lf 1026943874033778764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856932) (lf 6125012668180596998164) (lf 169328347856932) (lf 169328347856932)) (lf 61030076604459) (lf 9060728938)) (node (node (lf 101715094462613) (lf 1130500272888872972) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197744817) (lf 855785096081817648) (lf 141300197744817) (lf 141300197744817)) (lf 3252619) (lf 7822284264148849655836)) (node (node (lf 14966841503) (lf 1130496975964553252) (lf 14966841503) (lf 14966841503)) (lf 981897982089117834) (lf 3547567) (lf 1008911876090232884))) (node (node (node (lf 2483101701) (lf 119853881704506) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 999881586956746760) (lf 26941055131685) (lf 26941055131685)) (lf 1126021967331868826) (lf 119856096297018)) (node (node (lf 2214731785) (lf 125358553514068) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 6051225692985136201750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449747505) (lf 1116992773347000344)) (node (node (lf 85231410240267290920763402) (lf 138001058529300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 5033730115) (lf 3211535) (lf 8265123215508996046876)) (node (node (lf 106113677910169) (lf 1130517866820010022) (lf 106113677910169) (lf 106113677910169)) (lf 5436465223) (lf 3285391) (lf 123152416636980))) (node (node (node (lf 1237127) (lf 1026937276158607424) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 101166881308680) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 105785658228184424664121374) (lf 16644636807)) (node (node (lf 10403094675) (lf 136354744500320) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 6125057707475405668378) (lf 12953559197) (lf 12953559197)) (lf 2007269) (lf 8265096191712208519192)) (node (node (lf 1946378253) (lf 1130511268676403222) (lf 1946378253) (lf 1946378253)) (lf 125908377247941) (lf 3211553) (lf 981879282807029804)) (node (node (lf 11476967587) (lf 1130517867491098672) (lf 11476967587) (lf 11476967587)) (lf 14966972615) (lf 864774700667502616) (lf 8265006136212335362102))) (node (node (node (lf 42334217805837) (lf 136354475868256) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 6051225687487578062860) (lf 4362477613) (lf 4362477613)) (lf 15369789603) (lf 119855828156506)) (node (node (lf 954848893111279762) (lf 138000118136840) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 96114251522628260181950494) (lf 7010555471708161441828) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2105581) (lf 85769020932124)) (node (node (lf 6375612447) (lf 1130517866014703642) (lf 6375612447) (lf 6375612447)) (lf 50033081294923) (lf 3473717) (lf 954857687458938924)) (node (node (lf 3691307043) (lf 1130517868833275972) (lf 3691307043) (lf 3691307043)) (lf 1728707) (lf 136349911965724) (lf 981884782781349942)))) (node (node (node (node (lf 1204359) (lf 1008918473160097850) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 738671705165299720) (lf 58827831877675) (lf 58827831877675)) (lf 1646745) (lf 1008906381418037302)) (node (node (lf 1695889) (lf 1008918475173527628) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 6125039689778361270292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15906676909) (lf 16644137086)) (node (node (lf 12416393367) (lf 1130512367516958732) (lf 12416393367) (lf 12416393367)) (lf 106115288670369) (lf 3449251) (lf 1116998271173656604)) (node (node (lf 53328528777241) (lf 1130512369127571492) (lf 53328528777241) (lf 53328528777241)) (lf 44535388921869) (lf 3227975) (lf 1008918473160097844))) (node (node (node (lf 2483200005) (lf 123152416636986) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458404) (lf 792721498568917000) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 745557) (lf 9329000506)) (node (node (lf 5436088337) (lf 116556689129556) (lf 5436088337) (lf 5436088337)) (node (lf 136901614297241) (lf 6493992586751244533782) (lf 136901614297241) (lf 136901614297241)) (lf 2056437) (lf 1008889885857628184)) (node (node (lf 87421711769747) (lf 1130514567077117972) (lf 87421711769747) (lf 87421711769747)) (lf 14161584323) (lf 3326223) (lf 1035951070067294236)) (node (node (lf 123705863938193) (lf 138001058709546) (lf 123705863938193) (lf 123705863938193)) (lf 6375989323) (lf 3187075) (lf 8456585268))) (node (node (node (lf 9739988966106397196292) (lf 981890280339488832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 104465953177608) (lf 3288719403) (lf 3288719403)) (lf 1843297) (lf 136353133191244)) (node (node (lf 14161240211) (lf 136354475262048) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244527) (lf 828753601236353050) (lf 35738356244527) (lf 35738356244527)) (lf 2040055) (lf 981868290106933272)) (node (node (lf 88521223397517) (lf 1130525562327777302) (lf 88521223397517) (lf 88521223397517)) (lf 7822338331541218279556) (lf 3227943) (lf 7822284272944942678060)) (node (node (lf 12013854883) (lf 138001461477438) (lf 12013854883) (lf 12013854883)) (lf 6510223437) (lf 954846693215076376) (lf 109963377459254))) (node (node (node (lf 81000834017453136398098442) (lf 16644636778) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477585) (lf 6051252709085342334988) (lf 4362477585) (lf 4362477585)) (lf 1099008066820260036) (lf 136354475335776)) (node (node (lf 84022336846697872777953286) (lf 138001997414408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819284126) (lf 6494019617145101828134) (lf 12819284126) (lf 12819284126)) (lf 1153058959936815292) (lf 8043600157037493141532)) (node (node (lf 4228112407) (lf 1130494776672829472) (lf 4228112407) (lf 4228112407)) (lf 58829979623499) (lf 3440955) (lf 1035951071141036076)) (node (node (lf 126455045701766) (lf 1130525565549002822) (lf 126455045701766) (lf 126455045701766)) (lf 14295802005) (lf 109962706640940) (lf 125356540248118))))) (node (node (node (node (node (lf 548871) (lf 954868679756480570) (lf 548871) (lf 548871)) (node (lf 319525) (lf 1130525566220091472) (lf 319525) (lf 319525)) (lf 1630359) (lf 9328607284)) (node (node (lf 7526974222789667537028) (lf 1026937276963913804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12886352016) (lf 6272640659568023879692) (lf 12886352016) (lf 12886352016)) (lf 127008828350631) (lf 15436177514)) (node (node (lf 6715326495144419672198) (lf 1130484879725854732) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926222913568) (lf 909828290939273254) (lf 175926222913568) (lf 175926222913568)) (lf 17249018049) (lf 109961632235548)) (node (node (lf 12819112095) (lf 1130511269347491872) (lf 12819112095) (lf 12819112095)) (lf 99740291233317385855918090) (lf 3277119) (lf 954863182198259764))) (node (node (node (lf 1597579) (lf 125358553333818) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 693636807732150280) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1794139) (lf 100064887128118)) (node (node (lf 1695903) (lf 1117012568583127124) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 6125057704176870785044) (lf 105015777091735) (lf 105015777091735)) (lf 8523735087) (lf 774702702684110872)) (node (node (lf 1269787) (lf 1130485979774369812) (lf 1269787) (lf 1269787)) (lf 9445602264933595545776) (lf 3178765) (lf 8043735265026314502172)) (node (node (lf 87046200935750735069642768) (lf 1130496976098770982) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 114912724033677) (lf 3260747) (lf 136353669611572))) (node (node (node (lf 11074183301) (lf 16643866682) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 855774093314916360) (lf 97318390243469) (lf 97318390243469)) (lf 794653) (lf 126456723234880)) (node (node (lf 14027071633) (lf 1008926171754922074) (lf 14027071633) (lf 14027071633)) (node (lf 136351858475160) (lf 1071957876451164182) (lf 136351858475160) (lf 136351858475160)) (lf 2056419) (lf 864774698452910104)) (node (node (lf 981870491076804746) (lf 1130491477466808342) (lf 981870491076804746) (lf 981870491076804746)) (lf 1459208065340948484) (lf 3293463) (lf 85770363551772)) (node (node (lf 8265006124671624773776) (lf 1130517867088445482) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14027448523) (lf 3408255) (lf 1008906378532044854))) (node (node (node (lf 614411) (lf 136352327614528) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 909835981346619400) (lf 4228243499) (lf 4228243499)) (lf 141302345490593) (lf 136353670062164)) (node (node (lf 46732801155093) (lf 137998104625160) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576148527) (lf 1071957877122252832) (lf 34638576148527) (lf 34638576148527)) (lf 17249018103) (lf 136349643423768)) (node (node (lf 846764701413228684) (lf 1130496975293464602) (lf 846764701413228684) (lf 846764701413228684)) (lf 179225630400518) (lf 3260715) (lf 7822338316140471222316)) (node (node (lf 3557072931) (lf 138004682702958) (lf 3557072931) (lf 3557072931)) (lf 8265082710607389065360) (lf 864776899690758172) (lf 918834386655871030)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352327270458) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 675616911396012040) (lf 3288637449) (lf 3288637449)) (lf 1745097) (lf 123154631229492)) (node (node (lf 647185) (lf 954875279644983372) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 6493929535256949604372) (lf 12282388643) (lf 12282388643)) (lf 1108012517094375590) (lf 15436177534)) (node (node (lf 18143619768329) (lf 1130493675819008012) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389089) (lf 7453277332776530870314) (lf 106115691389089) (lf 106115691389089)) (lf 3195139) (lf 85769020981276)) (node (node (lf 14966579355) (lf 1130525562998865952) (lf 14966579355) (lf 14966579355)) (lf 927853687049044106) (lf 3408193) (lf 123151745237044))) (node (node (node (lf 7158066364012550996100) (lf 116556688949306) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 882787994900283400) (lf 94569476931722) (lf 94569476931722)) (lf 52232909840411) (lf 105562444922938)) (node (node (lf 2214731789) (lf 1008922871877861460) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 855785094202769428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1958094) (lf 136349642817560)) (node (node (lf 50031738724379) (lf 1130494775867523092) (lf 50031738724379) (lf 50031738724379)) (lf 9445602263833815416992) (lf 3293453) (lf 954848890023739420)) (node (node (lf 88521357631641) (lf 1130511269750145062) (lf 88521357631641) (lf 88521357631641)) (lf 1062963875027648652) (lf 3318163) (lf 136354072313908))) (node (node (node (lf 188423) (lf 7822338327135587500096) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 891803990382395400) (lf 130303739076749) (lf 130303739076749)) (lf 1826911) (lf 15302459527)) (node (node (lf 1812111379) (lf 136354072445018) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629418) (lf 6272613645666841002010) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1859763) (lf 109961364193304)) (node (node (lf 18143888236557) (lf 1130500273559961622) (lf 18143888236557) (lf 18143888236557)) (lf 125907840344261) (lf 3277083) (lf 819749697295401004)) (node (node (lf 2885984291) (lf 1130507971886301232) (lf 2885984291) (lf 2885984291)) (lf 13893198023) (lf 702645114081869848) (lf 7527136373262611120182))) (node (node (node (lf 1663115) (lf 136353670561876) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 6272559594774731063308) (lf 7449600047) (lf 7449600047)) (lf 1153045214564843680) (lf 126458468065370)) (node (node (lf 117108525670533) (lf 137999446966280) (lf 117108525670533) (lf 117108525670533)) (node (lf 96111964126363120197550110) (lf 6494019616045590200356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2105595) (lf 954848888547082268)) (node (node (lf 2214846491) (lf 1130511268944838682) (lf 2214846491) (lf 2214846491)) (lf 13490512069) (lf 3375413) (lf 1026937274816430124)) (node (node (lf 125905692565637) (lf 1130525565012131902) (lf 125905692565637) (lf 125905692565637)) (lf 1745107) (lf 981870490002604060) (lf 954863183674900534)))) (node (node (node (node (lf 1335429) (lf 16644636730) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 936825693675814920) (lf 1400875) (lf 1400875)) (lf 2040033) (lf 16644137012)) (node (node (lf 1187979) (lf 1035951073288519756) (lf 1187979) (lf 1187979)) (node (lf 169328347856916) (lf 6272586620770541846548) (lf 169328347856916) (lf 169328347856916)) (lf 1630363545429098570) (lf 8456585227)) (node (node (lf 10268893333) (lf 138001058463756) (lf 10268893333) (lf 10268893333)) (node (lf 141300197744801) (lf 936853188446388286) (lf 141300197744801) (lf 141300197744801)) (lf 3285391) (lf 8043645193033766928412)) (node (node (lf 8191210140627843104918) (lf 1130500274499485732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1679437) (lf 3178821) (lf 105560230330420))) (node (node (node (lf 4630585349) (lf 119855223881786) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 855768595756695560) (lf 26941055131661) (lf 26941055131661)) (lf 1126021967331803290) (lf 123154631229498)) (node (node (lf 3288473609) (lf 136354744402004) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 7010456384819777716246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 974947) (lf 109961363800088)) (node (node (lf 85232590831888008332066826) (lf 1130507970007253012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 5033746499) (lf 3244303) (lf 1117012564825030684)) (node (node (lf 106113677893785) (lf 1130525563401519142) (lf 106113677893785) (lf 106113677893785)) (lf 6376005711) (lf 3482023) (lf 136354475016244))) (node (node (node (lf 1368199) (lf 954868681233039424) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 855780690384781320) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12913288357382577569822) (lf 16644636811)) (node (node (lf 12013707411) (lf 125359358984288) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 6272631660065350516762) (lf 12684992669) (lf 12684992669)) (lf 2007253) (lf 1035944472728993816)) (node (node (lf 18143888187405) (lf 1130512368188047382) (lf 18143888187405) (lf 18143888187405)) (lf 117111747289221) (lf 3244321) (lf 1008900880973905964)) (node (node (lf 12013838499) (lf 1130525564072607792) (lf 12013838499) (lf 12013838499)) (lf 16040714439) (lf 109961364430872) (lf 864791191127326774))) (node (node (node (lf 80999653353768227677749252) (lf 16644866248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702993) (lf 6125012663782550487052) (lf 3288702993) (lf 3288702993)) (lf 15504007363) (lf 119856096591962)) (node (node (lf 954846693886673028) (lf 138000520839176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565935550622) (lf 7305703376888051138596) (lf 105565935550622) (lf 105565935550622)) (lf 2105533) (lf 136349911253020)) (node (node (lf 2080595991) (lf 1130525562596212762) (lf 2080595991) (lf 2080595991)) (lf 58829174317131) (lf 3424567) (lf 8265123224305089069100)) (node (node (lf 3691372583) (lf 1130534361507938372) (lf 3691372583) (lf 3691372583)) (lf 14698569923) (lf 94567328546860) (lf 1026943872557383734)))) (node (node (node (node (lf 1335431) (lf 112157300195386) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 747678904554258440) (lf 58827831894059) (lf 58827831894059)) (lf 2039961) (lf 126456052146230)) (node (node (lf 1302667) (lf 112158642618444) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 6272613642368306118676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15906480301) (lf 7822122132363240767512)) (node (node (lf 101715631349909) (lf 1130514566540247052) (lf 101715631349909) (lf 101715631349909)) (lf 141300197695665) (lf 3383707) (lf 136352864895004)) (node (node (lf 53330676293661) (lf 1130514568150859812) (lf 53330676293661) (lf 53330676293661)) (lf 42336231399437) (lf 3260743) (lf 981901273039798324))) (node (node (node (lf 4630814725) (lf 136354475016250) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 101165807435784) (lf 97318390292645) (lf 97318390292645)) (lf 745549) (lf 16644104250)) (node (node (lf 5436219409) (lf 136353669955668) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184537) (lf 828752501456273430) (lf 136902151184537) (lf 136902151184537)) (lf 2007219) (lf 83569997725720)) (node (node (lf 120407194837147) (lf 1130517865612050452) (lf 120407194837147) (lf 120407194837147)) (lf 15235326147) (lf 3162391) (lf 1008892085552283676)) (node (node (lf 123708011454621) (lf 1130507971483648042) (lf 123708011454621) (lf 123708011454621)) (lf 7449731147) (lf 3219847) (lf 109963377066038))) (node (node (node (lf 1138699) (lf 1026943873228472384) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 130854232637448) (lf 3288719399) (lf 3288719399)) (lf 53332689952801) (lf 981901276328181844)) (node (node (lf 7748434236364146507923) (lf 15301853290) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244511) (lf 828755800259641370) (lf 35738356244511) (lf 35738356244511)) (lf 16712130743) (lf 1008889886529028120)) (node (node (lf 86322065875085) (lf 1130534358420930582) (lf 86322065875085) (lf 86322065875085)) (lf 8412634141899923931268) (lf 3260711) (lf 8043645201829859950636)) (node (node (lf 15235080355) (lf 138001998348358) (lf 15235080355) (lf 15235080355)) (lf 12396644407632502292496) (lf 136349643497496) (lf 136352865108022))) (node (node (node (lf 95118293049477) (lf 13422805098) (lf 95118293049477) (lf 95118293049477)) (node (lf 532529) (lf 6272613637970259607564) (lf 532529) (lf 532529)) (lf 1099008066820260004) (lf 136354475368544)) (node (node (lf 10256524826167014998022) (lf 138002265882632) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 828755801064947750) (lf 1581121) (lf 1581121)) (lf 69826438225983) (lf 8264961085922410414108)) (node (node (lf 6375596055) (lf 1130496975696117792) (lf 6375596055) (lf 6375596055)) (lf 58829979639883) (lf 3473723) (lf 1117015864433705004)) (node (node (lf 1035927981061849222) (lf 1130534361642156102) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1098995421161226388) (lf 981879286095626284) (lf 126456052039734))))))
set_option maxRecDepth 524288 in
private def p24533 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14402989b09747072c1184b5780d213b45ab4b8d89e613bc26584c105660cbc17c4b89866e0da25b9cb3b16c300a41184b518a92260259ec4ed077e0f0c4e6c9d3166227423bcc495066e10bc1c4460380d62d42288cb3113f9001e0038b8516b2069c288860313791bae2a180fc8c07069c003851109e613bc03286eb0c060cbc17c82fb05320aac0b68195031a2e22301c6eb034e001c2888b85030e0bf414c82ab122e254402b877902ee034402780b1046e09a40328603139a02a41d88b9e939b031c25a89e28c0701bc301849513c11de64b58b3b002a00a40f88b8c8dd7069c00389cd0a232e145ac805709e613b41528b6b05fa07ec04f80a702da06540c6802d0396074c0b38395167a14444c08969122a265c4dd89d713a6053c21782390dd514460278b610ef2144411a8237121d1de60278779133d2d86279816709da244c4ca896712fe27144e4823b029e10bc3754b3d8322027c5ac8b611299001e02b800703a62dcc0d384f309de2cf40b68195032206340c3832f05f20a645d14ba9974a02525d0cba101292e9e2dc8542974701a40ed8ba313992e962a185b90a6d2e8e5c98b8992a223e40278263016e260c4b58b89021e03445d0c53916572cac07e4b3d967a001c0e9806900ae069c05481fd139a131c260848d07922e7610a8b9c973f025429b85150a86040a5cec4b512012e6e25a895a973312d44ba4b9782ee05ec4ae4b95892a25625c9c06300ca259a5c7c04303e1001e0038b8e8b4f01a40b08b4a800f001c03481db00ae069c0b68195032206340c385a700ca09a45c981fb054a2e2a5c9c9971292258c4bd89a301760f145b4810f11e12da60278b68969f2d3c2904b8992a2279402783c501292dce15281fa8b4f015c0fd82a51379001e27984f100d2076c12981a709da005c014802d16ba2e3c04d80a702da06540c38089010a0e541cb814b000e06442d3400780522d740e584f309e2076c129806504d22e2402780070ef225a44eb89d301a20f142178495070e2dcc09b4b918b6a153a3bcc20f046a23fc288c26900ca13b41df84950ef208942b185110a6a025405d8961085e263a003c99712c625ec4d1899f01a202ec0034b8f85fa0a945c6c9991717273410788f8971313cc27881db04a62d8417e82a5055625425b0c02916ba00b427680a7032a06441ca894f129225144ac895d046a125421787788b4f169c4a64b3d89e613bc04d80c11679169e4bf89bb12ce27244e280bb04c6018c0688007878a10bc00341a789e613c45b081a700d2169c5a18b8904a6076e0ed823097132d0c5a989e6807f073c03283a7074627dc502803f066a003a5adc2ff03492d4e18682a505f12d0e2d389a5137208144824b3385fe0a6417c45a7834e2d8412389d91686015c0e98b3303f515260ae8b6c8a1b143429f80fe8a8308244ec41a7834e027c5ad41a7924a2d845c28b75132202bc03084f30a92272c2d38b5b014606540c8818d1416257c4bc8167029e069c0878904834f03440278b4916a62dc404a8265137207ec14c80fd0a7e150428685110aa6152c0d38137026a114c10f874696b72d845ad8b848b4f2d845c285a716b72d6c17d45a7924a2d845c28b75132200a45ae8979029e15244e584f309e209640e989b904ca014401680af16a6018427680a7032a06441ca8a0b12be28145a480d1085e169a2a4c92516c22e145ba8991015e2d4c030823309da08fc11889a5005200b401d8b5d12f2053c03b85270a1a15245c482fb014e06540c883951416257c50280d1085e04da5c4cb6116b62e125c3c10903492e1627984f104ae2e0e12d8b7f80da2dfa5c0c25b16ff07541184b1f872e13b459883a5074627fc4fb8a0900a60ed41998b7d14160f4422d845d163d2df61da805302f62dee04a853716f314545bbc59d06c5169e09b80950a96145e2df8534800f04dc2a5854f0a22145c29a85a7012a001c1c14b75830e0c4c17d4b6196c2279a5b9c54f0b6a169a5b8c0d1009e2d925b7c2fb01520bfc1d881a5012a2d3c2a94b6d89da01ac0a24b4d969a053c0348924968b132c260805500ae0acc5a24b6196d62d844ec830d05f6026c1414b6b830e0c3c17d4b6196b2272c4c88905009a02ec5a9825d00ca2d840ca8191031a282c4af89791692043c5b4c0d116cf02545b2c53716c714542a180fe96c30bf41528b5f841226e25aec18d16752d0e5a189b896b70c344f34b5980da08b25abc3a307212d56598840a96a313b45a84b5382da13b40b7817112f2257c0358b5181b205225a7c5bd0a652d360a5814d029e250c4928b4b808202125a4c4ed07820ef45a3c9ff166228125a2c0a305f92d0e10489049683269459fc1d303f52cf619782fa967713b459cc06b02912cce15289e683bf2ccc2bc41dd83ba077c26845718b8215c228fc51f0b191dbe221876e966f13642814b3583460c122b9c51f0b1a0c1228ec573060a14742c84b338b8a15ba14fc51d0aee0a7a1f6c5bb0ae50f961f2809d07d908ae03681d504552cc603783cf06820e52597c2d309f92cb62cf8b2b8b6a1512594c0a1014a00ba593c11f01e12c961ec80a896470314590c31d050d2c7e1b183df0b3216f42d5446d88da13f258ec8ff085e240a1c6c06f06760e321d0c18908ca0f2c22d438d87420f1c1c64b1b85ae13f22e1c5c50b85) (q (ReplayFast.packedGroup 6 0x1f5c61781a112d60afc61946238d2a0ba43114c339002171414e82e911c906862e2829d0fae30bc0d089450c7623b4087896b12c20c74613c21512d118ee35982e90dc9068614e805501a6041c053816d030a064c4bb863b03423006257897883432584279826f09fe0f1434b86930dca236c22f819d034225d43a38095080e059c29b897116ae16e44b986df8b3a2e2231dc977053a2f3420a897909fe21fa2e2c29d0fae30bc16c84ed109220d431d85c50dbe251460080d30226041c0c2819312ee13fc2298979179a20f2089c4f309de045408983289803171436f894518821b7c49484ed106a212414e87d7185e113c27f845312f220f45e681c10d7e10340df882b01ca1c3a5e6c4ef182211ba36fc6030b8a212414e86df01aa2cec5c2c0a7031e257427f87fd895e257a36fc5c50dbe104420982c718751b7e41586030b8a249c3c885c5053a1f5c61780e718761afc15f88468b8b13b441a85c5082610f441545c58f921afc14e829b0c761f5c61782d90b8a25ac4b286df063a25a40fd88ed03a6083c4b146df984e25822e2c63d09da13cc27785c501aa051c0ad8329058e106c40a45c58b8a1afc49786df1256043c47446df8c7618f42768183029200a40fd45c58f221afc08680e710561044623429d853a1714621896d09da18f44ee87fd126e2e140a480290c7607ec36f4b8589da20d4424818f030627bc4c28453021620f420c86be8ffb13b441a884901aa2cec0c789ef08a620f40908417058d1b7e4d6820d11f5171614e879105f2171460f84f312d624a418781650e1e038c07486bf082620aa2e2cbfb12d6163460089688b7713cc04d81830b760a0a2c6c30d05f115e614581e917990a7614e878b053a12f426384f105160b442bc85c50ade0a540f2847f0ff90a762c6828d053a079436f8bcd0f2d1b7e36f8c449193061c5ba8b5d0a9200a400a8b8503e11b7e46486df05f930565b185648dbf2324187818d032206544b0894512ee1b7c1638c270db5232614e8c4312da23244e7831d130a233c0c789ef182a1b7e15f86de982b305416348cf80d613b40a488cf028930560c789ef18661b6a467c4f30052005406a85bb03e1232603584f309da13bc27882710656060c0a48549005200540f8823104ad16ee123816a8aef14544d4429d919e13641468c1505a215e42be85810b8a16ec2ca856f0aee172c14a829d040a232428186df188f0b1c47c48c9966e12f426384f108fe13b44648453082e234a60ac8cf0f761eb459b8c150b8d1eb627687ad08a6105c3da4c158b8215ec60a48cf851a0b442bc85c50ade233a622c9dd183e25aa467c4bd098e13c43de829503ca11fc46f458d988a0a342c646df91ca13b446784530832236236dc4ed0dca1b6c22984170dbd31163c5828b0b1b0b442bc85c50b1a09fc18145738ae615e2621c96d0c06254a620c40512ed30fe5ba8b84987b25145fd89269877254461cc60312d530de1458296986b0a2c1684c33821e23ea614c39513d51f5e17f87d718522122618c3a1173130be3eb880c90d321a43ac4c2d861a25aa434c78505d21d3a3ebc7d705b60ba443447d790060b843eb4c2b85a2147e181851f0af130a617287c8984f043c4764c2585160a52611c9eb077e27c2610c06b0459307e0c682fc983b085c18e85490476245411c89969837060c2a446038316180a60bc06b09da305a60cc06b09da00c40198919126e305e06a815f028d305614682e905a1169e06085a69827043c086892b0a92241a608c3cd095d303e4b3849512e5301e1388c07000e30046074c079802301c607c9ab041223e258ecb1d11d930361ee837d1401301e60382fd055612b426084c90912302e2058c0987b212ba603cc0104e2130426480a7032206540c384b117fe2e32602c3cd0151300e12e825f134d30061058c01054a08544794c01841609c428a8bf705f92f461e083bd17a12ffe244840a97fb083c4c94bfb81aa2d725a5c09b013e2d2a5fccbf917f6241c0a6890a97f7055c0a7892897f324ac4b0815312192fde05384ae97eb0ec42574bf3931605c44ac4bf185162f325e0cbc1128a05bc4a34bed82da25fc0b7817112ce180c4a64b2b96562fb25f7c0fd01a203344944bed80a22efe2af81f8847708ec5df891297d7118422d4be989da271459889c297cf13b41c883a3072e00c403c4be583a207e25f1c0d1173d2f864a6893111ea2f7e08680fc97bb02dc05888e697b7080c10488f0847708ec11b89948a4716e429145158a2a2f5e0c882a705f914560038b7317ae069c276894b0a2a05c40bf897d136e0e8425a89b496e7017c031806512ca269c0c68b7297af02dc4794515800e252c5e2804f034e2f4c13180950a6e14542a18bd712fa0c3c17c8bd985322e7a5ebcbd7021e23ca5ebcbc517ab013c07f4bd389da0efc1e18bd193662cc44d84b9f809e2e7a5e2c0cb01a22f125e7c0bf01292f3614a81df05a12f2e2e285789793031c5e3c46903912f165ae8964874713b40378b31072224741d189fa978702ec05b88ee978305c40bb8960977f08d44874bbd899613040c38b6b05660bf25ddc5bf0a512ee64fd8409140d2ede0218084976b16fc2b14bb382de053c04a8079176314cc2de8526975f2114251884296af0f1c5ab4bad877e0f0c4fc451b8b42025428d853c9757) (ReplayFast.packedGroup 6 0x132c2608519055e259418e820512c6011c078816701861f72153c2a705ce146609e82a912d50a9e1538519128a043c4b085c5818a0a1a298c58b0a610a9e026813d05322dd44b082fb054e02d40b68191128a043c02e85210b7a14fc080451982ca24a409e84cb098225b40da8121022e0ac2255c5690b5e14ba153c031006a242c0e6c9630353030c123828282cb06a44b5812312d604f44b0816502e62f04153896c82cb12ac4b484f301c205944b5813d03520ae428c8bf906aa258c061806902120a640e6896d0c420aa44a281db0506013c5f78967172608cc2a28267039e16d42e2462192ca081447641cd895625a427980e102ca25ac09e81a9057214645fc835512c6030c0848299054a0a9c4b28945050601440e68bef046609042a28967172616d413285c58ace089228cc6f50e361d1c387828b05c230aa255c4f301c205944b0813d035225ac15c84ab0dea1c6c387830117e225b410182a512c912ae0ac896086ab01a40618247176d079e5ba8968835325ac47681e7035204f43c887bd0f2e1ab4170810d12da0a9c4a241e792d623b40f381a9027a0a74086894505520b9e1068964853b1b9435f86c703d70b845f841e7835204f44b588ed041e08144b4896516a60aa44b68945021a06d637286bf05c21b1a0d4c8ed027a25ac15d86e3021a04444a2896105520c740d0c965041225a209ec4f3053a17140d081b5033204f4494816503520ba43a381e70c76038c3de41e789e606d40cc81a1027a05942e2829d03520ba43a389290f7a03a420988bc835313cc0da8199034204f4494829d0fae30bc27782d9065206a408e89450d6623b20d4c29d036a04f40d089290b8a18ec08888ec827b13bc279829d0fae30bc16c81b503320ca40d085c509da01ac09e81e703d6063c0a2816b00e206a434a863b182623a20d4c1eb031e2cec065806b09da05140a5829d0b8a06840da81e7027a18843eb819902e6042c07e853f0b7a154c35981a5035202f422e845b079624020f5c29d0b8a06840da81e7027a06640f589410d6631020f5c4ed0fe6200c0cc84ff08a61fe45e684191286042c31d41e7827a200c17584ed0fe6180c0cc81e703d6063c4ae84ff08a630cc4af41eb89de13cc3eb8c2f05b20664467832a83cf13b43f9862510061884301806b09de13cc3eb8c2f05b20cac4a4878b03ce07ac0f4874f05ce051459d816b010600ac06582410fce0e4c4a68959044a0de4176c569001e16bc28c42e78c062e1209ec60300d6188c27682e705d21a5c1768693014e063c4ae813d1296076c59f81fb129a252401681cb0f7a07a41ca822512b2158c1de84af0b7e12ac4af413d8c060bb4349809b05d201ac27784f30fae30bc16c8199065613b409e814702d60d5427784f30fae30bc16c819906561f761238284827b026c301892700d6005409e83550e8e055c484824701091a4e30182ed09de13cc3eb8c2f05b206641958623167600a40fd894b119e0d564a4820511d50bb617484ef09e61f5c61782d903320cac311829b05da2cec01481fb033213cc03584ed028a05ac46887bd119e264c0f48785010610fc44f42ed85360ba403581990c4613cc27682ed02d61d1c0a3802903f624bc0ab891085db026c14d82e900d613bc27987d7185e0b640cc832b0c4612f427684c709e20bb43a38147005200540fd8085010e24bc12387bd01d2237c45e835509050bb614d82e90d261f5c0b9814b05da24bc08580cd11e602d42d9c1a516c6155a176c623167e0ba446f84bd098e13c423f41b583420a742e2862309e613b40da82e705d2234434c869705da25843018947053625f40ed8b3f03f625fc4bd8029005a072c3de81e9028e05243c2822502d6029c0418563072a12bc44f85bf131626441ba84ab8b6612aa176c1a1053a171431182ed1252180c0c18b3b124e00a414d8c4485db171414e82e90d32188c3eb8c2f09da0bb430181831676051401481b70c761f7418e88f9021a30ea3eec7dd11d621a44a747dd821a0a6c0fd88f285db171414e82e912d6048c3ee82ed11791f7614e85c505d225ac091863b01ce1ef2176c411058d070626084c90236102a0dac1a10b8a0a743eb8c2f09da188440186250fe6189c17582ed0fba200443f8109036e06d40e081450ff224a4229803312ee116c1d083b112ea02e45a7c095169e017243fc80103420a742e286230fae30bc43f892903062cec0148935063a24cc1048c4583f624ba43fc29d0b8a18ec40086230fae30bc0868c3b063a309c30181831676253c0148869841207ec4a54801853a171440182ed05d6189c27687f30c4a1f5c61788ed0c06060c59d854911d6051406588e7037e1fe422988f912060c7422d88f7076202c45cf47dd834225844958603128e23bc359c4f3053a1f5c61784ef05b20ca408686b30d2b0afc40041a1853a171431184ed034201ac3018c1701aa051c59d815b014e063c34a863b0fba21a4087898f10fe200c3f984ff08a630cc4c8487f8c46130426482e9053621fc4be840b06d60802434c4f309e2239c620829b11e62cfc0ed88f111ea096411c88689883240c27688030fe613fc229890518672f343fc47dd898213244a3895d081630cc17484ff0fba257c1b584b0986721fc20a837111b6117c4ad469589e61f5c61784ef05b2048419441a1853a))) (q (ReplayFast.packedGroup 6 0x1f7605a8bc313011e463ee837b03060134104820513021c6c3c885b5100521fe1e28b488fbb026c3ee828690d313b43fa82e10f8921264c58b311311200e2a2816d009a043c08047dd830608143ee837b031e05b4053809f009a0bfc401826b109221a44ca89a30462072c25786f5134a13fc1794869831e08bc4e4822f02da029c04d8285095e091c4e58913078a13fc030809505e614e42da858690cf25fc117897a8fbb026c05a80ad12f61f74486484984d60dec0c1818f02da029c02687910b6a15142ac858705e61ef44c784ff108f12bc4c847bd82da027c02684ed021e1ef2401c37b030606340b6809f009a13b44c2899b016a043c11789bf0f2216d42a285590f7b03f40d280cb0f790dee09381ab0306063c0c6816d014e027c02684ed06f60a6c4c289ef041208140fb80b5139e266c11789bf00ca12bc4f883c5092a02544f5853716620e542dc89e906622dda1bdc18d0c060dec2ddc2090f590dee301818f12ba1f9c0c6895304d6060c4a380b5024e06ac0b680a7013e01342768801012a14cc2de85270b762424018837b0a32249c06a8147029601e403b839704660e446108959129a12543fe437b8c0616ec4848031031e25743f3818d12a609ac0c18947016a05b40268801012a14d42df850f0a6616f42a98527024e06ac04d809f09da07d41bd81470296069403b82ff04660a0a1bdc6030306251c053809f09da00ac06580d5072a003c493895906f6055c03c45bb8c06063c4ae87e7031a254c1358183128e02d40b6804d1002025429985bd0aa6305c4938111040a25242dd835490030194030894d048224223f3c4ed077a0f044ac8b3112ad1ef60a581468f5b273c14d894e8b77052c0c1860302da25244a38b5b0b751e5e0b6809b09e613c412c897b16b60a0a3c8c26503a22efa3c5c0d102ee0194166829b026a0a743c2cba70a99145e00780950a2e143a2b4c5af0ad11e0e026810f12a230ec0b7840513ca101c4ef83c10ec702543a7c5370e8f16e42ce83668e37265c5bf89ba8e1f074437a82ef05e60b3427f8c008deb1614371c5b90aba07e236dc6db12f108be0ea822e8db70b344e546c7872a274a35fc0c30482269c13389ad0d670c34143424180d2090411646ad87622f4c355c4af13711a5e5d880948d2b010c12181d503e11a4e29a80948c4b02d4056897d183624422e0c0cf019a2594301894a8b1326ec16689ce8af701b40ed423f8296053c1aa8916845f01b411f822e8a33043428c455b861a0ada29dc2cd02690c1e02680ad060d148e08689348a3f00c4019892d120e0d54499430780ee0174291852a853b034407e423b859a088a0dac065044506ae09e8165036a06ac301806b09e6132c26084f10306152461f853b0561051603584f309da0a0c04d80c3028a2cec06a816a836b147c183899902ca180c183851f129206ac03584ed030605140ad892d021a08ec09e829d057a06dc4338847036a1eea14ec165030630844ca86ad0d56307414e451f82ca04f428181f10c06132c260802903a62d7415b450380d613cc2768015008e010c0a38149030605aa11dc7bd02ca147c0c18b3b0052152442483070c0601ac09e84cb098208ec3c285030ab62324158455b89e6132c26084f117e20b6429dc2b703b62c8c12b423b83062cec00a802900d613b40a2815b0a92180c26584c1046630840f8823b129224b44cb810d16ea031437282b105720a0a297c2e106050c1e10781e502ca180c035813d035606640c18b3b0a9200a4297830703d2140c3c287590f0606d415d87628a0713cc278823104b10c1e09e87bd0f761e443d682bb0f2e0c1c170858f0b2617042ca857b0b960b4425c85028a5f132c26082b116ea2e2a0d5c165027a06ac2978125057a1eea297c51f027a06ac0b28125057a0ae44338847036b0b840da451f827a06ac0b28125057a239225ec25901860a1a0dac28b17e20b44107851e824b180c26584c1024a2fec15841ab809a0594301806b027a0a6427684cb098206d417f8625014e05b40c6818f056e076c25e805b0d26234434b852f0222043c4938c4312ba253406a8267028e0bcc0a585890b5e14ec2ad809508a206aa297c04d0c0601ac2768947130a263c4bf810d04ce24ac17980d50b12051c2d7814b0a7614bc04a83b7077a0f045f3898a8d27180c0c6818f014e13042648693130a263c27f863b13211a4e301818d031e029c26084c9021e310c4ae84ff12be18ee5ff84b0897b04f40da84bd05761b8a312c13d036a12f415d81650c421b8a311c5c10af505c602680b502e2069407e8ba70aad1886279806b09da051459d80d502d601c43018620897b0594301806b027a13cc27684cb09820ac45fd818d028a05ac03884bd0c43304c49385198222251a25ec4c1097a13bc27586e2854f063417d41b582ca04f415381b50d8e1464181820f053a1ab228cc6bf0dca163c2c985c10b2a15ec2e582d10972140c36d86e2854f180c03584f3097a13b426584c7098213c410a85190222043c4938c3d129e305c06a82b70292026c0ed828304b2074c02381f3054e03da28cc60300d613b44c08947021a24ac06a814905cf026c14342a787fa11f20b2c8ed184e23b41538c2d054e04f426584c102ca251415882b905760c744b0810f0dc5059615381651252044c069813d09e6) (q (ReplayFast.packedGroup 6 0x24bc5a582330b76269c13382cd0d5a0d544c981cf182a088a356c20112ca26b44d382cd09e613bc1958c2f10222fdc25189b88b77090412185ba8b8316cc488820112ca043c0b6809f009a143416689a7046209040ea85bb97fa26a22d9c20112ca018c080810f016a05b404f804d029e06942868559059a16d44d3852d045a08cc01880768a1b034403185c084e7080408780b502da013414d896d01a209cc1d2c14b0b6509ce14d80fb0a19040607d82ff02020a6417c827305360e94286c50d006200d448c899b06aa16ea286c20112da034408780b502da013402e850d0a4118ee20189e88c4b0e9c04343a584020a6417c829b12da0344087816d009a03fc29f85bd0a4213cc0cc820102ce052c14c82f9053625b407d8197089e043c05a804d00ba00d410483a50f5909ce17f810105320be4087820102da01344b289ad00c6034416d82e513561b0c139814b0b8304d4281cb630a9909ce10089650e260534090892e82030bfc08780b5040205b404d804d020214644b28063053a14fc2a285bd0b6a149c29c86ad012a09cc4c98035041e26a44d582830d7e08cc281891084e708044b2806305fe02d404d827313520d5414189110466149601885028a33080404d82090a320a1c4b4451982da0824087804d053a15142da855f05ce08140e64503829e01da1bdc9cb045e26920e6c71b03a209940fc410185fe066410084f302ce0dec0e6806309e606641008167009a043c0b681cd053a081410485430b721534068814b020204dc09a842f074a1c6c4eb8217032a16221d2c2410352268c4ca81950f16266a0e6c201041208140e64101821e05b402683a50b6a151408043a5821e02d429283a50a3107360e68968874b14e427981990402059c05a816d014e027c02684ed006e140c598839116ae0e9404189f313ea08b41da89c104ca0252281c035133e08242814519809a0172281c1a913a50dee27981990402059c0a5810f016a03ec0b680a7013e0134276896500c6034414e853f0a8a150c2de85b50b72148429c854d026a04dc1bd89b307220e945bb89ae86f7018c0b684cb098210bc4db8195056e26b43eb82dd06fe0252100c16d014e027c276818d031e060c1bd87910402140c31289ad136e25f45bf8b5d134e30841188233005200b40a38395029626cc0338519060226a440182410b6a244429680768a33043c5bf8625034a05c42ac85c10b6a24bc2968c1700ee2442281c18f0c06029c2bd87bd0a322d04281451989da1304264806500ce2d544e245038af6060c0c7818d0c0605b40268503137e25fc05a863b0a32025231dc57b014e1304264826f0c76272a28cc791030615ec4bf810f1715140e3c88183031a180c0b6809f009a13b43ee87970a32043c4c28ba71256099c01880d5012a051c299814b0b7a149c03b82330472140c4bd47978fba08043c8818d02da01343cb8001183203f41338ba88f2f1f741008791031a05b405380a3013e01342768797028e00a401580cb072a03f42a285b50a72167c04a826704d207f44f589f109122e244f447dd815a211a3cbc1830f2e1f740c68797176e05b40268b8b01292ede133825d139d1e5e0c7818d0c0605b4053804d098213243cb88471716025413382690c7627c25c5c2010f2205b40268b8b0a6d2e9e4868c171255211e09381ab0306029c05a80b9131a24345ab884713151e5e0a5857b024e06ac0c1816d009a01c40568ba70466086411c80950a6616f42a987970a07074c28181f0974f02b4100879102da013403b852b171716e42a181008f7b15ec10087910306063c0c6816d0136027c02684ed13de263c4e480b5021e01941338b8b012a14cc29b85bd0b72149c2a985430f7a03f417f83010196000406689d7028e2504141814b182e08cc03b89229717063c05384ed170a280c59889fd078612bc5054b85814e0eec1df89fd1416239624484b0840308040c7829906f626dc472821313450b8e24a8a0284031e441bd8183031a05b4053809f009a13b41008625135a25f40878b5b16fe2d744d38c21046208cc014802d03aa051c1ca8993029626cc03382e30b7e14a403b89110482155610789a885c714d42aa809505c606925aec37b16b606344d68625024e06ac0b680a7009a019413380950a6e16e42ce8b5d136612543554b7f806200cc4888c17125d2dde01b805c96bb0dec5ad80a7013e01342768b31072a23244d84b5b89da2f42100c0a704022d061e284af169124b613789ca8403084c1004847892a211a100c2010b3a16e429b8299030606340b6804d11ca24b44cd897b00ca099c05a809484030a64051820104262cfc4cbc0a7013e0134276899f16620e54464899c925b15ec4728994840315ec14c81270356080424a88e5120f084c4ca48e581462cfa100c2990401237e14c80a316810806051804d03f608040e98b89113e084c4d2489f8912084c4ce4791913e0a643c848c986620d9244fc603113e08544a7489f8c06063c4ae87e7031a254c1bd894b0af625341338183128e02d40b6804d00ca025429c85b50b0e029c3fe816d013613fc179880185fe0a1a3c8c60306f6252c0518b3f042625221bdc183031e0634301816d009a0dec3c8894712a6257405a826b0fce227c40080950a6e16e42ae8205129208bc5f2894c913f180c3c88209129d) (ReplayFast.packedGroup 6 0xf140b0816d009a018c04a85370b7216740a883450a7216d42d685330b7a149c0808191013e157c27f8555085e271411682410466149448f455f80c6027c4df822d048208cc29289188aab05b422b43fb89fe10bc22b4345814e027c02684ed06e60e54016833104620d945f44151878a05840b6804d00c6025429b85b90b3a14d42df85a30a9614cc2de8527020206140c880a7013e13b426384c102a22cc41ca849306620d141ed8b5707f6145448e814f17cd1456026836487f701341fd4345813e029c2768101032206141e2816d009a018c04a85350b7e152c2d18151072a0cc459885370b7216741a283fb86ca26221a2c101030a027c27680a703220f140b6804d00c6025429a85bf0a96168c0a88391072e14cc2de85ab068a13fc1668844868b27b422f83de82a3018c1e2816d023e0d144f5842f092a05421a2c4ed09fe0b342158836823f13b408f8984839b125441a4161820206140c88273040213b405a80b7015a02e44b08985131e26444c0890d131a09045ab897f023f262c1668495085e20d2080c101013e252c08f894d046207541028948823f040405387fd0202252c132827312ba1f9c100894500c605b402684ed023e2564217849511a213fc4a98bbd128e02d404a85350b7e152c2d181518712002c0a88136823f0734100894500c605b4053809f009a13b45988391072a255c1cb802b00320cc419d8955006e0d942cc859b0b3a16f42df85b90b2e143c29b8345001e02541fd80cf016a02b449389471212254408f816101e509ce0808193129608244a78bf7040225140ca8953040a2524117894d059a0734031826b0312251c05a816d009a15541398515108915564af84ed098e130411488430ac6124c2df8b310a6a25641df80948a2b064c0808bf70946257a139c4ed098e13044af8493092a2cc44ac41cd813e072c0e88231129906b627683bf07862122080c101035a09cc2aa80fb0996130416c82b7053609ac100816d014e01341048205039a14544b48963045e1c3c4b341cd840a082414d826b02da01340e6898110ce074416686f505dd07361028209053606240e6855f13ca0c744eb41cd839a0b3438d8561063a07d43ed812f08a61be40d987d48ac326f41178998839b13b40e687c48aab06b40808561130a08244ee89cf063a15522c2c495137d158607d8101035a2ef404d820913061acc4c04519831206544c2427384e60bfc0d6810101f6026c1048555177a14622aac09b050e273a2a3c5610b5e151c081427385fe06b408080fb0996130416c82b704e615542afc09b04120a1c4eb455983a20b342abc233044515560c4809b0412146614389808a2b25dc0c4896084e70a6c13582d901f6080405384c10992113c0cb82730a2a13fc17089790962102c1b587be8a2b18b422780fb040205b402684ed098213242058b3112e60ef428a8095173e14dc00486e28a2b0804053809b017225d4228c46906e20faa139c2d901f60804227819710d205b427684c10992018c068842f039a0b84097870503661fec2288b9f081602e459887e106e228020e6c7cd08a61f1c20a87be835b040407d820109da132c26084c912ca25f45de8189056e26b44db81ad039a07de276886905b60b9441b41ad814e06b435541f589da1f4c42e82e9101106b6080897d031226dc07d8bbd135a1304100896509da132427f81ad134e0b3441b81cd885e2d544d941ad820225f40c489b701f62ef44d684ff04022594053809f09da08c401681d5072a264c4d9842f10ba26ac18e85548203040413981ad039a07d414c858d135507d60e6810104e606b40ca89b716b62f145b9820112ca043c05a816d014e013414e81710a8a053c2da89110a72090404a89a704d21aaa0e6c273020206b40cc80fb014e26a45c684af0a2906b60ca80b5040205b4053809f009a13b40e68519035a155c2ac85b90b6a144c2a185390abe08240fb81f512d2275c03180d1012a003c1de83310d8d157e087816d009a000407f41ad8a32073408780b502da06b42af85450b6a14e40ca80b5040205b4026820903ee25a44eb806308be02544ea8b3d182227622afc16d016a043c0d2814b040a13bc0e6829905f213cc0cc8519065e0804026855f12c603fc06580cd1252011c09080f08abf05b406880fe8a7f08cc5a54519839a0a640ca858d13ca146410289988a3308044b58063021e02d40b680a7013e0134117823f137a06945b882650ab202542da83b7077a0f042968be713c107361008209039a25a44b5830d0a3107360b68209021e0134068829d02e215140a5814f0b6a14642af8205039a0c3448b8355133109ce080810f016a08040b6804d04e616cc104858512da273c068829d02e214fc0a5814f0b7a2464290805d06aa00d44cd45858b6609cc102820901f6132c26082b70202080405384ed098e16140d5896912c608bc2578979181e2cc424984a30ffd16160b6810f016a09ac1028199014e013427984ed09de018c068829d02e215142a185b50b72146429c85850656025417784af059a04bc1bd84a50fe516ce13982010202043c0b6804d12ca26b4068829d0b6605c42a18911029605342dc892f0b0a2d2c2dd89a704ce170616682ee84e7066407d82010996130415b8101021e05b4026827312ca26b403180d10b6624442e0814b029a)))) (q (q (ReplayFast.packedGroup 6 0x16fc2b1854b0d8e026c16681350012088c11982848a3f0bbc3128201020215ec5c9878b02da01345fb87cd012a14dc2dc85430a6616f42d58553014e027c27689c712fe14344e4842f08be27141ef839707210bbe10081010af62e4c3c5816d009a2fdc3e680950a6a16fc2b1854b0136027c0a582ef0a3e2fe429f82cd066604ec00480cf044624e41198045010914fe4bf814d1261147e1778201020215ec5c9878b02da01345fb87cd012a14d42df854b0a3e0b3409d800b0ff9147e0a58625040204042bd8b930f1605b40268bf70f9a025429985bd0b561484363809b013e271c4bf814f12260d540208087132a0e5c01a83df033a0172177c14b040204042bd8b930f1605b40268bf70f9a025429c85b50b0e14d42df85630d8e09c409782ef0fa61efc00180350a3e2654487853f04451efe3128201020215ec5c9878b02da01345fb87cd012a14cc2de852109de1efc2378193100220444a3892b108b043402e4811825a0804080857b17261e2c0b6804d17ee1f3404a85370b72150c40848018c4a13bc3df846f032604042bd820117262fdc3e6878b02da013404a85350b7e158c09786c70a6e16e429c85b50b0e0bbc3e9812d0296150c40047bf820215ec1008b9317ee1f343c5816d009a025429a85bf0ac604bc36385370b7214e42da858705de1f4c096814b0a861efc0c988011022251c49580ff821a03fa408c14d0fb6249a400c201020215ec5c9816d10061f6c486897f100225ea401c94d12122524400cb4b0aaf073c2ab47db809a043c07f47d3829e25fc4bd81cf0472088a3dfcbf704021894097814b05b2065c3df814d029e1f4c49f89431282117c27f88408fa7034c08b80f1020215ec5fb87cd0f1608045c9816d00920104199891a8f7f04042bd8bf70f9a0b643c58201172605b4053809f09da26444bf898f0666047c4c3833b07290bbe080857b0f9a05b404d80a303a60bba312c201020215ec5c9878b02da01345fb87cd012a14e42da85ad0a6e16e42a185330b7a154c3df87f31002272c4e287db12fe1f74312850d0fa5189619b85330b7a165c36381010af6026c04f814b029a0d544988995008200d4312808713820e5c1a3480197ee1efc3f98201020215ec5c9878b02da01343e680950a6a16fc2b182cd1002088c119880290032fdc3df87f3059a0804080857b17261e2c0b6804d0f9a025429c85b50b0e1b1c04d80a3039615ec3e682ef83f60a6440082ee90071b1c04d82848ffb0804080857b17261e2c0b6804d17ee1f345bd4333809a025429b85b90b3a0ccc1b247fb85fe0a0a3f9c1010af608043f3c1ab0fc3303c4bc4389892a0e22312c09b013e1892286c201020215ec4b3816d009a14323eec1010af625fc100896702da0134279891302ce053c39c89c90a1b064c4a6810f053a143416d81a48e7313b427f842f0e711f6e0b681890fa70fec4e447cd84ce24b23dfc78b17ee0804080857b172605b4053809f009a13b41ca87cd139609bc3df47cd8f160804080857b172605b402682670f7f1e5c04a47bd889e1eb61b084c10992102a3cbc5370b72167419885148f230a640fd478b97ee0d84080857b040205b402683c307820ed42af89791396069c5058a0916ae27c40c48193124a0b344c8895f029e1c6e087850c8e270e544e2470f96a62792383cb5312a11b1e080820102da029c026821512d21b1c4e78187032206540038981129e275c472810f01a227441e080ff165a0d9a363c215014e1b1c59e84af13b11c160a787068d8f04042bd8215137608044b482cd014e13b436389d11662274c47289d90d5b1254356438184ce0b34005800d02760e0411446c7840204042bd8b93042a26ec133816d009a025429b85b90b3a029c04f84ed06ca0cc419b86c68df300b40fd46f586c2130426486bf830a062420543c5877e13b40d683c50d7d1bae06886e3888204d235fc3c303121442359cb3114051ab621688348d5711341c3462d820215ec4df82011726029c04f804d09da00d40e7800f044a0cc424a8c288b7716e437545b3821e05c22c6c10f0539157e5d689ff07762812292c9ef0326254a139cbb704c226fa080c0a7095e04020a8c2cd10610406080819102a205860b0826d04de26b20b0c9b904d627c20a8c161020206140c88273013e05444dc899113e2282c29289cb0462075410289a48a4b08044bc806302da01345a480950a6a16fc2b1854b014e026c04f84ed059a07441118233169a04d409c800b000210bc5028b31072227fc1cb8bb3124a2d5c5be8a0882a30584080819104e608042768151136e27bc4bb852513920b342af83bf078614462888a028abf14944e481d1040225dc031816d014e027c02684ed012a14d429b85bf0b72158c2ce8229092a280c5988395119227f2292c09f04620d160ea8205134505460b08101030a06440b6804d09e613b427783c50a4a0cac0a8855f00c6025429b85b90b3a0d142d9897d135a26cc4d484ff0b1916ce10485af840a1c6a2c6c301085e21722afc20103410546292820102a20682292c3c502c208040b680a7013e01342768525035625942af8b93181e025459883950a6e25c41988b788abf08042aac22f040a258a292c3c502c204040c2819102da013403180950a6e14e42dc85b50b3a16b40a883450a4a26141fd898a8a4b) (q (ReplayFast.packedGroup 6 0x2e4c0b680a70146027c02684ed012606140c381890a3e146417786bf059a025429a85390b7e16d42a5858717ee047459886eb05eb25742178958823b15ec17782cd09da27fc4fe842f09fe27e417a839505321be2049c12b020205b405384ed023a06540c980930a32143429283751662239461182cd0a76140c1aa453b92be0efc4ac4503809a1c6a1bac193032a04ac10081010af62e4c0b6804d1312255c1ba80d1021e140a292c57b1386239431645198a32099c13489e911ca27c228cc57b137e270c47287cc8a1b024c08e8193032a04ac10081010af62e4c0b680a7009a13b404a85350b7e152c2b18375166223941e2850d026a00240688229172a257a286c11d01260f1429b85b90a860654227816d02660b342928984878b14dc2dc85430a6616f42a98195020215ec4df850d12fd0dd64ab89c313d2034429d4093823a064c28c8bf701260d561e28990812704042bd812b0c5a024c096812f02961b1c1008b9302da029c04d804d029a053c1ba83b9077e0e8c4ac893d123e0d545a5899f0466073c11185650b72150c3ed4375829e024c096812f0c4a2d3449283b306fe0dd411982471412207c11389a5007e15942dc85128c5b2fa41df89ca8a3304740ca81010af618b428c87078f9a212228cc11d032a18b4097814b02561b1c10081010af62e4c0b6809b013e013427680950a6a14dc2df85b90a96158c2d185430d86155c5988707132214644c58381092a0e14113839700ea08cc045890c8e0f04b4097814b03261b1c10081010af62e4c0b6814d029e1f6c493890906aa200a2abc14b131205340a7893b123a0d545a5855713391b0e10081010af62e4c0b6804d012a14dc2dc85430a6616f42a9812b0d8e26fc5f489cb0fba0d54483462d829604ac3638101014e12c44728989029e24741aa889e823b04ac10081010af62e4c0b6804d05de1afc08e81970d86069c13480950a6614dc2de85b90aa6150c316870712ba20044c74707820215ec09582ef040204740cb86c3034e09a435f8b9302da13b4217878b1662262c38389588f1704ac10081010af62e4c0b6898912ae1c1e0878b688c5b0804080857b172604ac35f816d009a0bbc08e81970d86069c13480950a6a16fc2b184ed029604bc383862d13f91c1e097814b040204042bd8b930d8e04ac35f816d009a0bbc08e81970d86069c13480950a6e16e42a1859d0a6a16fc2b184ed085e1c1c598898b029a053c49e891f06aa1efc5a54707825a05b44c487db12ad1b0e36381010402065c5a9812b014e23944ef411d820204ac35f857b05de08045c9816d009a13b40c8851f059a099c04a811d0a6a16fc2a5856317ee04d40048223045208cc36189fd14162cc417146c3840204042bd8b9302da013404a85390b6a161c09586c7013610bc31284ff0ff60bc235fc0a709da12bc43f89fd170a1aca08ec14b020215ec09582ef0322147c13382cd04022e4c0b6804d09da025429a85390b7e16d42b1858717ee04744fe8a0b0c5b263c598814d029e280c4a08923092a2d2c1198226823b147c13382cd09da10bc31284ff05e204744c48b31023d04760a6819b0d86047408b89348c4b13b45a3451f89da27a44f78b31085e27aa177cbe9085e2722095c201020215ec5c9816d009a2fdc3c5812b12f2259c3128269012904ae1778bf7020215ec27687070256147c41a862d032a26fc4f886bf0ef312544f5462d8ef21eb228fc70702561de4177816d009a18b428f81950a321c6c4a9451f8e0e1de43c58bf7040204042bd8b9302da01340cb81a70a3e025413488470f2f03444a6451f8c5a1c1c28f462d8e0e1de43c58bf7025a18b40ca88470ff91c1e3bc8796825704ac3bc82ef0f162fdc10081010af62e4c0b6804d10221c1c04a88690f591c1e3bc82ef0d8e0804080857b172605b429a85bf0a9604dc068870712a52046095877905de1e2c5fb8201020215ec5c9816d009a04cc4088095108e21a60ca8849937e09a44f84847820215ec100816d014e027c02684ed032e069c134897f129a272421787db138a15141ca85b50662167c1b1481185de05b429b85b90a86147c22781950a3214963ed85248a3f14dc2dc85430a6616f42a987790d8e0404100816d009a065c5a989830a3e200608781a516660a7228fc7790f16029c04f84ed12ba10bc28f89588ef30bbc3c58bf7040204042bd8b9302da013407d81910a4a26fc4f88269012a14d42df85a30d7e1de44f546bf840204042bd8b930f1605b402682ef17ee27c44df8269012a029c04f84ed0a3d04ae1b084c1099204ac35f862d032a18b40c887ac8ffb18b40c886c702022d4c3c582010af62e4c0b6804d012a14dc2dc854313061f4e3ed89508c5b052c177878b17ee1b1c10081010af62e4c0b6804d137e27c44c28269029a053c04a8937123214d41aa8b4b0b7e266c119850f0ac618b222bc4ff08ad1efe1198201020215ec5c98223044e073c4d28495132d0bbe0808bf7040215ec5c9878b02da01343e680950c4a1bd4177479783121eb2312c78b17ee029c04f84ed0fe6147e3cb839485df189410081010af62e4c3c5816d009a2fdc3e680950a7216d42d685370b72150c29985bd0aa60bbc3df89cb138e25fc28f850d139213fc22f84548f7f0bbc10081010af62e4c3c5816d009a2fdc3e680950a6a) (ReplayFast.packedGroup 6 0x275c10489b68127024c257433587660bd60268b888127024c5018a0701420f5c4fe837513de091c4e482f5066a2e5a17ac03f05fa024c50183370766013417a836486ef0c344f242f58532280c1d980b900c601342ce859f0b7216d429b8545012a097413289d7136e2dd4155898f0b1a0bd21bac09307ae27f419b80a1076602e4031804d02f2091c4e4826716f50dc605b80ad122908a64dd8209134d065e4e98195841226ca049c4af012610bc26084c907ae0f4c0ca840a830f2dd44e9409398220804049826706e210bc0bd818700c6013417a8a0101a202e41db80950a6614d429b85bd0b7e16e42d5854b0ac616742ae8135032e0dd44fc88e513660a6c5f2419794020edc05c80a1013a0f5c4fc8229032e088a049c42f09da0404049806f07a600841ca4371982201540c3809304ce0804217817b00c6013450080b9076e025429b85b90b3a0dc41ba89f911ca08344d94375876e0d9e026836686e3018c2178a01017205ec02683b7012a14dc2dc859d0a6a16fc2b1854b0a6616f42d580a1013a0f5c4fc82290446065c09a82ed80160d8a114c04d001a0d920cbc14b09e208cc0cb8085011601141d4419794020edc27883ab123e01d4410845307bd024e2178101032e024c5f44187825e04cc114818712ba00fc17689ef05fa0bec14c82ff0b66263c5b589e4868b008405441878402061c2178229026604bc01f82f513d60bf417d829905fe16cc4c58b6b13c1061e21784ed059a061c00f801b004202941188712845308a417689ef066b2f5c4f242ed859a2724036824783b608c41a289b6845301540c3842f032a08061e984ae832b27ac5eb89e0830f10bc166818705de01b40ed823103aa06540cbc06d046200b427683d30729065604689b2830f0b346088093885e00fc27684f1020201bc1e98391072a00b4198833b075e01c40c381950462024a0cac06301722df20c3c261015208c406189ba8203271404dc06d03b608c44d981d5011b08144cf403f814e080401f80ad01720234485897516ae12bc3f9408d807e02e405680a709da02340c38189032a0e8c0cb84af0202026c4f78a0314160b340e6409b8202065c01f80ad0172029c0ca83a3011a061c276809b106a20dc11484ff0ef108a604d8197014e00fc05c8195095e28244ff84ed06e2204a04dc08d030e029c01f80b9032a040416689ed013627a2080c0a7020200fc05c8195095e15ec4e5808d030e26fc0c489c909fe271c4e1819709da0dc44394197832a0234053803f015a02e41d181971402026c4fc4197832a02340c4842f13fa00fc05c8189140e029c04dc09b08a1065637a808c82db248c5ab8a06825724945ab8a08823f1ef450140939392244c4e3842f16ae2712046c03f016e02d40808981011a2d4c4c1408d807e02d4056890d017226345ab898b020215ec4bf8bf7132212542768985011a0b3419a8835130e0de41d3881e811b00fc05a80ad121a02e44c68b57131604042bd897f17ee264424a80b7130202341008b93130a047c166898f0326251c068809312f6074c1238b8e8127013401a81cf05da08a201fc1010402029c276812b007e25c459888e50fe500fe0958201020215ec5c9816d014e0134049803f030a061c0c485190d7e025429a85390b7e16d42a585630b4616b40cb88e5032a04dc1bb8796832b13b40cb8b3106ea065428680d102760b344f584950d5506564af819513e10dd64df8be913920fec4e5419792ae270c4f4819581a20106166813a807f024c0958201020215ec5c9816d014e01342768041032a064c28c8bf7007e0dd4598819706ee152c2df8535012a14ec61182cd106e20d428184a913210dde09b813901a20b344a94197814e040409581950a3208042bd8b9302da013431683c5012900fe5fb804103260654049812b040204042bd8b9302da029c02684ed0296065c1f3851f166214ec61180d1059a20dc41a813b095215344c886250b72053c08783b306ee144c2a18925053a282440d803f11bd147e4ff89890abe0ee40a783a287cf052c0cb8bf7014e04040958041032a14640c980930d8e08042bd8b9302da026c02684ed012a14cc29a85bd0b7e14842a585630b46067c1f38b310a1a034409d82cd130a27ac0878389000a0172286c95312b20e041c443e793d20b342ab419797ee029c080812b0082065428c857b0c5a1b0a020c1010af601045fb80a7025614640d382690d8e06465a989bc80832fdc08086c702561afc04982010af62e4c0b6804d012a01045a98191034e0804080857b172605b402680950a6a16fc2d1809309da065c1f38b310a1a002c068838912b114364c18201020215ec5c9816d009a025429b85b90a861f4a1f3c12b13bd065e08081138af626f2020c5390b6a16b429a85bf0b46158c2a58b9302da029c04d84ed032e010409c81370016044c16689e913e22cc41c489ea822714e42da85ad0a6a16fc2d189bf13862fa44bf89c913960e0c27f839708aa117422f89c706e20f9a020c16d0136027c276814b0226067c28689e9130a2cc40a6814f13d624dc48c849500820e1c1cb80868a1b13b41668557106e20d4598835589fe0b8a0cfc99113e22d34166823302760024111411389da26fc4bf853f1392272c27f8455033e067442e81130db9047629e8094812704ac10081010af6))) (q (ReplayFast.packedGroup 6 0x2ebc098809504da0fea095c07101260f541ec83e7025615dc0c88513896a27420c8c03f00e2024c1ea8513025701c404983d9079604ac4f6819113aa001c10489b4832300fc0388093079604ac4f682fb061a278a095c07101260f641f3812b03220e9e0038263896a273a0c8c09307b204ac0c842278a6e04ce2dc859d05e904ae038809307a2098c09589eb16a62782095c13300e2024c1ec83e7025609a404e8063092a0cd42cd82850b7e08cc2b182268267098c04983d100e200fc0978133074e27ac17e82fb16ea0a6415582ff0a1b262c2d98958874f0ec4031807101260f641f3812b04d2013409883a3812a14dc2dc86de84c701c4049812b07a200fc13183a313d60bec18689e08747024c1ec84c107aa131c24980710fae0f9a131c07101260f641f3812b04d20f441d88063007e013409880950a6e16e42ce855d07f6074419a81f90a1a27aa095c09307b201c409582630af6001c4df426381260f64095819180e20f9c1e883d50762131c2608493032204c45d74191825a1afc1d3412d84c609b44d4412b80e204ac2bd8191137d04ae038809307b20f9c1ea84c70982124c5d780710762018c01f8131025e04b403c812b048226fc17d830d137904ae038809307b20f9c1e883b1122604ac488412d80e2024c1ec83e707a20ec44e289b3025709b4096407980620cdc1ce80790a5616e42ce851480e3024c01f84ed0996130416c8071015602d405b80ad01721f4c3ad82cd0fb601a409585770fba0e8c3f983a1131626244be8409095e0adc4a389910ff70a6c24a87c88fe715dc16c844f099613045008bb90e3626d415b829b095e1f2424a8a088aef0f2c1ea89fa8257024c03880b5015a02e43ed8069016e1f4c3ad82cd015600fc276857708b61f740958b5708c626323eec057015115de04983d10aed1f6e276892107422432095c36109da131c26084af092604ac1d0898b13221f5e24a884282572804504849502551f4e2768981074227523adc4ed0e0a0e844bf824112191c164908241138d1b8e4e58241124915de03880b901260f2c2168a0082570d8426384c10a7d01c6049803f09e613b42788577042e0b34371837316620f443eb812b08a6274438283a3095e1f4c03882370c4a12a412b875a8e0b0ee41f1c4af0c4904ae3eb80930dc615dc166826707860ed409583d1095d04ae03784ed01260f4401f845b0722018c09384f3163e04ac50483a107c626440b387048faf13b4049803f0dc60f4422d845d00de0e5419d833107220e5c598857704ce05e4031804d012a14cc29b85bd0b72149c2d5859d0a2a27cc01b845313a20f7c1d1823700f5114e03784ed072a0cec010839109e20d1422980a88f2f10ac20289568dc7024c37187970f16024c371879707620efc25787788fa70b6427984ed09de27ec4e883a113120cac3dfc30110191e5e276803f0762116c1dd83b50e1d1b8e04986e3085a1e2e20189f88ef3100c4ff471b9772256a215c17900c610aa389c3d507b227fa371c57704ce018c0bc804d012a14dc2dc859d0a6a16fc16686e306c51c3e2308a008dc7152c031800b0dc51be62498bae8deb118450446c387960f64504457782f2024c03184ed0aee01bc1e88395005a1b0c118837317d20f0c10089ca8d8713b41e8806f072a00b411884ed07a201bc1ca833106e601345f485150b3a16e429b809504021f322bbc093181215dc201855e8aef15dc13781790126018c02680950a6e16e42ce86c30af6271417a86eb8806270a361c57704de018c0bc80930a8204b436186c7085a27e4204842b12b11b1e20189b08d8709bc0bc81970d7f018c355c33706f301345bd412d80da018c0268095012608bc120822d046208cc0e5812d080627e429a85bf0a1e14cc2de852700c601344ce891d006a0de2096c063009a025429a85bf0a1e14cc2de85270d5600d410289b312220cdc09646ab8a6a16fc28785330b7a149c031804d133e243c19b8031025b04b403b454184de018c0bc804d012a14dc2dc859d138a269c17a89c3081215022bbc09318120b6427684cb0982272c502806d03b626e42bb855f07660dfc2048a09056e257c1d087d701a20a6c4c887c9025e16ca2bbc9cb00da076c4dc82d902c205e4031804d012a14dc2dc859d05ea27fc204842b12bd0dee4e5806d03b626e4102837a8acb15944fc83b3182227ea2b2c3bb076a3044500455784c209ac4d445418856253229ec461138d10ae068824785362e7a049c093085614f4123816d13de14ee29d83770a8105b60b6806302f2155a0b6c0ad017205b22abc4ed1662282c4fe83c304d2013404a85370b72167450589fd0a9b0f0c1b34247885614f412389c88a8308244eb424780de091a29fc493108514f6215842d140514ee4db870f000d0dde01f837705f50de6178807706f204b6096800e8a4b0d145ba898c8a3f15dc4d5451393d20bec18689de87f700fc4d683fb05f5143614c82fc868b01bc27683448a070cec229c0c3075d0d161e380c9068a0e52228c2fd0556102a1fdc30d13550f9e0d389f0878b15044dc42f1806201ea0c3c0b5016e061c4c5411f8a7216d42c383c913f20274502826902f60b3427f82f1023e0bfc1d489d30602262c4f08119178d0ea604e8286874f12d44e943758412278418689d281270804608809286cb) (q (ReplayFast.packedGroup 6 0x168c2b1854b00e213b4504837b0c4a032416681d107020e0c31a813904460e5c03a814b0466022c492415582c2001403884ed098e130424983e30a6a16fc2b1854b02f201c40318a0906f6032416681d1027204ec111819f019e08cc4a181550b4e2492044c00500e213b404481610df20bc41e48a07136a282427f8837059a271c117820513411be60bc8063009a025429c85b50b5a01c426384c106c2124c37c817900c6013404a85370b721574050807109da1c3c41988cd059a0ba427f89c9174607e2387c17900c6013404a85350b7e168c2b1854b00e200fc5058a0906f60f1c08f85a1859a15861c0855982720ede2268382811305e40028063009a0f4c1e683d7140226d44fd833704d62dea002c1010112001403883b7095e0f9c31d854189da131c260836107f7124c1f1c8cd0946232a1dbc07100c60f541ec83d113d20f9c4f58337066a1fcc1d3c59b073316fc2d14089811204061d883b507720ecc1f14089800a0224257816108060402176c06d015104060318179009a025429b85b90b3a0d9c3cb89b0811b01bc1c8408982f20014031804d07aa0f641e88161012a14dc2dc859d011226c417a89b28113018c0bc804d012a14d42df85a30ac6152c1ec83d507a201c404689f901120e9c1c1408d80c605e402680950a6e16e42ce85350b7e152c038808d059a0bb409d408d80c605e402680950a6e16e42ce837b0a8208bc19a808c800b040404d800506df08344d6409b89da0edc1d98510800b05e41fd810100e2018c01f804d09da12bc0b080950a7216d42d6880100b200144db89b909fe19dc22a845f12fa0314054400580c605e4026809509da2cc429a85bf0b46152c29985bd0a4205e40388063009a001404d82cd106e04e409d814b00020174084836f07121f6a1b7c03f02a216844f3409b89da2cc429c85b50b5a14d42df85a302f201c4031837b0e1e13fc22a887306de026c1ee838286df2fa41c1836f07322702002c5350b7e152c29985bd0a4205e40388063007e0134002800b00ba04ec09b8109040a0b340a5856106f615642d0c0c50b41200627684c7098227f44ff84930ffb13fc46643fb820201c4031804d09da02841d883fb13de27a40bd8b3107ae27ac0b083e7012a14cc29a85bd0b7e149c2d187f3000a1ff44df8387892a0e6c1c347fd848208b448c8233073a01ea3f9c389070626fc1ce824112311f6e27f8a028e1f280c4e4838304820e7449143fb8202013403883fb0762018c0bc8161012a021c17885390b6a16b43878179076210ac22b840712b9021e29a85bf0ac6152c0bc80630c4a0dec1c080868e1f05e41d886f9936e115c4dc40878a6a16fc2d1854b02f20ec404e80a100e2018c312837b07060b341cb8399073a04e44fb89250296011404345a1863a070a2acc3db09da13bc2378867033a14c646384a311850bc603884ed13fa26c44ff84ff106e0b3417843fb82f20ec4050806307a60f5c4fc89b104d6025429985350b7a16fc293854b0ac6168c0448383000a0e044e18241045a2474119807a811309ac04e80a100c60e5c1cc839d13e6247412080451386156404443a782f2018c1c082f193860814117899c8203018c02683b5020212bc0b082f113de05ec3b142f1820212bc0b083b500c601340bc876282a30f6c277846f00e213b4505899106f6117c0a84101876a018c026810113de26b40bd82f102c21d8a178c3b500e2018c02683d313d60cdc19a859b0b3a16fc2dc85a30a6e0e0c04a839d04ca064648c8241137d04061da8063009a05e40808161012a14dc2dc859d076a0d9a080c3d302f202841da8063009a04ac04a826704d604044d38337048208b41b18911046616841ce853105e104ae02685350a6e16fc2dc854b0b3a0d8c049c17900e2018c005833702760b340804071807e024c038812b015602d405b80ad01720fec3e987db16ea0bec034898d061a0f2c295412b874e06442768093007e04ac22d8461080627ea289c4af07cd0e9e0958513095e1be400383a68df301c40958093007e064428984af07ce0ee42bd8063074e0bf45ba8299055616ac20189c312ae09a45f145138322024c01f80710e1e0f9c1d386990806144a34cc4cb09820bec17e830d080a0aca1d3c191012601c431d4191812613b401f812b08b601c40c883a70d3212bc00386f88d3306440388063009a1c3c1f383c30a9a04b42ce85b90a6e0254098869887f713b41fd470f825612ba37cc46113d90fee4f683a113090e9e0c8812b00e20fec25783a707cd0fee1da8191025601c4031804d095e0f9c096869902620fec04a469989820d8426386f887bf26b4113c209139d06461b084ed012600fc095845b00e2018c026819108a60f7c3eb84af07ce157c25382690b560254113870e8b57049c0b78bc1130a14f615582fc894f15ec276853d08b50f7e0c8803f0256114c2bd807100c60ed425783e707be27ac4e28b7505fa09a44c58299055605bc5f1895887bf01c4026812b012613b401f845b08ba064425783e7076a018c19b83630b3216742de85b90b5614dc1ef839d06fa129c04a8131082a2052253c57b04d2129c489869901861f723ebc4ed07422dd44f6474f89da1b7e03783948a572d140544191809a04ac0388361095e0f9c1fd83c30982131c249806303210fee1e1874e8323) (ReplayFast.packedGroup 6 0xf5c4fd400b80ea0014031803f00160bf414c82ab008212bc0d3809301a21ef429d84a704d22e7a020c00b000a00fc17e82ab00ea15ec0388063009a01040d387bd0a760f2c1e889c7140209a404340938016001401f82fd055601d42bd807100c601344ad894d068a09a44ac8087812a0ddc1cc853480830d8426084c9010d002e03a80050af601c4031803f009a002c2578707012a14d42df85a30082024a03cc2cd106e18d427f80a901922822005c075000a15ec031804d001601e43838095013627b41e589ee813714d42df85a300ea01e4002857b00e2018c175816d07960f443618377140101e61ec83cd140d002e03a80050af601c4031803f009a01e438380950a6a16fc2d1800b012726fc4f683e7068a0ddc4f5400b80c6013404a85350b7e168c2a5844f00ea01c401f84ed01260b3441b8333027604e427f89f7001628241c683b7023d01e603183d3079a28044f689c7066e099c16680950a6a16fc2a585a30ab101d6002805700e2018c01f84ed00ea026c0bc81770b562dd4062808912a602a4204806900de18d44f4891913d604a403c409b8136001401f82fd05560a645a98b7505b201d42bd81130a25026e03a800504da026c25781cd0c7627ba0e6c57b00e200fc27681510ef2114c37582cd106a12543c5415189da27f44e48a0b16620b340e68a028137018c0268075000a09b428c80950a6a16fc2d1857b00e213b404d815105e109b603a80050af601c4031803f009a12bc38380950a6a16fc2d18041137e0f9c1bb845313d5010629b85b90b3a14d42df854b000a01c4031803f009a114c1b1826d001601020b6c07100c6282c4e4816d06ee280a0a8c075000a15ec02b8071024e00fc2768151018a02a431a867709fe1b6a0a8c5390b6a16b422780050af601c4276815109fe20dc22a82cd08be25fa04dc4af00eb00142bd803f00ea0b645ba82fd16a616ac14c82ab0136040c08981a6853b255c2c689888227018c02689bd04d2025429b85b90a86254414e810f1305040e1eb89de813701d4002803f05fa0aac14c82d916ea16ac031804d0136069c3de853b07a2044c13480950a6e16e42ce854302050dde19b838882070d8c005833702062562089c00516a6044a04dc4c900ea001401f82fd055613041b0808787b2102a03ac09b00ea05e404483d513d101d604d80050af601d4383807100c6013427680950a6a16fc2d1808705e326fc4f483e716620e1c4f54087800a15ec03a870700c6013404a85390b6a16b404d807109da021c22b82f1059a0bd641a84a3106d0bc64e483d51385026e03a807100c6013404d817901120f9c1e889eb066e1fcc3a385a4813700142bd80750e0e026a175c57b13920f44136c5370b7216742bd82f51389026e031804d0ec5024e29c85b50b5a01c422b837a80eb00142bd807100c601341ec83d307ae022403a89e9138627e41668267012a14d42df854b0ac6168c2b0408982f205ec4f7407580c60134044809500ea024c13389dc812700142bd80751379022603a83d30256277203ac3d307b20274002857b00c601340448075012a2c844c2826712fd02261ed80050af601c4031804d09de06642378075012a022422f89ef04ce2722044c4ed1062231c461821f05d626fa03ac5370b72167429a85bf0a960cd428a809313d5001601f84cb0982001417d82fd061a0acc03a83b1011212bc0d3887f07860efc5dc83450abe10245014089876a1a6404d4075800a01c403a8089095e069c01f82fb061a2d14276826d13be278c59880c913c202a40368671092a26f2136c08900ea001401f82fb061a2d1403884ed098e13041b084af0926278c33780c90151022603a8005007e1a6416c80890a2508fe27683e2811305bc1ed8b7509de11bc044837682df00fc17d830d16ea260a044c07109da117c2984075800a00fc17d830d16ea01d40b7898280eb01d400281a7007e0bec18689ab007e001417d830d05fe2dd4031804d04da025429982050b7a260c4cc85530f0608fc0d24075807e001417d830d079a278c0028b7507b202241eb803f05f60c3403a89de811305ec0b7898e80eb001401f82fb061a26ac00283d3007e0bec186806300ea09944f08337066a00fc17d830d00e2018c2cd85bf0b460e0c1ce89bd0482245a03ac03f05fa0a6402680950a6e16e42ce855d0a2a00340fc4005800a01d44f680c900e200fc2768089095e0f9c17889e900b22cc42a0c9eb015213b403685850ce10bc62a083e68113001403a89ed00e213b426384c107920f3424983e307cd01d6002807100ea0ec404484af05e21186201835589da0ec401f845b08c227ea178c4ed076200fc22d83c30de902262768bf510fe282c1e183bf0d66200203ac179000a018c0268075011212bc0b080950a6e16e42ce82f10a9a1b1c03a8005011205e4031804d007e12bc0b080950a6e16e42ce82f10a9a13b422d844f0856118438d42f189da00fc37a845a811301c427684c709820f541ec83fb0d8501d60028071007e13b404484af00ea26dc4da89b909fe032433a81558cee02a203ac17900c601340028089095e058404a85390b6a16b403884ed02aa0d84598807505e20b3441a8355106d0bc602c803f05e21be650389c901920bb2178c179033f01c422b408b829e1ce203ac17900c6013404a85350b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c02d837113022754034812b079a2dac295405b8016001405a816e8017001405c80b7016a01c4080805b00161f4c0e689d68017018c0388005011e016c080800b07ce02e401f807900ae04a408980b7015a01d41a289eb06ee04cc2d2400b807e01c400280b7015a02e4080807500f20d1402d80ab09da0b3441a86350fba0f2c005809b05c5002e01f8071000a02dc05680b9020201d4055807909da18d43ee80b513220f241e5800b000901e603c836e823f13b426384c10926232a03cc05b042e00fc0388005016e02b405c810100ea02d427682cd106a01e41b08b31023e026c24a81510742262a08fc101041a26e203cc4ed00e2016c1668101098e1304249883280b7001405b805b06e226ec03481db00f1016e01f8071000a02dc05680b9020201d405a84ed0dc61d6c0c8813900ae15ec4bf89c9023e13fc1e481c100b61b7209cc005015a02d405c875b02021b8c01f8071015613b409c819f1002016437c84ff02a9067e27684c709820d84249866d119a13fc37c4139807e01c400280b7015a02e40808075098e13041e48493047d01d627689d513da282438282cd013620d4503849514020f4403a41019822001405c80ad016e02ac038803f09da27544f689210e0a0b34034863301520f641eb8005017202d44c6800b80e213b402d81c10d7500160028101001604e40d38007032e08245e9400b8202001403884f309da13bc0d6813910fe065c0cf800b059a20d441b84a914160e84195899104c70c04404400b820204e443f800b09da308c1f389ef16620f0c1aa41f7846e1d520fac1f703e906b6080800b000a01c427984ed09961304277813910fe065c0cf822907860efc316806d03b6098c1d08355065606b45988409056e27ac18081f484c713b42884229939601b40ed8b5e833f040443f800b09da282450383c3077e0d545988a00832f2cf44ec413997ea040610a8005020204ac08082d9001600144ea84a1079a144a080c00500c601344e781790202276413780950a7216d42d6813913a2273c4ec817900e2100c22b89d6827300144e7817900c6013408089d904de025429b85b90b3a15344ec4101800a002c60889d480170404005412d859a0a6c3e2410389da2732005c0050206002c0038b43096a0014081800b0257001c03c400b825612d4081800b0af61c1c031804d025604e40bc80950a6a16fc2b1854b024e04b2005c103025604e409584b502060584005812b032e26e4203842b12bd04b64e586db0259065e25a89fe82570014081800b139e27444ec840313ae05e4031804d04de025429c85b50b5a067a081c00b007e04ac17e8197095e0a94081412b801600140388063009a04ac114857b095e09cc1ec83d307ae02244fc89e91386025429a85bf0a96158c2d1838107360e0a114c00b032f04ac25783d7041226c2095c00513a20f5c4728079841a26a2005c00500e213b426384c106c2002c03c800707f62d0a03cc005001601c40cb857b025608a400581970af601c40028078832f00140058063009a0584020809502f2098c1f340418a6e16e42ce8366801712bc0028071001615ec02080070256065c114c1790271065e0388005001615ec020800700f304ac3838063009a025429a85bf0a96158c03c812d059a04e625a83e6825b01c4031813b001209e4111412b89da162417a89d880f326ec25a89ca8083002c01f83d90082022429e8b9680830f640058361007e1304264845107a60014031804d00822edc04a85370b721674026812b171227aa020c3d3001615ec020400b86c2001403884ed098e13040058493025a05e40bd83e7096a275c03c83d1119612540cb412d800a002c0968063007e013404a81390a6e16e42ae822905fa0a645f2851e845300140058139042e0d8426084c7092601c41148209135a26e41668bae84530d8426084c7092613b42c48832839b273c04d89d8825b05840968b42827300140058079096a0f12005c00507b2002c0bd83648017001409c8217001605c660182651351002e01f800b05f60f4c35f8375136504e6050800500c608a411881d5027205c412f8bfc82e3001403c416d8a4216f42cc836282730f4c02680950a6e16e42ce807904120cd44d940798b5e26a2005c3d3000a0f7c0028063009a155c0054041800a018c02689bb137e0984005c12b01290016038803f09da001402b857b00160ec40208079095e04e41f383bf00ea03240548677095219c209cc87f00e211840a8407980820ec41b083bb00ea0d14257855e80eb114c500404187620ed41dc83b30c4a239422989f88017001401f8075001605e42d58b750fae0222005c075000a15ec02b807100c6049c01f804d09e613b4005804116ea0bec17e82ff05320aac09c84af034e05b413480950a6e16e42a1807901920d1405480690ce2059c24a85ef1316053c48f416d807e271c4bf894d0192043c06880a902e201a40a789128273018c0268087012609a404a85370b72150c03c83c9053901e6026898d0b1a256a020c00b00ea00142bd805700e200fc02084af0252073403c811e825327b41f380c9068a150203cc4ed00f1047e27689cb137e271c27f80c902a901062bb8041010e024c089809b02a1044e4f683c913d1026e27682cd09fe20da049c04114120f244ff4087938e0f244e14041879a) (q (ReplayFast.packedGroup 6 0x3fe07f894282ab0134099c0ff126104ae0aa895e815701344e28959127a01940868b66811f274c4dd849513b1010601a800b000a05840d086030082016c0cf80ab011d0106005803502c20684276806b007e052406a80cb0052132c2608603056e0644020813308b6118c20a84190c4204aa099c0350016058409981a0808308c402041a186c2157c00284ed12f225a44b981a102e6016c61889608343019c0028969016e1aaa0cfc005007e13b40be817300b6251c231845a832300fc05a80b716a20dc201ac035095d021e00281a080bb2edc13989ba806b002c1ec80350c061304264803787ae102a01ac00507b2016c1e6811307ae0ec4026896912e625c413080670745002e00281ab007e0134276805d001625b462183e700d6052460c802b01aa24dc086803500ca09a424a89eb072a0ec41e383d1022627bc0bf8b4e806b01c4005c05d007e13b4278800b006a15ec094808700f20f6c0378391072a140c3ee40358016001401f84ed006e00d40378b31072a25c4015814882df13b4035803f029203540658603000a06ac0268067077e12544d38931129a043414d80fd0a8a16d429c8095016a02b44bf85491225030e002805b09da01ac01f814901aa032c301804d1396282c0b7806510fe15142da85390186025201bc05d0016001401f804d09da00d40378391072a0e5c015833106762cec4b78979006e0f0c1b485990b7a165c1a34035801600fc02e8129006904ae35886d305d21ada061c0b5015a030a094c4f309da04a203cc0050fcd002e02e80050016023c02d80790af61f34052805d0af6021c30184ed014200fc0a4802901962db40a583b1099613040fd8299056204ac1a2811312b6271c0328b9e8257027400281ab16460a1c17f809302561254286412b92be16cc4c84093929a16cc4bf4087800a06ac01f897512f20d146074079800a002c047805b014201740d5803f09da058403c80930256180c0a48029019603541188087092a0644598834513f506460208113079227e2095c975079225c2047c0a1000a06ac01f84ed07961b0c1e889751402052424a80290462271a03cc4c106c2002c002803f099201e41a2812a80f3001402d805d02c202840d5803f09da132c26080350c06052415b8029019603541188041016a02b403c80c3092a262c2a4891e80f3130426383610926023c4e44035800a06ac4bc89650aaa303a005c0a100ba001401f84ed001601e402d81910af61f3401a8603029203540cf41ad83f614dc14c85ba833f15ec3e6800500b602e41d8804d033e019404a85330b7a148425980b9009a257c4a180331089067e25989ca83230014005807900b601740b0819080f3028400281ab0e26100c1e88079092a27e20c8c0b90762028401f804d09da00d430181490052032c06a823100820dcc5988be91362255c49d8065053604345d04041876200140d5804d0082019404a85370b72150c0b78495136625640a8893c82df01344af894302a226e2020c3b10142013403a89a7129a019c14d8095174a2f8201ac0b90762028400281ab009a13b44b889791662303c4b9822f048208b40338963121608cc04a8035073a2ec403d400b8142017400281ab007e13b40208603029200a406a82310f9a05bc1e8816d01720ec4050804d001601d44ac893d00ca00cc0868b4e82df0174099804081570284276803f029200a411880d50196180c00281ab02660f44055816d82fa257c4ac8155892a2532055c7cd0155054614d8bde815702e41d880a1009a002c4d9807512b224f40e880aa8267180c3d640c39322152449240ab85360434595408f9396269c4a684ff05361ffa020c0b9076200140d5804d12f209bc047857b1726303c1e8805b0081023e0028979035625940558c0f07a2023a055c0050aa9023e002897906c21304263849304de02e41d8804d00b625dc27f868d0083010404a405d800a00fc27984ed1822044c055896d00d62db40a4801d01aa023c0028c4312da13b4035803f0292035449b810d183201341d883d307ae27ac4f4833700b902ae2578c11000a130426483d907ae030c055812b825625d2061c00507b2016c1eb83b1014a02846088113007e0134276807912e201941338603029202544ab80cb01aa14dc49d85b9021a150c07e80c3053626c2055c00507b20f5c1e984c1099202ac4b9812b8c06102a055c0ab0af600141ec805b076202846088113007e0134276812b0c06052406580d5066a002c2cf82670b6a2534498854501fd04ae055857b000a0f6402d83b11822044c4b38267001502ae00283d900b60f4c1d880a11822044c01f84ed025626cc03a897304d60194055412b800a0f6402d83b1014200fc276812b029200a4118813304ce04e613589a682670cdc0338c1102260de2095c00507b2016c1d88c1102262594135800a825301ac5b68149003a0354047c08f0151044e002803f016a02b405c898d124215244ba410181fe24fa061c005007e013427689710c0605244ab80290196035449d810d0f2203f2055c603029225640658246811f030c062816a80bb05b402e4071800a00fc276896d137e01ac0384079800a00fc276897100e2270a03ac005007e13b44b989c500e32d840a4405b82fa06044ae860312ed002e02680670a360cd2002c03f000a02ac05a80b70172) (ReplayFast.packedGroup 6 0xec1ce80b300b71a5c03d4007898e1304003803700ea05e40bb808913d626fc1f3895308121254249811f0262210a01bc03712da302402d403798120222003c00500f200dc03a808f11f6001c05589b312b201440e880d10536151c0fc40ab859a132c26082b70127001447988eb0ff62412047c03700ea132c2608079056e26fc4e289a7129a272c14d808f06c2100c27689c905de024627f87f4811f13b426384c1092610b43f840878996130415b800509da23cc47588fb163a04b203cc00b006e01c403ac7e102c901c600284ed098e130447d88ff120a0b3424a8835163a102429f4037895e001447683d9000a010401b89028083001447f403780162e4c01b85bf0b360f5c5d583b1000a00fe5c488fc806f0ec401ac5a30ac6152c21780050b4223ea019c00511de02f4480400b800a23d2003c00704ce09944d64007827226fa002c03f001600cc00282fb05fa0bfc14c82ab000e00d45ba8bc100e20f440944035800e0014043800a800f002c6038005001600dc003803f006a01ac02b8b6d05f613bc27982fd054a0cbc0dd80a907b20aac019894f02fe275a01bc0350016001401f82fd05560a6417d82ff0af62dd4094807900e20f640d340358016001401f82fd055615ec01b4005801600fc276800500de0104301814900560e541e882fb05fa2ef417f829900e1001601f84ed008201ac0a480290462010401a800b000a06ac03a8c07011d01e6019800503562fb424a8bf280eb002c01f860305f60bf45de82ff05323024038c4ed00d600fc0a480cb16da052c301803300e216cc0bf898e80e3251c0ba895c8067002c019807500e201e4043c201000d01e6005803300ea01c401f82fd05560a6417d82ff0af601bc2768b7501fe2db40a480ab0252052c06583d3012609a40d34075801600fc05a80b9010e14940c84033801600140d5803f09da030c2bd82fb05fa0bfc14c82ab0066044c0c3808700d62db40a481910296032c5ba8c11012612540d340338016030c01f82fd05560a9417d857b09e613bc03a803716da2fec0a58079065e15240808c07012200140d5893313762454019810d04320c1a080c94f04ba253203cc4ed006e01ac01f814901962db40a5800b17f60bf414c82fb05fe00140d584f309de2dd40948621024a024c0b58269043e08640d386bb0d4e30441ec808308de1ae460686bc806f01e425784c109920f6401b40758016030c01f82fd054a0bec02b804d09e613b427780ff00d62db40a48bfb019602ac19781bb01520ec4080809500ca019c03a4101801600fc17e82a50532013429b85b90a86040429180fc8203002c01f82fd054a001461d40ab89da01ac01f8149019600a45b6814b00160bf4155829905f60bfc2bd8057009a2dd40948621012602741d8806516de0254055894681ff002c061803f05fa0a94002896a8187002c26584c100e2021c3018191054e307c18682b2810f02dc05a800b000a079c4b04071801600fc27684cb098201c417d82fd05fe0a64043806b0c062db40a48bbd0566052c01480cb061a08c40b88092810f002c01f82fb000a259412f8c2d12d101c6038800b000a06ac04384a5034d021e5fa8071808213b4035803f0292032c0148b6d0296180c005804d05f60bf45de823105fe0a64310809300ca025429985370b7a16e42a98543034a03f44a34041810e00d60058005007e132c26082fb05fa0c3461c82b28017001401f804d09da002c01a896d139e310c035860302920644014802b0196035402089eb072a0ec41e983c707a201c4118870707ce27bc032817f02020252020c005006a310c4b684ed00d600fc0a480d5126e0434065801d0052002c0c881ab00ce01044d6857b137e017424a83e7018603fc0bf8c0913dd03fe02680ab0129030e1d883bb11ca27a2055c04d035901060058227006b002c002803f09da00d4061857b00ba0804020817300b60f4422d819f0c0625a44bc896108ca2e62020c4ed166201bc002803f0982132402080ab12e101062768b3100de00fc26084c90206010407f4101809a14dc2dc8543096a04044ad40ff800a013407f4103800a013430180ff92d22e4c4bc80b70786025429b85b90b3a03fc464874e81ff00144bc8969078e2e62061c00b006a13b4598806f007e130426480870157180c020c14900560e541e8840a806b00140d58035015615ec03c860302da00d4055857b00f213b4035803f02920354065800b0322180c3e68041009a030c4fc8959127a2714086806501fe025443f8403140503fe0268b64818700d4055857b00f213b4035803f02920354065800b0322180c3e6804d00ce030c04a855f077a0efc2018a0a818700140d5857b0256013429b85b90a86030c24a8132818714dc2dc8543009a03fa055c0350016001427680870c0602ac0be817300b6253c4af894707422e6a055c00b008202ac0ca8102815700d40b0800b0082021c05582170186065c1df822881873084119806709da01ac01f814901aa032c5b6814b0322180c02680950a6614dc2de85b90a4e150c061820916fe01dc488824317f9030e026894f126605444d440ab82de1de40614041806a002c00281ab008215ec03c8603032205b43e6807909da01ac01f814901aa032c30183610abe00140d5804d0156019c04a85370b72150c0958155092a))) (q (ReplayFast.packedGroup 6 0x1447d800511fe0034007857b00ba13bc279832b000e019c301800511ee2f0c47588ef009e05f4180803311d203340858037031e240c1de8b66806f001430188eb009e0e945b64033800a23d447b84f309da13c460b80d511ce095c59d82370ebe063c2148902801f001447d800511fe001c30184cb09820adc27784f3001a0cac0fa8127027a0dfc03385570c0600ec035800509da23cc47b8bc311d623bc14d817d0602025429985370b7a16e42a98543001e23a406a81470582052c5c3400f819a042c07e400d806e015c003860300d613b426584c1001a060c0a4802903f62c8c158400d811e00dc2bd8057000e180c27984cb098213bc278800d06520ac40a28b3f097900360038127001a04f401b857b000a23fc47a803f092a2412006c0370af6015c003800511fe23d401f8905001a0324019890309fe0a1c24a83bf04ce001430188eb009e23bc0b980670572003c3728095021602bc4748c1711cd00ce035818f01110036002857b11ea12541df82670c0623ac02788ef02e6019c4808033012a14d42df85630b46003c0a28233044a00340e7838511e20e740d488e6801f14e42da85870a6a16fc2878267000a180c475804f11de05cc033829900d613b417f82f309fe240c0c784030292233c47e80cb01aa23c419b88e9039e00f4007403f800a23bc0b980670af601c4608808a806f001c03584ed006e060c0a480290462001c01b86030996130415b800511f6060c2a48127027a180c01f8051800a23e201fc31d03ea001427888f311fe23ac47a829b06fa125401f890518220eaa01bc08f000e180c26584c1056e00da01fc0930f9d00ee0278051129500de093813d0c0601ac00284ed11e623fc47788eb00a209ac0338173053600dc48283bf092a23d4610822f048208c411988f111ce00a4057803b00b62cec1be818f0fea13fc481403780ce01440028c11120200cc1d980950a6e16e42ae81f90396074411888f4800f00d40478079059a00fc01b80070af6001427984ed09e223dc04380850122202413a875511f2094c0e980aa812300146048b1c810b001c27984ef064e02ac00b8084810f001447b84ed120a024404340858af6026c0608069000a23dc02b84f309da13c405581d311e2094c11a80850eaa06c45928b1c815701c402b84c1099207ec1548c0a8137001447b88ff09e613b4278825711ce040411b83a10eb21d541d580b480f3001c2bd800a807f00dc0628287000a0c7447c4037800a23ec00288ff000e00fc27784f3065615ec00288f7017a302401b403f811e0104003803f0af60014276890500f223d201fcc09007d022e00288f50066240447e82670766014c1d1403f800a23ec00288ff0116001c2bd8c11007d01c61eb88e4807f001447a82cd0155001e0038035800a23b2003c08f000e00d401f84ed00e20e8404d807a8127024c17087e881372e7407f409187422e72043c00511ea2c7404d890280e3001447f8007006a001403888f300f603fc02880870d2a2f6a043c3bf01fe155c0bc8063000a2c744818bdd012a14e42da85ad08ad01c601a84cb098201c415b809080e300d4038800a807f001447f8007006a001407f808711de155c00288f300f605e403180bb00a20efc04a85370b721674002842b11d6102401f408789de13cc003832b006a0014276890511de2c74481830109fe217203ac06d09e613c45c0822c806f001448288f511de125416687be806b001c01a806d0462075407f800517b623ca01acbf7000a23fc00380370186002c07f82cd09da0e84003855702f2018c00288f3010e2c74481805103a201d41de8035023216fc29a8583012a040c13e880882070154166817900c60bfc2e08299020e032c09d854f0b6a159c13b8222820300142768b1d03ee239a07fc00511ed030e01b83cd09da2fac06140cf8a720252061c4ef09e6001c19580bd800a13b447a88f711de2c741668262806f001c01b40b987662f3a05ac37d0ea101d627984cb098213bc157832703e900de2ab817900c60014479890111ea23dc02880bf07660b340e880950a6a14e42df85b50a96158c2c38223046608dc11a88e711e201a402180370b4e03044748085019e052c09a4037859a05e400288ef01560c042e0829b080a23aa003c00511da001447d800511fe00dc0b0800709e6132c26080b5056e02e40c48075045e09040b38063000a13b447988eb120a23bc47888e700a20a6c1df803b029e02bc3808bb306fa1bf203ac4cb098202d415b803700e902e626584c1016a0adc01b8091800a13b447988eb120a2c74481829b012102d601b8007030a064c045c00509e6241458e890311de026c47a824102ce022c47340ab89de11bc00284ed163a240c48088ef08be20c2049c4ed0f921f141be87c0811f001447d407b800a241203cc2cd0d5901d600288f5059a024a003c00511da001447d8063006e001c0368231003e08b41198241045e05e403c807b000a01d447f407b81920f240544075800a24141df88f300a201d203cc06302f200dc2af8bab000e01b4118801f045a08cc120822f00f601e4044c0c9079602a203dc0370982131c249800509da241458e87fd120500de00288ed095e0f5c00288fb00c600dc608800700da08b41198241045e2eac2b28079800a23fc03ac00511e6240447888e704d6) (q (ReplayFast.packedGroup 6 0xb2c18f8114848f03fc05280210e9e0032121c4470be508ee11d811e847f127c04183ae84770e9c08c42318146026408481c9044f01541134065883601920e0c4df057607020e8c1d103e5019626e806482730a2409c422f8886198a116c4af0921089e112822714460154114c10b1455089e02a8a3f044b0894087811115210896551810d1575088e00e801101ed019632880650c9d08661728b3703030c0c08985ca82fb0b5c0be414d9476082c51e4125841a0854572409584120814579406580b2015c030c471091d0026008801f03e5000e594809480030b3411b8003024a0004004814c800715445c885690a5a01940018060829b09740c0413182ee03440a6810b026107fe1f781fd89ca13420fdc509165d05e61f9809b02f2102a0fcc471012107de16b849f0106095a0fac34906a600ba0a5c14b0d16106c329414b8296023c050809f03ea136c17e862b0d3a0ba434884af09462c620fac08f038204dc3418657093a11c40488351069e199c224865c83cf136c0e0c50700f104de09b814b838218dc08d85e50882112c0a541e395862c0414d8b148383110c21d814b8c62071431a41378382105c0a580a1013e01b430282fd0d3a12bc09b8690838307040f1867f038a10ec33941e3838219fc2218666838310440cf81c10cc210f433441c1882207020f0c06f00d602d20ddc0250199052e0dd808f0296046c2f1812f03c217e20a5c06f02950786036806b15be0874313413785d204da0e0c4430876067c32f408f811e07020e9c4d503a3127427e419380d201b412b812d093a064a0dfc06900d605a208dc2d500d201ac08d41bb8c3a110c0e88618833b2a6c0a78a6a82cf01b40dd8167029e054c54f4167837601a40368a6f029a29fa08dc1bf02cd023e03784d30a0e067416a811b063a0c3c0df800703c2181c04785f70c22184c10e84fd0c1e028404b806d0936182c1f483dd04f22c42047c30f063a0b5403681d3011d078603782bf05aa046c1878007037e0c7428384d303c2071427e81e303a617fc21d860083a7004c01281d3093a07ca0f1c013004a08cc0f881e300de01b421d863703d2079c33d842d043a2bc20f1c669088a196424d866a83c301a4011801300d603dc0b441d1838a10ec30d419d882206720e2c06f00d6078a0cec2bf01ca06742f1844b0c31052e0a5861a81cb071407285d101d21772072c0e501c618320e2c5cf0bc2039c2f6419d80de0674225843d088617bc0a585f0833b008c15f801301e200940668117013e025c2f6819d082e07120cec2bf0bba07440ce84170cc1074654e8a1b151a0a6c1048aa5061a2a820e0c641022e07440f085f5025e07020f3c06900da01ac53a8ad7046e2b620f1c3f10155078616a806900d6059c0edc1b7058d074e16a806900da01ac096831d02cd07460e981d10af2185a0e9c1d10c56009403581db019a074c0f4861683b708cc009802503e10746315860503a20ba434e41d395aa0a6c55a41d185a601a4036861717e2079412c81cf893a1a0a0e5c287025907060cf867282af01a40358acd152a055c53b4117813e008c049819f0382045c22081ca839b040c2bf41cb883e17d20e0c41f0ce506ee034806d00d629e45678157152d06b612b81ab812e0a1a0d4c47109a1064e009802503e50646034806b0326064455281531505069e14f85c88327064c56941a5828e092414241a187d60eaa0cfc06f00d6065e1f980aa822f008c04f81170125046e034806b02cd045e034806b022e046c0b1419581d2181a0c9ca9902ae29ea0c8c14d029e29ca0c3c1e103c613420c2c1d3017902ee05880bb1421060611b8061095606d20bcc3cf02f105fe1f68590826f08742518b12811f094c12b815d026e00d400582cd011d05f6041816a81f3141c27e40f581f2005407a417b894614020bcc341012905d6272840a82e711d4017417188ea11cc017416f87e602e2046c08d0dbe0cec1d7416d808e07ca0b2c16d02ee05920b6c16d156e05fc570416d82fa05e40c08ab882cb05ec0bc8ac882c313540f94155831603640384151893e0eb20a5c3f308b2026a0a4c08302cd051e191831b09f905160648286828711940e44115863213f2069c04701a60454078413d862a13f209dc28b059d04e614a85710b1e0c0a09bc24f049a13f209ac311059504ce18884fc82632f543c28076825b095427d825082570cfc19e84d082530ab426282b480cb019411d412580c604d203bc063026d01860308076823f014c1b4411980ce0e0a03ec06100f9044e2ca8592820f16542c041038b6e16c2080c047164d03f626a847e819b015c0fd40cb80de0e3a061c06f0725030602b81fe817b015c0fe40b989da10d205ac4ed086d02ae2768438813713b4219409580b20db2049c055020d024626a847c81171354242408989aa1202043c4d50905021626b83fe80f3134c275407180d6050a02ec06d0461016e00288fc809f0014479403f800a23aa01ec00511d100ee24d84fc807315d42db856c806f116c1f9843880670cb427b8324801f162c2d4400d80a2001c18682e705f5001e028800d000e001400788ff11f6019c0c18b6d02b6052c2a48603000a13b447b88eb17ba239c4748261009e05f401c803300ee14a42df85350172025448083bd0742240a019c005046608dc61088f4801f) (ReplayFast.packedGroup 6 0x190407d82db146e294450a8a6314ae28b410f821d044202c41dd833702ee034400780cf0a2e0df45c8807300ed04de05780cd026e191c012847109b60ac209bc0af026e0284258868f0c3e1a1c25182e514c904de05084af04bd03ee036806b14a60ed451c40cd80d201b409b849d05a6095a05fc06900da29bc535823514e102ce33c843b0cdd02be340809f015e02cc27182fc8167033405980bf01f6062c12e848c819b01bc03580ab098613340c5848c817f02fc0cf80b38142027c22d80b3082a195a05fc0bf015e027c17e80a109c60aac11640bf819a01bc0358a27146a28c421783c1066e08ec51a806f146201ac513842f00d2283c1ce8a33017e078433940bf80de28c40348a0f0142025c0138013072e0e7c517835f08460fa2057c0af0d0502ce050809f082e116a057c0af09b602840dd822c815f070405786850c720b8432240af802600940f98a47012e08441438a568003053c000403f813e01a40578a13007e02fc5e48a16815f02c405980af14b62f2451e40cd819a072a1dac2cd14c1072e348806d14a601bc533849514d2062e05084ae819b01a404b801300da009406681c103e629240e5818b04222962066c025019a293c009820703e629220b9c49b02e50ece24d809087630964176c1ff05d90ebe1d7870d08861c221d7c4470896209208ec02b07ee02ac08e809a874f214c2238714874b1cc422187408687111c221872a85a30b44220843d0e110b46385844b1045021e24e835b010d06d617083a306ed069e26b8b1a81fb127407e413589d204d20cac4ed09f904be0978a6c831f0654318412f952a053c54e40a9837602a2095c28d05a104760c78070821704440858a20823300b4015812a819711c407e408980fa02ac05c80890676032a03ec4cd017202ac1a180ca80cf13640d38b3680a7060c038400f866e0eec029806702ee0474349800f176a2eec08c81b5025e01f2088c111021e2a3a1d1c58f0c4630d21d0c4470bd50e6e27084dd0d110e66221839486d311c402c805706d10e5633e841b0c990afe0c3805c82a3020c0a842b5856a0afa1c2c49d07090a0614080a8852f0a5c1bb439380ba09621c8c06900de0eb21c7c06b00de02aa1c4c473069a0242085c111021628a21c3cb75000d0e1623a81ed01f90dee1bd886a847b087411e422988b205ba112c225147e08a451140ff980e03fa1bac28b07050ca60f48328867b0dd419e438180de0e0205ac4ed01690e0e17082d086cf1d74221876083fb1114427418b812e0a0a05ac371016903660a08366816b0fcc0fe4037806e02d2049c18b01b2024a1c0c33b005d0dfe3a78006852b147414a437b90960b6c402437785c20c12194c32902fe30921b6c0cb0155029e0538376812b0db4522809515d90de60f48c2486e30a3c1bc436d86e20db21bcc291005d0dde40782e90fb10dd62218445111d0dc6107820314990dbe04183aa86db2c0404a8a5482570a4c09540a785ca0b843e5409d813a029c0e4436989b6123a1b2c3651602083452a41df984a0b840ef421984fe08621b3c3f9017104e616d813886cb082c10a8a4c849311dc124436391aa110c45b4361887a23021aac777087a1db21a9c44311690d4622187a885b3110c16c4349888610ec4514347966a0a5e0bf8296868b110c3d243198632110c21d879e868301140b4426b894609aa19ec8b30892227219ac443088a1e6a198c7a108921e72197c32f08860cc2199c3f309a10cc6222888c865f22c4224889a81970f440654319865e1e82157c2af0632111421d8882835313540d4432d89b21402192c32d06490cbe21e87aa865b110c21e88c4864b0c94458432984ea0c0a0d0c06900de025c05081a0864b10ec453427384e60eb20c0c1810a010c6e0f4829484c3126c1304319914210fc44243118946125c25b8500861f0c3c22184470e5d0c3e457844b0e7d0c1e183830d888610ec4524307857222ba180c301087e10ec44d4301918a111444942ff89c611e426842f585ea2314220874085eb10ec223873685e7218c223871c85e3068c35242ef8f6e111c37b42eb85d61c94222874085d71134223889a85c7012c023808485b31dac21d876c857f0afc21d84410e510afe45084470e4d0aee1728138856b112c15a42b9887a110c46142b5887a110c39a42b1819a123a157c43d0892110c44842ad88861bfa0b9c08b01fa0d640b942a781c61b520d4c4e503510a7e14f82a70e42111439442a7888e1134442429f8892110c2258722853b11c413ec4e109a109de1e383ea84e71b7c1e383ae84ab01bc01780f104a909be16980f8805300a402e4263814e098a136c4d30a0a13f2135c4d905ca1402134c0e1024e05a20efc1df027509961a1833b0121098e02e802d0dbd09861a781f884bf11c426d848c84bb13342054247803207ca0ffc01f00b903e626980f88177012c1d7408783de021a05bcaaf156613fc558405b81ce03a4350404f89ba1342000c2610001010626b81fe807f02dc05d403585ca2cda010c01f00ba00740518b3b1726015401f803501a2016402d802109da029436f80410776091c02b804f04be05dc0038bbd17862f6417e42558676021200ac029002a07ca128c87b094621e2127c4e308e21232126c3f10171092623c802e83bb077405e406380c603440bb8516822b)))) (q (q (ReplayFast.packedGroup 6 0x1bdc352828b006a0d1c38180e10e8a01c4087825506e2037a09ec01305ae0182095c2d7002604ac097c749088e2372095c2d7024e004c16980610826040c17982ef05c230d40da857d07da30dc0ac82f10e81048e3a4844b117d040e41f84470e2100de27c84f3006d016e16d812a80270b5c16984fb0822107c20b812f075e004c09b844b0242110c3a1873f00b6048c61b85750ade040c2e18bcb06ea049c0cb8373062104de22584430de1004e00981318dde111c3d04013802604c422382a68263048414587330e521a7c09181a3052a0794065872a8027048409887330e52004c34f4131888e1b5408f88b2825f0b5c208841f05a6105c097412382460482097c131024a04bc09b80e30242047c1d741378e5a110c39e41318d46112c36b412f8f66111c3794125824a1ccc22388b2824b112c221874282470b841d74121874e112c2218718823f066c00740678e76112c455403585b60a340338034806f00dc159411d83ca07aa08bc40502aa05ba002c4d70009044e1c5811c822306240a1410f851e0bfa080c30b027903c607887ba81e711c4604848c81e303c43da8411068903c620b87ba81cb128c47040d195ce2b1c0878a5e819f126c1c5834b0759014e06d8052818b03140e440bf83ba0aca058c4470dd102be2228766815b117416c406780ce171c2e585710c46044c61b837702620e0a054caed15f60a6c55f409f905e110c420408f905a110c41f4077808e010c0b4407389320734167407186ae0212031c243072901861d2844b088e22c202fc49f06dd013616a832a807f106c165403d8192301201bc48709161342013c0a706f50096092814c8047036c038401b8046018400d802300c2290a011c2110426081c525401b84162902009c1a3001d00161f7827c8003000400d400389da028404f806f00d600da000c005004e008c00980250002106c0014001809a025c0008013013e01dc20f81c900d201ac0b18023082203da000c41f0822004c01180f300ee025c026806309b601a4036802501ca023c000807909ea13dc143807300bd000603b8097050e01dc160804d0026008c07980e5011e018c04b803d013e071c0028069004a01ac02f81f3080e100420181a905420a8c0b280a91432286c510803f144a000450640a9841a0854556405f80d201b409685fd00be02fa047c09f012e071c0368167153e173c2f381a30be101de0e0808f03cd018e1b5800480bf08e411b8aa8809b105c00d4031893e2c6a00dc68b000a0dac32b400f85160a5a002c00f012e0014031803100360a1c0c9401b8036018c04b828304260854026806f00d2017c009806d004a01ac0f880b115e62be456c8af7150a2bbc15482a507760cdc0568abd15ea047c0bb82670a3500c610982150036137c0318097002601b4012806b09ee01e415e803100ee0a0c0f880b115b22bbc15282cd15e901de26f84f700f20af410a820d013e025c0348023002601ac16b80f1038601dc12280cf015217442f0819b15422a040a98ad0815308540578013004603c4054819b01c62a82067c09f012e070c009802301e201a403586090bce1754071812f15420aa40884077813e025c0e18013004603c4109806900d601dc30485e70baa038c0ce8a9280ef004c01180f1042601a403580770ba217840cd8a7d1596054c54d4077842601dc057c41b0bd101de009802301e201dc054c41b0bb101de0cd80e3153500c61098215013e025c011801300620b5c31786070ba603c40e185e50336038c5508245153500c61098215009a025c037806900be004c036802500d60a0c0f880b115b22bdc5428aef15f20aa415283bb066e02b40188abd15ea18f40bb80d10bf6099c10d8516803702bc031820d042a084c04f82f70036028404b80a900d201ac16084210242048c0b180770bce17942f181390bc101de034806b02c601dc0c88157025e0b340c740b1812e004c012828303e20182057c01b013e028404b80a900c6025c05740638382052a030c20d042a084c57540058c820014058811b0cfe009403080bd0d06195c13084450cb90186007820d0d2202c4031868b09c601843414063809a028404f801b012e01bc034806d00d602a408b808f160e2a2456e8b0515fe2b04056803107760cdc110821f00c502c6067801b013e028404b80b0819f192c0028691001e0854026809700de01a402f806d019e190408082830c0a08745878b0d15162c2c1dd8337015a0b7c16e8b7a8203025c14382d70201033e0028691001e0854106806900da009432080cf05ae06ac0968257037e12740b6410180d201b40e78256819f025c03682830c0a087457e82a5161100160028640816302a416180af850e0d92002c691001e084c10a80050d0602c406780fb0c0a08f42b583ed015d03ee26a849d03f5033e3258617184a15c42c780cf01f607ac34e40fb859a0c0a067c1df0d3902c62fa84470cfd02be612861680ef01a4011806d00d62b6c5438ae9029e054c57181011555003e03b80b1001e02bc34580cf0846194a067c1c1019e033624d80cc819f028404b83e90c8e19e432d827f07ba296a066c1a1069e0e42058c077001e025c14381c10d1501de00780af0316093a039c25703e1003e0a581ab001e027c17e400f815e01bc034805f00da01ac06681370b9a18ac348864b022e) (q (ReplayFast.packedGroup 6 0x7a01ec0cd00ae00d404e86df0e9e00f202bc035031e04ca01ec03501060b5c26a814107f203640b481110312035c26e823f018a134423d80e4806b00d403780970142046c00f4035808e0b5c05f803502fa03540a4403589aa12740d8805d03ee051c191831d00ae00f426084c700f60e1c03c83cf091a00d200fc05f02a20d3c1f540138026038461b856f0ae22f2c2c7801f0275004e04182d702fa05a40cc8012823b0b84041811d0b1e15c43118c3704d230d208ec3770a5e0664138814901ca049c08e40c9848203241d5419b85120b941a3419784ea00e20c9c2790071064613f82ba807307a411e803906f1063e0f781ed004101160258045072501a6034806f075505fe13f80a882d705ac0bf8168831b12741c940bf870a00840f7802e8067139401980bf0041062e24e81ef06b6022a0c1c4ed003905fe0c180c480e301c4437417986960d6401941779176110c46c40b181621db422586ec82c305841f2404981de012404241758f6e110c3d340b1888602c20b9c78108861dd205dc3510f7101b6036806904ad020604080ba807b2fdc01e820100bd03a60168246809f134c027404d85aa01340ed832681370b5c074405580aa026a05fc105017d04c626681310109038e1ad834d01c501761c2805c815f02bc22484430ed105c624e825a82df13f40b581b90a1505b602c8008815f02bc3b64167888620e20b2c80b0886201a0b1c4491049058613b83ac809f0fd402740d184a2034209bc6c907ba1b2a071c05901c502ae1f88137067602aa0abc2bf003504b6096844902ad056603680690359055e221889882ab215c221886082a701b40348258829f053c221844910a1053e0fe88528227044c1a48360829b1d2c221874c8287111440c413d8f1a110c3c7413787e20db412641338b8a0392098c0ef01da0162097c23f00aa017a096c88b088a22ba017c047005d04460638110808f11cc023412b91b6110c45e41299172110c46b41238fda110c3fb411f8ede1dea087c0ad021e0ae410e80b4821f043c10e8117904610ec4124113869222aa087c30d115d0436086844308961cf2086c8ad088e1cb205cc85f08862152052c0a501722252085c3350661040e08187e508921faa084c7f908861fba081c44508861f8a031c06310c903fe07f87eb088e1bea033c34300cd03fe22582ac815b02b41aa404786960eca021c043008e05aa07bc1370261026e029809a81bf037c44b8449115903a627681d281cf0c24099400d801a001a071c0330081037e2218445111102e622488aa801b003407f40b7801e096205ac43d088620c2054cc2502fe14ba052c4450886221a051c07f06bd026638f805b888e103443a401b85ae006a004c00900b5014e004805280cb0024124403d801200f202cc00902e1015e004828080ab00241c0403f801202d2019c00906e100be0048172804b00240fa4021801200ba00fc303042e09c40fb401d893e09ba00dc49f01060962004c0650caa103c0048415072a110c1d04011858e00ca004c009003606dc010831d064219942ef801d002203dc00f861501ce00fa010c0090036015c02a80210c5204a41898317003e0252010c63f0d36002401080a30132015c02a829905d20bf44ed8b0314ba081410480a9034a078a00dc01d0022006c20e80f7058e089c2ef401f8022007c05c81f080371074008801d01ee10541cd8395014a016400f8025003607cc257824f045d006e00482d502d6015c06f801b0012008402b8055049613f425f855b016d037e004805700aa037c18f83150251037e27a81ff04a50096008809900ae007c1428024807f015c01f80df143e080c51040df840a083c55640b980120b4c0108011003e05840e840b780ae015425f84bb056500fe02b8aa7143a08245544009803e0044004805701320a0c012c1f10035002602b8099050e00fc07480df016e015413f80090596038c01280b90215038e0748021014602640e480e30385002602b8099050e002400d403f81be03a401f85d681eb12740d340e9883a195404c805701d20a1c00d40e98022007c0f983690ca1039616b8083093e096a071c2d7093a09b206fc0e501d2037c07185da81bf107406f40e981be10541cc40e58212037c00e801101c603dc20a823081c7103c06fc0650ca902e62088222816f190c20d8648809301241a040a78af604b2038c44910d9016e27684d100a70fe41fb802e806b039447140238106127c1394013824e008a007c2d70026003c17a800f00260b5c01a403785b615cc02d403588220ad2011c3a30609003e20c801305ae105c206800f0e6e10f4398400f806a008c20b840d00260b5c00784410f5d003e01b819b01c6003c168403788961b6201ac40d002600d42258441115100d620b82d7081a004c399843d0e6d008e206841700260b4c16b80230e2e10f438a402388962162009c2d7002600d42068419082a08a40aa845905a60fcc091807109ca05d40bc82cb01ea055401b802300a606340948489016e089405c407181ea0be416280a7155e01c405cc6d90d4a03a43574071955e0554562810d14b9018e221885a806b00d400982d7025d00d6095801305a60b5c179813d09e613e416b801302060fcc05c844f032e0e3c21381170826018c1758113006a1edc3a086e101c6047a01ac2e1088e) (ReplayFast.packedGroup 6 0x7e208840d0826103c00084d710ee0b1c02883e5093a051c08082250d8204dc58b801f0dcd0076208840f000e21da006c40f0016000420884130592103400782f9004e277400e800d093e020c0b58b8303ed0076208840d0a1603d2006c0010822104c16483ef010a1034207800f06be0034171816b014e0252005c41107de02141a6887680030004005400d81460212000c00d082600ac24e800f02a6000408280e3011500060078001001a0104209802108ea0fbc00e84e503a602f409a82b680570004006804108f600841f78411001e00b40158084805b11ec24e84d702620454036402b804210441658001001a0fbc00e849d09ca135c06980e7030a0ada010c00d001e135c00083ef003a010423a8473093a062c010803301f60562010c4d700020fbc006801d008211d4239818b00660714059400d801a0064276849d04ca030a000c0010822133c04380208053127443b40018002002a010c40f10ed000624e800105220a3c1c48020804b1b3c01486a904f2009401c86b680531b4401681c10052128c3694029805200ac3694029801200942e385710d9a00bc014402b8d6200ac35b402d805a1b32017c1e5184a1ada016c6c504fe1b4c004802903ca009405486b680570ba4196402988e203f200ac84d04f61d92004c009002a21da012c6af0822005435740238822000a00fc2e90d69007626a829c8037003c0b84015882e000a005c40f0013104443b4003802a04f4004800305120c6c001800b002a0594011856f0b8609ac04f4003800600d40018009003600740cb8108803b000c00580248007000c183802d006e0c62001c015003a000c0478029005600ba00ac01f002a002409582e1065203c200ac00904ea002410e803109460b8400a84b90301007e004803b0326007a01dc00b02a900c600580090256018c05d8197013d007e005801e803b0024005814f025a00f40cb810a801700c40ba80310216007416a800b09da03e424d80310f46110c3d840358f12110c3c34031801613b400e82d50062135401a808f0a0e00ec01e4035806200d40bb80378326002201ac01d001613b426a82d50012141c01d81930259005625182cf00e6041c25b8014806300c40048193005100c61a988d2805f20a4221883a804720ac221883c80371f0c22187c68017006c19280090466008c00e82d501f208ac087800a80470c6400481e9003a0b54119832501f2043c5ac899480370abc24d8112802b172c0bd40098012007400a801b006a008c1b1402982ce209a00dc01b0047008c00a80090a0e134c00e82d5015a13b401d811e8047007400a8009030600d40894015801202bc15784ed003a0b54197850703a60292004c009002a0074197800706c5006e3b984430efd0026004801586ce0534057801503ca047c24d80cb00510056011817f02e5002600e802f0012000c041801b000e005407480310042012c24f82d700860204063816100ee04fc21281c88063007400480070006006c074803109a6005c0ec803f0245006e27684d3093e0b5c00d4031803a002427684d3093e0b5c018801b8266006c072814907520b9c17680c9086213740ab4031803a000c018800705ae07940748015008e013c01080770086049c0cc80370171013e00e803103ca011c00381d503ee09c405c81390f61011e09e816503222102018c443003a001c16b80b90252209c08e87a2804b1f4422187d48013029424e800903f2037a004c009020602941c284ed003a0cf4001805300620094023833f009d00c6018801c80a70cf40048103003a014c018c0d9089e00c2029c009014a0e1400e8003004a014c023c04706b9014e26284ed09a60462004c0a5070a007400184df0012133c148804700a61274048405380060e140108055067203cc06f404785ae01fc0f7818c8013134c26f838505ae00240a08053008e05b2029c1ed03de05b2004c4df05ae134c02981ed00ee01f4004405380ae0e14029808880af0b5c00b804780fe063201ec03d02c6207201ec443028500c610c814e805f02b400e82af000e044a016c0b5022d00a63be84430ee1008e3a984430ead0076033802d053e126c03083af056a13b407c8023003a00a4058402d824200b407f80f7024a0a7c24d819103ca032c086402d80c2019c15a829f019a0434015c49b09be134c27681f908e205e4199402983260c3a011c2d501ed007e3c984430f290066263849d008e02441a784ed098e13040068b310dbe0f4c246825100f5001e003817d05ae052406a806b005e0064003817d05ae052406a806b0106063c1a580cf02a2098c59c4019800e05f416b814901aa01ac01a8083003607dc0c782e7019e2ce2003c035093a001c11f8069069604cc0c780290b8a07da003c047003206e40668385017e0064023801f035e00d404182d7093a1354075816901ba050406d839305f6008c1c6800708f600ec27384d0803f011c00c81b9019a00d404182d7093a135405f80eb028a07dc03a816e8033007c018802d00560064234812e8063007c04182d7093a135401883e108da30fc1bf4031810612741d5801f00d200c426a82d7006a0ea40fb807508d600ea018c1bd03660b5c24e84d5011a065423380d9031e0ec200fc035013a007c26a803d0a1600c4023874e807b00d404e801f008e00f200fc05f018e))) (q (ReplayFast.packedGroup 3 0x3c0b480830156103420883008003103c208800b0052103c002800f07de012407684110002052c006805910ed00361fe8411081e024443b400b881a103c20980e108220004012884d110221d43ef819b0f310016208800b02be03b4077806b081e00041f784d7001a0044270806500a2001414981d7030e00a405b4011801a002c0ad84130002024c20784ad01a20092006c41300020b1a005c40f0016103c00683ef010a10442098001012601ac00e801f002e0d7c00881ed031e11ec06d82c700a2001406083648023006c0ae8c1f0021005e20980010126003400e801f07de0214208800f002e011427a8c1f0099) (q (ReplayFast.packedGroup 2 0x14426881701522202004c8171102001c38f8005109a0b8400983290ec9001e225805b10dd0016002871f000e001404c4007889621ba002c817000a21d43cc800b0012001c222886c80171d940c9887c800b1e6440b850910fa064c3b280090136001400c80fa800b21b421f887080030fbc0008085000a) (ReplayFast.packedGroup 1 0x184150001000e001840f00030004011841700031e640048005000e1c7c0008070800b001400a876503d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24533 : (runProg 6 (evenMask 217) (s24533,get4 s24533 0) p24533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h68 h84 h87 h90 h93 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s24533 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5504 u60 60) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z6656,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R u108 (R u107 Z2217 107) 108),Z4228⟩,⟨⟨Z291,(R (R (R Z5707 u36 36) u60 60) u127 127),Z291,Z291⟩,⟨Z1222,Z6935,Z1222,Z1222⟩,(R Z2610 u116 116),(R (R Z4676 u50 50) u51 51)⟩,⟨⟨(R Z518 u43 43),(R Z6012 u68 68),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1614,(R Z7578 u28 28),Z1614,Z1614⟩,(R (R Z3233 u61 61) u64 64),(R Z4962 u117 117)⟩,⟨⟨(R u7 Z725 7),Z6308,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1888,Z3596,(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5541 u93 93) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,(R Z6737 u68 68),Z1041,Z1041⟩,(R u108 Z2284 108),(R Z4353 u117 117)⟩,⟨⟨(R u71 Z326 71),Z5761,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,Z7071,Z1368,Z1368⟩,Z2825,Z4744⟩,⟨⟨(R u108 Z588 108),Z6084,(R u108 Z588 108),(R u108 Z588 108)⟩,Z1651,Z3351,Z5002⟩,⟨⟨Z776,Z6384,Z776,Z776⟩,Z1951,Z3651,(R Z5375 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5571 u93 93) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z6793 u68 68),Z1105,Z1105⟩,(R u62 (R u46 Z2358 46) 62),(R (R Z4416 u60 60) u93 93)⟩,⟨⟨(R u71 Z362 71),(R Z5817 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z7217 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u121 Z2954 121),(R (R Z4824 u60 60) u93 93)⟩,⟨⟨Z632,Z6160,Z632,Z632⟩,(R u65 Z1698 65),Z3424,(R Z5040 u60 60)⟩,⟨⟨Z803,Z6464,Z803,Z803⟩,(R u7 Z1995 7),Z3875,(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5634 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6849 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 Z2485 108),Z4564⟩,⟨⟨Z440,(R (R (R Z5864 u51 51) u60 60) u117 117),Z440,Z440⟩,⟨Z1557,Z7367,Z1557,Z1557⟩,(R u121 (R u107 Z3058 107) 121),(R Z4887 u60 60)⟩,⟨⟨Z689,Z6236,Z689,Z689⟩,Z1765,Z3505,Z5240⟩,⟨⟨(R u65 Z854 65),(R Z6548 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2058,(R Z4060 u90 90),(R (R Z5453 u36 36) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5513 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),Z6688,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u107 Z2233 107),(R Z4264 u90 90)⟩,⟨⟨Z296,(R Z5712 u51 51),Z296,Z296⟩,⟨(R u57 Z1239 57),(R Z6961 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2658,(R (R Z4702 u51 51) u60 60)⟩,⟨⟨Z546,Z6036,Z546,Z546⟩,⟨Z1633,(R Z7633 u28 28),Z1633,Z1633⟩,(R u126 Z3306 126),(R Z4969 u93 93)⟩,⟨⟨(R u71 Z740 71),Z6324,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1897,Z3611,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5546 u51 51) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z6753 u68 68),Z1049,Z1049⟩,(R u46 Z2297 46),(R Z4362 u60 60)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5767 u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1375,Z7084,Z1375,Z1375⟩,Z2839,(R Z4772 u36 36)⟩,⟨⟨Z602,Z6108,Z602,Z602⟩,Z1655,Z3373,Z5014⟩,⟨⟨Z781,Z6408,Z781,Z781⟩,(R Z1971 u110 110),Z3670,(R (R Z5381 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R Z6799 u68 68),Z1115,Z1115⟩,(R u62 (R u46 Z2365 46) 62),(R Z4462 u60 60)⟩,⟨⟨(R u71 Z370 71),(R (R Z5824 u50 50) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1445 u84 84),Z7262,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u121 Z2959 121),(R Z4838 u36 36)⟩,⟨⟨(R Z651 u93 93),Z6180,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1741,Z3441,(R (R Z5056 u60 60) u127 127)⟩,⟨⟨Z809,Z6484,Z809,Z809⟩,(R u71 Z2010 71),Z3883,(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5649 u117 117) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6868 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 Z2498 108),Z4624⟩,⟨⟨Z459,(R Z5960 u68 68),Z459,Z459⟩,⟨Z1566,Z7489,Z1566,Z1566⟩,(R u108 Z3116 108),Z4927⟩,⟨⟨(R Z703 u110 110),Z6252,(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R Z1791 u43 43) u51 51),Z3524,Z5261⟩,⟨⟨(R u20 Z875 20),Z6576,(R u20 Z875 20),(R u20 Z875 20)⟩,(R Z2080 u120 120),(R Z4076 u36 36),(R Z5463 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5520 u93 93) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z6716 u68 68),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,(R u108 (R u107 Z2271 107) 108),(R (R Z4292 u50 50) u90 90)⟩,⟨⟨(R u7 Z309 7),Z5725,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R Z7043 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2664 u116 116),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨Z557,Z6052,Z557,Z557⟩,⟨Z1639,Z7638,Z1639,Z1639⟩,Z3320,(R (R Z4977 u60 60) u93 93)⟩,⟨⟨(R u71 Z748 71),Z6348,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1921 u117 117),Z3616,(R (R (R Z5336 u90 90) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5559 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6758 u68 68),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,Z2339,(R Z4384 u93 93)⟩,⟨⟨(R u7 Z337 7),(R Z5772 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,(R Z7134 u28 28),Z1390,Z1390⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z4801 u36 36)⟩,⟨⟨Z615,Z6124,Z615,Z615⟩,Z1659,Z3380,(R Z5019 u60 60)⟩,⟨⟨Z787,Z6424,Z787,Z787⟩,Z1977,Z3806,(R (R Z5397 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5601,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R Z6820 u68 68),Z1123,Z1123⟩,Z2403,(R (R Z4494 u36 36) u51 51)⟩,⟨⟨(R u1 Z398 1),(R (R Z5834 u117 117) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7296,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2964 121),(R (R Z4847 u36 36) u60 60)⟩,⟨⟨(R u46 Z656 46),(R Z6196 u28 28),(R u46 Z656 46),(R u46 Z656 46)⟩,Z1752,Z3447,(R Z5224 u93 93)⟩,⟨⟨(R u1 Z823 1),Z6508,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2018 71),(R Z3988 u90 90),Z5433⟩⟩,⟨⟨⟨Z247,(R (R Z5685 u36 36) u60 60),Z247,Z247⟩,⟨Z1182,Z6890,Z1182,Z1182⟩,(R u121 Z2535 121),(R Z4636 u117 117)⟩,⟨⟨(R Z487 u90 90),(R Z5976 u68 68),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1577,Z7506,Z1577,Z1577⟩,(R u126 Z3197 126),(R Z4945 u90 90)⟩,⟨⟨(R u7 Z710 7),Z6268,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u108 Z1849 108),Z3564,(R Z5272 u51 51)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6600,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2115 121),Z4096,(R Z5483 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5532 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z6732 u68 68),Z1027,Z1027⟩,(R u108 (R u107 Z2275 107) 108),Z4332⟩,⟨⟨(R u71 Z319 71),(R Z5734 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,Z7059,Z1341,Z1341⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z578,Z6068,Z578,Z578⟩,⟨Z1643,(R Z7740 u28 28),Z1643,Z1643⟩,Z3325,Z4984⟩,⟨⟨Z758,(R Z6364 u28 28),Z758,Z758⟩,Z1925,Z3642,(R (R (R Z5361 u36 36) u60 60) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5566 u50 50) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R Z6772 u68 68),Z1082,Z1082⟩,(R Z2346 u110 110),(R (R Z4400 u50 50) u93 93)⟩,⟨⟨(R u7 Z341 7),(R (R Z5778 u50 50) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1426,Z7185,Z1426,Z1426⟩,(R u57 Z2941 57),(R Z4815 u93 93)⟩,⟨⟨Z623,Z6140,Z623,Z623⟩,(R u65 Z1689 65),Z3386,(R Z5035 u127 127)⟩,⟨⟨Z797,Z6448,Z797,Z797⟩,(R u7 Z1987 7),Z3854,(R (R Z5402 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5615 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R Z6832 u68 68),Z1127,Z1127⟩,(R u107 Z2428 107),Z4524⟩,⟨⟨(R u65 Z424 65),(R (R Z5848 u60 60) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z7309,Z1553,Z1553⟩,(R u57 Z3031 57),(R Z4866 u60 60)⟩,⟨⟨(R u46 Z665 46),Z6212,(R u46 Z665 46),(R u46 Z665 46)⟩,Z1757,Z3472,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u65 Z847 65),Z6532,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2023 71),(R Z4004 u36 36),(R Z5441 u60 60)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5698 u36 36) u51 51) u117 117),Z269,Z269⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6920,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R u121 Z2548 121),(R Z4656 u51 51)⟩,⟨⟨(R Z492 u90 90),(R (R Z5992 u28 28) u68 68),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z7516,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u126 Z3206 126),Z4953⟩,⟨⟨(R u7 Z719 7),Z6292,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1876,Z3589,(R Z5288 u117 117)⟩,⟨⟨(R Z943 u51 51),Z6632,(R Z943 u51 51),(R Z943 u51 51)⟩,(R u121 Z2128 121),Z4196,(R Z5490 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5505 u117 117) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z971 20),Z6664,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u108 (R u107 Z2220 107) 108),(R Z4240 u117 117)⟩,⟨⟨Z293,Z5709,Z293,Z293⟩,⟨(R (R Z1229 u84 84) u87 87),Z6937,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2611,(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R Z519 u43 43),(R Z6020 u68 68),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7588 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z3234 u61 61) u64 64),(R Z4964 u60 60)⟩,⟨⟨(R u71 Z733 71),(R Z6312 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1893,Z3608,(R (R Z5308 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5543 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z6738 u28 28) u68 68),Z1044,Z1044⟩,(R u108 Z2285 108),(R Z4354 u117 117)⟩,⟨⟨(R u71 Z327 71),(R Z5762 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R Z7072 u28 28),Z1369,Z1369⟩,(R u56 Z2827 56),(R Z4746 u51 51)⟩,⟨⟨(R u108 Z591 108),Z6092,(R u108 Z591 108),(R u108 Z591 108)⟩,Z1652,Z3353,Z5005⟩,⟨⟨Z777,Z6392,Z777,Z777⟩,Z1954,Z3663,(R (R Z5376 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5577 u51 51) u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z6795 u68 68),Z1108,Z1108⟩,(R u62 (R u46 Z2360 46) 62),(R Z4422 u36 36)⟩,⟨⟨(R u71 Z363 71),(R Z5819 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7238 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2956 121),(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R Z646 u93 93),Z6168,(R Z646 u93 93),(R Z646 u93 93)⟩,(R u65 Z1704 65),Z3425,(R Z5041 u127 127)⟩,⟨⟨Z805,Z6468,Z805,Z805⟩,(R u7 Z1996 7),Z3880,(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5636 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6850 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 Z2487 108),(R Z4570 u51 51)⟩,⟨⟨Z452,(R (R (R Z5868 u51 51) u60 60) u127 127),Z452,Z452⟩,⟨Z1558,Z7411,Z1558,Z1558⟩,(R u121 Z3059 121),(R (R Z4899 u60 60) u117 117)⟩,⟨⟨(R Z700 u110 110),Z6240,(R Z700 u110 110),(R Z700 u110 110)⟩,(R (R Z1787 u36 36) u43 43),Z3519,(R Z5243 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z6552 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2067,Z4064,Z5454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5514 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 (R u20 Z977 20) 52),Z6708,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,(R u107 Z2241 107),(R Z4272 u90 90)⟩,⟨⟨Z297,(R Z5713 u117 117),Z297,Z297⟩,⟨(R u57 Z1242 57),Z6971,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2659,(R (R Z4704 u51 51) u60 60)⟩,⟨⟨Z547,Z6040,Z547,Z547⟩,⟨Z1634,Z7634,Z1634,Z1634⟩,(R (R Z3315 u120 120) u127 127),(R Z4971 u93 93)⟩,⟨⟨(R u71 Z742 71),Z6328,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1902,Z3613,(R (R Z5323 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5547 u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z6754 u28 28) u68 68),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,(R u46 Z2299 46),(R Z4364 u60 60)⟩,⟨⟨Z334,(R Z5768 u50 50),Z334,Z334⟩,⟨Z1384,Z7095,Z1384,Z1384⟩,(R Z2851 u51 51),(R Z4780 u117 117)⟩,⟨⟨Z605,Z6112,Z605,Z605⟩,Z1656,Z3375,(R Z5015 u50 50)⟩,⟨⟨Z782,(R Z6412 u28 28),Z782,Z782⟩,(R Z1974 u110 110),Z3689,(R Z5390 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5586 u60 60) u93 93) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z6807 u68 68),Z1118,Z1118⟩,(R u62 (R u46 Z2367 46) 62),(R Z4464 u60 60)⟩,⟨⟨Z387,(R (R Z5828 u51 51) u117 117),Z387,Z387⟩,⟨(R (R Z1446 u84 84) u90 90),Z7293,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u121 Z2960 121),(R Z4842 u36 36)⟩,⟨⟨Z652,Z6184,Z652,Z652⟩,Z1744,Z3443,(R Z5198 u90 90)⟩,⟨⟨Z811,Z6492,Z811,Z811⟩,(R u71 Z2012 71),Z3886,(R (R Z5429 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5652 u60 60) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z6887,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 Z2499 108),(R Z4628 u50 50)⟩,⟨⟨Z467,(R Z5964 u68 68),Z467,Z467⟩,⟨Z1568,Z7490,Z1568,Z1568⟩,(R Z3119 u116 116),Z4929⟩,⟨⟨(R Z704 u110 110),(R Z6256 u28 28),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u107 Z1799 107),Z3530,Z5269⟩,⟨⟨(R u20 Z878 20),Z6580,(R u20 Z878 20),(R u20 Z878 20)⟩,(R Z2081 u120 120),Z4082,Z5466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5524 u36 36) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z6720 u68 68),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,(R u108 (R u107 Z2272 107) 108),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u7 Z316 7),(R Z5730 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z7054,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2665,(R (R Z4717 u117 117) u127 127)⟩,⟨⟨Z573,Z6056,Z573,Z573⟩,⟨Z1640,Z7659,Z1640,Z1640⟩,Z3321,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u71 Z749 71),Z6352,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1922 u117 117),Z3619,(R Z5342 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5561 u51 51) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z6759 u68 68),Z1076,Z1076⟩,(R Z2342 u110 110),(R Z4390 u93 93)⟩,⟨⟨(R u7 Z338 7),(R Z5773 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,(R Z7136 u28 28),Z1391,Z1391⟩,(R u56 (R u52 Z2884 52) 56),(R Z4809 u117 117)⟩,⟨⟨Z618,Z6128,Z618,Z618⟩,(R u1 Z1663 1),Z3382,(R Z5020 u127 127)⟩,⟨⟨Z788,Z6428,Z788,Z788⟩,(R u7 Z1981 7),Z3820,(R (R Z5398 u51 51) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5610,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R Z6822 u68 68),Z1124,Z1124⟩,Z2404,(R (R Z4496 u36 36) u51 51)⟩,⟨⟨(R u65 Z415 65),(R (R Z5839 u50 50) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),Z7298,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4848 u36 36) u127 127)⟩,⟨⟨Z657,Z6200,Z657,Z657⟩,Z1754,Z3469,(R Z5225 u93 93)⟩,⟨⟨(R u65 Z840 65),Z6512,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2019 71),(R Z3996 u93 93),Z5435⟩⟩,⟨⟨⟨Z265,(R (R Z5686 u36 36) u127 127),Z265,Z265⟩,⟨(R u20 Z1187 20),Z6892,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u121 Z2541 121),(R Z4644 u60 60)⟩,⟨⟨Z488,(R Z5980 u68 68),Z488,Z488⟩,⟨Z1578,(R Z7512 u28 28),Z1578,Z1578⟩,(R u126 Z3199 126),(R (R Z4947 u51 51) u90 90)⟩,⟨⟨(R u7 Z713 7),Z6272,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1871,Z3566,(R Z5275 u60 60)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6604,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u121 (R u107 Z2121 107) 121),(R Z4114 u60 60),(R Z5484 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5534 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,(R Z6733 u68 68),Z1030,Z1030⟩,(R u108 (R u107 Z2276 107) 108),Z4340⟩,⟨⟨(R u71 Z320 71),(R Z5736 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,Z7068,Z1358,Z1358⟩,(R u126 Z2815 126),(R (R Z4730 u60 60) u127 127)⟩,⟨⟨(R u108 Z579 108),Z6072,(R u108 Z579 108),(R u108 Z579 108)⟩,Z1646,Z3328,(R Z4987 u117 117)⟩,⟨⟨Z770,Z6368,Z770,Z770⟩,(R u46 Z1926 46),Z3644,(R Z5363 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5567 u51 51) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z6780 u68 68),Z1088,Z1088⟩,(R u62 (R u46 Z2351 46) 62),(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u7 Z342 7),(R (R Z5784 u60 60) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z7192 u28 28),Z1427,Z1427⟩,(R u121 Z2949 121),(R Z4818 u93 93)⟩,⟨⟨Z625,Z6144,Z625,Z625⟩,(R u65 Z1692 65),Z3388,(R Z5036 u50 50)⟩,⟨⟨Z798,Z6452,Z798,Z798⟩,(R u7 Z1990 7),Z3861,(R (R (R Z5413 u60 60) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5616 u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1128,(R Z6834 u68 68),Z1128,Z1128⟩,(R Z2451 u127 127),(R Z4536 u51 51)⟩,⟨⟨(R u65 Z430 65),(R (R Z5849 u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,Z7320,Z1554,Z1554⟩,(R u121 Z3046 121),(R Z4879 u117 117)⟩,⟨⟨Z679,Z6216,Z679,Z679⟩,Z1758,Z3473,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6534 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2030,Z4010,(R Z5442 u127 127)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5701 u36 36) u51 51) u127 127),Z270,Z270⟩,⟨(R u56 Z1197 56),Z6923,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2596,(R Z4660 u117 117)⟩,⟨⟨Z493,(R Z5996 u68 68),Z493,Z493⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z7522 u28 28),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,(R u126 Z3208 126),Z4956⟩,⟨⟨(R u7 Z720 7),Z6296,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1877,Z3591,(R Z5292 u50 50)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6636,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2136,(R Z4200 u93 93),(R Z5493 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5508 u60 60) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),Z6672,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u108 (R u107 Z2222 107) 108),(R Z4248 u60 60)⟩,⟨⟨Z294,Z5710,Z294,Z294⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6948,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,(R Z2612 u116 116),(R (R Z4692 u50 50) u127 127)⟩,⟨⟨(R u107 Z535 107),(R Z6028 u68 68),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7590 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 Z3302 126),(R Z4965 u127 127)⟩,⟨⟨(R u71 Z736 71),Z6316,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1894,Z3609,(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5544 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z6739 u68 68),Z1046,Z1046⟩,(R u108 Z2288 108),(R Z4355 u117 117)⟩,⟨⟨(R u71 Z329 71),(R Z5764 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z7073,Z1372,Z1372⟩,(R u56 Z2828 56),(R Z4749 u60 60)⟩,⟨⟨(R Z593 u68 68),Z6100,(R Z593 u68 68),(R Z593 u68 68)⟩,Z1653,Z3355,(R Z5010 u60 60)⟩,⟨⟨Z779,Z6400,Z779,Z779⟩,Z1957,Z3665,(R (R Z5378 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5580 u51 51) u93 93) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z6796 u28 28) u68 68),Z1113,Z1113⟩,(R u62 (R u46 Z2362 46) 62),(R Z4448 u50 50)⟩,⟨⟨(R u71 Z368 71),(R Z5821 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1443 u90 90),(R Z7248 u28 28),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u121 Z2957 121),(R Z4826 u36 36)⟩,⟨⟨(R Z649 u93 93),Z6172,(R Z649 u93 93),(R Z649 u93 93)⟩,(R Z1734 u36 36),Z3427,(R (R Z5049 u51 51) u60 60)⟩,⟨⟨Z806,Z6472,Z806,Z806⟩,(R u7 Z1997 7),Z3881,(R Z5423 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5637 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z6855 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2489,(R Z4582 u60 60)⟩,⟨⟨Z453,(R (R (R Z5871 u60 60) u117 117) u127 127),Z453,Z453⟩,⟨Z1560,Z7412,Z1560,Z1560⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4900 u117 117) u127 127)⟩,⟨⟨(R Z701 u110 110),Z6244,(R Z701 u110 110),(R Z701 u110 110)⟩,(R (R Z1788 u36 36) u51 51),Z3521,(R (R Z5256 u36 36) u60 60)⟩,⟨⟨Z864,(R Z6560 u28 28),Z864,Z864⟩,(R Z2077 u120 120),(R Z4068 u93 93),Z5457⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5517 u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z6713 u68 68),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,(R u108 (R u107 Z2269 107) 108),(R Z4276 u90 90)⟩,⟨⟨(R u7 Z305 7),(R Z5715 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),Z7038,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2660 u116 116),(R (R Z4707 u51 51) u127 127)⟩,⟨⟨Z548,Z6044,Z548,Z548⟩,⟨Z1637,Z7636,Z1637,Z1637⟩,Z3318,(R Z4972 u93 93)⟩,⟨⟨(R u71 Z745 71),Z6332,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1919,Z3614,(R (R Z5330 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5549 u60 60) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z6755 u68 68),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R u46 Z2304 46),(R Z4367 u127 127)⟩,⟨⟨(R u7 Z335 7),(R Z5769 u51 51),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,Z7096,Z1388,Z1388⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z4795 u90 90) u117 117)⟩,⟨⟨Z606,Z6116,Z606,Z606⟩,Z1657,Z3376,(R Z5016 u51 51)⟩,⟨⟨Z783,Z6416,Z783,Z783⟩,(R Z1975 u110 110),Z3754,(R (R Z5393 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5596 u36 36) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R (R Z6808 u28 28) u68 68),Z1119,Z1119⟩,(R u62 (R u46 Z2368 46) 62),(R Z4486 u36 36)⟩,⟨⟨(R u1 Z389 1),(R (R Z5831 u51 51) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z7294,Z1461,Z1461⟩,(R u121 Z2961 121),(R (R Z4844 u36 36) u51 51)⟩,⟨⟨Z653,Z6188,Z653,Z653⟩,Z1746,Z3445,(R Z5201 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z6496 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2013 71),(R Z3966 u60 60),(R (R Z5430 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5661 u36 36) u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z6888,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2500,(R Z4630 u51 51)⟩,⟨⟨Z473,(R Z5968 u68 68),Z473,Z473⟩,⟨Z1569,(R Z7491 u28 28),Z1569,Z1569⟩,(R u126 (R u121 Z3156 121) 126),Z4930⟩,⟨⟨Z705,Z6260,Z705,Z705⟩,Z1814,Z3531,Z5270⟩,⟨⟨Z897,Z6584,Z897,Z897⟩,(R Z2082 u120 120),Z4084,(R Z5467 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5528 u36 36) u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z6722 u68 68),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,(R u108 (R u107 Z2273 107) 108),(R (R Z4306 u60 60) u90 90)⟩,⟨⟨(R u7 Z317 7),(R Z5732 u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7055,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2735,(R (R Z4718 u117 117) u127 127)⟩,⟨⟨Z575,Z6060,Z575,Z575⟩,⟨Z1641,(R Z7688 u28 28),Z1641,Z1641⟩,Z3322,Z4981⟩,⟨⟨(R u71 Z751 71),Z6356,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1923 u117 117),Z3620,(R Z5345 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5562 u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z6761 u68 68),Z1077,Z1077⟩,(R Z2344 u110 110),(R Z4392 u93 93)⟩,⟨⟨(R u7 Z339 7),(R (R Z5775 u50 50) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1392,Z7174,Z1392,Z1392⟩,(R u56 Z2888 56),(R Z4811 u60 60)⟩,⟨⟨Z620,(R Z6132 u28 28),Z620,Z620⟩,(R u1 Z1666 1),Z3384,Z5029⟩,⟨⟨Z790,Z6432,Z790,Z790⟩,(R u7 Z1984 7),Z3823,(R (R Z5399 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5611 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R (R Z6829 u28 28) u68 68),Z1125,Z1125⟩,Z2425,(R (R Z4506 u36 36) u60 60)⟩,⟨⟨(R u65 Z418 65),(R (R Z5841 u50 50) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),Z7307,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 (R u121 Z2996 121) 126),Z4861⟩,⟨⟨(R u46 Z661 46),Z6204,(R u46 Z661 46),(R u46 Z661 46)⟩,Z1755,Z3470,(R Z5227 u93 93)⟩,⟨⟨(R u65 Z843 65),Z6516,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2021 71),Z4000,Z5436⟩⟩,⟨⟨⟨Z267,(R (R Z5691 u36 36) u60 60),Z267,Z267⟩,⟨(R u20 Z1193 20),Z6918,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u121 Z2542 121),(R Z4646 u127 127)⟩,⟨⟨(R Z489 u90 90),(R Z5984 u68 68),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1579,Z7513,Z1579,Z1579⟩,(R u126 Z3201 126),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u7 Z714 7),Z6276,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1873,Z3568,(R Z5276 u127 127)⟩,⟨⟨(R u20 Z919 20),Z6612,(R u20 Z919 20),(R u20 Z919 20)⟩,(R u121 (R u107 Z2123 107) 121),(R Z4116 u60 60),(R Z5487 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5535 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z6734 u68 68),Z1032,Z1032⟩,(R u108 (R u107 Z2277 107) 108),Z4344⟩,⟨⟨(R u71 Z322 71),(R Z5737 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z7069,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2816 126),(R (R Z4732 u60 60) u127 127)⟩,⟨⟨(R u108 Z582 108),Z6076,(R u108 Z582 108),(R u108 Z582 108)⟩,Z1649,Z3333,(R Z4989 u60 60)⟩,⟨⟨Z771,Z6376,Z771,Z771⟩,Z1928,Z3645,(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5568 u93 93) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6782 u68 68),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u62 (R u46 Z2354 46) 62),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u7 Z343 7),(R (R Z5785 u117 117) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1430,Z7204,Z1430,Z1430⟩,(R u121 Z2950 121),(R Z4819 u93 93)⟩,⟨⟨Z626,Z6148,Z626,Z626⟩,(R u65 Z1694 65),Z3390,(R Z5037 u51 51)⟩,⟨⟨Z799,(R Z6456 u28 28),Z799,Z799⟩,(R u7 Z1992 7),Z3866,(R (R (R Z5414 u90 90) u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5631 u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1132 7),(R (R Z6839 u28 28) u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2454,(R Z4548 u60 60)⟩,⟨⟨(R u65 Z431 65),(R (R Z5852 u60 60) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1555,(R Z7322 u28 28),Z1555,Z1555⟩,(R u121 (R u107 Z3047 107) 121),(R Z4882 u127 127)⟩,⟨⟨Z680,Z6224,Z680,Z680⟩,Z1760,Z3501,Z5237⟩,⟨⟨(R u65 Z851 65),(R Z6536 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u56 Z2044 56),Z4012,(R (R Z5450 u36 36) u117 117)⟩⟩,⟨⟨⟨Z271,(R (R (R Z5703 u36 36) u60 60) u117 117),Z271,Z271⟩,⟨(R u20 Z1199 20),Z6932,(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R Z2607 u116 116),(R Z4666 u60 60)⟩,⟨⟨Z514,(R Z6004 u68 68),Z514,Z514⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z7567,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R u126 (R Z3210 u110 110) 126),Z4958⟩,⟨⟨(R u7 Z722 7),Z6300,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1879,Z3593,(R Z5293 u51 51)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6644,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u108 Z2177 108),(R Z4208 u36 36),(R (R Z5495 u50 50) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5511 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z6680,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,(R u108 (R u107 Z2224 107) 108),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z295,(R Z5711 u50 50),Z295,Z295⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z6959,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,Z2655,(R (R Z4696 u51 51) u117 117)⟩,⟨⟨Z540,Z6032,Z540,Z540⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7591 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z3303 126),(R (R Z4967 u36 36) u93 93)⟩,⟨⟨(R u71 Z739 71),Z6320,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1895,Z3610,(R Z5317 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5545 u50 50) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,(R Z6748 u68 68),Z1047,Z1047⟩,Z2295,(R Z4356 u117 117)⟩,⟨⟨(R u71 Z331 71),(R Z5766 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,Z7082,Z1373,Z1373⟩,(R u56 Z2834 56),(R Z4770 u93 93)⟩,⟨⟨Z599,Z6104,Z599,Z599⟩,Z1654,Z3372,Z5013⟩,⟨⟨Z780,Z6404,Z780,Z780⟩,Z1963,Z3666,(R (R Z5380 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5582 u60 60) u93 93) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z6797 u68 68),Z1114,Z1114⟩,(R u62 (R u46 Z2364 46) 62),(R Z4452 u51 51)⟩,⟨⟨(R u71 Z369 71),(R Z5822 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z7256 u28 28),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u121 Z2958 121),(R Z4834 u117 117)⟩,⟨⟨(R Z650 u93 93),Z6176,(R Z650 u93 93),(R Z650 u93 93)⟩,(R (R Z1735 u36 36) u50 50),Z3428,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z808,Z6476,Z808,Z808⟩,(R u71 Z2007 71),Z3882,(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5648 u60 60) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z6863 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2490,(R Z4584 u60 60)⟩,⟨⟨Z456,(R Z5956 u68 68),Z456,Z456⟩,⟨Z1564,(R Z7452 u28 28),Z1564,Z1564⟩,(R u108 Z3103 108),(R (R Z4903 u60 60) u127 127)⟩,⟨⟨(R Z702 u110 110),Z6248,(R Z702 u110 110),(R Z702 u110 110)⟩,(R (R (R Z1790 u36 36) u43 43) u51 51),Z3522,Z5258⟩,⟨⟨(R u20 Z866 20),(R Z6568 u28 28),(R u20 Z866 20),(R u20 Z866 20)⟩,Z2078,Z4072,(R Z5460 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5519 u60 60) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z982 20),(R Z6714 u68 68),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u108 (R u107 Z2270 107) 108),(R Z4288 u90 90)⟩,⟨⟨(R u7 Z306 7),(R Z5716 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z7042,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2663 u116 116),(R (R Z4708 u51 51) u127 127)⟩,⟨⟨Z551,Z6048,Z551,Z551⟩,⟨Z1638,Z7637,Z1638,Z1638⟩,Z3319,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u71 Z746 71),Z6340,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1920 u117 117),Z3615,(R (R Z5333 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5550 u93 93) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6756 u68 68),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2310,(R Z4372 u93 93)⟩,⟨⟨(R u7 Z336 7),(R Z5770 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,(R Z7128 u28 28),Z1389,Z1389⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z4797 u60 60) u90 90)⟩,⟨⟨Z609,Z6120,Z609,Z609⟩,Z1658,Z3378,(R Z5017 u117 117)⟩,⟨⟨Z785,Z6420,Z785,Z785⟩,(R Z1976 u110 110),Z3756,(R (R Z5395 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5598,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z6811 u68 68),Z1121,Z1121⟩,Z2401,(R (R Z4490 u36 36) u50 50)⟩,⟨⟨(R u1 Z392 1),(R (R Z5833 u60 60) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7295,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2962 121),(R (R Z4845 u36 36) u117 117)⟩,⟨⟨Z654,Z6192,Z654,Z654⟩,Z1750,Z3446,(R Z5218 u117 117)⟩,⟨⟨(R u1 Z817 1),Z6500,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2016 71),Z3976,Z5432⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5670 u36 36) u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z6889,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2504 u110 110),(R Z4632 u51 51)⟩,⟨⟨Z484,(R Z5972 u68 68),Z484,Z484⟩,⟨Z1574,Z7501,Z1574,Z1574⟩,(R u126 Z3195 126),(R Z4942 u90 90)⟩,⟨⟨(R u7 Z707 7),Z6264,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u108 Z1846 108),Z3563,(R Z5271 u50 50)⟩,⟨⟨Z909,Z6592,Z909,Z909⟩,(R u121 (R u107 Z2112 107) 121),Z4092,(R Z5469 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5530 u36 36) u60 60) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z6726 u68 68),Z1023,Z1023⟩,(R u108 (R u107 Z2274 107) 108),(R (R Z4308 u60 60) u90 90)⟩,⟨⟨(R u71 Z318 71),(R Z5733 u51 51),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7056,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u108 Z576 108),(R Z6064 u28 28),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1642,(R Z7736 u28 28),Z1642,Z1642⟩,Z3324,Z4983⟩,⟨⟨Z754,Z6360,Z754,Z754⟩,Z1924,Z3632,(R (R Z5348 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5565 u93 93) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z6770 u68 68),Z1079,Z1079⟩,(R Z2345 u110 110),(R Z4396 u93 93)⟩,⟨⟨(R u7 Z340 7),(R (R Z5777 u50 50) u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,Z7179,Z1393,Z1393⟩,(R u57 Z2939 57),(R (R Z4814 u36 36) u93 93)⟩,⟨⟨Z621,Z6136,Z621,Z621⟩,(R u1 Z1672 1),Z3385,(R Z5034 u60 60)⟩,⟨⟨Z796,Z6440,Z796,Z796⟩,(R u7 Z1986 7),Z3830,(R (R Z5401 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5613 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R Z6830 u68 68),Z1126,Z1126⟩,(R Z2427 u43 43),(R (R Z4508 u36 36) u60 60)⟩,⟨⟨(R u65 Z421 65),(R (R Z5842 u50 50) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),Z7308,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4863 u51 51)⟩,⟨⟨Z663,Z6208,Z663,Z663⟩,Z1756,Z3471,(R Z5228 u93 93)⟩,⟨⟨(R u65 Z845 65),Z6524,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2022 71),(R Z4002 u36 36),(R Z5439 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5696 u36 36) u50 50) u60 60),Z268,Z268⟩,⟨(R u20 Z1194 20),Z6919,(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R u121 Z2547 121),(R Z4648 u127 127)⟩,⟨⟨(R Z490 u90 90),(R Z5988 u68 68),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1600 u87 87) u93 93),Z7515,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u126 Z3203 126),(R (R Z4950 u60 60) u90 90)⟩,⟨⟨(R u7 Z716 7),Z6284,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1874,Z3575,Z5285⟩,⟨⟨(R u20 Z922 20),Z6628,(R u20 Z922 20),(R u20 Z922 20)⟩,(R u121 Z2126 121),(R Z4192 u90 90),(R Z5488 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5538 u93 93) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z6735 u68 68),Z1038,Z1038⟩,(R u108 (R u107 Z2278 107) 108),(R Z4352 u51 51)⟩,⟨⟨(R u71 Z324 71),(R (R Z5749 u117 117) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z7070,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2818 126),Z4741⟩,⟨⟨Z584,Z6080,Z584,Z584⟩,Z1650,Z3341,(R (R Z5000 u36 36) u60 60)⟩,⟨⟨Z774,Z6380,Z774,Z774⟩,Z1931,Z3647,(R Z5374 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5570 u60 60) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R (R Z6783 u28 28) u68 68),Z1103,Z1103⟩,(R u62 (R u46 Z2356 46) 62),(R (R Z4414 u60 60) u93 93)⟩,⟨⟨(R u7 Z344 7),(R (R Z5788 u60 60) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1439,(R Z7205 u28 28),Z1439,Z1439⟩,(R u121 Z2953 121),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z629,Z6152,Z629,Z629⟩,(R u65 Z1695 65),Z3422,(R Z5038 u117 117)⟩,⟨⟨Z800,Z6460,Z800,Z800⟩,(R u7 Z1993 7),Z3868,(R (R Z5419 u36 36) u93 93)⟩⟩,⟨⟨⟨Z194,(R Z5632 u50 50),Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z6847 u28 28) u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2463,Z4560⟩,⟨⟨Z436,(R (R (R Z5859 u50 50) u117 117) u127 127),Z436,Z436⟩,⟨Z1556,(R Z7333 u28 28),Z1556,Z1556⟩,(R u121 Z3048 121),(R Z4885 u117 117)⟩,⟨⟨Z683,Z6232,Z683,Z683⟩,Z1761,Z3503,Z5239⟩,⟨⟨(R u65 Z853 65),(R Z6544 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2052 u36 36),(R Z4042 u60 60),(R (R Z5452 u36 36) u60 60)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5704 u36 36) u117 117) u127 127),Z290,Z290⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6934,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R Z2608 u116 116),(R Z4668 u60 60)⟩,⟨⟨(R Z515 u43 43),(R Z6008 u68 68),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1606,(R Z7568 u28 28),Z1606,Z1606⟩,Z3231,Z4959⟩,⟨⟨(R u7 Z723 7),Z6304,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1885,Z3594,(R Z5296 u60 60)⟩,⟨⟨(R Z967 u84 84),Z6652,(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2187 u110 110),Z4224,(R (R Z5502 u51 51) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24533 ok24533)
