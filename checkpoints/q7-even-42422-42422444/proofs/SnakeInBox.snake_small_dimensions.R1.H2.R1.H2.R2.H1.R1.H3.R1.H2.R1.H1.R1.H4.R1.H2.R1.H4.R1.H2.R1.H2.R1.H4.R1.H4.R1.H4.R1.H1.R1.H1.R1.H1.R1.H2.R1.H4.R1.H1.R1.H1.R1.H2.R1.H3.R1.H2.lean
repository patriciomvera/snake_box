import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29427 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 8486421108292781178934) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1103466581033435156) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 828759099599880230) (lf 1007735) (lf 1007735))) (node (node (lf 13758505101) (lf 1008918476045942860) (lf 13758505101) (lf 13758505101)) (node (lf 846773498580123788) (lf 139653010145376) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002017000365523092) (lf 1103475377931894816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 893021)) (node (node (lf 14295408773) (lf 1116998268757737512) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 9372062992111659581512) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 138000521101360) (lf 15101305051) (lf 15101305051)) (lf 3227925)) (node (node (lf 990895282853150860) (lf 8043645201829859950636) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 55531042021443) (lf 1144039658134257764) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134568226422340206660) (lf 747672310303211528) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3211601))) (node (node (node (lf 1597587) (lf 918828891312324652) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 8486529194683838267446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 134700107366420) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 101166479114282) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 8412634137495366893632) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 1130534359092019232) (lf 66526426865737) (lf 66526426865737)) (lf 14093884496544902398014)) (node (node (lf 10134659209) (lf 1117004865827602472) (lf 10134659209) (lf 10134659209)) (node (lf 35738356211759) (lf 9150593979034708475980) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321435) (lf 134706147819630) (lf 15101321435) (lf 15101321435)) (lf 3277089)) (node (node (lf 10671579287) (lf 8486421102795223040044) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 1130494775062216712) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 738667311682322444) (lf 16577847527) (lf 16577847527)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 1116992772475125814) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 112163608428616) (lf 57727112224777) (lf 57727112224777)) (node (lf 101553310987325458780586000) (lf 1130514567211335702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 7969876249829001691198) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 954857684640038952) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 1026926275271098432) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903762026697) (lf 134701181108260) (lf 136903762026697) (lf 136903762026697)) (lf 2105569)) (node (node (lf 14563942537) (lf 123152416636968) (lf 14563942537) (lf 14563942537)) (node (lf 1144019871287656606) (lf 1008922871877861460) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690051161) (lf 1103500669518282826) (lf 53332690051161) (lf 53332690051161)) (lf 3457325)) (node (node (lf 15100813471) (lf 1008900881645305900) (lf 15100813471) (lf 15100813471)) (node (lf 126457663258818) (lf 1130525561388253192) (lf 126457663258818) (lf 126457663258818)) (node (lf 61030076801067) (lf 765696606027989018) (lf 61030076801067) (lf 61030076801067)) (lf 3539303))) (node (node (node (lf 9731907717) (lf 1138794) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 139651667968076) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1130500273828397082) (lf 14698569923) (lf 14698569923)) (lf 1693419988264484952)) (node (node (lf 12013707411) (lf 1116992771199516712) (lf 12013707411) (lf 12013707411)) (node (lf 20669939732) (lf 8486484168583169130568) (lf 20669939732) (lf 20669939732)) (node (lf 122610379350219) (lf 137999850209318) (lf 122610379350219) (lf 122610379350219)) (lf 3260681)) (node (node (lf 14698111123) (lf 8412535047308448284716) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595480224) (lf 9371972930014716657754) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564941984) (lf 1130534363252768862) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309887)) (node (node (lf 11476967587) (lf 123157516910646) (lf 11476967587) (lf 11476967587)) (node (lf 119310502109321) (lf 134702523580428) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291535) (lf 8191102056431446442020) (lf 69826438291535) (lf 69826438291535)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 1138728) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 8265096208204882935862) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458688525) (lf 1103472078591655956) (lf 51132458688525) (lf 51132458688525)) (node (lf 1007715) (lf 882806693175001126) (lf 1007715) (lf 1007715))) (node (node (lf 13758734477) (lf 981901276328181844) (lf 13758734477) (lf 13758734477)) (node (lf 3288719403) (lf 139653278580836) (lf 3288719403) (lf 3288719403)) (node (lf 1827033) (lf 138001058627616) (lf 1827033) (lf 1827033)) (lf 2056381)) (node (node (lf 1252030384766599174) (lf 1008916274136809512) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076626847213796245654) (lf 8486457149184428113996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 138001461477438) (lf 15101305045) (lf 15101305045)) (lf 3227927)) (node (node (lf 4228128799) (lf 9371810775139363586092) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 1130480481410842632) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134568226422339960868) (lf 828759097586614280) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3342673))) (node (node (node (lf 872488965) (lf 1035922481624170540) (lf 872488965) (lf 872488965)) (node (lf 126455515504802) (lf 9371981917422762115126) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449731147) (lf 1130491477466808342) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 101166881767472) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 1144039658134208519) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 8265096213702441074752) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 1130500274499485732) (lf 15101272277) (lf 15101272277)) (lf 9445881521099734106334)) (node (node (lf 12416458903) (lf 1026937269984591912) (lf 12416458903) (lf 12416458903)) (node (lf 69823216672815) (lf 9371972922318135263308) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321375) (lf 138001460625470) (lf 15101321375) (lf 15101321375)) (lf 3211559)) (node (node (lf 14966579351) (lf 8043735273822407524396) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 134702523547656) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 855785093665898508) (lf 66527500755045) (lf 66527500755045)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 13691347020) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331913224) (lf 125357748158536) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12396644407632368042000) (lf 1130525562327777302) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986798647) (lf 972888577166475338) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1035922479140667432) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 1116998268758081600) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 1130500274633703462) (lf 1794139) (lf 1794139)) (lf 3195139)) (node (node (lf 972865490509791368) (lf 1117018059967332392) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581121) (lf 9150611997831264501844) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 1130534361910591562) (lf 53332690018337) (lf 53332690018337)) (lf 3244337)) (node (node (lf 12953329809) (lf 9150611975841031946284) (lf 12953329809) (lf 12953329809)) (node (lf 44535120437257) (lf 1130534357481406472) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288167125515646877738) (lf 7231862355198526914592) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457387))) (node (node (node (lf 106507) (lf 17046790270) (lf 106507) (lf 106507)) (node (lf 59926403964941) (lf 14227947604) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 1130507970409906202) (lf 51132995625029) (lf 51132995625029)) (lf 1153058410315284696)) (node (node (lf 12013756563) (lf 13690830888) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 8486511190180933402696) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 138001058709546) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149)) (node (node (lf 12684894363) (lf 105564659515436) (lf 12684894363) (lf 12684894363)) (node (lf 5033730115) (lf 8486529217773582450784) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 6125039683181291503624) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 12013854883) (lf 136351656640566) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1103492968776024076) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114718439) (lf 828759099465662500) (lf 17114718439) (lf 17114718439)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 9329000488) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9371900852629469298742) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 1103475377126588436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 999900283486847014) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 1144030862041055239) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 17046683754) (lf 3154468903) (lf 3154468903)) (node (lf 1827027) (lf 1130514567882424352) (lf 1827027) (lf 1827027)) (lf 2007261)) (node (node (lf 1237139) (lf 1117002666804314152) (lf 1237139) (lf 1237139)) (node (lf 136902151184567) (lf 8265123241897275113548) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810645) (lf 16443179088) (lf 1810645) (lf 1810645)) (lf 3162395)) (node (node (lf 6375596059) (lf 8486403088396713525292) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 1130485978969063432) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099004218327990436) (lf 972878683709308936) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473749))) (node (node (node (lf 1409392645) (lf 1144008871808172043) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 1130494776001740822) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 909834889216999492) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 139646433312779) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 8265123235300205346880) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 1130507971080994852) (lf 15101272265) (lf 15101272265)) (lf 9408965512754617893054)) (node (node (lf 14564139159) (lf 1144030862041055272) (lf 14564139159) (lf 14564139159)) (node (lf 106115691372703) (lf 1144026463994724428) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587355) (lf 134702925938750) (lf 17114587355) (lf 17114587355)) (lf 3408169)) (node (node (lf 53330676293649) (lf 954857686116761644) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670170696942895236) (lf 1103489669972656136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 972878683977744396) (lf 66527500754985) (lf 66527500754985)) (lf 3490145))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 139651399532616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470404363979179180050) (lf 1103469879971020826) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 16712130743)) (node (node (lf 792721505079361672) (lf 12214255656) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1466419) (lf 9150503904843137646664) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 1130507971215212582) (lf 51133398212635) (lf 51133398212635)) (lf 3293443)) (node (node (lf 972878685320413320) (lf 1144040757645852712) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 175926222913568) (lf 9371981933915436531796) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287299617) (lf 16442523728) (lf 53332287299617) (lf 53332287299617)) (lf 3473717)) (node (node (lf 15100813457) (lf 9371981911925203976236) (lf 15100813457) (lf 15100813457)) (node (lf 57730333810761) (lf 1130488178260787212) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 747685506053357600) (lf 7315742765) (lf 7315742765)) (lf 3482023))) (node (node (node (lf 1155211) (lf 1144019866924613643) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 125358956118106) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544200349672429731908) (lf 1130525562596212762) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1153058410180837560)) (node (node (lf 5704425477) (lf 15301640232) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503578646) (lf 1026930673317609544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 1103500667370799146) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162383)) (node (node (lf 14832377997) (lf 119858310889516) (lf 14832377997) (lf 14832377997)) (node (lf 14161584323) (lf 1035951066711900256) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 828752500516749320) (lf 15369789635) (lf 15369789635)) (lf 3260741)) (node (node (lf 1351717) (lf 8265042165009354391606) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 1103500665357533196) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718383) (lf 101166076461092) (lf 17114718383) (lf 17114718383)) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 819749699509993516) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 8412724203990356328502) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960038027404) (lf 1130514567077117972) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056437) (lf 999890383721447462) (lf 2056437) (lf 2056437))) (node (node (lf 1187979) (lf 1117012563684425818) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 8265042170506912530496) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568621060246) (lf 1103503965234642976) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2089087)) (node (node (lf 100615985488019) (lf 1008918473160097832) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559213) (lf 9371927886321861476428) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 134705074077790) (lf 69825498701903) (lf 69825498701903)) (lf 3293467)) (node (node (lf 10805829787) (lf 7822338316140471222316) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 1130491476527284232) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 8191327221019652587528) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681))) (node (node (node (lf 4630814725) (lf 864791188308672523) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 126456722931776) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412365) (lf 134702523662358) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 111063023288394) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 11543085096) (lf 2214731785) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 8412724209487914467392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777865) (lf 134701180911652) (lf 1777865) (lf 1777865)) (lf 17249067201)) (node (node (lf 12416360585) (lf 119853881704488) (lf 12416360585) (lf 12416360585)) (node (lf 140200551833775) (lf 9150566961834990714964) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587343) (lf 1103500669115629636) (lf 17114587343) (lf 17114587343)) (lf 3244331)) (node (node (lf 1319071) (lf 981879283881033772) (lf 1319071) (lf 1319071)) (node (lf 1695945) (lf 137997836746760) (lf 1695945) (lf 1695945)) (node (lf 57731139051561) (lf 7231862349700968775702) (lf 57731139051561) (lf 57731139051561)) (lf 3457381))) (node (node (node (lf 9740205138888510980100) (lf 15301959780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95669055742090) (lf 125358016593996) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916691) (lf 1103473178505953306) (lf 14295916691) (lf 14295916691)) (lf 2023655)) (node (node (lf 5570207763) (lf 1008906378532012072) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 954873079279550536) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 1103500667102363686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3383707)) (node (node (lf 1270064574955216906) (lf 100067101294636) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 106115288670369) (lf 1008926170412744794) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490593) (lf 134704670769240) (lf 141302345490593) (lf 141302345490593)) (lf 3408183)) (node (node (lf 2617548835) (lf 109963377180726) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098123517960) (lf 1130493675819008012) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1957999) (lf 6494001601647080685604) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 9887652990688889487364) (lf 1117002668079775816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 125359358771296) (lf 103915728511141) (lf 103915728511141)) (node (lf 117112149942421) (lf 1103472079396962336) (lf 117112149942421) (lf 117112149942421)) (lf 1007707)) (node (node (lf 14295408787) (lf 17046683688) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 9150620998433449492552) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869901) (lf 1130534359763107882) (lf 6241869901) (lf 6241869901)) (lf 3293455)) (node (node (lf 990879889287708812) (lf 11543593004) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1859779) (lf 9372063005305799114848) (lf 1859779) (lf 1859779)) (node (lf 1035953273856082082) (lf 738665112659066888) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3195211)) (node (node (lf 55528357437477) (lf 7822338321638029361206) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 137998105378828) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17181819056) (lf 8781623046772594769956) (lf 17181819056) (lf 17181819056)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 94560953106443) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 9150503894947532996662) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162635) (lf 1130488178797658132) (lf 59928820162635) (lf 59928820162635)) (node (lf 974947) (lf 8191147093527231856678) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 112159515033676) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 126459138850916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834291348) (lf 1130496975696117792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 208915397443676)) (node (node (lf 1237015) (lf 918844280247222312) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8043735291414593568844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 1130525564072607792) (lf 14832853205) (lf 14832853205)) (lf 3326229)) (node (node (lf 1302559) (lf 8412580083304722071596) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 9372063008604333998182) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134568226422340206628) (lf 8191102041038283653128) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3244369))) (node (node (node (lf 1597603) (lf 954857688331354156) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1026920777712959542) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 137998642249748) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 909820590197129258) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 1144037459110920203) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 918839884214009920) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 1103473179177041956) (lf 66526963769417) (lf 66526963769417)) (lf 141304358887615)) (node (node (lf 12416376981) (lf 1144026463994478632) (lf 12416376981) (lf 12416376981)) (node (lf 69823350956087) (lf 9371954907919625748556) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 138004682702958) (lf 140202833862875) (lf 140202833862875)) (lf 3326241)) (node (node (lf 12819095707) (lf 918828889097732140) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 1103475376321282056) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 828753600296828940) (lf 16040911015) (lf 16040911015)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 116561655005256) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396576851988690042896) (lf 137998776270870) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 972885277557784644) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 981879282806915112) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 9371972915721065496640) (lf 11879702701) (lf 11879702701)) (node (lf 15101272265) (lf 137999715991588) (lf 15101272265) (lf 15101272265)) (lf 2105537)) (node (node (lf 14564139169) (lf 1117015860944044072) (lf 14564139169) (lf 14564139169)) (node (lf 1144019871287591070) (lf 9150593983432754987092) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690051153) (lf 1130522267282505802) (lf 53332690051153) (lf 53332690051153)) (lf 3522861)) (node (node (lf 1319057) (lf 9150593961442522431532) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 134699302060040) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 101165405372442) (lf 61030076604459) (lf 61030076604459)) (lf 3359083))) (node (node (node (lf 13490004101) (lf 16643981323) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 134702523695130) (lf 14698569875) (lf 14698569875)) (lf 206716307161192)) (node (node (lf 14161191059) (lf 1144014369366392872) (lf 14161191059) (lf 14161191059)) (node (lf 169328146415636) (lf 981894677043822664) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245066955) (lf 1130534359494672422) (lf 122610245066955) (lf 122610245066955)) (lf 3293449)) (node (node (lf 981871590588432522) (lf 819749697295401004) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602264933327044768) (lf 9371981937213971415130) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564909216) (lf 134706147213416) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3350935)) (node (node (lf 12013838499) (lf 125356540198966) (lf 12013838499) (lf 12013838499)) (node (lf 118760746287240) (lf 1103486371706159116) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438291503) (lf 747687705076613156) (lf 69826438291503) (lf 69826438291503)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 109960491499560) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 8412670160794827784246) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710733) (lf 1130493676355878932) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007699) (lf 909828290939273254) (lf 1007699) (lf 1007699))) (node (node (lf 7527046280383705464964) (lf 1008922874092453972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (node (lf 14967054487) (lf 1103486373048336416) (lf 14967054487) (lf 14967054487)) (lf 2105589)) (node (node (lf 1252030385236402182) (lf 1026930672914726952) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9076653869361651826838) (lf 954875278302806092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 134703329247300) (lf 15101305037) (lf 15101305037)) (lf 3277079)) (node (node (lf 6375612447) (lf 7527172396562072010796) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 1103463281693196296) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 8191147077034557440008) (lf 125909316706469) (lf 125909316706469)) (lf 3277139))) (node (node (node (lf 1409359877) (lf 94567328989228) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375714) (lf 1116992771199942710) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449862223) (lf 1103472078725873686) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 104465953325118) (lf 2056403) (lf 2056403))) (node (node (lf 1695919) (lf 1144039658134208523) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 8412670166292385923136) (lf 12819226791) (lf 12819226791)) (node (lf 14564368585) (lf 134702523777060) (lf 14564368585) (lf 14564368585)) (lf 9445881521099734106302)) (node (node (lf 14563942551) (lf 1035944469373550632) (lf 14563942551) (lf 14563942551)) (node (lf 11732417495893667069982) (lf 1035940071595622476) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862863) (lf 1103500668712976446) (lf 140202833862863) (lf 140202833862863)) (lf 3227943)) (node (node (lf 14966841503) (lf 8265096202707324796972) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 138001058430984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 882806691430170636) (lf 57731273498697) (lf 57731273498697)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 14227767307) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 134700241584150) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 118754235842640) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715081) (lf 94565113888808) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 8412634141893413404744) (lf 11879686289) (lf 11879686289)) (node (lf 52233044189259) (lf 134702523793446) (lf 52233044189259) (lf 52233044189259)) (lf 3227907)) (node (node (lf 972878685320429716) (lf 1144039658134208552) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356162593) (lf 9371972926716181774420) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 134704670638160) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 15100813457) (lf 9371972904725949218860) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745221) (lf 1103463281961631756) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176132714901618730) (lf 738678306798600224) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506539))) (node (node (node (lf 221195) (lf 900825483422728199) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 136353669906516) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 1130514567479771162) (lf 46734814781461) (lf 46734814781461)) (lf 1153058410315284664)) (node (node (lf 7748434236364146507923) (lf 14227767336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1008916274808094792) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 1130507971483648042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301)) (node (node (lf 10403094669) (lf 109962706092076) (lf 10403094669) (lf 10403094669)) (node (lf 5570601027) (lf 1026943867457142880) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 720650714149552136) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 15235080355) (lf 139650191573046) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 1130514566540247052) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911055) (lf 7231916400593078714404) (lf 16040911055) (lf 16040911055)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 136348770959400) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 981884781439172662) (lf 30239321546787) (lf 30239321546787)) (node (lf 112713566560397) (lf 134702523645972) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 101166210678822) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 1144030862041055243) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (node (lf 1728663) (lf 134700912476192) (lf 1728663) (lf 1728663)) (lf 2007229)) (node (node (lf 12282224791) (lf 1144024264971190312) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 8412697194487219961932) (lf 16711622839) (lf 16711622839)) (node (lf 1810637) (lf 16845832272) (lf 1810637) (lf 1810637)) (lf 3195163)) (node (node (lf 4228112407) (lf 900814490588217388) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1103466580228128776) (lf 117111747289283) (lf 117111747289283)) (node (lf 134155788124324) (lf 101164197412872) (lf 134155788124324) (lf 134155788124324)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 1144008872681259052) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 119859653066816) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827023) (lf 1103475377260806166) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 107764488208452) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 139647305891946) (lf 2214731789) (lf 2214731789)) (node (lf 26941189365801) (lf 8412697187890150195264) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950553) (lf 1103489671851704356) (lf 16711950553) (lf 16711950553)) (lf 17249067257)) (node (node (lf 10805747849) (lf 1008926169741606952) (lf 10805747849) (lf 10805747849)) (node (lf 140200686117047) (lf 9372062994310682837068) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967070879) (lf 138001460822078) (lf 14967070879) (lf 14967070879)) (lf 3457321)) (node (node (lf 1297071879269629968) (lf 9150539918246993887276) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 8412670172895966150788) (lf 1130511267736879112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273269289) (lf 101164465848332) (lf 57731273269289) (lf 57731273269289)) (lf 3514795))) (node (node (node (lf 319495) (lf 15033524320) (lf 319495) (lf 319495)) (node (lf 10994736874783114616842) (lf 116561923440716) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1745107) (lf 1130491477735243802) (lf 1745107) (lf 1745107)) (lf 17114783975)) (node (node (lf 1204243) (lf 900819985864507432) (lf 1204243) (lf 1204243)) (node (lf 450611) (lf 9371864833728054919240) (lf 450611) (lf 450611)) (node (lf 52232909905947) (lf 1103489671985922086) (lf 52232909905947) (lf 52232909905947)) (lf 3318163)) (node (node (lf 1269787) (lf 136347495776296) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1144030862041235540) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 16845176912) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506485)) (node (node (lf 15101075617) (lf 1116987273641803820) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852041) (lf 1103469879031496716) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 87967910199328) (lf 7315693645) (lf 7315693645)) (lf 3359091))) (node (node (node (lf 1269899) (lf 918844284475113544) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 14630600794) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429731860) (lf 134700510019610) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2056315)) (node (node (lf 1243039678052057092) (lf 15435874344) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11437512780695877238806) (lf 9150611991234194735176) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 1130525563669954602) (lf 1810525) (lf 1810525)) (lf 3211535)) (node (node (lf 12684796045) (lf 123156845821996) (lf 12684796045) (lf 12684796045)) (node (lf 15235326147) (lf 9371981940512506298464) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 7231862342004387381256) (lf 15369789603) (lf 15369789603)) (lf 3342661)) (node (node (lf 55528088969251) (lf 8412616117599299239990) (lf 55528088969251) (lf 55528088969251)) (node (lf 120410416455883) (lf 1103503963892465676) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144045712428351662) (lf 7969849213937586257956) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3473789)))) (node (node (node (node (lf 1335435) (lf 11543085063) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 8486511180285328752694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 134700107169812) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 1071947978162110502) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 1144034160575987723) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 9150485886046581620800) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 1130525562998865952) (lf 1777753) (lf 1777753)) (lf 69826438225983)) (node (node (lf 12282159251) (lf 1026932871938015272) (lf 12282159251) (lf 12282159251)) (node (lf 1581245) (lf 8412724216084984234060) (lf 1581245) (lf 1581245)) (node (lf 69825498701855) (lf 138003608961118) (lf 69825498701855) (lf 69825498701855)) (lf 3178785)) (node (node (lf 10805829783) (lf 8043699245025388494892) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 1103472077786349576) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238713586335782) (lf 8781623031379431981064) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 918834388870463542) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 12885770304) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412361) (lf 138001058545686) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 118759604551760) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 864785690750451752) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 8486511185782886891584) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2040025) (lf 1103500666968145956) (lf 2040025) (lf 2040025)) (lf 2105593)) (node (node (lf 14563844233) (lf 1144034160575987752) (lf 14563844233) (lf 14563844233)) (node (lf 140200551833759) (lf 9371927890719907987540) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587295) (lf 1103503967650562116) (lf 17114587295) (lf 17114587295)) (lf 3260715)) (node (node (lf 12953329823) (lf 9150566939844758159404) (lf 12953329823) (lf 12953329823)) (node (lf 1892553) (lf 1103500665089097736) (lf 1892553) (lf 1892553)) (node (lf 66527500509225) (lf 828753600967917590) (lf 66527500509225) (lf 66527500509225)) (lf 3506533))) (node (node (node (lf 79791760605864921497911300) (lf 15435874315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 94569476931722) (lf 126457528238156) (lf 94569476931722) (lf 94569476931722)) (node (lf 1794259) (lf 1130494776270176282) (lf 1794259) (lf 1794259)) (lf 16577781943)) (node (node (lf 1812127763) (lf 1026920777309929512) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 9150539933640156676168) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 1103503965637296166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178761)) (node (node (lf 10404368998033136959498) (lf 7527091331768779194412) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 7121298999747529801888) (lf 9150593986731289870426) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214564942040) (lf 118755511042136) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522871)) (node (node (lf 2885984291) (lf 112162400469046) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 1103473177566429196) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324327) (lf 828753601907441700) (lf 69826438324327) (lf 69826438324327)) (lf 3408249))) (node (node (node (lf 9887797105876965343236) (lf 1144024264971190283) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 126458870415456) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 1130493677161185312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089211)) (node (node (lf 1220741) (lf 918839882200645672) (lf 1220741) (lf 1220741)) (node (lf 101717107859607) (lf 9371981927318366765128) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1130507971886301232) (lf 6510321749) (lf 6510321749)) (lf 3326223)) (node (node (lf 990895282853200020) (lf 136350985551916) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14161633475) (lf 9150621013826612281444) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 6778331173) (lf 8043699250522946633782) (lf 6778331173) (lf 6778331173)) (node (lf 981897982156300426) (lf 1103512759985618956) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1949872) (lf 999889284209819684) (lf 1949872) (lf 1949872)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 94567328481320) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 9371864823832450269238) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 1103469879568367636) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 792724800862027814) (lf 974931) (lf 974931))) (node (node (lf 11610988677) (lf 1117004867103031372) (lf 11610988677) (lf 11610988677)) (node (lf 846773498580074636) (lf 15301689444) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967054547) (lf 1130500274231050272) (lf 14967054547) (lf 14967054547)) (lf 2105595)) (node (node (lf 10256632915856606773254) (lf 954873077803057192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 8265096220299510841420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 134701986414640) (lf 14832853197) (lf 14832853197)) (lf 3162391)) (node (node (lf 2214846491) (lf 8486367059599694495788) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 1144050653250650218) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134550210374361710628) (lf 747672311913824264) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3260753))) (node (node (node (lf 873787397950750852) (lf 981879286095626284) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 127005875364007) (lf 9150611981338590085174) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 1130488178931875862) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 855785096081817648) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 1035953267949748324) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 9150503900445091135552) (lf 11745452199) (lf 11745452199)) (node (lf 1549304248486494280) (lf 1130494776941264932) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 140204310388927)) (node (node (lf 14563860629) (lf 981901273039798312) (lf 14563860629) (lf 14563860629)) (node (lf 69823350956079) (lf 1026932872340865100) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321423) (lf 1130511271360757822) (lf 15101321423) (lf 15101321423)) (lf 3195173)) (node (node (lf 14966579355) (lf 9150503889449974857772) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 1130496974085505032) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 765688909446594572) (lf 16577781927) (lf 16577781927)) (lf 3162463))) (node (node (node (lf 11074117765) (lf 12886040640) (lf 11074117765) (lf 11074117765)) (node (lf 10920688686960707141640) (lf 119860189937736) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12396644407632502292496) (lf 1103500666028621846) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 8191327254005001420868) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 1008900880973791272) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 1035933474525855808) (lf 12953460911) (lf 12953460911)) (node (lf 16711950553) (lf 1130534359360454692) (lf 16711950553) (lf 16711950553)) (lf 17248821441)) (node (node (lf 14564139145) (lf 1144037459110920232) (lf 14564139145) (lf 14564139145)) (node (lf 9371810785588483047582) (lf 9371954912317672259668) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332690051105) (lf 1130525565817438282) (lf 53332690051105) (lf 53332690051105)) (lf 3178801)) (node (node (lf 1581217) (lf 9371954890327439704108) (lf 1581217) (lf 1581217)) (node (lf 48933703852101) (lf 137997836943368) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 972862188887408666) (lf 58830516477995) (lf 58830516477995)) (lf 3391851))) (node (node (node (lf 13490069641) (lf 16644137080) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416811) (lf 123159530176596) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 138001058578458) (lf 1744981) (lf 1744981)) (lf 206716307161176)) (node (node (lf 10403111059) (lf 12885426216) (lf 10403111059) (lf 10403111059)) (node (lf 20669825044) (lf 9371927884122838220872) (lf 20669825044) (lf 20669825044)) (node (lf 122610245001371) (lf 1130500274902138922) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 10805797013) (lf 9150404810258172526636) (lf 10805797013) (lf 10805797013)) (node (lf 9445602263833815416992) (lf 1144034160576118874) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214430691488) (lf 138004682096744) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3408193)) (node (node (lf 15235063971) (lf 126456051843126) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1130507969470382092) (lf 1663051) (lf 1663051)) (node (lf 13503584176538449985582) (lf 8781397866791225835556) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 112159514787880) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 8486457137089800208438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1103473178103300116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 101166210482214) (lf 1007667) (lf 1007667))) (node (node (lf 253969) (lf 116557561544788) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 139653412798566) (lf 4228259887) (lf 4228259887)) (node (lf 2023641) (lf 1130507970812559392) (lf 2023641) (lf 2023641)) (lf 2105565)) (node (node (lf 10256632915856606773254) (lf 1035937872303685672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 9150539935839179931724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 134703731900490) (lf 1843421) (lf 1843421)) (lf 3293463)) (node (node (lf 2080595991) (lf 7822320301741961707564) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 1130484879457419272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134155788370116) (lf 792708308187611144) (lf 134155788370116) (lf 134155788370116)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 1116987274916986924) (lf 2483101701) (lf 2483101701)) (node (lf 126456052433063) (lf 109964048269376) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695947) (lf 1130493676490096662) (lf 1695947) (lf 1695947)) (node (lf 2056371) (lf 104465953521726) (lf 2056371) (lf 2056371))) (node (node (lf 927837191354318986) (lf 1117019160754192486) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040452263) (lf 9150539929242110165056) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 101166076616740) (lf 16711885013) (lf 16711885013)) (lf 9445881521099733975230)) (node (node (lf 12416376969) (lf 116555346772008) (lf 12416376969) (lf 12416376969)) (node (lf 11732696719070564040734) (lf 9371981929517390020684) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862815) (lf 1130522266477199422) (lf 140202833862815) (lf 140202833862815)) (lf 3260711)) (node (node (lf 8191210140627843104918) (lf 8412670155297269645356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1103486371437723656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498665) (lf 909828289194442764) (lf 57731273498665) (lf 57731273498665)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 14228217940) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 13422641224) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107603027) (lf 137998776467478) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 122052770775120) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 1116987273641295912) (lf 11879456905) (lf 11879456905)) (node (lf 12953460881) (lf 8486421118188385828936) (lf 12953460881) (lf 12953460881)) (node (lf 52233044189211) (lf 101166210834470) (lf 52233044189211) (lf 52233044189211)) (lf 3252619)) (node (node (lf 972878684649324680) (lf 126450951569448) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 175926223028272) (lf 1035944469642133588) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332555800609) (lf 134705073340496) (lf 53332555800609) (lf 53332555800609)) (lf 3391797)) (node (node (lf 15101075617) (lf 1035922479409578028) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 1103464381473275916) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 828753601639006240) (lf 7315742821) (lf 7315742821)) (lf 3285391))) (node (node (node (lf 352267) (lf 1008911876090232839) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 139652204838996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076869) (lf 137999044706330) (lf 51133264076869) (lf 51133264076869)) (lf 9445854497302812229816)) (node (node (lf 1220629) (lf 14630469672) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 9371954905720602493000) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029609626) (lf 1130514568553513002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260685)) (node (node (lf 10805747853) (lf 112161729380396) (lf 10805747853) (lf 10805747853)) (node (lf 1614019) (lf 9150612004428334268512) (lf 1614019) (lf 1614019)) (node (lf 7181492323) (lf 6125057697579801018376) (lf 7181492323) (lf 7181492323)) (lf 3178821)) (node (node (lf 12013887651) (lf 8412580088802280210486) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 134699570298892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 792723701350400036) (lf 16040911023) (lf 16040911023)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 139646432772107) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 9150566945342316298294) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027460) (lf 1103486372243030036) (lf 120960038027460) (lf 120960038027460)) (node (lf 13651140118577370775602) (lf 1071957877524906022) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 647215) (lf 1008926172627337306) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 7822320312737077985344) (lf 7449468971) (lf 7449468971)) (node (lf 2023647) (lf 137999447359520) (lf 2023647) (lf 2023647)) (lf 1810621)) (node (node (lf 1302679) (lf 954875276826345512) (lf 1302679) (lf 1302679)) (node (lf 16711688377) (lf 981896876067078220) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 134704671424600) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 6375596055) (lf 9150485875051465343020) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1130488177992351752) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 7969849198544423469064) (lf 1892455) (lf 1892455)) (lf 3539285))) (node (node (node (lf 4630618117) (lf 12214255627) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 123158187999296) (lf 57727112241189) (lf 57727112241189)) (node (lf 1958095) (lf 1130496975025029142) (lf 1958095) (lf 1958095)) (node (lf 9224480056518695862450) (lf 111063023091786) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 1144050654123114616) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 9150566950839874437184) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843417) (lf 1103492970386636836) (lf 1843417) (lf 1843417)) (lf 2105599)) (node (node (lf 12416458901) (lf 1026940568519524392) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117039) (lf 8265123246295321624660) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612367) (lf 1130534361105285182) (lf 140202699612367) (lf 140202699612367)) (lf 3162411)) (node (node (lf 1297089471455674384) (lf 9371900847131911159852) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8412670172896167501956) (lf 1130514566271811592) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 7969903243938975268876) (lf 66527500738633) (lf 66527500738633)) (lf 3391845))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 119860458373196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586323) (lf 1103472078994309146) (lf 14698586323) (lf 14698586323)) (lf 2089207)) (node (node (lf 1543675923) (lf 918834384642424872) (lf 1543675923) (lf 1543675923)) (node (lf 417827) (lf 8412670170690432434248) (lf 417827) (lf 417827)) (node (lf 52232909840411) (lf 1130514568285077542) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 1270031589404983306) (lf 139646433312808) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691389089) (lf 9372062998708729348180) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517664) (lf 138004682096720) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522869)) (node (node (lf 123708011454609) (lf 1144008871808679980) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874249) (lf 1130491476795719692) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 972865487422292000) (lf 7315693613) (lf 7315693613)) (lf 3391859))) (node (node (node (lf 1400971) (lf 1008916274136809479) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 136354072559706) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200348022960848916) (lf 137999044902938) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1040507)) (node (node (lf 1220755) (lf 868392) (lf 1220755) (lf 1220755)) (node (lf 101717107957927) (lf 9371972920119112007752) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 134701583761450) (lf 6510321755) (lf 6510321755)) (lf 3244303)) (node (node (lf 14832279693) (lf 125355869110316) (lf 14832279693) (lf 14832279693)) (node (lf 1663171) (lf 1117015860944126048) (lf 1663171) (lf 1663171)) (node (lf 15504007363) (lf 738665111048454152) (lf 15504007363) (lf 15504007363)) (lf 3457353)) (node (node (lf 6778298403) (lf 8486403093894271664182) (lf 6778298403) (lf 6778298403)) (node (lf 120410282221763) (lf 1130525561656688652) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248936113) (lf 90166933454884) (lf 17248936113) (lf 17248936113)) (lf 3506557)))) (node (node (node (node (lf 1597579) (lf 11543085067) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 9150593966940080570422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960037978252) (lf 1103500665894404116) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007251) (lf 792726999885283370) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 1144034161448697946) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 7822338327135587500096) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 134700912672800) (lf 53332287332425) (lf 53332287332425)) (lf 14093884496544902529118)) (node (node (lf 12282224791) (lf 1035940071326973992) (lf 12282224791) (lf 12282224791)) (node (lf 1548461) (lf 8486511192379956658252) (lf 1548461) (lf 1548461)) (node (lf 12913153249393756454942) (lf 16443179112) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211553)) (node (node (lf 12819112095) (lf 8265060173910305767468) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342661) (lf 1130493675550572552) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911075) (lf 999873891047030792) (lf 16040911075) (lf 16040911075)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 1026920777309929483) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 136352327729216) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750395977) (lf 1103486372377247766) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 12348883024) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 900814488306286632) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 1008911876761583680) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622493385) (lf 1103503965503078436) (lf 123709622493385) (lf 123709622493385)) (lf 17249018081)) (node (node (lf 14564139157) (lf 1026943867054456872) (lf 14564139157) (lf 14564139157)) (node (lf 864796144030826654) (lf 8412724220483030745172) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9371954918371161129118) (lf 134703328591940) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309867)) (node (node (lf 15100813471) (lf 9371927868729675431980) (lf 15100813471) (lf 15100813471)) (node (lf 1892547) (lf 1130522262853320712) (lf 1892547) (lf 1892547)) (node (lf 61030211084331) (lf 101165136936982) (lf 61030211084331) (lf 61030211084331)) (lf 3539301))) (node (node (node (lf 9740205152082650513412) (lf 15436177510) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 95668988559498) (lf 13691076684) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728707) (lf 1103475377529241626) (lf 1728707) (lf 1728707)) (lf 2023607)) (node (node (lf 3422773267) (lf 1035927976698888232) (lf 3422773267) (lf 3422773267)) (node (lf 100067571941522) (lf 9371900862525073948744) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357895706) (lf 1130525563401519142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211529)) (node (node (lf 10671579283) (lf 7822239236948668891180) (lf 10671579283) (lf 10671579283)) (node (lf 9445602264933595545776) (lf 9371954915616207143002) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1013431976714764448) (lf 134705073422430) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244351)) (node (node (lf 2886000675) (lf 116560447045686) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 1130494775330652172) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833871) (lf 7231871364596804927524) (lf 61030076833871) (lf 61030076833871)) (lf 3424633))) (node (node (node (lf 81000834017446539126980612) (lf 954875280517398604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580123812) (lf 15033253984) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002018649834406036) (lf 1103473178908606496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056411)) (node (node (lf 1745045) (lf 981890277923356712) (lf 1745045) (lf 1745045)) (node (lf 135802102669479) (lf 1117002666804592712) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1103489672657010736) (lf 6510321741) (lf 6510321741)) (lf 3178773)) (node (node (lf 990895282853200012) (lf 139649520484396) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15235375299) (lf 9371981942711529554020) (lf 15235375299) (lf 15235375299)) (node (lf 59930430971941) (lf 6494001586253917896712) (lf 59930430971941) (lf 59930430971941)) (lf 3490125)) (node (node (lf 6778363941) (lf 8265060179407863906358) (lf 6778363941) (lf 6778363941)) (node (lf 981897982089117834) (lf 1103464382010146836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17181819056) (lf 1071946878650482724) (lf 17181819056) (lf 17181819056)) (lf 3408255))))) (node (node (node (node (node (lf 286731) (lf 327691) (lf 286731) (lf 286731)) (node (lf 125355869642914) (lf 8043735279319965663286) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 1130491477332590612) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 855785095410728998) (lf 974899) (lf 974899))) (node (node (lf 13758472325) (lf 1144026463994478603) (lf 13758472325) (lf 13758472325)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (node (lf 1777875) (lf 134702523744288) (lf 1777875) (lf 1777875)) (lf 2056413)) (node (node (lf 1252017190627065862) (lf 981894675969933352) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076653869361651925142) (lf 8412670172889455689804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810651) (lf 134702926594110) (lf 1810651) (lf 1810651)) (lf 3211543)) (node (node (lf 2214846487) (lf 864785693569187884) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 1103458883646619656) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568224772871192612) (lf 8781397851398063046664) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3293521))) (node (node (node (lf 1089541) (lf 1008900883859898412) (lf 1089541) (lf 1089541)) (node (lf 100067236438178) (lf 9371972910223507357750) (lf 100067236438178) (lf 100067236438178)) (node (lf 6375989323) (lf 1103469879702585366) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 972878686393663536) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 1117018061242564708) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 8043735284817523802176) (lf 12819226795) (lf 12819226795)) (node (lf 1549304248956297288) (lf 1130496975964553252) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 140203773386943)) (node (node (lf 10805764233) (lf 1008922871206674472) (lf 10805764233) (lf 10805764233)) (node (lf 69823350956063) (lf 9150611993433217990732) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114603743) (lf 1130514569895690302) (lf 17114603743) (lf 17114603743)) (lf 3162407)) (node (node (lf 12819095703) (lf 9371864818334892130348) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 1130500272620437512) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 792710507210866700) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 13422911560) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 123158724870216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12396644407632502259728) (lf 1130522263792844822) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 8781623064364780814404) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 1026915279751708712) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 9150620994035402981440) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885001) (lf 1130496976098770982) (lf 16711885001) (lf 16711885001)) (lf 3187075)) (node (node (lf 828750302433935496) (lf 1035953265466703912) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1144019320927797406) (lf 8486529211176512684116) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690018385) (lf 138002266128458) (lf 53332690018385) (lf 53332690018385)) (lf 3211569)) (node (node (lf 1843361) (lf 1026915280154820652) (lf 1843361) (lf 1843361)) (node (lf 57729796874309) (lf 1103512759717183496) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609034) (lf 6125057710773940551712) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441003))) (node (node (node (lf 109960827576452) (lf 17046683659) (lf 109960827576452) (lf 109960827576452)) (node (lf 24741897609229) (lf 125358553464916) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 1103486372645683226) (lf 48933972369429) (lf 48933972369429)) (lf 206716307046488)) (node (node (lf 12013723795) (lf 13422362664) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 8412724213885960978504) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 134702523826218) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 10805797005) (lf 9371765739143089799212) (lf 10805797005) (lf 10805797005)) (node (lf 1597507) (lf 9372063002007264231514) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 6051252706886319079432) (lf 1859683) (lf 1859683)) (lf 3440961)) (node (node (lf 11476983971) (lf 12214681654) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 1103489670241091596) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 765702103586127908) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 9150539923744552026166) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132458639373) (lf 1130494775867523092) (lf 51132458639373) (lf 51132458639373)) (node (lf 811091) (lf 972878685722574886) (lf 811091) (lf 811091))) (node (node (lf 385035) (lf 1117009265149542484) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 16643981418) (lf 7449485359) (lf 7449485359)) (node (lf 1777815) (lf 1103489671583268896) (lf 1777815) (lf 1777815)) (lf 2105533)) (node (node (lf 12282159251) (lf 109958276907048) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 9371900864724097204300) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 138002266783818) (lf 14832804045) (lf 14832804045)) (lf 3326231)) (node (node (lf 4228112411) (lf 8265042159511796252716) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943860034904068) (lf 1103464381204840456) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 134155788370084) (lf 855785093397463048) (lf 134155788370084) (lf 134155788370084)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 1144008871808172039) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 112163071557696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14966972619) (lf 1103473178237517846) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1071961177267748926) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 136348770959466) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 9371900858127027437632) (lf 16040583343) (lf 16040583343)) (node (lf 1777877) (lf 138001058660388) (lf 1777877) (lf 1777877)) (lf 9445881521099197104318)) (node (node (lf 14563860617) (lf 1117009263874179112) (lf 14563860617) (lf 14563860617)) (node (lf 106115691372719) (lf 1117004865827848268) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 1130525565012131902) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 1318945) (lf 8486457131592242069548) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1130507969201946632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 101164465651724) (lf 66527500755017) (lf 66527500755017)) (lf 3440993))) (node (node (node (lf 73735) (lf 14630469643) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 136352864600136) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933443) (lf 1130534358420930582) (lf 5704933443) (lf 5704933443)) (node (lf 2040055) (lf 999917871512141912) (lf 2040055) (lf 2040055))) (node (node (lf 11879587985) (lf 1144008871808172072) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 918844282260521032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133398278219) (lf 138001058676774) (lf 51133398278219) (lf 51133398278219)) (lf 3260675)) (node (node (lf 972878685320429704) (lf 1117019159478976552) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 175926223028256) (lf 9150621005030519259220) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332555735073) (lf 138003608223824) (lf 53332555735073) (lf 53332555735073)) (lf 3424565)) (node (node (lf 12953329809) (lf 9150620983040286703660) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 1130485979237498892) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 747685504442744864) (lf 7315742797) (lf 7315742797)) (lf 3309935))) (node (node (node (lf 614411) (lf 105560230330375) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 123159932829786) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 1130522264061280282) (lf 48933972254741) (lf 48933972254741)) (lf 1121531563521802424)) (node (node (lf 5704425491) (lf 15033172008) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578662) (lf 8486529204579442917448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 138000118448170) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326221)) (node (node (lf 12684894349) (lf 116559775957036) (lf 12684894349) (lf 12684894349)) (node (lf 13624713411) (lf 9371972933313251541088) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 15235113123) (lf 7822320307239519846454) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 137998105182220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718415) (lf 855785095276511268) (lf 17114718415) (lf 17114718415)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 139647305891880) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 9371927874227233570870) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713499443340) (lf 1130507970007253012) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023669) (lf 91266445082662) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 1035947770391609434) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 8043681241621995257920) (lf 4228243495) (lf 4228243495)) (node (lf 1826967) (lf 1103500666699710496) (lf 1826967) (lf 1826967)) (lf 1153058959936684220)) (node (node (lf 1499287) (lf 981896874993221672) (lf 1499287) (lf 1499287)) (node (lf 136352328261814) (lf 9150566957436944203852) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 118759604838488) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 6375858207) (lf 9371846803936382615596) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1103469878763061256) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 74773770665992) (lf 61029942616103) (lf 61029942616103)) (lf 3277145))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 125357211287616) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 972888582535184458) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 819749693805658152) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 9371927879724791709760) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885001) (lf 1130514568150859812) (lf 16711885001) (lf 16711885001)) (lf 17249067233)) (node (node (lf 14563942549) (lf 1035947767908483112) (lf 14563942549) (lf 14563942549)) (node (lf 140200686117023) (lf 981901274113589332) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612319) (lf 134703328395332) (lf 140202699612319) (lf 140202699612319)) (lf 3195179)) (node (node (lf 10625756967207516225552) (lf 8265123224305089069100) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646787) (lf 134699301863432) (lf 1646787) (lf 1646787)) (node (lf 66527500738601) (lf 828753600833699860) (lf 66527500738601) (lf 66527500738601)) (lf 3424613))) (node (node (node (lf 9740061023700435124228) (lf 15301640203) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783720904639398026) (lf 123158993305676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 1130493676758532122) (lf 14295916739) (lf 14295916739)) (lf 17114783927)) (node (node (lf 1812111379) (lf 954863182198259752) (lf 1812111379) (lf 1812111379)) (node (lf 417811) (lf 8486457146985404858440) (lf 417811) (lf 417811)) (node (lf 50033349713947) (lf 137999850012710) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 10404368998033136959498) (lf 1144050653250650152) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691323553) (lf 8486511200076538052698) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944727638820388896) (lf 1103503968992739416) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359031)) (node (node (lf 1335331) (lf 9372062976718496792620) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 1103472078054785036) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 999887085186564128) (lf 7315497005) (lf 7315497005)) (lf 3252619))) (node (node (node (lf 1663115) (lf 1008916277022687304) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 139652607492186) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429617172) (lf 1130534358689366042) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1007723)) (node (node (lf 14295408787) (lf 16643981352) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 1035937872572366920) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869909) (lf 138000118644778) (lf 6241869909) (lf 6241869909)) (lf 3260687)) (node (node (lf 846764701211852940) (lf 126455380754476) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1728707) (lf 1144037459111002208) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 8191093033839028895752) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 3020234789) (lf 9150485880549023481910) (lf 3020234789) (lf 3020234789)) (node (lf 8043708269824413548682) (lf 134699570495500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2097390) (lf 8191327236412815376420) (lf 2097390) (lf 2097390)) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 11543863340) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 9371954895824997842998) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 1130525562193559572) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 972878685991010346) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 123154631311456) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 8043699256020504772672) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 137999447556128) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544902529086)) (node (node (lf 10805764245) (lf 112157300195368) (lf 10805764245) (lf 10805764245)) (node (lf 1564735) (lf 1008918473831350348) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577569822) (lf 16845832296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244321)) (node (node (lf 14966595743) (lf 8412634126500250615852) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 1103473177297993736) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 1071931485487693832) (lf 15504007335) (lf 15504007335)) (lf 3440987))) (node (node (node (lf 11074084997) (lf 1026920779927552054) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 139650862661696) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750363153) (lf 1130507970141470742) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523817079) (lf 118759604682840) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 918828887084204072) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681310224) (lf 9150593972437638709312) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101272277) (lf 1130525563267301412) (lf 15101272277) (lf 15101272277)) (lf 17249018049)) (node (node (lf 12416458889) (lf 1035951066443415592) (lf 12416458889) (lf 12416458889)) (node (lf 1144019871287656622) (lf 8486511196778003169364) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 138002265931850) (lf 1843297) (lf 1843297)) (lf 3391789)) (node (node (lf 12953329823) (lf 8412724198492798189612) (lf 12953329823) (lf 12953329823)) (node (lf 1892559) (lf 1103503963624030216) (lf 1892559) (lf 1892559)) (node (lf 59930565173323) (lf 828753601236353050) (lf 59930565173323) (lf 59930565173323)) (lf 3457383))) (node (node (node (lf 9740205152083120300038) (lf 868363) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 136353133035596) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 1130496975293464602) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 10403094675) (lf 100062672109608) (lf 10403094675) (lf 10403094675)) (node (lf 20669939748) (lf 8412697192288196706376) (lf 20669939748) (lf 20669939748)) (node (lf 104576584816600607743361050) (lf 134701315325990) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227913)) (node (node (lf 14698143899) (lf 8264961094718503436332) (lf 14698143899) (lf 14698143899)) (node (lf 9445602264933595545760) (lf 1026940568922259546) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005191840) (lf 138003608305758) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277119)) (node (node (lf 11208532131) (lf 119858981978166) (lf 11208532131) (lf 11208532131)) (node (lf 14564270217) (lf 1130496974353940492) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324303) (lf 747687703466000420) (lf 69826438324303) (lf 69826438324303)) (lf 3449251))) (node (node (node (lf 11611021453) (lf 981896878281670732) (lf 11611021453) (lf 11611021453)) (node (lf 792728653582860428) (lf 136354475212896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9002984002601856041108) (lf 1130494776672829472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1007725)) (node (node (lf 14295408773) (lf 1026926274868150312) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 1144024264971468872) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 1130514568956166192) (lf 6241820749) (lf 6241820749)) (lf 3195157)) (node (node (lf 990895282450497676) (lf 7822284272944942678060) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1613893) (lf 1117018059967381604) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 828753600028393480) (lf 57731139018789) (lf 57731139018789)) (lf 3178833)) (node (node (lf 88255274378863047984037892) (lf 8412634131997808754742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 1130485979774369812) (lf 1679437) (lf 1679437)) (node (lf 2097328) (lf 828755801064947750) (lf 2097328) (lf 2097328)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p29427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40c33e8a731cf618ac0d28fdd1a5d39d631580df1dc6069409e8e749ec3040c68486190c52334418a8fe1151e16ec2db823b149a2a147b08bae9f8719ec19f8fe51fce068c7e183469fc319f45398e7b0c560c547f08a8e9fcf1a243438c6506aa05ea7f2cfa718ca3f8c7d28c609fa71a2434380a7013606647e982ce9fc719ec1a9833e9fc33f6c3ec87fb0ff23afc7efc5151fbb145c73a84b514f93f6e31f86629fb3159429e4fd780e619f40b186890d0e007c00980df1fa608127eac1c506c13f4e13d81809fa31fbc3ce4f49855e3d227e7c51509313f367ae87389f9717642fc47dd8fbe1f727e4c6f9012d3f1e6348f03187d3f167988f3a9f870abc1508f489f8330ec7dfcf0318c93ef63f7878c9f7709746754fb59f6a39ea7dccc5b18d218b43108c251f6f0c3417589e69f6b0c8c4f34fb180e63ec27d9c1a3068d3ec612d8259003e029c7714f0383423c0a7d7c02900562f940b58c169f5b1fec3fc8ebe8dff1bfc3f486dc9f57317c2e18c6a9ddb026c0658eec9ce739cc5ca4fa9886e14f27c4c4271f113e9e06f8f189f4319ec7d04fa585623e8e34285fe9f430d1c18783429f3f32440c38c409f3b3dec612818518513e6e0c18c83030a061c62f8f0318693e5608280db01aa300a2f0c0530dee1cb404b85e104412f7e3f3873497b33e545ec8bde9f3319f4366ce9d19d91b1e029828f012e1bd4366872b0de21b1c3a28f989e1f01d4153825904ba097c0eb8f0e9f3319ec78282e7067e0d2415f4f97817602d45c44f9584d6098c6534f938e3e3e463eb86de9f1f19f474e8bb49f1b01440834f8b8cfa10a47c4ce9d19a93d5e0288f569f0b034c06d8f849f0f030c04b4f859e32316a7c1c0a9068d3e0633e8e9c9eff02fc05d8b989efb3b3c3314f7b830e06346294bd984c22f627bcc74d05bd3c8e33d862d0c4206747918309068d3dde3f486e89e033c0415d4e678c2a1a0c73387d29eeb1b6475f4f73892e353a7b8c7e90e6d3d667ac872a9edf1bc43f386e69edb1bd404b4f6b83ae09727b4c1dd04353d9e00f825c9e0701cc7814f659d3a31aa7b1c0db1ead3d861ee858c9ebf015c00181049eb73d6c04b4f5d8fae1c227adc7091eb31f5c37a4f57812e1bd4366870902193d560c6819118913d4e035806d18bd3d463f387049e4301447904f4f80a200b405c8eff80ae025c77f86da9e9b0aac17b82269e971f3438b4f498d0a17f27a3c34903653c3e14580530cf6025c15c86f506921b3419f872b05ce0862393cf0f0e4d3d160c681049e871b1c38281069e831f9c3934f3f834605f279bc4d51e6d3cf63f487129e771a24140828500ea0a9c79cc1e104b93cde0ab80971e6b1c4c799c7e90de53cc60ce867b05423cbe1ab83429e5b1b1c38d81b49e3b036c0288f1c9ddb1a24342867b1dd93cae33d8343015a0d2420f8f298366025c793ceff0e353c9604d82ce9e4719ec0ce835506853c8606d8f1f812e3c7637a8f1b8d9a1c240834f1983463b8a78bc70b1e2b1f343964f13820a015c788c7051e1f1f9c36d4f0d8e3a3c2e3f486fe841f01d41074e8b80ee3a2a784c7fd0f8b1fbc3e246d38e5e025c36986f89e0719f4781420f854e0962103c207002a083a783c0731e053c160ee82189e0703940b142b985723c0604b87451dff1f9c3784efd8cfa109c77dce9d1a913be615085f89def3bbc6624ef5827205ea779c67b1de3026c04e83469ddf077c1134eed813a03341b283429dd718fc34f8ee99cb61982773c02304093b96322869f0db31fe436c87eb8fd61a0a771c67d1dc301cc0b14e5d8c7e397276fc62b0c420f04219849886831a142fb433f8682029c19f4edd8d6a17a43554edb8cba0c3c08b82d9060d1d6e31d83990a1e11ea36bc6d70eb507a60f481eb0c693abe18d85131d5d3b662398ed78f26199436ac6d50fc53b5608b83089da7020420e4ed186fe107275fc63f1d7d3b3e3ed8ecd8fde1d32765c6370d7619a2764c63706261aec3364ec783ca0092350c6470d413b163fd87568f5b154c3c687ef0f593b0e0e180fd02f53b0631d8453095e144407e847c9d7f19d43504ebd8ff21fec3a54e8d8a221a5a3a7c2e10d063a343a7478f8fbe1e3a3cdc7fb0f353aee06782ce9d7318dc3344eb7839a159275ac7df0e9d3ace1b08eb1859a0b140564579803e00842bc4eaf839202040be4e6b8c52186c7354ead86361a5a755c5530f5f1f743ef87ae9d5318e42c64ea78d6619aa752c64706460bba751c01300420eb2750c07503c20a9c12b4e9f86ea39da74ec077085a0dd41fe4e9b8e4e1f9c3a24e998c9e19ba74bc67b0d720c6434b4e958cb20f02749c7cd0e153a4605280249d1f1a0c3db8e8d8fbe1fc20f2c1e303ca18d2745c42f07f93a2632786689d0f17dc2ff82a31d0b10dc0564e838a161062740c6230c5e126273fc42108891e963f387a49cfb142c20e46718c6e19c273dc67b152139e606680669cef01dc21683f69ceb188424c4e73976a13545e04e718d060d343f687ef0ec939be289831d0d2d39b6315861d1cd70c6c28986969cd313e433c83e70b9e1364341879b1ccf1fec3f54e6585520962731c6630b0639863ed87b58fde1ed272fc50b0d2d3976331869f1cb71f6472cc7fb0ff1395e2dd84a30ccd3956321866488b3115c22c80249ca71994728c60705bd) (q (ReplayFast.packedGroup 6 0x40045e750138cfa109c74e8c40811f06640d180a7009e0bac7d78c8d0172015c36d86dd0fce1fa437887050dd2404c047828b052233ec6758fb12002097c03c8be4a027068c0c1804f2026305e60b80d5020d404e0d18199191a02e40d28d2f0306013c0b58be500d2025c2138f811a4d3f4e67d82eb186d3d1e0cc8f03030630b46148f471fa5404614881dd00da19ec37b872d012e08842ca85dd0be63bf46b0500f8cf60a847d9500d81b6063403682eb201705543fc8f5d0e293cce00780971e661b2239ec7a90e7932a66548ce51e7301d479c500985f23f8a803c2a30be53f360f08fcca00b0ff467f476f8fae1dba801c20704160784140500180e209d412c4f6f9ede025a7ffc04504ee07841024f35812e3cd40aa4ffb854617da7fbc0b9016231fc0b38bdc9fe3035c06a8c5b1e0630c27f6c0751fd13f9e7f583509faf03241674fcd80ea09cc12d4fc59f2606ca7d0c2f706c13d3616482809e93077c7a64ebf81b6300a73dc04f016201e402c8bd99f221baa3fcc0db02091e3625c81488e9b19ec399c1a3056b0a841a1424f80da093a129c0550c5a188447a84c504a23c0c5ec8ff11ff63f147e7830f056a1ccc18681a31fae094c11d8cc88e6723d42628fe71cf609445ec8ff11ff63f147f680551f9e0c3c15a8ff704161864314858d0c7e3c0c03982110e6616ec3a686650936052406f8025072229323a6c7db0fde1d343c6837f0cfa29cc52682df05ca0e7c30980ed14d2052427b849b08e11cce7ed82471cea1f8215ac243046e338464f82f71a660d2c51d425384a23fc42628ffb00aa2f647e28fcf1e0618b43108fd704a60c347a48fa084a72f647f888f5098a09447f38e7b1ff63f1434486871dc6037c0c0827701a601547e7830f1fda3f6c51d87e10fa21ccc12f8f0305ce013c10882f7048e02ec15a87f91852320c646806d032604147e682528ff33f6c3ec87fb0ff219cc1a58fc719d6397475f8187020a01b42158f5a9f8b3c0c03986890c5a18840cc81671f8a0c347f48281019e0a7c05682291ffb17ac1a04ff197b209440398ffd03323b8c0b3801f1fe13ff67f382511e0630b45ec8e7b00e6131417388f5009e0154344862d0c423fb47e78c7b0c7e02e40c38ffd061a08447f4828304fa05ac15881491816126c01580d50cca04143f087050fa21f9c39986db048e16ec02c4ffd8d12068c7d082a7054209f25eccfe704a2131447a80551ffa2f647e7830f1ffe0bdc0d18fa1194a0a8411b8ca89fff3c0c3168621061a25e47ff8ca9056e28ea7bcc7ef1ef13ffe3448687053e0b3c04d80c91fe73b8c06f818097b309447818fe71ffa3ec447a84c50c5a18840b38caf038a070c7ff830d12f22f647f98ca89fff3cc417b8ca9046e32927fec251098a3fdc1028ffb9e0618b4310801f03be3c641864ff9856e0d427fbc0730d121a1c33e8013009201140b1819903013fd62f585f69fe70a7c1674ff18d120a141418fef853a09727f6c4c504a201547e78313151d3f9e47a81fb03e21864314858f15093f6631486190b1d3f3e781862d0c42051c7d383069f2b168c2f94c03809e02e40c381b3020a1d5e7ae871e8e771f3439d42519f461d5c60184c50d0e19f431686210cf61a14128803d019a019c09c813b026604841838f9506623f3c63883b91fb13f3e310862b1f9d09461288b949f731e243b186ee98df1b6c3f38705021509461288757180604f4632425198de3fbc1284f958c4219ec31582a10686069c0d5849884a3094463a4f7b98ae1cd6064827b059d094602787571806131417388f5048208ec6328c5718b601240ef82fb05ee08146128c69026a097c13d82731ef6314c5e88c5f1ea602e4014829300b21b6c3f387050e6a041400482508eaf131417388f501da31941878fed025204fc0a18c25172a31bc028802b1fce31a47dc81931f2a1c143f386db0eae3184067829f059e3fbc02c80b117a209ec62b824118e93fbe1eb8c749fcf0bdc7988fe69fdb1a2434380ed02f53fae3ee87669fd3079c152825c9fcf316c11b8c609fcb0a7c1134fe18cc63f7e34187db0fde1fb27e1c1b31ec33c6c38f4e758fa21cca623c03b03011e7631584988eaf090c63a44c5898a3ed451d831f0f3a1d5c6128c470d121a14091811f06bd311e3ce8757184a13147da8a3b0d0e186431086850c56311c6388e7514fa122c23e8c6f18da29a42a8849f18a62a3c094866c9ceb1a2434381cd02f5311e33e8a731cf613147da8a3b0a2a145c53e81cd0d0e1a142b047579d823c0c3ce89e71cf6191c2628fb5147623d4343868514d21d5c1748fc1038a0c545478c470936127c2b28a7c988f311c33281450fb62e443f782331ef11d5e534879d13ce39ec32384c51f6a28ec16982f31f821d5c18a87fb151e1f6473a86648f3b279c73d86470cfa29cc2628fb514760c7c339862b02063d8418a8a8f1d8229a422684f71cea19943ed87ef0f3a3f7c26d4f618d121a1475bc1c506bd39d624d86870d0a127c75b8a7c8dab1b543c944c591ea3f0c7e38c691a12040c73a86870c321a1431584c51a5a11f45348f6114fa3f760e385649ec318643108685093e19a454744c58cfa218468481031fba058c00f8a731cf619ec2628a7d0a2e34bc29e84bb01560c5c1138f60898b13142618317151e29342dd8fe09fbb) (ReplayFast.packedGroup 6 0x41a5ffc21d05ce06ac05c80070306013c7f18c651a36036c5ff8caf183e3c6a5ffc00718ca01ac05c8183009e3f346748f1d0522025c2138f811a1d08760d580b9000e060c05480a7009e0c8475f8253043a318462b8fcd17fe317a78dc04f046600b402b4bdd845e001c5ee8f1b1d7e31a278dc18317ba3c6c11780b9052e301c11d8ebf000e31d278dcbdd000e08bc75f8c5a97bb08bc5ee88389ddf3e443a44bdd800e02e40c1804f05d631a406d8fc2845f0d241178bdd1071307e7a186da981f029c05081d703ba3eea5eec0070cf60b9c19f82eb18d2036c05c8183009e2f747b081b497bb06bc003867b05ce0cfc1758103035a2f742448d2c97bb15446944839800e060c0278c5b00d61b8e06d81551e361c52366c02900f1087605c8007030602a4053804f0cf608cc0ec8c070dc60a643d48c770e5e0872190c0b9046e0a2c603421d843a0ae62ca85f2845f0d240d780070d121a1c0be82b9064201ac3448687035e001c0be804f030608bc190c0b9000e060c0538321180e0a2c1488c612002317a190c007014e08dc1198f7b18c10ae60038183009e316c035822f81b6402a003c1830152029c050867d034606940cc8007107208bc15c8ff719a2337463f8f89202e331c7d8825d04be008c1fe8cd500de0c841a58cc9205240043e68bdd0dda01e2190cf891fee06cc60187211fe21f3460786ed02d601e45ee42b98152029c33d8fed05721b3477783208d9b19f4036806f0d990c867f681990346060c0278c1f19d6320c05c8f4f0642025a7a7cfed0152029c33d829b1f2a33e2662c293051233ea60fc1a3030602a4053804f0cf6307c190809705260a547ca8d34864308bc41c8183009e0c8437a4c1f83323592190c7d70e12042a15ccfed045e20e40cc81a50346060c04d80a7009e34bc64d8cf3017201b414982b9012e1bc437a87e70fae1b9c38d8709203a04141a4834b000603546818c1f059e05ac12f807917e90ae60d2867d064108be41c8007033206940d181830cfa0b9c1178cdd1a5e326c7f68cf300da0a4c6628cbf05723d3c190c321194b3a746a243218152029c33d84291f2a358215cc22f034a0b9c0038cdd198a32fc1208d5e845f001c0cc81a3030602a405380a1009e19f41178ff719a231fc77b8f89202e331c7d8825d04be008c0f083fd194a335403783210fd21ba403c8bdd200233241a5828d047a0ae2190c6f30e3a025c19081b2a02f001c7c48ef7034633447fb8183009e01b414980970de21f9c36d8ce100b20f5466b4f89805200ac5ee816b181d3bde33e8f88845f02a4053867b045e3bbe2158f951df9359605c8ca7817a3252117c2e7014e08bc6538eef0cfa3a7465b4ca7845e3fb417388390332068c0c180a9014e028433e822700460ff46488d2719da01b41498f4f0482351a117cfed05ce20e40a982530332068c0c1806f045e170c6758c83053633146538f4f048233da662c0a71ddd08be1738d65202e08bc2d182e7014e3bda117c0a9014e19ec11785f303be331280bc06f1fda20e40cc81a3030602a4053867b1f2a34d46508cf905263d3a6b2c0a7044e08b40ef85a3198a09046b248399e0606946249013034630fc0038c311fda30d41498199185202e40c1804f00da025c37c87a90f9e054c12980a9014e028433e9011189e170c62083fd004620e42ca8228a02302a40538f6b8cf63e52637c54b088d20e634d85e6811f02241414007833206940d18f03030602a4053804f0c5a188433d8211061a023c0038c29187e312405c8297202620e480b80970dea1f5c3958c6f046630b47e68c3503ba08842ca85f3189e1a6c4f54c6f814e028478282191ed630d241ccf030346001c61f8297033230a405c808f0c5a1884108830d009e1a243428361186e08dc1a588392031001e0cc8055000e31bc05c8f7f190931be003808f02a6094c0d281830152029c0278c6f046e08cc8088ca898df023c0c18c6f052e301a7d7c0a701423c1410c8f139ed6320a603c04f0dc61ea43978219001200147894007811e06940c180a70142013c8128c6f052e301c00386e30f521cbc78282191ebf3dac67946e3809e1b8c3868f5e980f40946378297011e06640c180a7009e02e40588bd502d640046038c8301aa3c1410fcf170209001e8128c6f052e023c0c180a9014e013c33d8faf0f9a1bdc3968219043e001c2ca80970be610ac77e4faf811e40a27accf59043d31be04781a30332060c0278faf191a02e46378056a04b029c0cc82330476407c047815304a606940c180a9009e4094808d0110f9a40a2816c67d13bd40ae74e8c90a0531c2c0c19027809e042a812ccc320473f3467b50218f9a1d7a63dcc831f9a31ea80fc0b9193d40760c181b297ff40443e687210365023e0d18bff05d6023c80dc23b1a653c9e04b8f27036d2ffe0cc81a31e06013c3448685185230fc05c829717fe0d847e982370696210c80ccf03033230a40d18c3f06960694624901303063d1e04b86f10fce1d1415f4bff9e0606946249013034630fc14b8199185202e40c180a9014e0284027867d202e025c37887e70dce2ffc5e7802900f60ffc1fd8c41080a310a5ffcf03034a312480981a3187e0a5c0cc8c290172060c02780a7202e025c37887e70e361b6c0b58bff0056015c1198f46a02f01b40348c35202b))) (q (q (ReplayFast.packedGroup 6 0x1c638806b0306013c33e80970de61fa439b82550b863292195c00718e201ac0c180a9014e0284027867d04ba008c0eb81e107fa32fc6a28233005a10a42de42ed845e04340cd81a70d1219f433d86850a3e0d8417685c10656177463f8cd119aa332434d86c68bbb029c36985dd046e08cc65446d38d0a1a240d3819b06c2029c050867d0cf6075c0ec8c0f04ba32a434d8c8319da1b1e1a584d5156d17762158183009e01ac04b86f50fae1cac37887e70e8a1a1434481a703360d8410c82e70da61a6c2ee86c71922135410e46d3814e02846758cfb04b21b3612f82ba8bbb1a6c363834b0bba0872363c06b085619f433d8ab70e92177626a8cfe8b831a14344810d034e066c1b0842b000e060c33d8c5b18d2314c630869b046e0d2c438874885db04340d3819b0a3e10ac003818300da0bb462d8c6918a6318411b834b0e91147e215822f000e19f428f825318b6170474e8faa8b83001c0c180a9014e0284027825d20023f3401181d717a2315c0348029046616f604b85e10de216543f386db17b9147e215822f0306013c035809705da0cac37b87cd0f4e1bc43f386e7021a069c05380a10b7a1a6c28f84d519da0964800825f0d9a2faa2dec06b014e028467582592002097c3668be48a3f060c28f432b8152029c050867d07ca0ff4011825d1f310bb6215822f0306013c03580970dee1f343af86f30fd21de4389810d034e19f474e806b0856060c1768d2709aa170c2ee42ed8cfa19cc33d869b14ee0cb454884d509a613342e085bd19aa0ba617682e91ccd08be086819b1ac90436109810d000e060c05380a1009e30946188c4900d60cac809822f186a09740f08c2d04661b1c62782990da6178405d80b1202a30da369c59718991b1e0868007184a084c62480a1015219f4053822f186a097401183fd1882135461881e1185a08cc809832b00d6060c02786870cf61a142f985950d8e178414b8c3f1e4630a462185610a9624ca2f0c6d3043508be08682131892404c618832b000e309403581830152029c027867b0522178462785f30b2a08bc10d872f0f521be404b86c7817a310a2f0c10d18620a441098c492026001c612806b0306029c027867d0cf63e0462084d50b862d9434d8c3f1e4630a405c80970de61fa438987790bbb0fbc0058156842704340d48c31042608be11d8c4c842704340d48c31035630fc0cf8c290c5a188418682131f6a08741958007184a01ac14b80b90306013c117872f0f521be404b83e91f023102117c2970cf6086419188f8842704340d48c310656001c612806b035630fc14b819f185202e40c180a9014e013c33e867b045e086c2ca85dd0be630dc6278e9d188210a404b86f10de61f9c3f486e70e6e084c61a85c304a917761958007184a01ac61480b90306013c344868505620d8451d86c7189e17743a4432b814e02840eb81dd04ba30d2117c1a9021a067c61480b9000e30940358c31035630fc14b8183009e1cbc3d486f9012e19f46218e9d08423102109c00703523094035819f185202e405380a104b2400412f86cd179d043610988390dbe043417581030c5a188418f830d11a2001c11d8c75047608cc11b82eb052e060c05480a7009e19ec035822f190a407c63d81dd13d60cac3ae875f0fae1f3439585e104420ae4650422f85d6067c1178ebe821b20e4086901b000e04346348213191a040c05388d50e5a1b7c0dd867d1d3a349c26a88fc8e930a6402780bb1e8d1b1e14580a9014e19ec2f9859504360afe74d82be821b029c081821311aa1cb436f8839000e3c8c6298bff021a1b1c1458291190a320c164820e8d8f001c629806b030602a405380a1009e19ec6448353190a02ec3638ca10be6165415f87490fae1cac10d8f691e251c6612e8c828d8f32142158f0f0d8e320a36fc2130206001c05386df11aa1c646348f2318a523560cf81ab19191c6636f88390426040c0538719047634cc7918c9e8e33029c08182130dbe1cb41a4883901520284343867d0c5a1884086830d11aa1c6414582911fa633ac12e900100462f941fe8d290832349c20284d5122d2f761e083c300b51c6660780db009e2f7410d872f0f523e0469384d50e312f7605480a70cf616542f98d350b2e34ca38cc06b03061c640ab47d58fde1f5430a48d5981e036c0c1804f11aa087c10c48d58152029c05086870cfa0a2c1488cfb19d60974800802317ca0ff469484191a4e101446a410d81b620e41098103014e013c343867d0cf63c8c19f82e7021a324426a8bdd05160a446428c8320022f5464a8419080a245a5eec04f01b6060c10f8fae821b060c05480a7014219f41fe802304ba0434641870b05223c54782472d9a5e3c8c64d46df9072084c08180070c5a188418f82eb061a1b7c5ee872d11a23afe11d8d5e8e5b0bac14b819f01b6060c027810d0e161f343968faf17ff08ec64f4bdd98e2067c62946df85d60c7c08180070a2a06b4117d02d0cf627ac28b81c113c1087633e867b205a0c8c53b42158cfa28ca109c22f17ba084c7d1821505ce3f8c6674215845e2f741098f851805084e0d580b9000e060c05480a1009e19f410e8bff1d7e1c7c39087d70f9a1b2c36f87090dee3c7402b8237042a084c6308d0300d6036c04b800f084e0d9c8024f1d8306013c00181069d7f02e480e4c1f81b6) (ReplayFast.packedGroup 6 0x17cc2b2807107763cc45f284191a66349c20283d510e5344e7988d2899f319f41fec07707f933ce3bf844699930d0c1a98d129953176c52d4c2d84ca307e21b834084370994003821b015e02ec05880bd1a021b8c5f7807108662ffc7c0831f0a2a18b43108d3f1ee6170466b830d05d61d144f385c31aa92ffe14f80ac8dc72fbc2698cee843719f474e821a89af0f24220421b831e0994035804f0436125c3718c408437099410d841f085210841f484d71942355226bc8610cfa19ec003841f0a7a0c7c316862117fe1d1426b8ce3092e3eda5ffc31f0d1218b43108685092e0c347da8a3b03a60d823a2c2a31949171602f829b9f2606da10dc21b0526063c132806b009e025c37986f50fd21f5c38987370e12171414d8497183e31022e2c21b052601ac0c7804f012e1bd43eb870904ca10cc3668ca104b61714266849718811b360278c1f09ad171633e82650cf6001c219853d0a7e086c149806b031e013c04b86f50fae1c2437987e90e6e1bc43f3877f0a2a096c0ee825507ce133473f85c19ee6310a26bc497189d13360c7806b09ad0cae027867b0be616545ff8d5285370a4c0c7806b0b860caa10dcf810b8a086c21284291a7d086e2e2829b031e0994035804f012e1bd43eb870904363fb424b85c0843717141328bdd195209940c7829b00d6013c04b86f50fae1c2410d825b809e125c60f8c30843701d414d804f012e1bd43eb87090de21f9c3a2831f092e1224664823704361b3412d421b8dea1f5c39586f10fce1b6c027802303ae078410d82190b2a0bac76f8c2d07861332664c04f1fa6042c61b4ca980ea0994003829d194b1a1c33e867b0d0a10cc29e80ad0912033c2b24bdd853601ac0c78cc7092e2f722e2c2650b8a35246528ca788423552652ccf900ea3fa4671831f05da063c035849709ae313a2e2c4370b8a32861568f6a980f0bac6034c7b851a0a5c66445c5800e17147d14bdd89ae30d22e2c67d0cf610dc29e818f00d61a1c34282a3092e12242b280cf015a01d46768cc719de30d414b842109af036c1758f5689a70a7480044d1800e19ec15084d306851336016805a85d300a403e42bf86b2343a132c3410cfa3a742668d4509a2135c035804f0ce6353c05e8421057e0a1c15182ad055e0aa46818cdd1a5e33cc11b81dd031e025c37986f50fd21f5c39b872b1e02095478282650b8a0ba215fc4cd1a9e02f4003804f0cf610d45ee8cf318f602440c78f55030a34bc64d834706863cc417383010692340c66e8237057d31ee33d85f30b2a13346a28421017a01ac0278f6b19ba357c14881dd17ff08ec2f04bdd800e1a2403a825904ba07844f5c0ad059601fc14242bf857e3c12269c3531a3513364f582af0ebe27ac15682a3050e133426984d5032201ac33e8bdd1d3a2ffa48bc917012d31363f3877f08852ffe02786731a7e33fc66a80bd0846077411b80970bc21bc437986f50fce1fa43eb87450e6e1cac15d8255043217442b682e897bb27ac15484d51f3127ae00386870cfa1a1421a89eb00ee2f724f5c67b086a27ac26a80070d0e1a146938d3f06863e8c7988eb10ac2324455bc54b10a527ae00386870cfa1a144f58293156e01dc2188bdd87f60ff4056836f083a03242ff4ab789aa0644035804f0cf634fc05e8423012e1bd43eb872b086a17cc2ca8f6b19aa351c11d8f6893d713540c8806b13d62adc7cc49eb99da01d47f4825d03ae07844f54ab780ea0aa412e80230cfa10c41fe49eb809e19ec69f8cd5196e10d405e8423052e08cc2f985950bc1245e37a8f9100b50fbe61f8c4107d60fba37dc6fb012d235662484d5188121c662784291881001e0038340907319f477d4007a022001a3afc67d1a5e3a7426a8d268ebb013c083474984a61cb67d58c7687df170c1f747198d121a1c0be45dd85ce089a2e0cc1f1869147e7c8878287d70a4c005800d02b60fac12a432b84aa00240aa422f9a5e06a461f42138de2025a086ccc5051a33aa003c10d033608bc63f80b9000e316c035832b0306013c1098cdd1dee025c37887e70efe338466b854b07aa111a117c32b0152029c33d822f0be61654086819b0426001c027851f18e2326c03580b90bba170436fc67d1a9e1b4e74e84211a89177628f82131d7d17060c180970dea1f5c39580a7014217847b48f5e8a3f0cac05480a70cf608bc2f98595021a066c00381830142013c33e851f0b82314c05c85dd0d8e097401181d707fa17840378c6a8d8f3d4c62f81dd0bc1177633e84271ec9170628f832b0152029c33d822f0be61654086819b0306013c33e806b0b82177465385e1084e40aa2eec0a70142075c0ee87188b8301ac28f832b0152029c33d822f0be616540c180a1009e19f405c8e9d0b82075c00481dd04ba3e642138f3682af1bcc3f4871302ad17062f084230b7b109c69f451f821a066c10980070476327c63a86870cfa1a142b08d531d3a152c6a384d514dd0cae053810d0336069c00386890d0e147c14b828b052233ac1958cfa8a3f029c086819b034e001c344868719a20a4c1468cc719920cae800817c845f04340d3822f05db0bb414c829b19a10bb667182971a6908be117821305da35840038c7700d6060c0278efd012e1bcc3f487130cfa056426a8efa85db08bc109867d05da3374195842919490cae1958cf303ba)) (q (ReplayFast.packedGroup 6 0x177669f80c11921170669480c11919094e0038b9901822ee2126c24d000e049c5d2424d800e2e940abc6890d0e04840bd400d801a0a4c1488cd0801b1cdc67540079f4a1de40ab824d0682001c4078073055619ec1a186850d120d1c17b8365039202b421b8301001a30dc0ca8d02849b203c0ab8779000e19ec155834705ce0d0c1a48f310ce6307c33e8073000e058c0698f03001a0934601819519350936614818b189100367c086cd02ae1de4003867b05560d1c17b8fed0b823e8c006800702ae19ec1a380551e623f3a006c157000e19ec1a1800d04a61c4c62f8289049a318421a8eb10592207a2e0c1570ef2001c33d82ab068e0bdc1a1804f0d1219f4342880f00e6058c06985dd06ca0724056841f0dc6025c036806f0b811b8e0ab80070cf60aac1a382e7009e1bd43eb8709020a055c003867b05560d1c17b800d1f81177633e8073000e058c069801f02ae19ec155834706020b9c1a183491fda013c79886730dc6027c20f806d1e56025c2ee8c28901f055c3bc80070cf60aac1a382f7001a31923a6c74d201e0d4c18447799f46055c00680070c5a188433d82a106860d1c1a98fbf0611177602786f50fae1c242ee81048e9310a465346c78d8e313a0abc1571f450436662810d19c919ce34486870cfa19ca389c00d0e911b8e61a8c031905055e0ab83408d8f170c61a4157801a001c34486870cfa0a8c38982a3001a001c34486870cfa10d4371843502ae0a8c00680070e8a32843638ca50da51b1e33d82a3086a17cc2ca81570d9a0034003804f0c5a18846528d531d6216f410a830d1e06316c63a829704761b1a3a2c6870cfa01cc038807717a210641768c6a8e6f0a5c66341578546003400386890d0e19f40ab871398d201cc0b180df086a177a0abc2a3001a001c34486870cfa10d40ab86e398da19ce039816301be177e33980ac82af10d4650800d04a61a1c33e8e9d02ae01cc0388c6b08320f9c42441578cfa1b3421a8e9d0cf60a8c2f985950bbe0a4c036800d000e013c3a280ad0b7a1b4c06780970de21f9c3bf86e319aa351c1ea81568dc71b34006825307ce39fc22183d51abe152c64f46cd801a02e405880bd192a2fbc0b38c6c8bbf003400386890d0e19f42ef8fed18be01cc0b180df086a2ffc339c0c9019e06022efc5df05460034003867d0cf610d42f98e9d0b2a354c7cc8cef18be331c67b806f084201cc14b83d5194a16f40ab45df816202f437145c1801a001c33e8c6b19da3d9c0b145bd8326065c6248f0318e1134604b8c4d0de1086e6768fcd196d003610d800d017602c405e84d10cfa34046aa86e314e6170c74e8d3e89a3003405e80b1017602bc0038d0117de0a8c038821d886a02b210ac21d04290fbe17589de801b3e8c1a08d1319420032176c40510fd096e28a86870d0a06bc2a585610cfa29ba006c0070c5a188433d800d05420d0c1a3835306120bb41f7849704b50fbe20f8d610da50bb600684d11a26003415080070cf60d0c798821b0d0e19f43428d610ac20bb463f8cdd0a96225475842ed9e620bb415080070cf60d0c1a9831f0436186433e86210ce61a141f78eb10cd62274407889904763972268c2a1000e19ec66443ef8b7a001c33d82a106860d241f784d08b7b001c33d82a106860d4c7988c8887df01ac0278299012e1bc43f3871b0a9606da195cf59012d0bb60c88185193505661488f04801b0034694800d0436001c33e862d0c4219ec0ac825b19863a7424b830d10e235547c582eb142e177c509425b8cfa3a742de8d4e82b3063c10d806b000e013c0ac8cc305da025c37a87d70e12096c0ac800d000e086c66182ed0a2a13342e04159831e01ac00683ef02b2001c1518d5319ae33bc14b81dd06550fbe006821b0cfa19ec21a8d4f185a3552006c00d07de1b3420f8425084234d441c46cd87de0034035804f183e34d41768c3e87df003410d800707de10942108cc310710fbe0c7800d043601ac003804f0d0e19f433d868517f214f466182ed012e1bcc37a87e90fae1c4c39b87790e121b3412d8e9d092e122426683ef0aca2f740678ce180ea0a7405643fb80ee0fea661c67d054621446524bf988660036035867d1a261b4c0068d2f19a2064474e8341000e19ec15185f31aa616546998ceb07aa0a440ab46d38cfa108c369400d9a2600340acc2ed00d6063c0278158801b086c003867d0cf60a8c2f98e9d0b2a354c0068bf919c20f541dd8a4497f3063c10d806b000e013c33e8297012e1bcc3f4877902ae0f546a383ed080a2fe442880c90159055e02780970de21f9c3bf8443000a08ec1198d471abe347c661840518de2fe464f83590e69001602780970de21f9c36d805b000a1782006c18f00d6013c005800d198e055c14980969aa701d412c83eb859602b20abc21b00d6055a006c00d031e01ac0278297012e1784379823b04661fa46a38cc30e261cdc1f590229a2710d41a04159812e1bcc3f48713031e086c0358158985b1a6c53b426597ca134c675421b9f46354c33e82650cf6001c616853d0436344c34386851ac93a6e056807102f9359624485649aa7354c1a04d618cfa19ec29e86870c5a188434282a11e620d0c1a3856506a6122c1844c3f892e30fc06d818d1e3d354e132821b185a3e8c69ac67d0cf6001c29e86870d0a0a8c74e8489194a) (ReplayFast.packedGroup 6 0x58c00f8fef03760024781862d0c420c34003800d04a61b8c5d742538cfa01cc0cc816301a6033c0b38153098a3c0c2e084cd07de10a4343841904a633b46a48c411a7e2fac0368193020a109405b8f5a87df19f4039816301a6054c7818687054602b420c841f086e16f43668ced188234fc5f5806d07dd13362668c3a8deb001c5d545c1827e001c3438ba1176a2e4417584d388321b32004c1bb0012349c0038baf0d121a1c2e084d3030204e468445c180de32340a98fc7030e3c0c214800d1a52170421080970dea1f5c3848d09030e001c5d78139182d1be667485c31a45002600483408cd300f43448687188d094e36386cd05d6331c2e18ce2801306ec781862d0c420c3412986890d0e00242698419030204e4687829d987613343664009854606ec781862d0c420c3412980cd0d121a14004829d06be0b3c141816b0076052c2c6c4b900cd13361758cce853b094c30c86210d0a051414e82bf8cd20c5a14ec253019a01cc343829d0076019c15cc2c901160f7420a429d8d0e094c09c8689030100260dd8f030c5a18841868253019a0a8c006800900da054c26286890d0a00fc73c83c3053a0d7c167873504be343c266821508520fa41f38c3b0326025c15c86f100061f9c15f877f08862fba14ec2530c421a140a2829d1d720c5a214c05100a630c215cc0970de21bd43f387d70efe1c24221810505d6335a14ec03f1cf2186431483dd0592163410340099e0633b46638c831f3630d4677806f00a60bac21080c1012e1bd43eb87090e560414029867b01a60024771822101520ae2129c153098a3c0c03980070cfa19ec5d08bb517322e44029829700de062417581d7179210a42e18ba51f623f34269829d04ba097c5ce8b89003e02cc01982bf1dc60f9c0d28a170d362f020ebc06f00a6001c1518bb904a6108404b86f50fae1cac37c822103ae077412e8ba48df30a8c33d8595086a17ca371c13f1a111b7e0cd80ac8da7077c10545dd821e03aa266c4cd192a02dc5ea44cd818202cc5f742ed8d121a1c77a4265812e1bdc3e687a70a3906ee1a081bb04b710d4650425980ea3992128c2a90be5093637b8096837706ec7d1422f88423e1a10fc421012e030c0608c848377093405080a7030606ec6348c6b18b601bc0298297043e1b8c63b8fcd09a609642148c5717a2097c019822f057e02dc636422f880a31b210fcc5b052e014c635806f030602a405380a10cf617cc63a8c6d0b2a10841178fcd09a6097462b8bd103ae08d410f422f98d631b421080a7015219ec2f9859500de316c0c1822f018206e4629422f98be077414b8053000e2e5404b86f518ca1f5c395812d04420bac612421f816e17820ddc341037633446938007175e093404d80a701421a1c30c86291a5234cc10f824b1f9a134c12e82651962163c20c8015080a08d4033891b07ba15fc692421f8376349c6948421049a029c054867b0be616546998cd1181e014c0038baf00d6060c006821f033e17042f08235196200fc1dd8e78843f087c12681ad837206b210fc1bb1a520934081819b035208bc646875f04b5086e029900c83770d04035824d030602a4053862d0c4219ec2f98595037633546a38053052e09441868c4105d6087c10d823511a1087e17580db052e014c0ee821e84a334fc0c1819b035232442ee8d450da6025c37887e70efe31bc1e8848f1a8506ee12680a701421a24343862d0c421c4c18681bb1f9a134c12c82c9042a09440cf817c84a3135405380a90cf617cc2ca806b030632fc1768bf504a21b7c66e8d4f1abe08d40288297016e0caa0ddc62d0c421c4c186824d00d6060c00681bb033e1c6426686f91862335c63f805101b610840608f348df3067c05380a90cf617cc04d80070df20bac5c8803b0776019a37cc1dd00a6029c054867b0be616540c186870cfa1b344f389df044210541f4872f008e1ea437c809704a60f7473c44cd833e33bc6418cc7186a108406084cc8e5b130c2b241bb8c5a1884389830d049a001c31581ad03760854739814109311c4e08a824c8d9b19f44f389df07ce276a339c4d302f909361a0824d086a0a746a943ef816e3d5a176c687083219f446a8c43179e101452a42bf9ede01f2126c24d0681087e10f822084a3135446a82eb19b909363168621049a0c34003868705460afc1288c6918d62e5462d8c2518da03341758435015a01c43398744857f0a8c3168621049a0c34343867d0cf61a1421a85f305da329429e807109120eec20c8565057e349c6948d3317ca34b420283d110e50afe33e867b106e21a4428886110920c8c1f382bf10890bb6151862d0c420c34343867d07de0334056807108321b34693875f1a520bb45f246cd8cfa20dc4288861109223541f382eb19a90fbe3168621061a001c33e8ba117222ebc73983ee8ce710641f3883a849b093433986cd024e055c36646e38e5a0942366c0070cfa2ed45e485c314e6125c7394673854619cc0678435015a125c09380070cfa39cc42846738546001c34386850ce609446358b9518da314c0668435015a125c03887450ac231c420c83e70a962202339c435092e19cc0038bc1025a346a339c6850d0e125c2b082a3000e19cc73984d5019a34fc6488ab7015919ce3428687092e158415180070cfa214453780ad091e03345de85471771)))) (q (q (q (ReplayFast.packedGroup 6 0x1ece01880788f630e6c75446a3855e1a8c1a147ab8d4e0abc1a247a99d1e161a3d3c39b1cd63aa23d1c1591e2e1aa23cecf510ea91e661b683b08f2f04e40bb47939eba3e323c5c6830e820d3a1b9c37306e218d23c4c0571e221aa23bec6b70caa149c2e2477b8db61de67a88f8c8eef11341c184708eeb3ddc03c430b8cba0c32181c3030c4e0c2a3b9c02900f1087e027821e8bc3014c2f0432b80a60caa26bc0bd09ad1dae2118c6e8ed319d47ba476380d239ea3b0c6751cb91d7e31b8e888ebb18dc74c400d830e00323aac1870eb90c860c3832085d301a41744007800e39ca3a6c04904091d2633a8eea8d4319d4350405b809e016a02bc04f00ad0176027805c80b3013c02c405f809e017a2e5c6770b95172633b85c88b8f19dc2e344dd8cf2137226cc67909b1055603581548433014c10c407d80d201f20adc06b02b501e603480788443014c110410980a20422085c05102150416028810487db01bc1f6407b80d201ea12ac06d04a91a7633a869c89bf19e426f44db8cf2136a34fc6750d3d075e31b81d68e8b1f7c3db46cb8fde1b2a39fc7ef0e7d1abe3eb86ae8e031f5c38042138fce084a3a1c7e70eed1d063b587688e771dac3aa47378ed61d0a397c7b30f611cae3d987a28e4b1ecc3c947218f661df238cc7d10f911c5e3e887be8e271f443bd47118fa21dd2385c7d10f7118563fd86148e131fec3e147058ec61eaa37cc7630f311bde3b187888de71d8c3b946f18f521f3a228c7cd08a11ba63e687a68dc71f343cb46d18f9a1c82356c7e90d591b3e3f487248d071fdc34146cd8fea1a0a365c7ed0d051b263f986828d8f1fc434146158fa61852228c78b08a1003e368800e8d631b3c00746af8d96003a356c6c9001d08be05c804f045d1aae153825c82b3014c0ac46a981b601447a246738a223b0a337c67b1db919b631b8ea687ef01dc1fb408b80e2022a2c7c6390b1d0fe603b83f884bb01d412e425780ea095a335c67b0d6119a633d86ae8c3319ec35545c58cf61aa22e0c67b0d5911f631d847c89d719f427544ed8cfa13b2277c67d09dd13a633e84e88b2718e42c945918c721642241c63b090511fe31d847e88f718ec23d44818c7612022dec6370cd513c631b866e89a718dc33644cd8cfa13c204bc3e5012d12de0038f8e885300fc73c43ef800e2ef21f4c00717690f860038bb286c7001c5d3435b800e2e92176c00717410bae0038b9c857f001c5c842b9800e2e3214ec0071729096e0038bae84a71adc34b422f9f8a015a10fc55107a6171210ac7d10e8105e636085fe82ef05e434a817683af12dc74441b3831e075c3ab81b283af063c02982eb0ff106ee29e845b09dd058e39d871682af1ea43b0410d86c61a3c1ad4097801218b431080971e061d3204bc009012e3f8c37a810d00763bcc033803b00120a8433d834701420cfc77986870571025e0b180970012188431683091e62055a0b1c6f5012f002479886890d0e3bd404b410d80123cc438c409785ce025c00482a10cf60d4c1a181ab1e62001c5d08e730e32001c33e89390e6a2e7411a8bc4812f002479886890d0e19cc04b41078fce1c4204bc009054219ec1a983431e6240247ce80a1012e002479882ec812f001c5d08ba50522170c0eb8bc88013025c6878009012e3422004c1bb1e06025c004819902a618b43108307098a041c7f6867d00e6058c00f8227055a1be2083c1bb0c5a18847818097060e00240b38687099a134a004c0971a1206ec00480970dea0434334862d0c423c0c183868900e61a1c14e8fed042a3b8c053809b034a089c0ef827d0116060409d8106842b19a4781801f01be089c0a5809d0b1904360dd8669012e3c0c34382150136019c10f816b021a052a10fc687083108560dd8669012e3c0c03986890d0e19f40b180df0302052c0628067021b0f8420a4097801206ec0038097027e2ed45d7806f02ca059c7818007174e2e447cb8b89171a0a3402881930062043403c86e90fd21bcc1178bb8821b001c12f82631f622e9204bc007042a025c5d781451a5a06ec0a98fc7191a002467d8d27030e01447f6810d043d025e00481bb000e025c5da8cff192204e405f834b1e06310460c80d500a232447cf8fc2812f002410a8fed0d0a1a241b081bb057e04e40a28097034a041e3108f030f39025e0dd80090d0a1a241b08fed021a0afc129819300a201cc343867d02c6060406980c504b6025c083425b883e02b41568748812f1c2c3e686f7012d094e03780091fda0434342868906c206ec7818c29186e0d2c1f4825304b621c21f4cfed10de096c36342bf9e06001c5d38f7f17222e640c9834b057e2e3406a80071e062e440288fc2857f001c5d28ba70d1205ac5c4828104c625a210ac00903763c0c0a98007042a3f1c5d78d2719f605146968c8d19a20a2c0c38429043f34a405f806f045e154479686f0842b06ec78184290012001c10a8bb519aa33fc7cf8c91188204e417580bf0696306400681450e0a350c3f3871b036e154469f421583760024781862d0c420c34342868906c208540a28619057d025e037821f012e340405f8c9484a73c0c6148c37031202fc1294215842a054c26283e900de31ec7818429000e2e9c7bf8b911732064c129c34b1e51003606a810480131a142fb825b037601cc33e80090332) (ReplayFast.packedGroup 6 0xe142da85809d4f06746614e9b8b8e3c2434e4e998c7e198274bc56f1d5131d62c78ea9009a31d2744c4f50a2e1362742c31d01120a026afc3910742009241bcd1f0629207e3638eb505bd0c5618a8865106e357c40f4e7f80ee01c4441466f8ca619ba269c6c30bf10c5618a84d29cf7193c2de4e7980ee01cc6d8c50709d935862858d549a9f1c9423848838a261062413c5d71105209625c8498903314046a74315862a21946b08d1f1031208e170873b0fca199240cc8190c860c6c60b8db1104e208c27d849f0cca1f6c7de81c500e201cc0be81770a0e03b46a288249ce7173c4154e6580e2004403a801b04160a0a730c5831cbb1c2c3a84d1f8632347a70fc2d305c1358618a8865106e357e404831b182e214c6b08db10fb6357c4264db180e201cc28880fd02fd305e18d807100e6305a6afcfbd0636357c27d849f0d9601c403986790c16214423985071acb03b40bf4d618c86395c33188470b620eec42e4d5f8ba22182632c50918c922962d885b71149355603b80710831354e2b585829a9f01dc039852309d935262548564982f14340e6817c8d9b13ec24f86cd0d8e1c9460b48838ba2220a6a3c3e70b8d351622684729a6b01dc03985031a69350e23982e11a7f1cec3ca4d3588aa13ba699c0111a5f006c1024d2d8d721702694c31900e2004403a801b1d2e2e665cc82829a4f1b2438585809a4b0a0c691c0110036082a44fc89f0cc5347e03880751e992f6603b807308b614c4266489f8dae1f92446c5270abd211603b80731077116c2774671805201645ec82e88817220424f887c854b223424f889e84d301c4039883b04d2048c08f82a510ca19c4346868f02f90a96134811f01da3b04426883700e201cc32182a502fa13cc283850d10a2214c226849f1db10a960508269106e190c16980ed1d82213408180a306360b8419e88450e961cec76287e505e23954191849f054909a641d8ec1109a20dc038807500e605dc09481c710a613ec205868f063a207c3388865093e39546d88e1f1a2e1f6c13486ca881701c4039817f0d1a144c283884910a219e4205867110c9102e27d807700e2127c72a8db11c6e1f6c20586ca907701c40398125025605da35fcc6f08e1134e32784bb0d7e134a152c853107621a20f3c2a503ce08a268dc3cf048215fc4854d139e220412687c29f19f53426023808a9a0724a448a83851209340633a85d10bb63b9267fc1ed03de18d267dc1df045133de0678359059d33be1fc83fd0a0a2fe2676c2431c2533ae0678ce9833a02b2672c0cf033e02b2671cfad0fb13376730866299af0edc01245878ad6161a66acfdf1ca93346014840500f50fb626a83ec99930a8419e4cc785420b3a662c51f08851f267bb807a8bcb00dc3e445c38b861792661c075054e02b2380c70101e51bfe1e6846f0dfe016265fc0e91dc214c419f46ff8dfe03ca3bac7750db932de0288f1e8f2706343c9871502a932c60268024990b10b46424ca7895212c41d64ca58192022a650ceb50ecd327e28980890301326e1508346992b15a42c14c918d7e1a5a646c50908f53226754837f08e131ee31b8c7a990b0dd41e04c838e8a1f1a63fc08905090ed6308858687570eac00b83b498f71aec34b4c77808e104c63ac36f075931c6169873b05bd31be39286cc98db145c27a855498d7140c22a847c978b17345e24c699f7a1ed42c0860f08e1319622984a908f9318622a848098bf19741834c5b873e315e229847e98a7067c7434c4f8d821592626c2d306460bc2624c6c90e3217221b8c62f0b1e3aa402683710759310e229847c988304447404c3f8d821a5a61dc65d022e0c1a61bc65d022e12bc24c4c35873e3aa2618c573004930b634785f69853114c288847a89bb145c26e4c258c7e199260fc2a7068530663ed8664982f1f7423986050cc9303e2b985710049300e24f8ed108e12fe622d84ea87d70b0c1f54bf597ea17125dcc4f717712fd62f885ef037a15825f7c5f10159072e7f5834e837b072c0de80ac97d703f423e4be58caa17025eec13d02f52f5634186010cc92f467ef8660898313047654bcf85522f260f08256978b01bc0368bbc97833f7c332479f8f3e1f743324bbd8ad617225dcc44d09bd2ed61538fb28cd719543354bb380e2031c0564baf802608125d5c5131d5e0c6c74d4ba787f60ff41b78e7c974b01241054ba1806201440598079001a2e767a886e6973318e41054b958a1a06025c8c52f08b613a25c6c6550c31158e261855d8ac61a342ae4b898c6a0794012857104192ade22d85010a4213a2509c0b7006a103403e45a18b3a168431a49698a4e156a1bcc37906ef0ddc31a49398a16105246ac45308f521c62f785c48e4f0a840678357059d08660ec8f1b0e4e0862437c423042520ee32a86b70a4e170241cc0290792103402c880f97b201ea3fdc3d300b21b9437b84468ff313d436347f785460b3a268c42509a11fd60c781548fe706ac3f4475b8956114c3ad47f1863a0a0a3f7c1b500f63ddc38e47ed86e60ec23f4c2af1d091f9e38086ea8fbf103403d47d79ea21eda3e9c55103691e7602f879d0db51f461b683ac8f9f1b440da47578a9206d43ab8f8c8f9b0abc2fc47c988de03ca3e1c68f0bfd1efe3df833c8ef71dec02f47bf855e17123dcc6550b891ede0c680db1f19)) (q (ReplayFast.packedGroup 6 0x286285cc5d1130542de21885f6a16b142c2ad50b383ee24a2858c1fb119d3f9600a8fe4a15f027c16785faa15b126c7b050ab85a6192430a4c318b26163c1d38c30a12b176484a50a99cba0b927fdcffb0bfd401e80385fe8ebf12ec3af50a78c623aa2852c1fd1e6f3cdc72a50a388b6428632e81170931427e32e8117104942760d78350a13716d476f464b8c96171238cc5d90e31425e7d19096a13317642fb50858c82421284bcc7107f1425615885faa127127c5e0509183fa423e16982de9ed73dac341508d8d7617da845c1fd05c9421e2e6908a9f47008c00b8fa298e302ac04f9086964b15b42ed85c6938f31c434149a3938e17542e989a2938f271c2eb8b24a11717442e7899ea11318942755087859e421a7d1c37d06de3e8a6a1c49f08e52a862e785cd154111ce6a184729d9f3b3c3305087886217f2842c5a90cc5420e3a9873b0e4a1a0c30584749eb33d6423a508186ea10b41fc5053889a414a83fc6770ad6173474785829e6f0b4c79b507d8cee15ac2e68718a0f715bc32c8634a0ef19ec83b49478b7616bc4a35079a09e199283bc6550c6941d601083fca0e705942af4be58d6a2f920e5c323039535967708d64a0e3068c1a14c03893e300c333506f85a60b8a836c39b1e852ef62e68bbca0d7184c16f50698c8e0c8c34f50678c86198a832c1b90159300e28987db1f7a300a831c6c10bed418635c85c4a0a719dc2b686410faa414a82fc3fd20bb0df41b78ea883df07bc0f0858e8f3f18fc24f879f1d11416e24f84a115d541661cd8e9688e719943ed8ecd1f7a11ca82bc37f0b21415679b8666a05719d481550538fb6198a806c63f201a1f1a828c7db0ccd3d4e36586c70fb63ad47a9866298df31bc23a504f9e9a1f6a744c44d1d11413622f86349a7f34fc23a504b8c5e1772824c11b08be03aa823c5171ec9411600b820aa0871b042b050418c2e1a5a81fc49f08ed40f61638284992318dc64847af8f5e199a81dc3eb050940e667186648b9715b42ed85ca8dab1b542385037809a10721cec39d083940d639d82e08397072c72a50339d6a0b82818c199015940be16484d2a05b0e9c20e502b8d961f6c7ed50298cea1b2c3ed8e98a04b127424f8af2a0471f6c330501f88ee34fe69f82e4a03b0aa42fc4d5794f6176c5404c999aae151c2a88c98989319dc2e68c4888e73d642394c498ad6312280dc6750c7e2f027efcfdf0ccd355e64b854b1aad406618b8d149df7143477d475783161d5a10fc0bd043d3fa605e8fe8a02f02cc2f04ec388b63b0a80ac0b9036932fe0d58cbe8fd301c43f44f7380663dca7c0c0531f013b7e2e68ede8fbf02dc3ef4ceb854233aa446c6b711191e4e06d879289bb13d426e4839816e20e2809c293049d1dae060876a8ec700a43b14fc7834a3f1a7a1c5131e85161e2e68586a0230c8c35047ab83561eaa006c05100190ba605882e8a0131ae48044f618d663d82739c5d71ce53bae35a8eea9e0700ec781500f89562352806c7dd0cc5402e0e68ed8a0130ccc78441f98b5a07e42ea8c94a00b0a7c116500183be08aa7fbc6330611088621b81ab0d4e14f20eec1dd04413fc6067855c9fdf197424b830892070e241c389028eeb00a43ba47e9818a1fa27f4c3d30aa2111a7f1c45509d53f4e31a83731f9f15dc0124ee98c7e3ba434e477581621dd402b4fc7885e139429e4fc58a1a0c7461f4fc3838a0c6c35c835e9f830a7c1144fbf8ba61602733c2d31ccd3eee2e98e629f6f144c0c04fb58a2212027d9c4f7089a11c27d7c3530bfd3e7627b844d1f393eb634e8e5b0cc9178601887ee83b307642f04fab81da31927ccc1871f313e8e10285909f3f144c20d4f9d9f7a11c27cdc0ed02ed3e6605f8cb69f2f1ad434b4f9587fe0eb27c7c1871f1703547c64f89831606d27c3cc6b07593dd62888f749f0b141420c4f8180da07743564f7b806202cc03d47e7806202cc3f34f7588a612027b9c26b00f93dbe3f086668df71bec37b84449ed71cec1724f698cc63b3c1704f679cba162210cc23304313d966718fda8bc308c42f04c8d88a632327b0c64b1d713d7e0c381b6812f025c1f44f5b89ee35127acc61305c13d5628788d49ea7181c17046bd8fb63ef423b44b38c9e12cc35e8eb88dab1b543304f4f8ad617342c14d8d8ade163a603cd8d1b090a5e14b8c069e9b3b341724f478c721a5a7a2c63f0d393d0e044841c9e4306347904f379ef21f6a79ac1fd0baa1622798c6c31d591f9e03d87e701e53cb627d85549e570ffc1d94eef9cba0b7a15dceef05753ca625d8ecb8c9e3b2a400c741100136361188d8c993f0c7464f4d6f847235ba791c6b303ad377e28386969aeb377c11d8d748cdb192c3364de9846e08cc6f44d978466365a5ccc6931731178614585e09e3f03a4070817a9e3b141c0c04f179d220f0278ac43507813c4e35a88709e23027c04e86a70be53c3e1b783f69e13195c30c422185220882782c50507e62e42781c0c500cd3c0677a86349dfb12c42ad4efb863a05f45ca8ef781be3b8277ac43106fa0fe2779c5270d6e12a42ad47198d921c642e347a18e321e82775c5e90ca61712772c65d0c693afe2e98ebe9dc718441714edf870e3b762b585809d87045c32e88251d85350e30286071a853b6628685609a5b195c1998d2c9d87116c64284e89d7f) (ReplayFast.packedGroup 6 0x9407c847ca3331274527518595ae2e0e250849f148d2ad63c88ab5157d2d8e5b18957160216cc5c14b6395ae1e547d9893b0b622d8a35ec6650d7a2b5a88dd199230a446a8d1d0a108ba0f02185c2210a7a06a41854113822605228ced19d14d5468683489e1233f145c4ef519d94be0e0c527519b8cba3b5288cc08911052ab608b8302953744645074a99893e277254aca9515362ab424e8abe952b2a54250849f153146665808b55093a2de28c2c4a1093e2bb2863d0c71d312ad655a9184a32f28c474c87db1f7a3ecc5194d899c0237a46c45195864627a23d6ca6b14ea297c53f87ad149d2ad655a8517157d464e51984f9145d285650a8a03141e27dc3d68a1ca18f431c3ed8fbd13ba3ecc4ef519181c2038c31a518f8386019a832c1c320c946068c08e01047636228c6cee102ed462e28384e8a3130b4c4f05187945a28cc51787ad14613af675e9068a30b2a9455a8aad0f5a2a6a721c43d1c8530fe2868c3ea307118c27551818472090c6bf4e4387061274721517f97be1c6a86dc07f0501431e19187489d17431c86d43f19d062e9c1f88e8aa2fb0e1c747517b8cb2169a8bcc56b1d7d43fe0fe90fea2ef092c1f285c8868b027404d8344a2eb15ac2e349fb89ee13fc4fd5173838e2ce28b8c4f9178145be1508344a2db19d433b8b52a2d70c8c1a64ad187122b428b4c5271dd5459e25a8968967312c462749698d6e25a258bcb1709ee13e45864b17967213fc58b4ad1870e2b42334c52b0cd12fd635b850d17e945963618360a1931b2c86451638d863ac41b250fba1f6160a7e7c6590c6a15d62ba8fcea2c30e6420a515f8dee1c8a81cc63f20713dbe7b78582924b13ec492515d8baa17344e9515b9f721102828c49f09f62c7c36586b30afe41428acc1fd163d455e35a85e90bed455635a86189edf1c2c7b74f098d6a3c228a9c5a90b6e24fa3eac6430fa926c62ea85cd1361441e2f88eb1220e02b2256c0ed0959454635d9144a17b42f45a2514f810e3eda858c1fd2161230e0fd88c2a29b13ec27a8b3aa297054c0bd44ad895a310a764c4bb1d91452635d864d228f0c4c2de51458c9e12b475c514389f626a275ecebd211d45060fd8d529d1f19dc7474d53a11e39746a94eef83fa3bbc6a94599842e1662879c123025205ea3d0c7a10b8d421e1bf90f29347421c4d1513f893210cc29e513d9d520134102513b8cca396c34f41d78d76075a806c42f07f5132e265900c8f5b0e0c21e849d0f5a3eca7b0c4bb1ec144e66af8ea8a26f013477383ac97bb050c5ee51358cea19dc5c25133885e0fe2898c5ef0bed44be2f58eb0a25b0b4c3a746af83b61abc39c824e9623266c80d4b03861e30ea3c8cb1116051c4e22683e7093a0e0c21e847108221c4c3c8512b83e2164276bc6431dae3eca894c3831f653aae7558664933326642eb85cf1361266658585d11331449e0bd817f018e022a892c1170615448e4cb85af13a12d6600a802307592cd633c867716b12c161c18afa96072c1427e84f516052c1658284f916693e767ce899aa20b0f9c3cf4fd38cee3f4a58fcbd50e760b7c30686071781266e88285cf0ba2266a4cecb1f0b9e17444ce4b1f963e175c4e04ad795ae16bc2d889049ca711c43cac7950e4a1cec3f18e528dab184c30386d495af2b5c2dd892aa243190c3208a0ca23f15cc102511d809205fa816c513010e40b288dcb4509462b7288cca1d093a27da177c2d30c860bba5adc4fb09ee2d6a54aca951551445e15b834c952b128c54a503f941212844f84ab189ee2ac2725c4fb207d37567258dd50a96393a514c63f0c86190451446738a2203f43398d0902fd4456039807102fd444e0e18181018a05225eac7e517a944460798f0d0369443e31c8f96a21b0e8c885c36f07f1442688485cf0ba2269a884c9d50bae2cc27b1c0511ec52cbe59785cf0ba22692597c9d30bae2cba883c1c906c144164dc85d71629440e0fb82dea1e7114c87944cb8b5e3f6c81587d91cb2132c860510183ca0812819c15309bd3f4e33a867916c930660fb908e8d6719e460c46538ca63f4a325c6b30c95208e81986010c1a208a87fcfdb21fb398c3ed86111ef143ee3038eeea09f413c33350f9893603b462150f79e9a1ff2589c4fd09ea2c4a87ac1fd03f62312879c4ad08f543c614f85f8a1df43bc27c84f5164143be5ad84fd162d43b650a8ab506462d9a875c65b0aee18d2874c1fd03f62332805c6c32015230e0fe88c2a1cf1ad43dc500d8b5e403459250e5938a07dc4a2503397821b1c3039032a1c719045b94b2d8c7e190459650b983ee24f2854d0a90b0d42be32c8fd29003173485c454d815642ba2a2c4310bf5150619185450a9a15041a788010d4115161918e5503961f642a28e590d4143865b784fd1651437e1918e70a1bb0adc73850db967613e458750d98b9e173458350d787f639dc218902f1f45435636185f6935326a427a89aaa1a707f485950d18bda06f2867ceab1d3143362e68cdd1db94276158909c9a9f175436547bb9a9e1eea45dc1fd03f622ea769c5131da53a3e7478edc9ca31cec72850cb893a0e1c23850c98ffa4302863c4f709fe2c62862c50d0ab5430e3208bc0a183176c322869c9833113435f47d585a61f5460c50bf871231a2588c4f709fe13ec58850bd89ee13ec5ae50bb893e))) (q (q (ReplayFast.packedGroup 6 0x12de00290d51b1a144c28386c30b1e164c2ff85711d460b141d685f30152012c8c643e1924e085c59f435b846608ba15fc2c90509034e5c28b0116661c4c5b34005800a1b0c31c831b01a6144434b8f030dea3ebc36186390636144434b800907ca12da12dc5170f59034e00280d304b6144c2c9804715490a76355836084b71b0c18d8f030c721a5c31486f50b2231dc004835304373e941b140d3800a0c6c781863901a6143461f821b1b21034e02280050d863c0c069821b0a260eb401182bd0409086e63b86c3063618e434b86f51f5e0022069cfff000a1b0c18d8f030c723a5c069817502d61a5c37a835b0cfa1884315829d06360c3c09e90f320020afc176821b227e12640d5825a81a73a5c00286c31e06034c28984d3057b0b242ff42b99f7a29b453b8a510eee2982069cfff008a1b0c18d83490c721a5c33e83e10dea0d6c15c8037207e081412f80890592435c1b1800907d20a247a4835506d20bb40bd8f7f1e320af40698f810e8d40fe18d8ab5038a05ea55ac023003e19f47708f190152287667c800886f70dec1fb44d3808a022c06491bb09a523f681f84a311f9285655a879121da0c8c50e851714293eb665485d7203613fc27c8a629dcf14848214e91822e466c62f8e53855608a271dc2af0be538de21983c0989b0c3418b4ac9947216bc51649f182ba05ec0cd80ea800b2b2402289f1000a08142b98ea88c8f191c6264e27a236389a4ddc7911375389e85e8fd322123f7c5494de98c7e3f6c72d91a09b2318a47544d8b955e00924f8c9f1000a3a5c564827b17133c542fd4ac9800a164a557c507155d2af68c4919f236d2abe231816113ee2a5e89984ee93ef141c8c584eb07f2058474849f1800a27be2b88ea893af057c27549bb946228b451a8a3314761c4c51748fd93de27c424f89f68f2b273c45e41ad8b6226420b8c17502e20542002d1b31b1a00143608a9704f617fa002d1b31b1a011c0388639035a097c5c489d7008e2af41d68081171206b412f91b31b1a07c40388639040a007c0f181df13760b3c2fd85ff0bb217ac34280ad18ee1654023837f1e0601c432c90af0896124c22d800514d62d6c0dc814901da34fa002c005170611de31f8c250fb2396434f831f061a465c47e40059fa6060c88d90bd229a470c3b284771c4e38dc71d8d91000a383a23bd11b062e06e40a4912501da0c7c23b8473155d11de88d8795222e11dc4984abd835a097c8d98d8d008e3b9a0d6d1b31b1a011c0388639171237a40d689d78a220e8c1cb8d090136027c06491a50bfe007c0f186850d1e443455e8ee1224e11e485741ad971237a48d98d8d008e18e41028023075a02044dd82cf035926ee6c681df0ade17b48bd41ad808e081401183ad0102077c0f8837f1e0601c42fd85ff0bb217b42f58685015a3eb422584930922116c4eb81ad119a26544dd8d8b1c9d06b6781863f159206e40d68149063e03b487b869e93af275c4da911b217a394a7d6c047040a078c00f8071215d37a68d98d8d008e01c41008fad072e46925c4cec117110a2e32d89b30c690016145806f0842460406183d500092e268d9856f1b1a19645c4827b01920b3c2f6829f0b4d2e268d986591b1a011c03886391f5a08142ff801f03c61a142438b88952f17fc7fd8fd691fb18fc33287ff0fb614547de91ad1bd228c47d98a970b7623f28cbc63f0cca1ffc3ec85151cb246b48d051958b7616c452550c39706466257fcadd15fe2bec57684fb0cee17448618b0091cb239446850c7a32a28f26f4d0c7232d36266c48d711bd2376a8e4c4552315471e0fb8246a33329ac8cc8a7e97072e0c53284a31485471635f91b98ba22a3a8a6cfd3217a45345c291b916a9453633391c30fb542f68a690bca3873ef423886cb0ba22d4a8dfc09d01360d0a8dcc5d10d7d1a768d8869ca1cb07dc47b455384be199c3f1872f21ca07dc8d78553087a248a8d9c047236646e4064808b059e0e5405583c0939f273c2dd91bea383197482651bf8b5e23224e7c9cf0b662332891d12313ad46e68d985fb008e46ec04583951e2926364c7849f13193a6e32287fe938728a45e049b385b246e24cac995138612744d949d38cba045c89f80a9078119164bb85db12f1100e4be8403157e274c2ed89ce880719d477489d3134a273c34e89c3165e15b432284031d3546f60878148a377027404f85f2a35b116c8c549bb9386145c4dd4d89a35a36228dcc2db004946ce7608fac9c0717cc2fd4d8b9b16380c1218d829b1708e411d8d8a91cb0c8c472513b855a08a27d6c0891f59430631f913a9f5b011c3e84ac982ce05ac0a48151022e0c5a3ffc63f1f591a7634e86451515100e3ff872f1cb213f42a984030fd52b1e2b9858e957b144422a84ef02d631aa55dcabd0bb62aea55fcfdb1dd21f8c3978ca91aae13f48d98552954b0eb42b8858e8db319d48dc8ac9157e2b1c55290c109fa173c36c51b99dd228ec2ed8a38a36f3f6c7b287d9064639644f390c113c9355e6ab8a7ca36b13ec27e8a52a36719d431f8bd1195210f42e78a4c995332a452e51b1951e176c54551af89f613f458747138b9e1c4a8d6c23d046235fa8d5c15f037205ea0f7c1ef04b938fe18b8e3e9c53364c71482371c2546a60ae80f5037205da8d3c65d08be0b6c31a51a1a3421a728d2c51108b2) (ReplayFast.packedGroup 6 0x6b424d84d305aa235412a42d5874e0a7434782d4874f0a740d684d304aa126c33983a70c5e2faa1d3c58f16023b8405380a918ee380a12dc62b0f5a11f455a81350de909563c887470ece25ea0d6c4d3053a001412d86c1035a35847418ffb18e206f47738ba6835b06b46c68e97009a15bc31c825b09a6001489b8b01040a2c4400d81df04aa0c9e344832588a642ba12acc3f0c423ff43d690d10b4d06b631c825b0d82134c14e8005035a39f4741839518e22e9c67c8c3f0a42095216ac2d518590956821816919dd06b612d81ad13764424360829d212e2a4c55b825485ab1fdc2ff425594c22a3453b864122e106b614e825b0d82425c0d6897b156e29d452f84f90db106b614e825b0d82425c0d684650a7e095455b82d5184a1f943a087db1d9a1cfc31f869d0f2a0adc88b8ff9064e07dc83c82df04e20b5c059803122210b562a691932035095674d8515239225e44b8896d12ee25ac2e784ca835b096c360829d035a425c55b41ad835a0a7412d853f04aa0b54192863f0cca1f943a087db0e7e3eb434e87950d7a1ffc3a481f7056e3fe480d819720f209c42079016864b1534517901a85ab25bc4b6838312d506b60d68255962e3ba20d6c25b0d820a7484b8255035a2adc35e42558d82425c55b853f0c7e19943f287410fb61f1439f82d511f60e9c3408bd51f5a0adc0fb8ff9222e09c412a907920aa062405986110bc210242e342d58c7e19943ed8fbd12de3ecc4b842558d023f6c3f287410fb63b3439f82df17aa0b5415b8ff9222e09c41368189064a02cc12a917f03690e9e81485d7184a1f6c7668a53074e1b5416f48fb91f628be51884ff145d23ee61287db1d9a40a42eb8a9d11f61b5488149cf896a14842af49bb8cee2a423cac5d70ba229723bbc4f509fa29523b3d0ef0db319d45478a5f14ea0f9c36c425b9d82096a35ed1950d3b23d447988e711da1744265454d8bae17445514545886215321d3c1f711d10dc632c904c84b7096c549837104b644d431c869d1d2e36341bf83a716022c44102801b12f61af42a2469d86e2096c89a84d3000a25ec34e841b07ca1d9a34ed0e506fe44d434e476794d629fc27d86d9951e17443f58709164a2a2a34eca6b14fe13ec34e906b23891a7639d91b90d0515165358b5b238a113453a437184b62a4c12d9135165e154c36587fd1b2215141b886d92316145434e46d99dd2154e2a98b4309fa2c322a9c4fb09fe2c822a2cfa31cee0a743bb9133096e151223bc7671c81100e8d78b4509fe2c8a12dc40309a6001412d8d910db2106212dc25b09a6001464284190aa60dc48848e2712fa462c57f85151375096e201829d0c72096c74b8d8d0ade36441d38b011622081400d81df0db245ec2ec90c1063e00241bf8659215e124c23b46d99b1a364474b83a7040a006c5888b010c7237dc35ec67d0db115161b8918b0a8a1dda12dc40304b614543ff85d90bf5096e12d8c852359096e31f840309a600146fb84190806134c00285ff0f221a3c12d86bd014e02a470146bd8d7a164c7548b010ae63b8488e82048d7b0dfc7518d650d7906b64e781ad0f2937de7d1854507f9355e33e8ee499531a6c6fb4bd591d213fc4754ac982fa04d40bf4abf89f6155a55dc09901460b3a51fc57118e91d9e722869b1c8d1b3646885b113c9100e201829d09a6001436684191b1a3a5c1d3820500362c445808395096e18e41fe8cf90db3116c85746cd8d9a100c0028c851f091b3679d8403853a12dc63b82b109a600146c887770fee1b641b88c2d080606bc322910906a21d9c3a087dd17aa19948d790e28c8b3f9c612440382fa060406f80ed1dc2462c28a86450806154e8918aff0b7616bc4a8440388062bfc2a9904e8c8b19d455f87ff15ae32a43228d570bae1b324ddc55314c22c7c27f8a6c8db30a746c887f7096e1ddc63b84d3000a28fc61287e30e5e0dc46168ac9035e26ec8c585150ffe1b6455d8f2d15ad2b2651f817d0302037c770918b0a2a2b2436c4ee593663b927bfc16123053b9622d8ee49e770a7425b84d3000a1f7c20c4f258d2e3fcc0be4f19837613b23bbcfa307f112de05584b68e8f446c8c287470eed364674b91371b192ad6020918e84b7096c71344d3956a364212dc25b1dd22afc34d84d29dd32cbc535919d0d6629d26c8c68d0bfd331e57485b1121131de0538f24956b0a7428985110d1a2ad42fb87f7226e3a5a5d7d1bf198d2ad614e868d1b1a17dc3fbd1bb0fed12de04f82ce853b1b0c18d80050c720a7428886970cfa12dc1648f3b1d3a002225bc6c30a22071425b47df9f460ff23a6c0350fbd12de31c831b0d2e18a43d6874d0b210a76361831b000a18e425b829d0d2e2ad41648f3b1fa92ad60e2874d863605f40c08ab50e99134e2698776853b071414e4b118c62078c89e429d896e1b0c18d800516220b24100829d05012de60d18ee09623144c25b8b1101f608140118573075a3aa2588c5070a2612dc361800502ee2c0477080a9014e17dc2f98e97009a1f42580c01f175d266e0268ea8896f1b0c18d80050c7212dc34b86290b2207143d6c17d030201cc55a80df1f4e012c004836f004912de0e284b68eef267481544d39dd2145c4cd902a84b7096c4ce902914fd096e269825b14e91d1e24f89992055034e5aa80d316f1134e7b285171621)) (q (ReplayFast.packedGroup 6 0x1a4c34584972226314c2adc6910d26444c3458ed5034a3a1a204c49b168e03b434886390d26127c2d88409092e156c57381c703023c0c0a4455b893616c431c868b0c6e18ec1dd8d91114a3cfc2948e868813126c34886390d1618dc31d84090776156c6c844098d2218e4345840915cd2d1e31c86370c763dcc5a78b490b6216ec5a34b4f8c6e18ec2d685b70b722d3c1dd8ada9ee718e431b863b125224bc2da85a9120a0eec4954b478c7218ec56a83bb168d3cfe348868b03a2159279ec65b0619166632485989e770ab480285f89d1b18ec18e8e8c9e5f07f46b24c6998d2408a76ecedd1885378e0fd8d649b0b143c1d1847a8e8f1d1c0124a15886e28526bcc6550a761702603cd85180e35e26c2cd85046e08cc6f64d859bc608f47024231847e08c46c24ba583be2e92796c63f0baa43fa792c63b0cfa140c34b4f218a2e3d1278fc0d5030e4442779c69505011ace01d86b29dd307ec45c4ee7943a0dbc0044c3788a630da76bc49f1dad3b96632850909523b76025847a81c7037c07184ea9dab1a4c348817a9b8301b40358dc09d4702c402d42a98552097274dc6b913de170274cc50f0905391e0fd81f712c1391601f9100905b229c0fe882c9c83090c02f42fd805a01620f4c22d04520bf40f44e2781b6056a701c31b02f937e667f82569bef10bc2728f0e9be700a402c4de98de61bba6d4c03f1d52082a3e9c0c10fa536465b48b47093e2dea2c8c37d09de13ac2c88d8f86de44ca029c05100a60bca156c2ad0459362e08b814e9acb359430190fa9acb43f433142bb81760aec02d498b931622fa4d2c4210885262e6b289a50b6216ec4d083bb1315359645f915103ae262c2d985b9134236444cf437d8c5e13ac277837d226533e621783f699c718cc313849899530c64164916498e314c48d64917833a3cba402c04f122d09fe03a807104fe20122a9c02b01ae02e40ad855300b12fbe0ca8f8a97d715240c590148dff00ac37f4bd588de0e325d3c5031fc52e2627d8d42968b2d141864b6389fa1b2a5adc0c306a12d1618f9038965b144475642bd8d860af2591c39f1d2d2c8667f825c962f168c89d4b0581123e7a57fc5cd22e92b262879160957b19ec8874ab58b9a3b723f4c1ab0fd102d605a8f728f6702cc3d943a78a020e9a552c5071efd26ee33a89ba95470f240178058953f01ac79042c1858e0b040564a9d89f21b1a54dc5091de52a4625a888c947f17bc5f74a3387e613a2517c52b1e2528561518ce493df0cdc19a80ac83ab07541b049d3a00e17da47ed05b15b2128c5a048fb99c63a62350c5170d41235603f903c8eeb01c403b841a8ecf01cc03b84ee8e93046c18447479366470236cd13f02ba03aa36ac117214218cc62f46bd8bda17ea359c0c501150e5e2b883971d510b5616a8a9f09fe2a9a34ec4f709fe21fa339caa50b25178627b86b28bbb028c01245539e7a1b72207c507081d134e18d81cd1729132e3ed8f9d13310dde0d58342857304540a7429d91fa2a6a142cdf3195237e212dcc1f033a3cfa002cec1000906b62b982010b1d034e7f682850b4d00160d6831d000a034c6c6856f0402096c14082851fda45ea142c5ed04b9096e0698e9704b60e5428981ad000a220c6c682c30402080c18e8077077e177474e425b81a63a5c0d6869d1b1906660cc8ee081a7034c35e81ac81a700140d6831d01a60a1414081e10ce5034e15c81ad063a097c14e80050c720b0c12d84d30b26080c10084291a1e0ddc75486310ae2132c8cd840f0aa6178406944d384b60ae40d6825f053a001427985070a1a1b542148d0f01a63aa42f085710c6208042698e908dab096c2c945e1862e0cfc50a85e08d9b06740bb42b9835a0ae435ecc85223119ce7e6825d055217ea1bbc6c1038e30fc5ca817d1e4a19f407a8b7901520fec00442b986ee06b418e80050c720ae436081c7096a157c2948f248573001414e81ad06ee0c743398201040607c412f825b1d5218c431185710d7a0a0416184291a1e132c76a833f0bc20ae4207c8451b150ae63c882b9081e0c8c5c186cc89970c5c2658ac88d7b3f345c4469d84061f422eec45b004a41940b080f502223c7c075437786ee0a74286850709e61a340d6831d000a1a740f8820304020ae420786bd0bba343c3e886d5214e466a36ad099232e46146f446cd8d9a2af482a45e18bc238b235ec507147e39da34ec1ad063a0014339cac704a917866d48e071b1e08ec3ba437784b627bc1bb42b9a2360ae43ed86650cce2cb43208b63160a2b5a2eec281203a09721bbc29d000a06b418e825b06ee0c5c75484d38a1a141c346862f0c62274c2ff813d02860b0c6878177099741c4892440f946a28cc28b918686ef0a0c1428591058615cc12e43278cba0dda192c0f50bb9096e1b681ad063a00141d68015040609561418285058609720d6c2551d2e103c6c6804d035a134c002863916020814588801b064e126c12d8324881f095474b8d8d035a134c14e8005009a126c89b82050036430c3608e830aca3fec63890648813071c2af43a78a422fe212ac2550d8206b424d84d31fb90b5627b84f91539095612a81ad0936134c16a84d3035a09548cc849b17060b561d188d484ab06b412a8ec12235095612a81ad09360e9c16a9198874f09540d6849b17060b5607e8c6a84ab) (ReplayFast.packedGroup 6 0x211e11a823b1af520ee6e3823b1acd205e12082351ad1204619189e0848714f472180ac847f301c11f82431ad92036114830c90170c8c4ec4809917623fa11fcc07047e090411a8d7c8f4319448a3479f819a171e02080668823202420888590b8e20ec2dd8861108e217443b8e9722ae21241cf886907ce21343cf87f110a5171e20885b110b2204441d85af101636c440683e70b9e15b43d086790fd61c242e38b250bb235bc40b4859882221642db88088fe314348b947a1899201dc038807309ee13d43d087f1159203f434e81c702ed1fc63f884d890ef211c82c885c907701dc03988510a0e20ea439c6750cee22ca3f8cd6111151e8627c84f510e6358443b44bd897a313a129c50d04a51e3e428884907ce2182390c67910a11a7634e888109ea21fa34ec4f909fa2252326c07100ea1fc226cc69d111213e443e44bb873e403a208cec109763de4447864d0f421044052801d09b212ec6d883bb114e34ec45644d99dd60f02208c8af114213ec00e80190022006c44285cf21ce176443c8f17115a12e45ec856d113211341f384d90b8e1f1c3e5878f0e423534208837f0712229c754862f1d0242841344d4d89f601dc03885471b6a10342384879910a228443c8bd9113121e627d87131ee51e867bc84bb1142223c27d864d10f22f6444c844d1ade12ec00e8bd9113222bc456856d0022006c00c8f170a2a176426c88851b62353226cc3e70b9e1e8426c4db180ee01c41cd841690f3455c326c4bb1ef201dc039864d10f214546d84879897622bc7bc864d1c86141443c4e438cfa0294050807700e63c6243cc8a1116a19d444784fb110a173c73c848910f20eec86488ac90f3221444788a1003a004443c83ad1c85193645788a1116a223c44c8517089a39fc73488848977007400c8011003612ec0eb8f168977193425d8eb909e21a3434791151eff01c4039813502f93de625988649ee70eec43c4dd98a1a066a121c23b048609046ec4ec98ca23b223cbc13f0f2d378e05180a1062a0cf26b7c6b50bed35b66b78d6c9abb028c05285f29a9b229c69dc5ad10253416011802105b933f62e6914099a72ad486687bd0c0e40d2661c681189b16dc6f142538cf6094a3dcc5310f711026348868b096a1592178c3cf07aa353469b419b896225a2084c01b00ea00440388b99062903962048d1d05e21f04072849b01da04240cd83b91899323e3da83559ef218442c2410981ca04fc64787c1081218dc5e18c4b1a0a00ac06a80bb02110bc63e080e50812126c30b861d0336126421982f1027e0d545e14c4d8d221a4c067911518990d56015840901ca1f0424d86370336185c30e849908660bc46478c4b01aa354405e810980b21b6c7a88cdb021234c41738355062d313630b861f0c6e33ac1ac8bff1899323e3e080e50812126c30b861d0786066c24c843305e204fc5e183d31aa10bc624d80ed0d2605340658f031efe019c65580110082342c237903b05e11f06072812908123472297c64302073df484740e5820611bc24d80ed1f0a05240a884090d2218e434986370c7603c46ae83170692060476a87c101ca14bc64f8085092e323c64cc36d0765323e31c8cb31a76323c5d8827b0416062c67e81df045e08dc669452f8c72081c66040e58936052476a81a101ca1a4c134863702a20c5c3458cc306c214bc24b8c988a5f1a4430e82c11dc214bc21684e8998707c40d08637062e185c349868b06a6125c64c827d198621c45da4c998c7232647594cc38d262354661827c9d6743d485c89be8f830394348868b0abe1f042908b789abb03b424d8f851687045c0a447c18d161a4c31b831706c2045413486910abe166e2928eb087c31614179c61105bd0bc617886390c763dcc46042f18c7218ec86941039f3a126c0768f850292040c0a884090c721a4c34586370c763e7c08a8117062e09a46ae8b43167a282432182d305e60efc44f82f1063e3aca179cb3f07c215a42cd82f30dae1f026aecc9d0a9235727cfc49b01da3e1424b81489f3b126c0768f8502921a2c34884970abd3e162048c9d1a3a04b46258d511f1e061c7c0cf5d0e3e1f4a7bfc639007e082c0f082070d263c0c21482809ee707ec4d64f2f8baa3cba79fc1cd0abd35360268b469933126c64c8c930a9215446a64e8f88260eca66dc1931f15314e05e8aa296db1a4434581c10a52157a5a7c5cd1d1d2b9e29c8f1295ab2b9c8128ad4843b1a2c2fb8ffb04392d1e31c863b0f312896054868b1d0d066e30b861d033e066c24c48a58d1610d42fb455b942a17da204c49b168e10242ad84a1093e1a443458fdd0c72242449e83bb22a5156e204849b01da18e431b8813129222944a785ab1222156c1dc863710261a2c7fd868b0bbe17fa452c63709362d1c40980ed0776244424e8943038e2292204c49b081216b42db85b9144a03b434586371ff617fc1dd88ad0ab60ee42efc6910d26177a2adc6170c3a04540dc855b09312896076863710f22be4452868b1ff617dc2f59064914b1a44349868b0c6e060478181510292045c08a83170bee44bc2ff440989362d1c34886390d1618dc20484a1093a3f745b6440981da18e431b840915e618dc31c849b0d22185c345861d07762dec8b98b6d114a12648508f3b144a085c6658cdb025215242a38dce914b18dc31c8691114e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0c1ef82351672345446c85511a21015e30f86170d1618dc1648317061a17dc00b827b00ae09d421a8ac9034601745c78ba317862e4c11a87a280bb04e476a405797363c0c1ef813919760394604401781ba02e402b82c90c6e0c5c02e82f905ee0b9c1398275002e0bc417e86db1ea23d040828219012208cc0ac810b18650416617800d0d5230340b58c5881bb015c1648637062e017417b80dd05ce09cc13a8017005a320463e823302b23d0436d83f680bb0374164863700ae0c5c1738017005a04ac098813d026a322c6028c27032603540828e930dc20bc464e824100b904d609a8057025604c40b18c3d017205520b1c0b9002e0b2431b8057062e0b9c0c381fe826b0b2431b8057062e04ac098813d01ba0b9c1398275002e00b46198c111902003405c816282570374164863700ae0c5c173827304ea005c0168055025604d40a4816b06ce0a5c1208cf486cf09cc02a86370592015c06e801704ea0c5c0958135029205ac173825f03b60ecc05c83668767322c613812518a10d9e13980550c6e0b2402b80dd002e09d418b812b026a05240b582e7005a055461e8c670f1209046984125824a1aa20aac01703b600b412f90130e723e440aa41ff805a042c0b1ce930dc205561788058826b0b9c09182fb180a304460a8c0d01720a4c10c412b81ba0b2431b8057062e01540768b4281bb015c094813504e603745fe81670f263002092c7071ee2404a06ec0570c6e0b240948143062e0b9c1398275002e00b402780e519e2311403681db01aa22b408287070d5a0d9c31c863b010a02241d98d3906d242046a0405784e6015c0b6827500e2005c16582c30592097c67381db1826059c0dc8c6301ca035c68a812b01ba341c80981630fe9037661c8c6319ce185c30f833d06860b9c18486990d522ffc3868a3f083e3c4c3788d21085e170c6864057802e049464380b9002e09cc13a8ce703b601c401682cb0562097c02b86db0dba1b945ef81070d9e1bdc0ff84430aa603b40b58c6320260614117834d0eca3b3417080dd02a9154e0168c870172015c37286f700aa051c76a81a10aa6186c68545538c721a2c31d83ab078634443b58e871a31110e1ff861b1a16154c6868d110842110c1e1887e8c3715fc68e43f785e2017214bcc5d1866320405c878884e7005c01682c905e22e7405e80590db63d445928be10c6e0c5c13982e717960a5c0a1813117a600345e6429784e62f2c0728bf084e718dc18b82e7024604d45e68bd3030e042a092c2411a39005e1788b99017a0fdc30d8273002e18e4691812505862c5c5f4829717ce2a8c37286f70886107c2118ce517e50a5e58b868b0bee0fdc30d8639009a082c0ef8bdb17321a4431d8273002e0ecc20c80bd1a46049416582c308622fdc36f8ac919d608ec5e68183052e2f8a5f4c6390c760ffc5f4804d07652fa61ff8be7080242045f44bb188620fe2338c0b10ce12e661788b98973b2c945f64b9987ee2fb458bc25f0ec5186e1fb825f162e2f5a1fbc27b0c360fdc1e183c910fe32ca1fbc3f704f60494161816702da3154604802b01ae1a2c2fb843500b22ecc36d8183020e05525a3c68b0bed154e02386390c76154a30dc27b19710fde13d80bd1971049616182c9024a02e40588c790e6a2f4a092c2f1024a18e431d82c30592097c1fb8cb91a6e1cd4139804d17da005c795867087ef049412f83f70c362d1c3b18be6968f09cc00b86390c76097c02683b307fe2d1c3388bd2968f18e4026820b03be09cc31c863b002e0ecc1ff86910d26097c0be876317b62d1c3c18f9100be08ec5fb4b478ed6110c5f9841f034a2b2230dc76317ad154e1b78e8e87ef049413d8cb3008e18e431d80891931049616182c904be0dfc017861b07ee09ec65c83c900b23e443728783024a269465a412584f632e437b876b197a10bc0928f4307f5049626484e518aa061402c85530db61b8460481070da21f4c0ad8cbb01b6049461543f784be0b24161861b005e0dfc3488693083a2c945f68bd7079209cc00b80590dca1bdc3b58bf3168e10dc4d28be907ee13940be49a5880226925a3cbfb084a44cc221840117d12c9612f8b1785e21d8a30dc02f18f2324c39a83c917a6284c30d86ea959318e434982cb07d633840388d2491ff241424f890891672c5c2fb48ad85ce02440468193043234ac17b8cd8914f18dc80c47fb817a1fea450c0e5182522560728c0c911f050c09a8bbb01ca2e2a445c637062e2ea243ec6d11f11186e7c8805887973ee4221428383ce343c14142f1911e0f2c445887d07861a4c34585f7176e34dc178887f0c360a0a447c88b07861a4c1618d3d168e21fc00a804d04ba0a0a445c87d11160f3c6a8488b90fa0f2c5db48898c6e0c5c68e40178046005c5cc4881973a042a1e5c87d07860b2c03380411a6e21f46a883cb1a960514688487d90fa0f1c1e283c91ab22f0c0a28d1c90fb0f0c43e8f0310fe34f41ea8bb090ff011c5a3487d87861a4431c86930c760b0c43f83ab10fa1064141836f0762005412e461b8c36185c1b68b471e2a0054069487f9a7a0f541e88bb11a720514685487d8d2218e431d83ab009a106443cc36f0761170e14a85c290ef21dc6f88e130466364a43bc877047608d46b848779bb609046bf48698382157a42cd1811c5121364af81fd1431) (ReplayFast.packedGroup 6 0x2b1a5f1c6c317c30b342ff4bdf8bd240225edc2c920060afa5e9c31b0d863c925e6c31d18f522b618d88ac97970c7463f4b9d8d8a2e7226dc44d1a8a136c076914a978f13fc85f4bbf8a1a3cfa5d6c4a1225119ae0e38ed88b8b19545fa41c18ac21b040e081d1147e171433585fd0cae33225d1c6c121891586360850b0ac10fc604183f086bb0c64361835c883714141fa839508352e862e685d5130d23ee0c5818911f5156e2ad85fe973f19f46ef4b9d8a1a15925ccc5690fe92e4e025836d075d2e2e3218fe096b314c48514b5783f6160a5a1c035071a37a403d45838d921a0c385873b0b052c962ea81fd0f6a3b342c1c2f30b052a8e27d90928ebf3ac436186f086ef1d7c18b4221886e0abc353822103562a8c1bb831b00e6458c187834686ef0abc3538376962f1a9c21b8e3a9593061c0da4aa39c060d0a110c5070a1a088254cc63105b60b6489c4a778b9a45f221dc4a3087614648674a3993de037451f49e58736164a481c1050236335a459c8b31206246a4ebc01f00462d6461883b09207340c459838312151fb602587ec9167240c68143fd883a14141fe8416915b0c3c75b47bf8f7e1702450c3cd112f2fac7c98442912b1f4c78685e487db109c1f645818d8e18242c0488f8ba6173c5c0488b922621fe2db8af490df287431a48478caa45523d5c1fb0f560b9241dc49f17a1205e3da8ecd1dc6160a408c6c11cbd13c62788e1b1bfa08cc6cf44f1908e361c1208de4846b13c411a883b1022152c6ba48119bc208ec6bb4235902e090411a8d830a963602278c4f11b9637ec2a58df489e313c440882331ba2152c70c48119ad6152c6ce44f19b2e385a263c4c70ca213c23fac3891f7d1ece3048e628ca719ec2298c4308f603fc07b83bd1366194a366c7b30d9a1df23e0c31d02f51ece366863f20c62d723d5ce5d0b091b36366863f14ed0dce17a82231e923b9c8e083728d9b17a436647a386de0ff22b1c1d10ac51b363208b570c82149c44b863d17e909863668da71b4209846d2435d85920d7234dcd991b361a6c6ca479388a636123c4c4af18850e661cc8e988f0f0dfc7a14739855e33a2386cf31059d1bc618d83608d9b1b3470e82671bd91b3613582631bcd068e0d186cc8dbf030443746d3882e3a74282841c8d9f027411346ad805e0f241b346a9985a17dc34681808c370d243d545c387fa0fe428284ea8b4b167c2d286348b1b1bdc17e45538a3e0bf2246c5211dc1112622083ff1d3e132428e44438172016220fc0cf0dbd0fde06680ac876706241468212852701b41498f6c86e70dcc6584367817a016a17ec0c3088d0be67f2806685e30f742e3429789ca3a72141c6f10f0d09d62728ee084e70c7403f818083ff445c650910283b71ad451f85fc80af19dc02b41638baa174c4d34159946e0c8c4f1415594720c8c4f24135891a121c31a4131a18e2a4a097c12f10220c8c54c412f9462127c51a412b8a660392092c5470056108c3fd411d9366317a085c11d020b197424c40e58a0e275a06ec6b51af1015e33c8a72802f144c20a400d802e003402b8b97111e005c5d4805780ae003406e813f028a30140728c9681bb003464380dd0282345206ec8a100af003409c8133190d003600b863705960b2400682e7062e222c02b803d0242019c09d8c390786229c0c38d11018215443e987230dee1dac22384491a32107c21083ff159234342998e9e80af0b2431b800d05ce0c5c609825f00ae2f8400b888b01ba30e409787c1114d03763d986eb1eba3e3a02bc2c90c6e003417383171826005c44582cb007603942c688a6801b06bc00b82c904be015c082810b11162e3c06e814717160bdc5d0800d175a2e1c383827504f63dc45d18135173503761648017021604145c78bb71116037402b86170c3e1a4c34582cb058604f41838125050608a40958023083e12e41e0412b830e0304038827502d62e8c5c9806d01b61aa47ab8f5d052a1c7c5e381b50fe6152c5df410b81ba04ec06e81af0d221a4c1658c470b19041606e8017025e04c206ec0dd0216041409088a11a29041634581af0d22159406e810b00ae185c30f82cb05860b240a5803d00ba19340828307114e34442a889e0820b1a2c30e812b020a08b2095c68b0b4617da085c1af0256053a06ec057035e005c31c86930d1618dc164831705f60bdc06e8b8f02922eb45d28b9b02160a0c092c2231165042e12f8275174605ac0ed81251725037609c8057059218dc18b82fb01ba2ff40c38c1d18363e0408540dd827218dc1648057062e0bdc17d825f01ca311406e8d2b001a09d413d870719e232ec7b8813583b6404a02ec6390da5015e00b8057173e017466c8ccb0272225202ec1451995015e02b805d025504c60988ba882570b2400b81171115017602b8121025a304c02b812f025a039468a405780ae005c34886170c3e1a4c31b82cb0592097c02e8317061a04ac5c78b8717422e2c7bf813d0d161874082c1050bed04ae30f8617059218dc02b805d062e0c3409c814504be0374072868b0c3a0b2c2fb8c21082204163f990a081bb2fc46228ba1183901760d780170d22185c30f82cb0592097c184888b17c230e45d08c13007a04ec0338d1516720f74688841d1a16154420689fc80af06bc00b86910c2e187c164827b00ae0c2444588891956)) (q (ReplayFast.packedGroup 6 0x32a45fa49138bc22bd488d8f3703f6244a263c1cb12d6131a516c49b173925ae2868a38898f072c67881cd0bc22924263831f195225ac47385b71e59131e5168adb098d28b681c87198a2a402a0e5cec1039519a636086688397178440589d919e229245218a2d0e322abc5238e5509f61f6c56f81cb20362e240d785d301da33b256fcaf915bd1c6651687190a1a1b0467d849b1fb933ee3218af9039640e45e081af0a2a13fc2b08a4099e317845284ced993e2902674c6c5039a1bc25cec1cd1739131e24d8b8314a2131c7b249938a26264a405c80b1459339e35a914499931ad4596c63b165914ae33d86b51d190fc629583f095df16c457745398a7202b21abc6b906ae3222642cc85199210142008daa999338c42068dac990b36bc71a84071c6532061998de313dd315e1bf8c5698ff07c45794c71a11e387c0f880ed15e52fd64ec90a512d52bce64f909d1795178676085e0811f0c7404746698a2212fc7ee41d58d7214b433481d5147d2b8e6618b568cd30b3435c866885f3301c17c46699d6228fc33445e18bc214c46388eeb19092b3e2e985cd159d2b868408c709033195c5fa45c59032148c2e246058d7e18145e04adf9a9e25aa56dc5b711cd1eee27f83890d52180c30287bb1f7d292e5e390228c9707c415f45e18bc2290a1f8cd610d6a14b41f585fd07e228fa2f0c64b0c6e178435a867b1cde2be45248a4512d6455c27b85d514961b1c3a281f911cd2abe5c18a4e8c97192c5214a4d8d6a19ec7378617001a0a9e5e58e8503c2097612e82a9054e18624c9c31d01122c140bf83e5206519ae2ea85cd1325192e2f08a49148a293c27b864b12d617543358b8322b119ae52485e10c9625ac2ea8a4509ee142c33591588c9729143258a47155e1c662e68a4c8c971ad4325466b893625a2325c089038e19ac2968efa8bc3290452185e10c961c6456d915715c12b6e38c8ae3071213fc48385ad169d1c661c485d315b5192e56f844d0c963bac28a8e6915e1192e56f844d09fe2bbc578856d0e323204325471987ce173c57c87188bc31784520490d8b6e16a448645e19492293c5228a43071213fc2e98a4d07ce1784579907c98df127c7ef4af38bb21df45c14adba15a1782568cadb15a22bca630c4af18d52fc61998fc296f714c424c4af98cee293210cc0b104323c6c0488d12833302245e582c30596144c64f817f0bce44641f98255003e066254ec5d30da9131e28a84c694731b140e98d48929f173c6a344db89f6145c26d48478a0631823a3c5cf1fc11b5633c8a9c8d9f0b4c63f46a98ba62fc225ec5090979073e0e783648b671aa42d98b7b0b722be22d9c5b30b5a2bca354c911129216ac4a7462d854e18b2170d08305c218343098c6e88f318ec8c8847917fd077e2b981df0b1d037619d80dc85f328e44f7884685d31014174420b84160be201ec03d00cd0be61df85a30bf6033414f82f900ce045c008803d0d521224672814a8d53168c2fd82f9019a019c01e8f031dd61b3c0a086a88d9f045c36a89170295179e03990308417168c61685a304160dce34685f684173c0c09f8139030104766eb85511c99017601f81df00ba332403386cf0132027404f8cfb0cb6167c105836d136600940878373064e3bb408e427581be09d2271c06b1ec50dee271842f06f50a0e65a8283084a0a3c2f34327864e1d1a664c3dd03be082c0ef8cc888ff03dc23f4cd78cfa18d423184610049082e01f820b0ade36a2621c62f188533267e08cbda27617ea65ac425088d32c60e880d099433a048bd4c999caa396c834498f8942127c4c745498a92374c2a38dd48d9f1b3c03345498a923752645c45b0931322630c8a150b8105de0bb81810a0e2de246cd08305c1235e46c88e1093e235a628cc51035a357a643c6270c62169a5bfd15d139217445bf4c818a2a39a263ec453095e31f263fc6431ed121c632a836d10e20f0263ec47b186e0db471b478988a61e2425780f706da11ea405c80b14a131a624f8f5a833b06746bc4c678b6a2d3a2b3c56720ad318e32085b10cc51e8e21887a298bf0c5c0a54c5d9262255c250891298b70d3c7f58fda98a331447544c598b9a313262ac6312095314660782030b25311e0d69138988b1c7c7ae87b6964312a45908c64988703ac2ba4c3d94a6127c52b4c3991e2173447a415982b22a22590c3a70a4241ca316c6270c3e18b43198b2090e314e443840d38c62189c316863319fe034a07bc0f701fe00925fec18517f92f1e2e98bc6914300bc4504bbf830e409a11ec4fb219508c611e8230817702ec72047ad803e1eb246ac31b11a908de11b8cec84830f5412044c78d8a2efa189c313098d1b3629f86cc85f3033417c4b6d896a2db2619c0b11be530be0148ea2922f0a8448b4c278956316a60ec4531dc906860d08f0698371b0c883430b886e0c2a557c67920a11eb60098aae8d131a243d64c158ba23bba609c5cd1aa50afe18c82be8e5b142c3964c118a0e46aa606c53f22851c4e27b8712980f1ad48984c0585b243aa4a3c5b5128d3006103820b03c23bca5ffc0491d8d2ff605981b48ee7098c3b94367a2f60f02120c02d04820d9a5fdc6251fed10561cd841497e71b0485a42ab855608b25f8c4fd0712127c6344bed8f6a13f475f85d30c121b2a5f4c44b0c5e32225f3c2291a1e) (ReplayFast.packedGroup 6 0x18c60385659d5215c41e04339867217c47844563a2ae018a261c50d0d8a3ab223ed081156d04a626185630aba04a439c830c88b319dc4aa410584520a7c13e4063800e018c22c841108fa31442cf86c10962117c08d81050a4a274a23ec06308b2418c3608ffb02f211f416783bb2375120636089d28753004c1d484810ac9169657b85d1132112061cb863908223aa431786290c461202229c0f91f6904b60d5853c80c7001c22c812d08222a6432e811709721694003845908222a642f584b908fa167c580806285db0bb422984fb09fa16c448a45a598a200843d6845f01ea1b62031c0631abe077c8928baf0bfe17ec35180a91c75018e2088ea907c6018c60742ed8b4a0bb427f85b1163917b65b985b1128917ae00384590b260e4409685a70f5a163c317909f077203d429e81a518a916a6114913b21e1169e2088593158e357a2d2cb3f0b62249a23ec0070b3e11641878411153211f22d1cb510b6224c22cfc3bb08b115f607a91bc8a8b196c2f682250b4d105e4ce849f13310ff620b854507f915e682c85778d8617dc2bac43513a504b63d886230c5218bc1cd89e520b2104454c863909720f8c02e812d1c8a1b4c13d85fb086a38ea296c6310a59159620885930b1e0ea460743098c620c22296c623060d11de2c9839518610c26588858e860f0c2423b8306890712bc3c9447f8cbe001223ece9103be466a0f4c29f03d111ee2dd85af127d11de0ef8e5288b3197c002800688af195c19d852d0b81114e27d84fd16110ef62bc91a6875f174c5b143a58a021a5a1c9c41106e70fac2ff4007800e0d8e1b188f10b622a0a1b1c5a90b6e23ca1a0c49f068236421a1c5a90b6e454c24f892a86630cc455782fe868316c44944305860a0d020e9c1d316710bfe17f893c8683252c2d88b7c866316a42db915309fa2472182c5a90b6e254217fc5b116d104ae22d812a839f251c486894715de242a042c08511cd001e00386c3061e0bfc19783311fea073a180c14b007a053a17fc0070d8622b20e7c6c308223ac405687c3039d0bd618d8f1c85db13ec27f891885170c645ed420b8c7619f422a8634812f025c10d40078776001a096c305025a0c320e8c9310b6e2d2a0a3c68b0bfd03de287814708fa11ec1c980f6828f143c22b845901ee0e94241410b82162b3c57840ff8ba629e2042c5b511e1001e00380ff010a17642f4828b0ffe145461b4085800e418c61b84af0601001e003851501fe02142ec85e90ffe0a2a042c085022e074411283bd08220bb44d982f5077e082c0a342ed81fe001c28a9039063e196c24881d1077a0efc2cf8b4710dd074600380ff0cb6321c5838085a2ae0a2a003ceeb051619d40e880ff000e0b44042428b85da222a042c63f184a1f6c5218ecd05be021455188ef0b6e29e2042cc390afa0a2a003c0850b46001a176c5bb05d90a2e2dd8a48822713dc27d8a6e800f02142f685eb0bb23bac0e880ff0cb6104408b8309061a0c7c8608aed15ea13ec6a1906501da044c0a283bd090e16741a1907101ca33bc76a8135012e001a089d065191604140a4845f1e06068c8c6408588220ef40898117010a08942cf8487077e082c5a383410516169417a8147a0ca03ec0a34285801a31da042c113022e3bac32d841122f6321c142830d028604f417f85fb185a41c45d78c43002602140bb42ff822e196c643830d05ef0a842fd42ed8b6a252a089c2ed02260bfc671411385da10441df820b02260bdc6c5830b99d617ea089d0a10c3a1044176862b022e082c1df82251dd6074407f865b06161fb4089430ba0ca0522089c0ed174a044c5768b8915e90bb608b8ca0800f0d8c1768007047224ea0e8c4b520c617b42f580ff0616045c5f986c1082214a405681d10aca13cc2ff83eb07ee268c0a480ed10450c2e2f685eb0d8210446768868850b196c643848f0611044e23b869b1a360a12085cacf0b9e2b2a07fc49b08220ebc43f845302160c042f485a3077a167407f8fa90616067c16c89b308fe03dc020811281ff18ec63080ff1aad0c0620883bd022e0efc18082250446082c3c480f7029233945904301822e114c32d841118ba45ec0d585770f12140c8ab913e82170ebc43f84530c76126c32d84111dd6042c24c811b077e0ef418083730bda16741a18a1d0516144476e43018cb60bfc180859f10dd0dce229841122f615d41b98edc90ff197c5fa8ad50b6e23fa1d7c49b17e621fc60e8c8d077a0eba43fc49b17e645a4360841117ea21fc57c8cf10a2a149429490630bb217b47a280ad0ffa07442b285ff09e60b2c4d186ca99e3126c3608411077e418c67685ed10d133b63608ff10bfd3176643912490ff2fd432f887f18b921a6056850d10d12fd62dd85b5094224a25f9c6c108222fc65f9855b098d2d1631f84f50a2e3aaa590c68d0bf1290e53385b514852c1e28a8497168912065ff848095db2dbc2da8aec95eb2b742da8b4a95bf34b421b900895b70c3c5f84aaf89fa13ec5834a459a2e2f02520c6750cee2e0251cc6771509276619880ac88bb11747e749138396293a284c509164112a62548c8c8d43148464544c78d82142c2b241cb9d82131c5c181cb098e27644898c250fb239642f08a491486291c0e28a39063e40e43508515148a141c5fc815f11ce2ed464d85b70f7629047428bf49473))) (q (q (ReplayFast.packedGroup 6 0x163c2c9862f0ece357a1f8c46d1fc107061f881c08e7b022439a46b188aa2a5c5d3456781da0dfc66944cf9d162e2a228c44d1dae159c3ea436b91ea30644bc424f83f6423a080c31d0a2641b435140f9820203e46074039955e2cf2007c6430cc21f6c3da8f4f156a1f142e687d91d8a3b3433b8bc1212200e400741f589f62132029cbd10d3e2ac201cc5cd1caa1f6433b864305a611a45e0400f80722f142b586770c860b4c70f81f50faa014c1b580d9001e1ac439e8451099e2bfc5de8295049d14e629d85388ee7282c797895c8ed3178456e45a783e20dfc2d3475389fa2e2a2d9c79512f1148e24f87ba83330c740cc43f18a460fc20e7c1cf0b651d2e0618cb481a7187c069473981621dca30ac6010c29182e00d860a8bd7027c2f546b780421eb2344c6870d11115e35b84568e6b13ec60146538c76194a36fc04f1dfd1b4e18d8c1a8d3f13ec41d4665853e2f9a30ac67f0f65182e00a89d6876702fc1d945ed83161b7a2cfc59f132917ae0528a248b4f023c8bb8b048b3f26344c784a3135515e61c28b0a8ac7018c02b87911fbd12060318fe088d315ac86684690c29116633e88450b3d114e50584fb14310e4e0898a6309ea29921b1c4b1173909461bf8992834f09ec65241558cea1162042c39f0b25018e0aa8063010a41b41b14155810a0ee4042806308220d8c62882bd02aa1ad41c985ff1ff6069c39a91a8834f057418e8abd0d6a06b42c7817584aa05d40d3415580c61d4c1b180850822314401087ad057a0554161845282ab018c15e80850902197c0038a29082231440d6822b062e0c742fd85d90be60944053827d0a7a07c40aa8563093603d40888e81029a15de1ee8ea882ab001c19f85b102aa381c11c8e2486c71d4c1b141a78c5e18c431180eb0352069c2e045638cca1f6472c85eb0c15114e003865f0822114a2a7c6430c8228820aac1551519114e07a90650972044462f43a987b612621a0cbe305f10bb653384ff14b10ae655c84fb15550756095814f8a621efa031c2b900c6021425c8c070caa1ad4003865f0bfe3fec0ea8c77062e3aec3df8497029d0ae603186b508222f8417c419d8972067415c41d5882217fc7fd8c7707ed074635381d480c71d4c176808503a20ea4031854f2212100c4dd8753000e0d044e143a98822144461a839f075218bc2298c0e80c71d4c03182ed8d82418c0bc89d3086e402c3fb412f8ba22caa031c54f0aee018c20b81d1000e04bc24d8753010a0bb42b1876903e214542c78c410b4d018e2a7875305da018a2bbc7530aed158e2b182ed1376105c4e34563800e197c1a185b111ad153e0e8808506632794816911f0f6107467608753060a02143f88675000e1d4c51482ff0662153c369833f03a21d2a198c3310ac5153e0e28411000e02143f887890d861d4c17f85131cda17fc7fd89d30bee02a421b8431193613a400485790e1a12e42a745a58cee45b424f8b768b472d4424f8b728687286c24f8a0c80c71d4c003901b00c61ce41a185b108f628021a1c8f311ca237c68088b6868317b424f85a285ff0d0c32f834122a60bfa2bcc0850d8617dc2ec87530af21694182869f203520064d384fd13891fb631c8f308a87150c4fe84ff1411150e27e84fb13f10746003865f040e0c5c7158def1d6613ec2a1903903a1153e1038d4b1976325c2a78eb28f87287c24f8a108ac726ec4d185628f13027404d809f03920d1c3af474b97821d2c3894753877602123a5c7390e4a406a141c0c305051ce672a87e50e82326484a916a8e4b1c944b085cd12c51c962e885d514451c4e5d0880115811b6602480248da7001c47285b702b11a7e32186650fb2396461c85b714f23c8453845a5800e23442db89e28ac7001c80d8bc10c86238c0038e47163d11ee2eb85cf13990216760847b0b4a158c34f808515ad1a7e18e85630cbe143435181ce810b0c742b180070cbe021435184f30a26141c36991850b622be42b1869f121e241c2b6844d0fa91b4e57c89f515ee2ba4566849f0b9e335223dc5a50cbe11ec18e850d0d46021223dc5a50ac62b5c18e85630cbe021431c80050cf61ad455e8e6f0a0e16bc2dd847b129a247438989368d472af4002469b958a17444c245a58ac616940e7865f0a1a459c00245a58ac62b5c8c2869b15f21a7c66384fb19aa16942d8890f0ba222f234fc00711a616c44fa469b800e16ec2d7847b11ba23244a684fb0cee174466a460594f213f452c447188e2181232dc74b1d8a3a92305cf3711c513e650384f913f111c630584708bd7239434f459f88b63f3a2b1c0850cbe15368ab8004839727cc2508a0a810b001c32f81cb0b76021225dc137027a0d7a23ac67712f1079e60689a909ee26da082c1e702090ff6022804903010c1e832818080c715344c585cf130d001e003859f00c604a628884ba80c7158c2cf80630cae001c20886b501ba301c19c8a99015a17fc2fb80cd17ce0f8c1d08475060e0c34353812907f911d631c84110236303c249907687fb158c0318c070672104406e80ad0b3e1ad400385ff17c60e4c06483fd05da03341f1837f17ce3aec2fb8a99022e12e48928b5902921a9c0768057213e3a04225858f03e20b943a9873b0e4a11d42f543e389720f8a1fec7b1073615c41fe45eb93321a0a2cfc56300c61ad443880070ac6) (ReplayFast.packedGroup 6 0x83e12c820f0c31068e0d18d788a6f14dc07244ef8a4e12d48d1416382c613ba1a1c6410c860d0a2a1ca0b09fe27fa2a0c4fb14f1148651a84fb146113e627f8a6489df2ca42eb89ca899f21e474144bfa3622a4a129cb8b04a5120e24184bf169113364138e73104112fe1c18387164d120e1c28387161911ce26690b70b850e9633e83a488e319d42d2446d9452198a1d1c6870cfa002477383a288bb14a42cd437186e21174012445580960ec2229c0b31e4d0e8e20e83fa836f02e40db436b81563e0a15cc65d096a045c35041f58a4e20620e5c67d0a0e3d1a0e0c4550d620dbc27741598c8218fc2d1411382c20092007c00f13ce07d4089865f096a071c28687f1111a0012089c00f13c607d416a8063001e07d40898159096a071c0e089fb09f1070627985210d82157a0accc650ace12a2089c063001e07d40ac82d5022619dc28681c120563f8436486030e1637645088a050fea289a0e0c1130cee40ac7f08fdf0d92180c24d81cb0e1625a450887f514090566007806303ea0dac33b82b90b9a1c9425f84c7035e003c41f89ed00c60704513815918b50dae089867705733eac7a941f583ea0dac15c800f074611464ee84fb13c10e8e00783a301fa211c4ef84f513c107d61b58681001e018c2288ec108a61dcc0fa8d6488a30dac34082b9001e018c32f84511d82114c62688d688a33b0433387db0f8a1ed434084530ad63dbc2d38ab486d70dac76082b9001e19dc031865f08a2133c4af85d11fbe3f8414e864120b20d0a228cec106d60ae4007867700c6197c228846d1fbe3f8414e849f20b24482236c00f0ba22562228c31d06d60ae432f846c86d73b04007867700c6197c1b582530b9a2d5c46b436b9d820ae4007867700c6199c3ed87e51d9a1b2c3a085cd0e4a27b450c8a0b0e7a11cc30980ed18fe0b7a15cc00f06d619dc0078ec108a20ae42e7800f00c63f8481586410f86455c1a1445180c6003c33b8fdf0b9e276a1b5cec10a850ae64fc849f13f9094e85d8a0a822717342e789fe801f003c089864300c6198c3ed8ecd06d5094633187db0fba1ed42c04123827a048c0a7c45b0caa2dea089c64300c6094433187db0fca3b343a08c71001e2974089800f063a197c0a788690905053e0318113001e0c740a7863904a63b0453484ff13762e2a0a7c113001e071c2868ec11522190c03186630fb61ed453484ff171618243fa8a408227003c52e800f14fa11c433f8451001e018c32f852f03e20ae40898a730a0e053a238c00f1d8215045a084ff08a2018c2388b8b11fa211459a45419d82003c27e8a69093e11c632180630cc61f6c7de865f19aa11c41c18af909720c5c5224451801e2974760800f0c86018c33187db0f6a1f742288b6b1682174c1c484ff0b01114600784510907174c54244519d82003c228849f14d1114627e800f0c86018c15c86a914722f0215ccec114d109460078a3a8227127c22840399eb63ecc0768250801f0ae401c800f0c86018c33b865f05aa11b43d684830d1e00140ea91570a82044c7f085d112e5150632186770d3e1744169897720a625c2241c2b90072003c24182d50c86018c53286770cbe11b43d6868f000a07542a08fe10ba225ba2a0c4f514c5133e32f810087e33c0c6bf400f8572003c2e680538ba225d2007c03905aa190c03186771716014c34f8a790c86018c1f8800e80a700e416a8ec100a629942a084f514da1ad40ea8a62857300e402980630c86198c3f287410fb63b3463841038ad643342d38f4e80a700e415c84830206197c3d682d508da001454a868f22ae075416986770c86018c267805300c6174434d90531301133e33b897f15522a9c2e884f51715075632a81d48573040c38980390cee190c0318ec105aa198c1698fe10fb20ae42348a308207197c0818101007111b628987ad0d45040e01c80630c863b0416a81030cc61f6c2368ab915662aac226873c88db1ed43c38ab482070c74732864302563c141f58bcb03e2040a16ac4b50f6500e601c86c108da12d433b864300c6197c0e3850d1d821fc4548855f000a145429089a305aa198c3ec8e592022133a16acec105a916662b685db0b3111b63fb846d00c600e476086c10c86198c3ec8e590fb61ed43ee84b5038e14343f889690abe1454290901110de1eec594909b15a521be59d90d90daa2c3a434c63904a61fc4002446d88da1fde18e80390cbe143435187f1007111b601c8ec100c62a8416ac6770a1a071c25a86c10abe148416a8b8a807300e40318ec108da29943dd8c3c88db30f433b85cf0ea500e676087f70cee018c32f803910d214bc0f8886f1716158c279814f82562b1c23686a3000a1a3c32a814e90df17444b648698cee173c3dd8b8b09fa299201cc063134621bc01c47f780c61fdc18e8e550fb219dc321865f10d21a8c00284f30a0e2f442e791571d8219dc5298a5b14aa15b422690aa8fef3b0403180390fee21be3dd86770c861a7c0078b1a8f7719dc3dd40398cee43645c5800f007121a625c8e3e908b141c42286b718a1213627e8fe0907719344f5482398a21a8a1f8c6770b9a0fc486647f78b9a1abe2e78a58852b2f1457f8bbd052a1aba316c627055218b430c47bf8b9e25b234ecd350d391eee2e784ff17151ece0e384c68f5b1ec44f28573205a0404102446d8d6e)) (q (ReplayFast.packedGroup 6 0x1a5c3cc83db193a35446608d590aa23aca1a3c621208107e636181f9062a0d6c64d87cd068d0d6e3618ff50ebd07e632986c30cfe144c18d857b03f2136c0ac8d1d0d86056418d8207069217ac20b900509d2060c608813909760d6a0fcc57b03f217542d2849f136117ae361836b06a638ec2fc44e9862a13a43af44db945219843ed87b50c9a07ec26d44e98d8639b428983f302b217ac274464d9e9e3cbc4bc44db9fa23ef44dd857b0c9a23b447584f709b6353c46241f98af628a466e81f88d0f03ec8a7435b9976336464b8bbb005a0d6a33fc1cd0ca6131c2b0849b0cfe199c3ed87b5164a3ba47a789788cff02246548221205d19ce01190448ca715ec15e86148c5b3cbc4b74615840e0572304c6630fb63f4c6a7897c8c073cbc4b34601870e1a6a14ac3e5052917be2e9838904a3094430186011a4d04b6219812c8baf15ec33f450383da18b20e0c5030381170e33d8cc8860f445418345a79f6237e22c4c4af0ca515262f786d289c706342714275834a09d22a1c5150a9113f60c084bd81be2de20e8c65520c105760ae8adb02ba1ae40e882c91a3e235420b8337046728fc81741d183a20414119815d097a041403181d1134617a451c854f15c213f225ec1d1020a12f4119c0631d82162411988b9182a150a2c4c9a3189913f653c8b131fc112f6082806303a212f402b89a31d821e44129c2531fbd12f60ae86b90f71100e844906083a305743be8c1706360744805423385a623420aec063020a12f40ae8233080613f44918c59166113f644789bb189a25144aa84fd1ea63f7c5a780ed0afb126c62b44038a222ca452090e1111e1b22119c15d097a15f425e815d080604145948a4116de2d2c4478c6e82bb08cc0ae457d94c215f44988523128915f62e98c4c8ac713fc2b144bd82ba1b0c16481c5097a32a22b1c5d30d95150e4a0891f0a4624b2265cfcb1e4112f618f8fcb0ec10fa6674831f0e323d92192c3e707d108ce2868c17039a32a482188d50fe640ba0aec10502ba08cc1928163000e3cbc62688ce864b08cc0ae8007064a3cb44b68105097a001c79684cb0afa2312265c1051346001c7ed87db0f6a07ec40b858901da0dfc7ba44bd800e3cb44d1896d039a001c7968fdb0fb61ed426584bd117a45e446544cb9fb61f6c0fd8fab102d0c96119815d000e04142e18325189908ce0828a8902ba001c08286750c7e25d44d18fe10c0a041411980071fb61f6c76687dd0d8a0414265891b0daa142449a4233800e08ca265c1f71f560b92119c60905da40aa0aec063099604142a1823302ba19347968675118a22fc3a988b68467041426585430466058c0fd8f2f0c2a20042c14233820a132c2a18fdb0fb63b34119867515c5150e2a185a70c99150e3438fdb0fb63b342a18563133d150e7ed87db1d9a18fc33a85430bae2134759908f1431150e4df84fd0ce5132e2a1810512d6170c49888cf1296248c47183890996397479a45c382ba19d47ed87db0b863cb445f88c109fe1b2a2e1c91b125213fc2e145438cd2150a343ca270d42272a2a1c543020a1a1c2868f2f12ce269c4da8643149612840e989968d0f289c4e58a2d0d5119fe1c483850ed1150e4b581050cfe3cb47ed87db1d9a158c2eb902b1832150a33fcfdb0fb63b3433f8233189919fe4d6899f09fe19ce4d1902a8c9b233c797894a8b4f24f448d857d89fa170a2b1cc1913fd07e62b18eb303f6127c0fc8f2d1181158e2c48c950b463f6c3ed8f2d102e11bc4d744cb919e42444a54417838a1bc219dd15f0ed50c9608289a28467093c343419b9982337c1198bc282eb0194658415d8cfe169a0acc31b173d046618e81ca820b3634082410f8a0e105a082c1190ac61ac456381050b1e1934628831d0d6a0ce455e8c07107605740ba41058ac604643268c51158e163c3d986b10c4618c4317831d020a043c192830d0e661aaa08cc5630252164c35881590cae158c1d0837f03361ecc031858f158e18bc318833b0996126c35a858f074216a408c8abb0bfd0466603863106721ad46078119015a17fc06780cd0af90cee31c86b70a0e1d9c19d41598336158c1d0837f00c6163c56386310c4619cc3c88159099519ce31c86b70a0e390c19d45638b2611fc35a88708997199c2658562833719cc286819b0f7519ce3dd8a9b0d621eec0fa80110ce51aae355827c8f77143432f80050d8217dc4e984371df911c653485cf14a5105e2988ec282b3056420b84711fc11ece6c686b1061e045c296c52d0b1d1eb60e2830f1b151b267a990f91fbd1ac600782bd001e1ac418d865f0d911ac66c687ad0d621e4402b80630b660d0a3d6c507001e1dce33e87ec8d631ac418d800e8e2729bc7d98a648d93144404286a28d6318e47ec8c3e8d53190c7678c188d4307dc29743a58d820e9234dc4a11f651a1e2e985d512b519fe2e985d5117d182652c85d712e9170e31f86751fb63f843ed85a71a9e174c45f45b38b661e543df45a7918e175c48d41f996a22d2c49881f9136914e6603853907d6436a08cc657023116964e085cd137d07ae0f58c0f014608a2130c07504c10cee6078cd684c31044038826084ff1a341be426184c208fc13f411986760464186459b8cf63e5a2c0c3f70291069e02281a686873f7c1a18fe08acf077c115455f88b641da12cc48315a1) (ReplayFast.packedGroup 6 0x32c7008dcd051e0a2470a8dff17620ffc74e80b51ef614146ed8db701c6078436c4201809a382c0488e0d0846034c05782010db61b943d286f7089108060698c32809b383421180d304ca1e0c3c08f911eee013470080c9019a368c6198d7e809b034c7068ccb199e0a3414782891c0e38546ff82411b46101405a8ddb03c21d34704804d04ee35fc06582fd0402373217ec09f01320db41ee802507823a542ce919084ef08dc61742419bfe38340628d7f1c2609046ed82771d4109960698e0d015e11042028da301920bf470042139c1a384421180511b460314063805b1afe373470680d3015e084a10ac48f1c1d084e02787830efe3e442f6800100b1016e0698e0d015e111a028ce0d1c22108c06980af00d2016c6dd8051032a084a02dce0d1c22108c06980af013e027404c82651b9a032c20f8d7f1c0200a410a855300b5085610a8d7e866f2f246ff42659c22062c0348e0d0846034c05783c70427084c132877f099211041ff8405066d0f1e0d780d3009e35fc0328875091e1572069ce0d01a6383c1c9c3d11c25034e1e18e0d013e332c6678e1307aa0f1c6bf8e09019a0314065836d091238046d18dcd0782123c2438e110a96062c6dd805107260a3c70a80d30b410e4e706842300d202bc37d826507fe101426483379d3e382a069c28901a637fa192c3cf1c2509b61eb8e12849319c405a825f04c6376c5e78dfe842b08dc70042019ef636da0ffc77f1fd1079e6118c210d2d07760ee82e70402003c1c984f90d7607540ee820103ce0b4c2908215064a07fc1f941dd83ba114210aca8109f629b20eec1dd000e08520eec1dd042b3b2427c41dd87e60cdc1ff820103ce14840fb8681056e05fc3318c630c0e440c3a88e75042a471c124826d04e20774014864c82ff0adc0fb86810fb61f9439f8ecd02fe09c2281c395002d08061f985410a061a0462682008a830e4c33e84f30fd9140e279831b072619f464884f887e723bc27d88ea872b001c79742018a82299a0f3c33703ce13e40f38201072a022406f8503063a13cc73285f503e22f2c1f986810b490fce20c812b87e604ac1f545a5989a169233fcc4d11dd17d63408d64872b037c53c84fb0729140e03184f994d613ec53f4477867202b220dd05900090e5606f8a66866f46d427c8a56864b0c8c29041e78c6e13cc35d832503ce2f3433e839283cf2e7c0f34325863a08064b784fb12e505fe88182e505ae1d0488b8ff903121f9c27d901682270cdc6bc40978012025c7a486f481bf18e404480df022639bc31486891d51044e34281018a260c7463d810081bf0224289831d037240b44418d55022605fc0cc820101be10c4846810082273d0c1ca85131aaa03d423b40df81be106c089427584ea05f212ecf030649083e3618fed0672140c56f8d2d04ba083c18681a903c232a45d982be8b230734286831b057e0ff414544e78cea437a272c4e519f11386317863101d511ce1038cc108c743a44a481f713910e8e33d8f0300ce027c77883a286f71a0c7288fe084ff07c40ae4205800e3cb20e0d05d1cee41740e08bb10bf5070631c81c10d8605620e0c20503821b4c3648fc720ba01dc5528279096e0fe213cc20304020092102c58f1dea417484685730382139c36986c91f8e00142c983a113ed070613c81c10d1e1a541028bf884f34174317913304fe11ca0e0c1c10bea072a0e0d05d1d5201dc2fb83f90d1a1b0c055809f085e07042758c7508c6311c167420589ca0dec27085910cfa17dc7a38ef51d52013413c86390cfe0812369c6c10bee3bd4218910b1d51017e05c805e8d932f94298900c8d6322ec40481f7130515f685989ac84a309442be8fde8d573c542fb46a98736001234dc50d22cd1a1e03186628cff125424881e48ce7027404d833c89af108420084d68ca700bc02c8c530172373a326c0b10f921ca2310cf7d05c9182608b865d104a007400c801100363c5a140cc1f056a0a0223bc1ad004a080c23b44e98cba13a216dc2db2091180e36187a681f330d407c8c26864f3aa42c7804d064d133e18e8669038e022434384cf1cf917ae33a897c8b4b169449384f71265169627a89248a6b07ec83f44e985b61d2226dc31b038a1a1a25ecbb3050110de08b8d8b007a052a20bc0dd180e1ad41b943b1814e02a42f9439d8c660c9a1adc089063a2f2c043900286af005c0074335876211548a740878a26021c81b42c78a26021c1ce42a781661fba00bc063002d06ce29a8a328247144c18d8fb7097a380a06fd0751dc1005e7608653002e048c18d85130d720d1c6948089054e0b1c1ab8c9f1c06037c89889ef06b5048e0e280170d72194c18d841706ca06cc19b8335086e44c464080811f6e03d409144378d7244c45d54417802e06cc1668c07190106ce00b86b90ca6144c18d834906c2105c03880810cf61a5c1a385c10c3210dc15180ad22ae3cec64e8cdf1a6206a40d28d51189631cc06081b2882f0c6c32980170d72144c7db8e0301ea0d6a091c1231dc10d6e1a385c1034a3b842728418802f071400b41f98ce62ffa00bc653002e02242898e03059232a45da8e84802f071400b40e58d8639aa00bc67f0ca61b0c73681f9002e0c7c0d580e521aa17643b08603217a190c30440178636194c361867f03f21a1c2bd812b040e144c74e8009002e)))) (q (q (q (ReplayFast.packedGroup 6 0x108c2a3809b1b7e036c3ab409b82d602d46d1403d813602ac70880791c1e383401e8dbb0846151c0c887b70e1e1c1428e84c909aa3a74705403d824200f46bf40ab8156373409980ab1b9a125c6dd8e0d1afe032c62940c59ea20312055c277030e383403c8e0f0fa61c747bb874d1b4605ac6228dbe80f312e4017403d82da20e46d1402f807a04ec6bf81371b9a02ac7048325005e02e402c86e50dee3834244876b1c2100f670780fd0eba02ac704803d1afe0f3406785e1223603b40698a9500f20a74169865b1c3d01e607e875d1c1e02ac704803d1afe0f3406785e101da00046658ccd199e10dc274865d022e2ab45fd891700f2031c6c48c3881a702ac7048e0f007a35fc1e680cf0eba1eb448940cf81da03f4055875d007a38247078d7f079a333406380cf0b3e174447e8afc819f02ac7048e0f007a35fc1e6875d04be0c746bf86a30ec605c46d140cb82ca1b6c3eb8dbe818f07743a7912d05a2466c14e40ab80fa03d407e804b0f320db41d68025181e031c28980df1c1e0db40008ccb199e384c2e38d7f07ae02ac42c89051212127c3ae891081571c3405582a306cd031e07e8ccb199e182c0f18134807b000401e40c58f6e026a04eca9f013705946df40938f6e36ea048c16d1b45020e0998dcc80fb104470940799a4607e202fc0b7079601ea02dc4250846385450a8e10809b10345a1400180b6368c0648e01000238440268dcd1c1a152c21180d300be1634391405f800238440268dcd031638342a580af0369016e0008e11009a37340c58e0d0a96108c06980af04821104028c7cf0f090136026809f013602745d980cf1b463804028825f04c637fc0f6825680a3016c375809b013a027c5d98da3019635fc01480511c1a02bc50982e900fa382470583ff1e1d016e04d809d013e2ecc6d180cb010635fa028c4c91c1a0004708842301a602bc0498da300be373406580cf1afe380402885471c1e02442478dbb00f2389c02d8dbe80f300a402780690e2a3d2c7c886ed049a30bc159807880b7033c70080cb1afe034c02d8762812300047088e0d0a8e383c0ca848f1b7501460498da3000203140488050818b02bc70680d300023844211851d0dd21e14223405f9c1a00047088423015e017a05ac40d22b61d32049ce0d0002384421180af018e373402fc54b0316147438287230369016e02686270c660274665825f04c602d2000ce0d0002382402f8d7f18a61b6c3708f510da2122424b8e0f1b76016c3db8e071b7e336c0c98db7012602560b28dcc8127154480a405f8002382470680af018a032c6d18dcd0912125c7078dbb0aa20a2437686d11591000600080950126122424b8e0f1b7605d4181805f1c0e0db406980cd01960f740868e370cde202a02fc04d0c4e18cc06980af013e026c04e8099199635fc02f8dcd176633946d18e0110b200a43bd82bb01b6097c1318dbf016b169c6ff405f9afe38342a880b51afe034c619805f1b46032442c41759c1a000424b8dbb0912383c2128e151c26034c05781e11afe070c02d8dcd0e1e3d742a886f90e3e129c7af80070c3500060ff800102ea078602680d31c1a026406680cb008238046e6855106da0f744d98e371de2165434c86a7050638520bac0011afe09dc70681c31b9a016c38786f71fd1016e0e18dcd030e01340698e0d015e2efc3aa87b705ce000c6df8cbf0692016a000c09f013a026470380011b4605d46e680cb19ca380414681e1032609da0f0cd7f0052380403480d3015e08dc40241759c0e06bc0f08d7f019a04340ba81ff8912383a0bac1e11afe0334700834b051a06240008da301a638342a8806908a621b40ba886a83c306240008da301a6383401484891c1e15440dbc443016b1b8436890148003034c70680af018a03240638d7f1c0237341a581890912383c02d8001036d016e2a8829b08850136706804d016a368c02d8e0903c2332c6678425084238547058491092a104c78041e1816a368c0f08e0f04d635fc0638dcd1c1a15443fd8003016a368c0638dcd019209ac6bf804d01a602bc24b8dbb10b21e720dbc04f076607fa02dc1e11c1e09ac6bf80b51b46031c6e68e0d0aa20324700804d01a6194c37086e50da21bdc3a58e1500b6024c0db83490696381c3538fef068902d61208099013e013404e82011b9a3394700826b1afe034c05a86708483013470683ff048108061358d7f00520784707804d01a638342a884430dba1b847bb86d117fa36fc17e8e0904ca0ffc202820085fb09ac6bf802901a6110c36e8f7705131d34706426b818a368c706826b1c1210340f08e0f019637342a880d3015e1d3437686ef0da21bdc22080930fa509de24b8dba84d703340268ccb199e0db41ee8e37092216842fd4265815e01ea120c4051c1610346c78e08842736fc100cdf71c150786244804d9c1a027c04d809d1c22108c026854b1b9a032c5d980cf1afe368c70081e101a638340578cc504ed0786026809b013a027c7068e110a9637345d98da307fe1014071d0811c1502d612f826b04c60cdc6ed408381a63e44619404d9c1a38442118213009a382c1ba80b51b4603140648d7f1c020a3c144805b1c2a37fc3c18bb11f22020c2098bcf1c12362435640b59c22383421180b50dde1bdc02d40b59c22084c0268e0b06ea02641008d7f019a) (ReplayFast.packedGroup 6 0x38240178d7f0006020c74986e118a63832001c0011c1200a47058031000600046db8e091c1e11bc01780291c1600d470883691afe00ac0058dcd071a1db437987430dca0fb461980951b7d00d60178003092e12240a640019c1a384c0018db7005e35fc01580291c16108405e83d500b21b9437b80011b76125c24784471c22151c7074001805e35fc70983d5000636dc01580bd00b21b6c7a88f9108220db40058dcd00023e2c3db81951b7e38442198e370076179a017c04b005e383c70680291c16000c6db8e09006e0da41e2840108de0e343b886e31c26018c252402f801605046e6400b805e38342a580c10016368c01e8e09000201441ff8047011600d428a81af0052382c0018db706da010c232851123921f040d08dbb1e3e00ac1f84051805e38342a580c10052382c213818b00a2111201ec0350016368c0178e0d0a9600a4705803d07e100d60178e0d0a9603040148e0b084e000c6db83c3006a382401b8369080200f42208d7f0f060f7c3b78bd51c1d00d61e1802f1c1a152c0c580031b6e0f746bf802b036d00c62008e0c805f00bc70881af000600d2017c4891c2100a601484890062373470680c11c22062c2a581b5005e1c6a026cfc50d6500c60188e0c8077029c7068d7f017a013c000803b1c0e064c35e805b19c20a4c6ff403b855e0c2a018c04d1c1200a401786db18a605046bf402f80523d4401740298006002c6d1807d007600a4704841307ba00c2014c07d005236fc02f8e110322000c6db80d71c1e179437e8f5117de36ec7068895011901f602f80411c21017e0058da300be022403e408d824e373203ec0031b6e383c0058da300be104c704846f006e38341e283ff005236fc06b85e50e061bcc1c7857b040e000c0058da300be104c7048db7005236fc06b83ff1c1a383c2f28037078a11bc38186f3071e376c2bf8e1280bf0134704842f000636dc0148dbf01ae383c2f286fd020e017c6e683fb0992056c046818d0dfe36ec0938d7e80bf000c6db8e0f005236fc06b8185112a3832026c00b0122368a014c029052e3842014ce0d0016368c707854702ce37340c580c1036a1c8c37b804d1c1200a43b5404d8182151c0c581b50e461bdc1e2876a8097000417840419afe383c7068003024a36da018c36f1f0e3a7a017c48901063842005ce0d016e000c6db803100fa383c0178e09078a11bc3a6804d0dd6002c380402f80fa383c70680031b6e00c40178e0b080a10841c9805e805f0db403e8e0f1c1a000c6db8031005200bc70885470846017c3fd83ff1afe3a7c02083dd1f0d00be03e8003005e00d624b814a805f00a41b68001006a01dc0018db7006230cc01783ff1d3e1394264804b1b7d01f6706807d016e000c6db803107be12242478e111b76020c06a87071eee3c2c3a6807b01e638241ff846500821f4203ece0d000636dc0188d7f10723824049802f080a01f470540939c1a35fc41c8e09016e00a42448e0b1c2233443758f5d0107000c6db848f01050246209908080fb0f6c1b780031b6e00a4244848f1c2236ec0ca8f8b0e0e3a4c7bb86e1186635fc02081411b9a12bc7ca8f7a80530f0c000807d012200a203ec3c30002384403e85c7012501f603e9080812b059c6d1407d878610b400083ff082638346d180b7084602546dd85c700f9025603480031b6e000406a8195196e3e2c14387070bce3ddc7bd8dcc812735fc048836f085a33ba048c48904da383a025c0031b6e035c36d86dd020e3ddc0ad80010322063c7088e07085e3a9c675804a81072fbc6dd40798bfe10a42c7404387fe10141d680471b4500f6629851f09ad00a62e38d7e8007333c66580030052368c0008043007a00a46d1800302e6332c6678810807b3f14045403585e235fa014c0030a7e00d4704803d1afe00a46e68e0d00f20f4c25a8e0e80f302c461980ab0dc221f4708404b9bfe1ce47004029807a35fc01480351c12012c00181651b7e01e46dd83a71c1a0db403e802f07fe101473b8e0a80fb38346bf83d3042901e606d818d0ef238346bf802901621b9c36d8cd100f630cc70583ff07a60dbc6538e0e807b020c00180351c12000409d81af0aba0f7424b8300806b00d405880b3010635fa01ac0351b7600f441c8e0c807b04846bf4035806a00f4376807b07fe101c071403d800614fc74986d10f6e2b2404a8dbe805f30cc058880e8007383403c8e0f012615446e6811f00fa36ec0178e0d007a382404980791c1e15446e680030786109421c805b1c2a38041ee8e131afe02ec36e8f7704920242049c03d1c1201e4706802f0126047c6dd809b0842382c1ee80771c26016c42c875d00c6250a04dc0930007000c708819f007a3824706802f00020f742198e131afe104405e80ad050e0272049c03d1c1200bc1ee8d7f1c1a37340018e11007a382403c8e0f005e0f0c0558da302d636fc0c287d30e3e3d7404d8092815703040148c330dba1b847bb86d100f633445fe83ff0425026e00184971c21000e03c8e0f1c1a00bc0018dbb024235fc055809b1b9902ae001811f1b75026e1e1833b17d5000e70680791c1e00bc1e18195015635fc04d8f51018a3e346e68003112d02ae01e8e0907ba00ba04dc3c3017a108c2a38cf2807b01e47078e0d005e0f0c0558e11007a373404d8dbb024222846bf409b8182)) (q (ReplayFast.packedGroup 6 0x2c67ac80ed033207c41f040ab980e037423b409d800e198a04dc569049e07ec2d68e60812f14140d940958d3a0772049c31d0a71024633b8468811b0c7441d408581321e22041c035149101f62e6810280f31b1c1708eb506fe44ac1724065800e3f6a02ec0890b21016e2b6894e80633ef47e8803080b303e4002404b80960eec02d404b91de012c02d8a7b03ae0172025c05b0096075c53f404b800e012c02c8a791e5e02444b987db22ae1ed47668a810c7e020c0f882df0c22019202cc04b000e01f40ee805b20b2455c52b8a81010a40aa025c00700fa077453d8641009625cc03c8fe10cee29f2025c00714f6190433187db0f6a01f4532805b012602340f8804b13ca016453c404b94ae0414025408d800e198c3ed8ecd00fa077416f860d1fc229340464093800e29ec32086630fb63b343da807d03ba2a04815808303e20b7c308806514f2037c046ca57010b173c53e408380fa0774003902b14ca020c7de8ecd03323d0c076837f1eb1020e52b810501fd01f602d808314fe02340428a7900fa024600390851fb629ec8ab8a80810b016c0418a7f000e2c8c0428a7b03e21904310408d80b6214c04680f914f1023602d808314fe023466188ee811b016c0418a7f000e03b4255805b073231ac52b8a6f0ba619e412840838ca2130203cc5d114f901962c28fbb06fe3d0c52b405b91de3ca40328a7b00ba3ca453f8ec11706291c0328a7b0b5e190433087db1f7a016c429800501ba301c19c80ad00f2043c38940799d822994523837f07063b4c52b40659e52153402d405f89363b2a02dc85314f2017c02d8a7f06ae019424d8b8301ee18ec2878015003e0b6463e8117186e162422c8223025a3cf2032ca7900be016c53f8357148e16d403c80ed010628d4797866712e61f6c3f287b50e822bcc0f880648107071456d8c9f15023cb44b9407d8fb601647a6407980b2413a032cf4f14f9016e53c805b2292291c53c805f11de29ec032850f210e16ac2b484ad0f5501962d58a6503ba29dc53e405f91de017c4f08a4714f2019452b405f80be3b2453f4065870a174c2dc81fb1ece093a02fca5714f2174c33f405d80ba29fc2d889e1042e165418b852f000207ec2b38a7880bb29fc2d889e100ba1a844b9405d94fe278410b86430b62227c177831f0d861654164835d195204fc2978f3b0462381202dc8ef06ae29fc0eb8a470b7223bc4f08cfd14f901660fd88ee80972e6453c4035806a071c360804a806b1b040e380351db101464cd858e806b1494293805900b61b04028900d13a6196474b856f1b1a01443608035077644dc632839708f1016e292852907d605e202cc4b30a4e001483183bb1ab901460e3850b152212cc0e386c10e5a0012025c501139d011e31c907a8087391c45b81fd11b50106858894b03ee272a01fc463195500f60d88b5b157d00ee35a85fe8073085c00040379e76216201ace971b1a15bc04b83dd00f100c62268038805f0b2418c833315be34b432b83391952067c10784bc80531ae473685370a2606cc3ba8eb11da6076a001c00b0b26163c6c683a1005e00d400188770a5a046c0f54003805e163c2b98d8d0016000c65e823e8007000c018802f03ae27940828d8d1516163c314862f001618e40f480290146029445785f30bb613c2014cd8d0b1e18bc314863903d200d40eb89e5020a2a2c001800b0b260e840188029005e188c3188c0f02360c341a983b91c7633ac27885db16ea0ad40d58234806b00bc2c785730b260e846c6800b045608fc01a8be30d860b2418a803b181e02a47438036807700d46c686c30062274a01ac00b005e163c2b98d8d045621dc0eb83168007002c6c6803103ae00bc2c78573000608ac43b83b9006900de311862f0222209201ac9d30d860c5a001c3b90b2636342c783a113ca04140eb8031116a303c2b9808516aa0e4401481dd06fe046c5998b850b9e18bc170909f01da000c35b853c8063163c2b986230c6218bc2c983a11b1a279408281d7180e1ad42d48ffb0bee00c406e8865181e02b408d830d1e22427a018c02f001636342c785730d6a16a443b837717c620dc17c40298d8200a2017c9e5020a075c47b40298aea418a010c5271745002e00583dd0b25002e0eb805d007e0eec005802100e601d40388077014602942088db10be634bc5ec8d1f00520b9c08b8797005e38f471c8db31c42370c6de8421016e0a442714029882201dc18b800f1c72226445783e711090086010803f005100ae2a1811d1ba9002e010803f001600a660785768017418c1dd803f00e601dc05080a51b6212e41ee8ea90bee18bc31486230d1a1ad41be81bb227e1824005402187ba00fc01484b902223aa43188e810772008407a814a8043117c0108019003e04cc0cf855b01d61a342ac86b5052e1054207853c805312e422f80210032007c02e83bb007e0ee4014865d023626cc481830d03562c5c03282f7015900a608883b9027e117c00c81d700521264015853b062e2c0435c8319058201944f7836080570ee409f83bb03ae274c361813918bd00a600f86231b51002e1db8639092609a4088802503ca2b1a001c0a1034a13840124001800200d47084001805e010400083c3005e35fc0148e0b07b6383470480bd18a61b9437b89a4800300bc6bf80011c120c9401a8e110002) (ReplayFast.packedGroup 6 0x27423640958cfa141c080831d01c501e6834901108560c8c16987410e761b5c1a6834f211e3a9405f818b0231012633c87f8808b030c2118102806f01a435a8095001e19541bb85bd11ee01240348095001e195435a83770b7a04cc8ab8a8b019600046038035008a0dfc09a83091d82077431c803710ee085c63b80bb03e22c042c58a0f016e407c2af80c901da4632024c069012a003c32a86b506ee16f409991571516032c01a8001180e01141bf81351d82077424d8049006e21dc10b80bb0b16283c4b28a2b02a2174433b80ed00f10126007892f11c2254c46686490cee15b42e882d31cce119c46c40458b2634cc7548b01181e011431c862f0c460124573813322ae01a435a81a3016e04ec1bb81d50b7a1f7c81680c4827705640e4918c816f2b9c35a80b6826b1ad432a800b026a1e7c2ff41358cf618e42c98ea90c5e3912099c1df0d6a455c2d440c5801e0312096c1a7019234242c94049809219ec880405f813a1f6c00386cb205619e402f41278eb61852092c4a314c9027609286c1000e199c24d809d1ac22fc204ec09d025a049c0038fdb024a199c23e8ec11d1629442508b0f16a6175c633412d824e049401a80070cce3f6c52484a11696319425482d5172502761dd8127024a1fc404e8641000e199c7ed8afb09423b045a84127824a027431e8a2f22d237642774125824a3b040038667013a19047ed865f22360eec2d14125800e199c04e864100563b040ee812514ca12842f083bb16d22dc429a893e824b077401580070cce02743208fdb0cbe127c2518769077636444958535169904863168a66823f1a041a8834d04e2062415340218042134208ec0210dbd046e0108f32823300840ec410d80423e62083c021196d0416010824c820700847e440ff80420caa07ec5610fe617f207cc5dd045103de1b8856f041103d622d8046816b1ad405a40f3835a07bc15482c30bf1025601a8341012a0c52037c31505f1017e0378b6700be0c4c57240eb80de2d9c02f81d715c901be03180eb16c201bc4de865f00be2b9444e803500b22d740ee8b3b093e12e46ad8fdf0ba22d92075c06f01a626f2037c06300de2d8406f806f16c204140f88ec11d162c647e98b650b9e0dea037c06f01d5017e02f893b1e522d9c2dd86670fb61ed407a8b6103f603ca07acf2907860012079cf4f16c9017e02f8b67094203ae7608b3a80df24ec03781fb0af62d9c62685b70baa174c4de8b19011203cc3f88b5d093e03aa079c08915ca133c2508b5d01d74154309873480df1aec0eb8ae500de1e8450b406f927616e40fd8c1316c901b6031846280d700d410340659e8644643d185f6805f03b47b5402190be03cc0758063178a1f1c3ee87450cce2ad424d837f004230a4036402181d6018c0798bc50f8e1d1455a837f005e0d2400787dd00ca1f2c39580f500d601bc01084a908fa03fa07ac0f301d600bc1a4800f00c601ac037885f178a1f1c3e587dd0e8a1cac032809d0cce2ad424d837f1eaa01b4010889317720ae4366406d80de01b40ee8c4881e7217c07980eb005e0d24007806301ea1f1c3ee8065013a199c455864110b603e424d80eb20b21e4c43d84a1112503d607980f510b603dc42b80f981d600bc1a4800f0ade36342a280eb00c600bc1a4806f00da3ce47118dc120e2070207bc0f301ea216c42b80eb0cbe106a07ac06f00da15b42e585c9115617442e7883101be221a079c85701d600bc1a4800f00d300d4015402181d6018c333849b004100be075806901ea018c01780f720ce20f2017c0eb00c600bc0348843002e03cc03280f9116100be07a80eb108600bc00b883d0c8601a4343402f805e03da07ccbdf01f103de075806900ca001c07a884311562f7c07e402f83f607f4075806900ca210c40a802f100503d603480eb100e03d4403806901d600d4631885b01ee228c72b83bb10f503de075863f01ed03fe44d8bb9112503f6331864110b503e6842885a81ef1a1c07540f5a2ae318c42d4069908601a43ed87c510ae2f1442f40698c721f6c7e8806b00de03d43618035009601a401780f710cd01a639f806900da207440381f704de174442f40f581ea18e47e8806b00de219c3618035009603de26e8159109d03d676680f5103a20d460c880681eb1ae47e8806b00de170c08c884b1772213a079cf4f19062f12075cf2910c5038e35b882281bb3b040ee40db86361ae40e540d780b20772069c503072a003a067c32f13b1032e40980391081031618b8a8b190a248401c8a028057455c60386b5005621c42b240958cf6025408080c50132004400d83390056019c69982cf1b1a08a413040c59a3e0ccc699858f0c622c0a04ac6b50bee17a43d08094805700ac6d883bb0189031e06385cf0549031e2058884818b00ac791809597b21c8404a841110ba219443088490c821d1a02bc41100ee1e3c71c403b8d061cec17288f703ee25ea015c02b00160f8a015c3a1072226cc01586b50cde17fc3329124805700ec33d8639018a469c1d083911366195c31a844b1aae0ccc18f839f03ba0e6c1bf8f230562163c0f882790016045c25c872702921244076805700c600ac69f8a6480af015c0ee8b2f1ce228f2062c58b000502f67d08364817733ac64440b7947e02b477c8618816b0b0c2f885f881671a0c3d4873b05e5))) (q (q (ReplayFast.packedGroup 6 0x2b408a818305f218e410386910d261a2c31d835306b22db41dd81dd0106008c03180a11982312c6ac8c9d1a62010c0208eb309760514194843b03ce2f0c06a80b9020d008e31c800d040e18dc23180231972020c1ea83d11736051465d402d805a00341428637062e18e431d82071956118c3588043005645bc02083231a0d00b6142861f005a0a8414f9124805b0b9c00a8639001a12dc7eb82071d760b3c55d83f7015e045c20483bb010600b45c38b9b172e2e3c5db80331d66061c21e888100f500b60068ebb157612dc1fb8015022e0eec01680830c72081c17382b10c6e18ec0338c791926118c35883d3005619140204067802a0eec0418639040e3f5c31d806719722f5c61583d307922efc65d8cb30e0e04f41d58f7718120ffc7bd4067802a0eec0418ebb08122aec25b86390c6e18ec23180a10bbe03ec09e8d4b07921e6469c402d810618e4349863b1a222ea41e48d0b07560db419a40238c7218dc23940158c7218ec006801500ea01c42088d2300ce330467a8bf70056099c6ae882b106620a42ed8d62802b008c00a80cd0439008e00a80cd001a31dc17c80a90d16274a00ac015001a18e431b863b004602641a482c5059a042417c82070146020c0e78bc30336330401684630082005c68e892919ee128464e88fb045d028e04c869103a612e431c800d040e008c08482cd05f20d2400a86170c3a22947588183037e04544128515168e176405180a5178635440cd8d59043e3272052c6390c760c1417f87fe814718e4103863708c623dc5cd8ca30476330204cc023001a1a2c7fd86390c6e18ec1038889062e3aec0e78cab081212e423182ff114d019e00686390c6e1044691882d1981008e006861f002a449439382a123360c3c7eb8639040e045c173868b0c3a17dc01182212141008e31c8637097204f40e78cdf178630846608bf71896035410c4015801a005404c829f0452008c25c868b0d55005614f8fc1019a005400d8067045a0b3c76d83b9019d026614f800d0d2208b40528cf7189e18ec0ee829f014a33dc17d86910c721a4c31b830f029231dc7eb80a301da220c04c89a3029e26ec36587db013a00ea052c61f1b161c9c61d40a3853e3aec7eb86910d26187408b90a11b1609d405140839e52293c05280a701062be42bd8357013a1f6c36582d50215029e52780a701622922053c035014b029c52480a5149e2924037c06f0009029e5278af906ae02743ee80b501ba1b1c33585cd15d60d5c04e87db1f7a3b343da806301123b0456c8b89014e1cd205aca4f06ae02743ed857b15f2042c06e86ca8163330c47340a788d602c2052c0690009028e63b84b719ee2aec2c0408786ae07741294081810e0832015c02b00dd01fe003873c8057020403f802a81431284092408d94721b2a040c081063a399420b408180fe077404e87db00d20204365808d12ea027e2e68978811b034c2e88a84810311d40698a3880ff01bc04e87db01020ce422b8655145e00d4286867b063a02347e28e65001a06f405683fd00fe400a040c5c503ea358426c8721099a1b2a037c029001d01467248e4f09aa3712014c2bd006e1ae408980510c2a00a4028808115b601ba04cc17d1dee0602040c31b03923abc0408ef71f6d01460e2805080c31ebc2aa4051995207140308051013e08ca04bc27b02b9024e18d84fd1c05018618d8e6480a30b044f7807f01a20c6c35c83650052048c09c806102ba30040c040298a62195401480631a5a1ae42e090610a0e024c73c8050812710c45c840518a0e005c06d89ef039201fc13980ed13c6190c16986630fb63b3432582e28053171406d8d2d002e018c51c80291346116c8c583150126057c775854f03a23bd4218854900960fe4352869f1a0a082c50581dd171500a669680db08b6025c283831b062a018c35c80290e4a0d1c3678e9b01da07240408180805334b400b80db08b6462c1fa80970a0e0c6c18a8a3900c6171435c867b165a0d1c0ee8e9b0392020417a80291fc2014422a40938a0e1ae4275840309da189423084310b820fe475789ee80a30eec2a740478bc6043200cc2bd035a002400c8051062e003c1158a8b01960cfc32a8673016e301c35a867b008e18e41bc83c100160672028c317045600040078a8b01960c745f281311c5a02942cb8e2f055210d41f5827d1c4a07c411c80be808f0c740d686330c4e18c468282dd1d52039c1d486ab0d1a1a8a00cc0091dd60eec0024009835a0af431c80990126006405080a7015206a40d5853320be002402380a3001e04c418b8227000238b4052856f00a20dc2052c3b11516165c71740a38c720c9c892856f0451011e35d864f1d9639ec2428377008e203200cc093013200d400c83bf0a7a19f407a40198032163c2b880031c6d0066049831d013206b415e82030146029400c801d00e2219407c8281224a003a052c093006a0af404c81ad014610cc04a853c81471aec3278ecb0b7a16a42458377061a0ad458b85f8812706b415e80350d6a02d4079802b0a76003c1bb8227067a19b43378a8b0196024a04cc0990d6a028c3138ae70a760dca051c099035a00d400c802b05b9026601a80c50132028405180a50a7a141c12140c5857a3ca4062831715320012062cf29000a12e4628800b022203840a640bf91c2240475e89568177) (ReplayFast.packedGroup 6 0x8600386048003012c011803d004e000404e87db063a001c01080150a0e390c76081dd011a014c04482c7200604ac4414053800e013e3578a84804302743f1872f0fb239643f08e750fb607c41e184f5000e0234010849f00873b04533402180c6001c0218f2118da411c5a2807d0312030454288550b9e0082021c007151100060f8831d000e018c00786c3059201ec00a800106c2021418f8092807b001c01e81dd0086003c04e87db008a0232021c03d03ba001c01186c300f6010c022805e8087001c0118a4100c60114043403d807a005c093800e807b001c04e87dd009600f45e98015008a012201ec09d0fb6001c011803d07fe010c022c0531509010e3ed80070046290401386cb0057001c0158974807b001c52089a30c0a1b2a015c00702fe28da013c00711e2009c06f85131d8200ac1cd87750b2600c63d88b01205a303a015c02b08fd009e760802b02aa009c29f81dd00c623a447c863f1fc2173c47a4027800e23c401a804a800f3b041ab809d0fb63ef40218083000e005430080310fba2a7452940078086020c018857b000e22cc0fd803c800f00c40228043013a1f6c3da8007156a009c18e807514ca020c04e87db17da2c2a022c02700620c7403a80430106028404e87db0f6a001c76f8bc714b9010e3f8802b03ba001c01880432056313449885ef1245010e2e685d30062297201ec09d0fb6001c0188c8f070e1ed47a78579191d00c61ab809d0fb61ed40038027006206640f88f4306fe0d52018c02706ae02743ed87c501da3d340f8808f04960224289841907ca2ef40fd88f4805b01ec00a402781a6027c01180d31d8226ec1ab809d0fb2001c01387c50f6a1b2c0ee897d12f2206c4b7863f156a3d3c2b1809106fe0e041c5896d05ae0a5449c40278fb602741ab402588ca00ac26484f700bd00060e2800f038a071c760802b03ba06bc04e87db0fca1f743a080250002127c518916d0d8e0d4453382b1075e17340168ec1004d00b6003862c804f0d6c5854025838e012a000c1af038e3b040e2802d008a02743f287410fc61cbc00382e7005607742ab80610846009400088a915860d441a780c3012d000601681af0372071c76081c5013a1f8c39781dd0056155c00380610846145408b865d05ce31b428d80150cfa322c22d91ad0a0e2fe476184b90286050409b81670b2a010c041842d060e10fc143822500020c0c84080ff122e0a040408d88804b02743f1872f035e3b040e381dd0aae001c03084230a2a1f8438887db1f7a1ed408b865d006231b428d80150cfa2a94645845b235a141c73c8bf91d8612e409b837502ce010c041842d060e009421f8387047a0f6414380271c96183c22780d9009e04742c281f3023500c60e28ec1038e07740158007013a06bc03080d30fc61cbc2ab84230fca1d041738031105e26241a8803d069e025e1468197020a408419640318386071476081c703ba00ac00381af00c2145408b865d037200c4645845b235a141c0a184eb1d8610b40b385e7044a0a0418140319d82071c0ee802b000e02743ed8523002a017c01885cd166101160ee8a3114ca299c0038061013a1f8c39785570fca1d04173802b069e0d441468197012e224402281570659025e80d85cd14d100b604e87dd000e071c760802b03ba06bc34a831d02de05a401680d30bd61b1c04c804b024202743ed8fbd000e025a04cc0070096127c316402d813a1f7401581dd14821b1c533802d013a1f6c7de80070096025e030851517f2005428b8fb31da2058a049d047009502162978a2680831b0c020407d851e0a64123400d801a03da026c00d009901ee006815880eb00341d2406f801a166a036c00d0779019e00684c280bb00347e24059801a2042021c00d180901060068696807f0034317839c805b127c0254029802e197c0374017801e3b04006803f0a26136c18d802d002e00a404182070d861a5c5cf8a4100c60e8c17580150dea15f40218041089a13dc2508fdb0faa40a41f787db17ba3f440a984df0b7e131201fc615005b005c0168029151100b6041803f1d8202840068083007e30943ec8e590fb63ef402c80170d8600b40ac8b1b14ca2eb400a40598112136c145403f80c600fc02e81cd063201640768b95012e0fa202cc063007e3f6c3ed8ecd00ba005c4f1827f20dd00fe00b8029001a2e0428681cd182e1b1418c82c9074a3f146548015010a024c1b580fd07f60974594402d801a0c6c36182c909962e7c00acf29002a03ac53a80239d8200aa00ac02314ea003c53a8015040a29cc00a85d114ea1a6402f802d10a2035c538401594e629d44b8803f005a29c402580df0eee005201fca7314ea18fc04e87db0f8a1ed4003897100fa19d47608a550ac6298a011ca75007e005c04e87db0f6a001c01480eb0cea008c0ae81f11e9e2c547608563166d008e0118a75007e005c04e87db0f8a1ed4003802901d618fc03e8a72804729d401f8017005203ac04e87db0f6a001c2bd88c31e9e008a01fca75005203ac0318a71057a18fc33a803510a229cc025897100b2174434f8a6280670e1c041402d806a29c2011c9b9040a2d7a00ac0632056173c52a400d828e0054016830f002a3474003800d0c7218dc103803e802b18e400682070c6e005468e806d19550056006802d059a04241628015077e)) (q (ReplayFast.packedGroup 6 0xc6c28681cd00020104263813d18150006002801706c600d400282bd009e000400680492151000e004800303e2001436182bd001e004418d82071602007401881c506be0d94096802f02ed00260018005057a01ac0ee40038006001415e80068007001465780030636144c0204003995a002c0ee8003000a0af4008802900460024013400b8036001401a8069195e019a004c00100ae004a003c1f10006013a002c005005a00240ee8007001e004401880230096009c36586830eca1cec00a82e1022e03b400f806100363fe40fb81af01661e340058000803f003c01886bf0c26440c00d4005805a00240ee8007001e0044011804b000a005601886cb0ffa00ac341873b0eb2009401e901120d2387c323807909ce1e2c28c80ef008d001600a82e101da008400780310036001400080690165001618e800f035a001454c80030972314410183b908be010c4f8803f006d002601180350002001c007801100121d44385802b003e009c0fe8587002d002601680350002001c00780110056007c01381fd00120b7c3de83b4803f00d433a800100ba005c01c856b09ee01943d440098e6e1d0401a8675000214fc0fe908b016603c427f811f056e006a003c02d0046003c01880110012007c0ee87eb0e121e1c014837f001e0e240008e9700a2005c022802100b6001a00fc03500021fc401940098022002400f800100661fc4025401f806a014a004c027001e00c427d86cb0eca1cc41bf803b01da00244e3881f004a0b4400d82b721ba3fe418f81af022e449410891c7048a01543c68062801307c42c9804e800f00240038c5100090046008801f0051004600880010b9a005a00ec01d01ca3aa2008c0df0022009a021c05f05b5005600a801f0a2600a200fc5cf002d005628980150052007c1f38016803f1434007803109e61fac3cd85110056012c74480228007000c0024013871202ca006cb9d001a0c6c07681cd0a1a05ec80581a50919003680580ed039a143418d817b0d8a01bc1b2848b09a60af4674807100b2013401a800f182e3eac00f801301d2022c77882e7062202f4258806d001a013c021407184361fa42fe406f982e1172034c1fb0001018e1e7808280c31274041403f899214f200ac507002900e633e8014806f240c315803e803b003c35440118ba2005a002c005001f1ad42ff801100d2004432b86b5228e00e434d803703ba007400a86790022455c0288001001e013c031403980220b2c18e8e65015500de295801119ce003c000915700a2007400a86790d36013c02984f500c500760089157021d00467b0801080330b4c0124011a2ae1ad400882ad05562e32008c011149a0062008c017003600648ab8051006e007401c8011062d00de2e8802522ae014404d8037000100660148061003200da030c00100c201960fd801a80c300042e9915700a201943a8870b00c23252032c0010036093c012404381060eac0218db91bd637746b983211b91018e2c180618b5a006a02fc161002900060008a8680af0004872403b800200ea029c00114fd01460008a8a809f0004231404980020962022c001097d010e0008482807b00040984031800244d2016c001147900ae0008a928053000452f4027800225ea012c00113d1008e0008a6a80430004432401d8002259200dc00111ed005e0008a8e80230c6c289806e801f00040348b7e800f2a9400a4001801e006c28880010ee60074000801b000e012c232800f0046009c32f801509ea0af40028011002d0076000801b025200a200dc01d00360eec014401d803a006c00780010c0600a200ec0230036001c0ee800f004e0af4361801d004200940ee89bb00c61e541a1402580c625e405d87e10e2e25f42cc8958804300844d789cd13422744882802c804326ec0ee8063068611ec097401d937628a44ce84808037003c3618001013a1f7400380230cbe006c002807b0f4e012c00a87950091006e000800f000e008c36182bd0cbe001403d87a7002a012c4bc896f12fa44144b6400f8046000432f80050042003c00880df1d8211c2008c3311d822662007c0230002197c0028021000e004400785b300622792007c0230002001c010865f000a1a04007809d0fb63ef4004804b093e2fa484f401188ca197c0028681001e02743ed8fbd00c601cc00d8011003a01c403b8db1018e13345f4800913ee012c00a805718d201440a18f9a8043003c01180070002009c06e8017813a1f6c76680630cbe017c365902b10e60254306867722062752003c0350003001c00b809d0fba008400a8001009e1b5452c4001800200840138017002a009401586c100c900ae04e87dd000e011436a802a804b001c0108015002e000415e8045004a19a45334021802e027400080270cfa0174010831b007a0ffc015c7db000e0114015808c807b001c000867d00ba005c04e87db0d82268c046850905d9008603a8000802f000400b8363001d00060258001002e02743ed803d00a607c40108007002e02743ed8ecd05be184c03f80428043001c01040538002005c04e87db000e00840008017007a0c740118089011e144c15f82551fda096c16c9124800300f400380010096014c3ad80890332144c15f841d01da003c1bf809d0fb63ef47258a6680a70004003815d001e02743ed802180422a1452c85cf0119) (ReplayFast.packedGroup 1 0x3ca47608001000600141878019001e00c40ee82bd00221b1c75a800705bd000601a8005057a000c103804f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29427 : (runProg 6 (evenMask 217) (s29427,get4 s29427 0) p29427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h99 h104 h107 h116 h117 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s29427 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z5459,Z897,Z897⟩,⟨Z1925,Z6106,Z1925,Z1925⟩,⟨(R u57 Z2938 57),(R Z7578 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u78 Z288 78),Z4528,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1126 u118 118),(R (R Z5571 u29 29) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2187,Z6302,Z2187,Z2187⟩,(R u62 Z3191 62)⟩,⟨⟨(R u78 Z484 78),(R Z5125 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1384,Z5707,Z1384,Z1384⟩,⟨(R u126 Z2377 126),(R Z6516 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3415⟩,⟨⟨(R u78 Z704 78),Z5239,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1720,(R Z5859 u117 117),Z1720,Z1720⟩,⟨(R Z2581 u58 58),(R Z6813 u104 104),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4212,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z5494,Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z6162 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4668,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z5602,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,Z6348,Z2256,Z2256⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z574 76),(R Z5146 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1558,Z5736,Z1558,Z1558⟩,⟨(R u107 Z2428 107),(R Z6566 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3472⟩,⟨⟨(R u71 Z742 71),Z5263,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5980,Z1754,Z1754⟩,⟨(R u99 Z2656 99),(R Z6957 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R (R Z5521 u29 29) u93 93),Z986,Z986⟩,⟨Z2052,Z6212,Z2052,Z2052⟩,⟨(R u57 Z3020 57),Z7772,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5063 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R Z5639 u117 117),Z1210,Z1210⟩,⟨Z2282,(R Z6394 u116 116),Z2282,Z2282⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u76 Z590 76),(R (R Z5174 u84 84) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1602 u93 93),(R Z5770 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2455,Z6658,Z2455,Z2455⟩,Z3531⟩,⟨⟨(R u76 Z791 76),(R Z5294 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6020,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2732,(R Z7341 u116 116),Z2732,Z2732⟩,Z3792⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1077,(R (R Z5541 u29 29) u93 93),Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z6252,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5100 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5682,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2323,(R Z6444 u116 116),Z2323,Z2323⟩,Z3355⟩,⟨⟨(R u78 Z632 78),Z5216,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1656,Z5827,Z1656,Z1656⟩,⟨(R Z2504 u104 104),Z6708,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3611⟩,⟨⟨(R u65 Z843 65),(R (R Z5424 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1859,(R Z6062 u28 28),Z1859,Z1859⟩,⟨Z2842,Z7498,Z2842,Z2842⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z5466,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1933,Z6114,Z1933,Z1933⟩,⟨(R u57 Z2942 57),(R Z7589 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u78 Z293 78),Z4560,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1132 7),(R (R Z5576 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6312 u28 28),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,(R u126 Z3199 126)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5131 u84 84),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1391,Z5712,Z1391,Z1391⟩,⟨(R u126 Z2386 126),(R Z6536 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3425⟩,⟨⟨(R u7 Z713 7),Z5246,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,Z5956,Z1729,Z1729⟩,⟨(R Z2586 u58 58),(R Z6829 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5502,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z6176,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4689,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5610,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2269 107),Z6360,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3258⟩,⟨⟨(R u76 Z578 76),(R Z5151 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1571,Z5742,Z1571,Z1571⟩,⟨(R u107 Z2434 107),(R Z6584 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3500⟩,⟨⟨(R u71 Z749 71),Z5269,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5990 u28 28),Z1758,Z1758⟩,⟨Z2668,(R Z6992 u28 28),Z2668,Z2668⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4380 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z996 u28 28),(R (R Z5526 u29 29) u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2056 u56 56),Z6224,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3033 57),(R Z7838 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5068 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),(R Z5648 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,Z3319⟩,⟨⟨(R u76 Z594 76),(R Z5181 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1606,Z5777,Z1606,Z1606⟩,⟨Z2461,Z6672,Z2461,Z2461⟩,Z3547⟩,⟨⟨(R u78 Z798 78),Z5301,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1831,Z6028,Z1831,Z1831⟩,⟨Z2744,Z7403,Z2744,Z2744⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4420 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1086,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1086,Z1086⟩,⟨Z2141,Z6260,Z2141,Z2141⟩,(R Z3118 u116 116)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,Z5688,Z1352,Z1352⟩,⟨Z2342,(R Z6456 u28 28),Z2342,Z2342⟩,Z3373⟩,⟨⟨(R u78 Z681 78),(R (R Z5222 u29 29) u93 93),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1666 1),Z5838,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6780,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R u65 Z851 65),(R (R Z5429 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z6078,Z1885,Z1885⟩,⟨(R u120 Z2856 120),(R Z7512 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4176 u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5472,Z917,Z917⟩,⟨Z1945,Z6122,Z1945,Z1945⟩,⟨(R u57 Z2946 57),(R Z7594 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4585,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6328,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5136 u84 84),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1427,Z5725,Z1427,Z1427⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z6550 u28 28) u104 104),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3441⟩,⟨⟨(R u7 Z720 7),Z5253,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,Z5964,Z1741,Z1741⟩,⟨(R Z2611 u118 118),(R Z6844 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4251,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R (R Z5511 u29 29) u93 93),Z971,Z971⟩,⟨(R u71 Z2019 71),Z6184,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7742 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4719 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z5625,Z1182,Z1182⟩,⟨(R u107 Z2273 107),Z6368,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3263⟩,⟨⟨(R u76 Z582 76),(R Z5156 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1585,(R Z5749 u117 117),Z1585,Z1585⟩,⟨(R u107 Z2439 107),(R Z6594 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3509⟩,⟨⟨Z778,(R Z5273 u117 117),Z778,Z778⟩,⟨Z1762,Z5998,Z1762,Z1762⟩,⟨Z2675,(R Z6997 u28 28),Z2675,Z2675⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4392 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5531 u29 29) u93 93),Z1046,Z1046⟩,⟨(R Z2105 u43 43),Z6234,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1235,Z5661,Z1235,Z1235⟩,⟨Z2304,Z6416,Z2304,Z2304⟩,Z3325⟩,⟨⟨(R u76 Z598 76),(R Z5186 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5782,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2472,(R (R Z6682 u104 104) u116 116),Z2472,Z2472⟩,Z3568⟩,⟨⟨(R u76 Z802 76),Z5306,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1835,Z6040,Z1835,Z1835⟩,⟨(R u62 Z2781 62),(R Z7421 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4467,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5560 u29 29) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2157 u58 58),Z6284,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1364 u28 28),(R Z5694 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,Z6478,Z2347,Z2347⟩,Z3382⟩,⟨⟨(R u78 Z693 78),(R (R Z5227 u29 29) u93 93),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1694 65),(R Z5843 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z6796 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3637⟩,⟨⟨Z864,Z5447,Z864,Z864⟩,⟨Z1898,Z6086,Z1898,Z1898⟩,⟨(R u120 Z2860 120),(R (R Z7529 u28 28) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4196,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,Z5488,Z938,Z938⟩,⟨(R (R Z1974 u104 104) u118 118),Z6148,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2950 121),(R Z7630 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4644,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5591,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2238 107),Z6338,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3211⟩,⟨⟨Z531,(R Z5141 u84 84),Z531,Z531⟩,⟨(R u126 Z1541 126),Z5731,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,(R Z6558 u28 28),Z2409,Z2409⟩,Z3447⟩,⟨⟨(R u71 Z733 71),Z5258,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,Z5972,Z1749,Z1749⟩,⟨Z2635,Z6878,Z2635,Z2635⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4319,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R (R Z5516 u29 29) u93 93),Z977,Z977⟩,⟨Z2032,(R Z6194 u28 28),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1203,Z5632,Z1203,Z1203⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6382 u104 104),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u76 Z586 76),(R (R Z5168 u84 84) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1597,Z5766,Z1597,Z1597⟩,⟨(R u107 Z2444 107),Z6614,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3521⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z5288 u117 117),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z6012 u104 104),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2682,Z7207,Z2682,Z2682⟩,Z3780⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4400 u29 29) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5536 u29 29) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z6242,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u1 Z396 1),(R Z5095 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),(R Z5668 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,Z6434,Z2316,Z2316⟩,Z3341⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z5208 u29 29) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1649,(R Z5819 u117 117),Z1649,Z1649⟩,⟨Z2490,(R Z6694 u116 116),Z2490,Z2490⟩,Z3574⟩,⟨⟨(R u1 Z814 1),(R (R Z5419 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1842 u35 35),Z6048,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2825,Z7490,Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4508,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1113,(R (R Z5566 u29 29) u93 93),Z1113,Z1113⟩,⟨Z2171,Z6294,Z2171,Z2171⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1373,Z5700,Z1373,Z1373⟩,⟨(R u62 Z2356 62),Z6492,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3388⟩,⟨⟨(R u78 Z700 78),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5852,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2556 u117 117),(R Z6804 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3663⟩,⟨⟨Z877,Z5454,Z877,Z877⟩,⟨(R Z1920 u117 117),(R Z6096 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7563,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4123 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z5462,Z909,Z909⟩,⟨Z1927,Z6108,Z1927,Z1927⟩,⟨(R u57 Z2939 57),Z7585,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,(R Z4540 u117 117),Z289,Z289⟩,⟨(R Z1127 u118 118),(R (R Z5572 u29 29) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2188,Z6304,Z2188,Z2188⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z493,(R Z5127 u84 84),Z493,Z493⟩,⟨Z1388,Z5709,Z1388,Z1388⟩,⟨(R u126 Z2380 126),Z6524,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3420⟩,⟨⟨Z705,Z5241,Z705,Z705⟩,⟨Z1723,Z5868,Z1723,Z1723⟩,⟨(R Z2582 u58 58),Z6815,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4216,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R Z5495 u117 117),Z958,Z958⟩,⟨(R u7 Z1986 7),(R Z6164 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7676 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4671,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5604 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z6350,Z2259,Z2259⟩,Z3246⟩,⟨⟨(R u76 Z575 76),(R Z5147 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1560,Z5737,Z1560,Z1560⟩,⟨Z2430,(R Z6568 u28 28),Z2430,Z2430⟩,Z3475⟩,⟨⟨(R u71 Z745 71),(R Z5264 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5982,Z1755,Z1755⟩,⟨(R u99 Z2658 99),(R Z6961 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4371 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R (R Z5522 u29 29) u93 93),Z989,Z989⟩,⟨(R Z2053 u56 56),(R Z6216 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3022 57),(R Z7808 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5065 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1212 120),Z5642,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2286 76),(R Z6396 u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u76 Z591 76),(R Z5176 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1603 u93 93),Z5772,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2456,Z6660,Z2456,Z2456⟩,Z3534⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z5296,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1818,(R Z6022 u116 116),Z1818,Z1818⟩,⟨Z2735,(R (R Z7360 u28 28) u116 116),Z2735,Z2735⟩,Z3801⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4415 u29 29) u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1079,(R (R Z5543 u29 29) u93 93),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z6254 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z5101 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5683 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2332,Z6448,Z2332,Z2332⟩,Z3357⟩,⟨⟨(R Z651 u93 93),(R Z5218 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1657,Z5831,Z1657,Z1657⟩,⟨(R Z2505 u104 104),(R Z6710 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3613⟩,⟨⟨(R u65 Z845 65),(R (R Z5425 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6066,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2843,(R Z7499 u116 116),Z2843,Z2843⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4144 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5467,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1934,Z6116,Z1934,Z1934⟩,⟨(R u57 Z2943 57),(R Z7591 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z296,Z4564,Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R Z5579 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2222 107),Z6314,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5132 u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1392,(R Z5713 u117 117),Z1392,Z1392⟩,⟨(R u126 Z2388 126),(R Z6538 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3427⟩,⟨⟨(R u7 Z714 7),Z5247,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,Z5958,Z1732,Z1732⟩,⟨Z2596,Z6836,Z2596,Z2596⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4240 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5504 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),Z6178,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),(R (R Z7736 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4691,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5611,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2270 107),(R Z6362 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3259⟩,⟨⟨(R u76 Z579 76),(R Z5152 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1574 u29 29),(R Z5743 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2435,Z6586,Z2435,Z2435⟩,Z3501⟩,⟨⟨(R u71 Z751 71),Z5270,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,(R Z5992 u28 28),Z1759,Z1759⟩,⟨Z2669,(R Z6993 u28 28),Z2669,Z2669⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4383 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5527 u29 29) u93 93),Z1023,Z1023⟩,⟨Z2083,(R Z6226 u116 116),Z2083,Z2083⟩,⟨(R u121 Z3045 121),(R (R Z7844 u104 104) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5069 u84 84) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1224 120),Z5657,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2297,(R Z6410 u28 28),Z2297,Z2297⟩,Z3321⟩,⟨⟨(R u76 Z595 76),(R Z5182 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1614,Z5778,Z1614,Z1614⟩,⟨Z2463,(R Z6674 u104 104),Z2463,Z2463⟩,Z3563⟩,⟨⟨(R u78 Z799 78),Z5302,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1832,Z6030,Z1832,Z1832⟩,⟨Z2745,(R Z7409 u116 116),Z2745,Z2745⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4421,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5549 u29 29) u93 93),Z1088,Z1088⟩,⟨Z2145,Z6272,Z2145,Z2145⟩,(R Z3119 u116 116)⟩,⟨⟨Z436,(R (R (R Z5105 u29 29) u84 84) u93 93),Z436,Z436⟩,⟨Z1358,(R Z5689 u117 117),Z1358,Z1358⟩,⟨Z2344,Z6460,Z2344,Z2344⟩,Z3375⟩,⟨⟨(R u78 Z683 78),(R (R Z5223 u29 29) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1668 1),(R Z5839 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),(R Z6791 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨(R u65 Z853 65),(R (R Z5430 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,Z6080,Z1888,Z1888⟩,⟨(R u120 Z2857 120),Z7514,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4184 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,(R Z5484 u117 117),Z919,Z919⟩,⟨Z1957,(R Z6130 u28 28),Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4587,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5586 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z6330 u104 104),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z525 76),(R Z5137 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1430 76),Z5726,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6552 u28 28) u104 104),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3443⟩,⟨⟨(R u7 Z722 7),(R Z5254 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5966,Z1743,Z1743⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6846 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4252,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R (R Z5513 u29 29) u93 93),Z973,Z973⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6186,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2963 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4720 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1183,Z5626,Z1183,Z1183⟩,⟨(R u107 Z2274 107),Z6370,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u76 Z583 76),(R Z5165 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1586,Z5752,Z1586,Z1586⟩,⟨(R u107 Z2440 107),(R Z6596 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3512⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5275,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1763,Z6000,Z1763,Z1763⟩,⟨Z2676,(R (R Z6999 u28 28) u116 116),Z2676,Z2676⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4396 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u29 29),(R (R Z5532 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6236,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z3055 121)⟩,⟨⟨Z387,(R Z5090 u84 84),Z387,Z387⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5662,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2308,Z6418,Z2308,Z2308⟩,Z3326⟩,⟨⟨Z599,(R (R Z5188 u84 84) u117 117),Z599,Z599⟩,⟨Z1637,(R Z5785 u117 117),Z1637,Z1637⟩,⟨(R Z2475 u64 64),(R (R Z6684 u104 104) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3569⟩,⟨⟨(R u76 Z803 76),(R Z5308 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1836,Z6042,Z1836,Z1836⟩,⟨(R u62 Z2789 62),(R (R Z7481 u104 104) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4472,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1103,Z1103⟩,⟨(R Z2159 u58 58),(R Z6286 u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3124⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R Z5110 u29 29) u84 84) u93 93),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1365 u28 28),Z5696,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,Z6484,Z2348,Z2348⟩,Z3384⟩,⟨⟨(R u78 Z695 78),(R (R Z5228 u29 29) u93 93),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1695 65),Z5846,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6798,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩,⟨⟨Z868,Z5448,Z868,Z868⟩,⟨Z1899,Z6090,Z1899,Z1899⟩,⟨(R Z2877 u117 117),Z7535,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4197 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z5489,Z940,Z940⟩,⟨(R Z1975 u118 118),(R Z6150 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),(R Z7632 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4647,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5596,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z6340,Z2242,Z2242⟩,Z3231⟩,⟨⟨(R u107 Z535 107),(R Z5142 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5732,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2411,(R Z6560 u28 28),Z2411,Z2411⟩,Z3469⟩,⟨⟨(R u71 Z736 71),Z5260,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨(R Z2637 u35 35),Z6880,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4328,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R (R (R Z5517 u29 29) u93 93) u117 117),Z980,Z980⟩,⟨Z2035,(R Z6196 u28 28),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7759 u28 28) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5060 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u56 56),Z5633,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6386,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u76 Z587 76),(R Z5171 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1598,Z5767,Z1598,Z1598⟩,⟨(R u107 Z2446 107),Z6618,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3522⟩,⟨⟨(R u78 Z787 78),Z5290,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6014,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2686,(R Z7217 u28 28),Z2686,Z2686⟩,Z3782⟩⟩,⟨⟨⟨Z164,(R (R Z4403 u29 29) u93 93),Z164,Z164⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5537 u29 29) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6244,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z398 1),(R Z5096 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5670,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,Z6438,Z2318,Z2318⟩,Z3351⟩,⟨⟨(R Z625 u29 29),Z5211,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1653,Z5821,Z1653,Z1653⟩,⟨(R Z2501 u104 104),(R Z6695 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3579⟩,⟨⟨(R u1 Z817 1),(R (R Z5420 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1846 99),Z6050,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2836,(R Z7491 u28 28),Z2836,Z2836⟩,Z3859⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4511,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1114,(R (R Z5567 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2183,Z6296,Z2183,Z2183⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z5116 u84 84),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1375,Z5701,Z1375,Z1375⟩,⟨(R u62 Z2360 62),Z6500,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3390⟩,⟨⟨(R u78 Z701 78),(R (R Z5233 u29 29) u93 93),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1703 65),Z5855,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6805,Z2560,Z2560⟩,Z3675⟩,⟨⟨(R u26 Z879 26),Z5456,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1921 u117 117),Z6098,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z7564 u116 116),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4124 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5463,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,Z6110,Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R Z7586 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4548,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1128 u118 118),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2216 107),Z6308,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z514 u12 12),(R Z5128 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,Z5710,Z1389,Z1389⟩,⟨(R u126 Z2382 126),(R Z6526 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3422⟩,⟨⟨(R u7 Z707 7),Z5242,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R Z5871 u117 117),Z1724,Z1724⟩,⟨(R Z2584 u58 58),(R Z6816 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3692⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4224,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z961,Z5497,Z961,Z961⟩,⟨(R u7 Z1987 7),Z6172,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z7688 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4676,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z5606,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6352,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3255⟩,⟨⟨(R u76 Z576 76),(R Z5149 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1562,(R Z5739 u117 117),Z1562,Z1562⟩,⟨(R u107 Z2432 107),Z6572,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3489⟩,⟨⟨(R u71 Z746 71),Z5266,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5984,Z1756,Z1756⟩,⟨(R u99 Z2659 99),(R Z6980 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4372 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z991 u28 28),(R (R Z5524 u29 29) u93 93),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z2054 u56 56),Z6218,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3029 57),Z7812,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5066 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1217 120),(R Z5643 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2287 76),Z6400,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z592 76),(R Z5177 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1604,Z5773,Z1604,Z1604⟩,⟨Z2458,Z6664,Z2458,Z2458⟩,Z3545⟩,⟨⟨(R u78 (R u76 Z796 76) 78),Z5297,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1829,(R Z6024 u116 116),Z1829,Z1829⟩,⟨Z2738,(R Z7393 u116 116),Z2738,Z2738⟩,Z3803⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4416 u29 29) u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1080,(R (R Z5544 u29 29) u93 93),Z1080,Z1080⟩,⟨Z2136,(R Z6256 u28 28),Z2136,Z2136⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5686,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6452,Z2336,Z2336⟩,Z3359⟩,⟨⟨(R u78 Z679 78),Z5220,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1658,(R Z5834 u117 117),Z1658,Z1658⟩,⟨(R Z2506 u104 104),(R Z6712 u116 116),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3615⟩,⟨⟨(R u65 Z847 65),(R (R Z5426 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R Z2849 u56 56),Z7500,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4148 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),Z5468,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,⟨(R u57 Z2944 57),(R (R Z7592 u28 28) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4576 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R (R Z5580 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6316,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z519 u43 43),(R Z5133 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,Z5715,Z1393,Z1393⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6546 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3428⟩,⟨⟨(R u7 Z716 7),Z5248,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5960,Z1734,Z1734⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6837 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5509 u29 29) u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6180,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2960 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4704,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1174 71),Z5615,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2271 107),(R Z6363 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3260⟩,⟨⟨(R u76 Z580 76),(R (R Z5153 u84 84) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1579 u29 29),Z5746,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2437,Z6588,Z2437,Z2437⟩,Z3503⟩,⟨⟨Z754,Z5271,Z754,Z754⟩,⟨Z1760,Z5994,Z1760,Z1760⟩,⟨Z2670,(R Z6995 u28 28),Z2670,Z2670⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4384 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1027,Z1027⟩,⟨(R u57 Z2089 57),(R Z6228 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R (R Z7846 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5071 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1228 120),Z5658,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2299,(R Z6411 u28 28),Z2299,Z2299⟩,Z3322⟩,⟨⟨(R u76 Z596 76),(R (R Z5183 u84 84) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5779 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2467,(R Z6678 u104 104),Z2467,Z2467⟩,Z3564⟩,⟨⟨(R u78 Z800 78),(R Z5303 u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1833,Z6034,Z1833,Z1833⟩,⟨(R u62 Z2777 62),(R Z7413 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4441,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5550 u29 29) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2147,(R Z6276 u104 104),Z2147,Z2147⟩,Z3120⟩,⟨⟨Z440,(R (R (R Z5107 u29 29) u84 84) u93 93),Z440,Z440⟩,⟨Z1359,Z5692,Z1359,Z1359⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,Z3376⟩,⟨⟨(R u78 Z689 78),(R (R Z5224 u29 29) u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5841,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2518 57),Z6793,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩,⟨⟨(R u65 Z854 65),Z5437,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z6082 u104 104),Z1893,Z1893⟩,⟨(R u120 Z2858 120),(R Z7520 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4187 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z5486,Z922,Z922⟩,⟨(R (R Z1971 u104 104) u118 118),Z6134,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7596 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z4624,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5588,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z6332 u104 104),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5138 u84 84),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u76 Z1439 76),(R Z5728 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,(R Z6554 u28 28),Z2401,Z2401⟩,Z3445⟩,⟨⟨(R u7 Z723 7),Z5256,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z5968,Z1744,Z1744⟩,⟨Z2613,Z6852,Z2613,Z2613⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4315 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,(R (R Z5514 u29 29) u93 93),Z974,Z974⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6188,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2964 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4732,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1187,Z5630,Z1187,Z1187⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6378,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u76 Z584 76),(R Z5166 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1588,Z5761,Z1588,Z1588⟩,⟨Z2441,Z6600,Z2441,Z2441⟩,Z3517⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5276,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1764,Z6008,Z1764,Z1764⟩,⟨Z2680,Z7023,Z2680,Z2680⟩,Z3776⟩⟩,⟨⟨⟨Z141,(R (R Z4397 u29 29) u93 93),Z141,Z141⟩,⟨(R Z1049 u29 29),(R (R Z5534 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2115 121),Z6238,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u1 Z389 1),(R Z5091 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5666,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,Z3337⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5189 u84 84) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1638,Z5788,Z1638,Z1638⟩,⟨(R Z2477 u64 64),(R Z6688 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3570⟩,⟨⟨Z804,(R Z5309 u117 117),Z804,Z804⟩,⟨Z1837,Z6044,Z1837,Z1837⟩,⟨(R u62 Z2790 62),(R Z7484 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4485,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5564 u29 29) u93 93),Z1105,Z1105⟩,⟨(R Z2161 u58 58),(R Z6288 u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1369,Z5697,Z1369,Z1369⟩,⟨(R u62 Z2351 62),(R Z6486 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3385⟩,⟨⟨(R u78 Z696 78),(R (R Z5229 u29 29) u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5848 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2547 121),(R Z6801 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩,⟨⟨(R u26 Z873 26),Z5449,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1902,Z6092,Z1902,Z1902⟩,⟨(R u120 Z2913 120),(R (R Z7559 u104 104) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4199 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z5492,Z941,Z941⟩,⟨(R (R Z1976 u104 104) u118 118),Z6154,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2952 121),(R Z7641 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4648,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z5598,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z6342 u116 116),Z2253,Z2253⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z538 107),(R Z5143 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5733,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2423 u43 43),(R (R Z6562 u28 28) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3470⟩,⟨⟨(R u71 Z739 71),Z5261,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1751,Z5976,Z1751,Z1751⟩,⟨(R u99 Z2651 99),(R Z6881 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4347,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R Z5519 u29 29) u93 93),Z982,Z982⟩,⟨Z2041,Z6198,Z2041,Z2041⟩,⟨Z3018,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),(R Z5061 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u56 56),(R Z5634 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2279,Z6390,Z2279,Z2279⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z588 76),(R Z5172 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1600 u93 93),Z5768,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2451,(R Z6622 u116 116),Z2451,Z2451⟩,Z3524⟩,⟨⟨(R u78 Z788 78),Z5291,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6016,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2723,(R (R Z7255 u28 28) u116 116),Z2723,Z2723⟩,Z3783⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4404 u29 29) u93 93),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5538 u29 29) u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6246,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u1 Z404 1),(R Z5097 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5671,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2319,Z6440,Z2319,Z2319⟩,Z3352⟩,⟨⟨(R u78 Z626 78),Z5212,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1654,Z5822,Z1654,Z1654⟩,⟨(R Z2502 u104 104),(R Z6702 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3609⟩,⟨⟨(R u1 Z823 1),(R (R Z5421 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1848 99),Z6052,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2837,Z7493,Z2837,Z2837⟩,Z3860⟩⟩,⟨⟨⟨Z270,Z4516,Z270,Z270⟩,⟨(R Z1124 u118 118),(R (R (R Z5568 u29 29) u93 93) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2185,Z6298,Z2185,Z2185⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z5119 u84 84),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1376,(R Z5703 u117 117),Z1376,Z1376⟩,⟨(R u62 Z2362 62),Z6502,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3412⟩,⟨⟨(R u78 Z702 78),(R (R Z5234 u29 29) u93 93),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1704 65),Z5856,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2573,Z6807,Z2573,Z2573⟩,Z3677⟩,⟨⟨(R u26 Z882 26),Z5457,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1923 u117 117),Z6102,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7566 u116 116),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5465,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,Z6112,Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z7588 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z291 78),Z4551,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1129,(R (R Z5575 u29 29) u93 93),Z1129,Z1129⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z6310 u28 28),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5130 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1390,Z5711,Z1390,Z1390⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6534 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3424⟩,⟨⟨(R u7 Z710 7),(R Z5243 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨(R Z2585 u58 58),Z6817,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3694⟩⟩,⟨⟨⟨Z35,Z4228,Z35,Z35⟩,⟨(R (R Z964 u67 67) u84 84),Z5498,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),Z6174,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7693 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4688,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5609,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6356,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3257⟩,⟨⟨(R u76 Z577 76),(R Z5150 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1563,Z5741,Z1563,Z1563⟩,⟨(R u107 Z2433 107),Z6580,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3498⟩,⟨⟨(R u71 Z748 71),Z5267,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z5988,Z1757,Z1757⟩,⟨(R Z2661 u116 116),(R Z6990 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4376 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z992 u28 28),(R (R Z5525 u29 29) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2055 u56 56),Z6220,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),Z7814,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5067 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,Z5645,Z1222,Z1222⟩,⟨(R u76 Z2288 76),Z6404,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3318⟩,⟨⟨(R u76 Z593 76),(R Z5178 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1605 u93 93),Z5774,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2459,(R Z6668 u116 116),Z2459,Z2459⟩,Z3546⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R Z5299 u117 117),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1830,Z6026,Z1830,Z1830⟩,⟨Z2740,Z7398,Z2740,Z2740⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4419 u29 29) u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1082,(R (R Z5545 u29 29) u93 93),Z1082,Z1082⟩,⟨Z2140,Z6258,Z2140,Z2140⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,Z5687,Z1341,Z1341⟩,⟨Z2339,(R Z6454 u28 28),Z2339,Z2339⟩,Z3372⟩,⟨⟨(R u78 Z680 78),Z5221,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1659,Z5837,Z1659,Z1659⟩,⟨Z2507,Z6779,Z2507,Z2507⟩,Z3616⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z6070,Z1879,Z1879⟩,⟨(R Z2850 u56 56),(R Z7510 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4160 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5471,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1942,Z6120,Z1942,Z1942⟩,⟨(R u57 Z2945 57),(R Z7593 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4584,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6318,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z522 76),(R (R Z5134 u84 84) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),Z5716,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2391 126),(R Z6548 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3430⟩,⟨⟨(R u7 Z719 7),Z5251,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1738,Z5962,Z1738,Z1738⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6839 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4249,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u67 67),(R (R Z5510 u29 29) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2018 71),Z6182,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z7740 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4716 u117 117),Z334,Z334⟩,⟨(R u71 Z1175 71),Z5616,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6364 u28 28),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3261⟩,⟨⟨(R u76 Z581 76),(R Z5155 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1584,(R Z5748 u117 117),Z1584,Z1584⟩,⟨(R u107 Z2438 107),Z6592,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3505⟩,⟨⟨Z758,Z5272,Z758,Z758⟩,⟨Z1761,Z5996,Z1761,Z1761⟩,⟨Z2674,(R (R Z6996 u28 28) u104 104),Z2674,Z2674⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4391 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5530 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2091 57),Z6232,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7849 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5072 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),(R Z5659 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2300,(R Z6412 u28 28),Z2300,Z2300⟩,Z3323⟩,⟨⟨(R u76 Z597 76),(R Z5185 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5781,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2469,(R Z6680 u104 104),Z2469,Z2469⟩,Z3566⟩,⟨⟨(R u76 Z801 76),Z5305,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1834,Z6036,Z1834,Z1834⟩,⟨(R u62 Z2780 62),(R Z7418 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4453 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5559 u29 29) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2151,Z6280,Z2151,Z2151⟩,(R Z3121 u116 116)⟩,⟨⟨(R u26 Z450 26),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1363 u28 28),Z5693,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,(R Z6476 u104 104),Z2346,Z2346⟩,Z3380⟩,⟨⟨(R u78 Z692 78),(R (R Z5225 u29 29) u93 93),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1692 65),Z5842,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨(R u65 Z856 65),Z5444,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z6084 u104 104),Z1897,Z1897⟩,⟨(R u120 Z2859 120),(R Z7522 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4188 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5487,Z926,Z926⟩,⟨(R (R Z1973 u104 104) u118 118),Z6136,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2949 121),(R (R Z7625 u104 104) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4632,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5590,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6334,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5140 u84 84),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5730,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2404,(R Z6555 u28 28),Z2404,Z2404⟩,Z3446⟩,⟨⟨(R u7 Z725 7),Z5257,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z5970,Z1746,Z1746⟩,⟨Z2620,(R (R Z6876 u104 104) u116 116),Z2620,Z2620⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4316 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R (R Z5515 u29 29) u93 93),Z976,Z976⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7755 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5058 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,Z5631,Z1193,Z1193⟩,⟨(R u107 Z2276 107),Z6380,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u76 Z585 76),(R Z5167 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1589,(R Z5764 u117 117),Z1589,Z1589⟩,⟨Z2443,(R Z6610 u104 104),Z2443,Z2443⟩,Z3519⟩,⟨⟨(R Z783 u12 12),Z5285,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z6010 u104 104),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2681,(R Z7097 u28 28),Z2681,Z2681⟩,Z3778⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4399 u29 29) u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1072 u117 117),(R (R Z5535 u29 29) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),Z6240,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z392 1),(R Z5092 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5667,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2313,(R Z6432 u104 104),Z2313,Z2313⟩,Z3339⟩,⟨⟨(R Z621 u14 14),(R Z5192 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1640,Z5818,Z1640,Z1640⟩,⟨(R Z2480 u64 64),Z6690,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3572⟩,⟨⟨Z811,Z5312,Z811,Z811⟩,⟨Z1838,Z6046,Z1838,Z1838⟩,⟨(R u62 Z2792 62),(R Z7486 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4488,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5565 u29 29) u93 93),Z1108,Z1108⟩,⟨(R Z2162 u58 58),Z6292,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1372,(R Z5698 u117 117),Z1372,Z1372⟩,⟨(R u62 Z2354 62),(R Z6488 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3386⟩,⟨⟨(R u78 Z699 78),(R (R Z5230 u29 29) u93 93),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5849 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2548 121),Z6803,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨(R u26 Z875 26),Z5452,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1919,(R Z6094 u116 116),Z1919,Z1919⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z7561,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4200 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z5493,Z942,Z942⟩,⟨Z1977,Z6160,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z7648 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4660 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5600,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R Z6344 u116 116),Z2254,Z2254⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z573 76),(R (R Z5144 u84 84) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1553,(R Z5734 u117 117),Z1553,Z1553⟩,⟨(R Z2427 u43 43),(R (R Z6564 u28 28) u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3471⟩,⟨⟨(R u71 Z740 71),Z5262,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,Z5978,Z1752,Z1752⟩,⟨(R u99 Z2655 99),(R Z6883 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4348,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R (R Z5520 u29 29) u93 93),Z983,Z983⟩,⟨Z2048,Z6200,Z2048,Z2048⟩,⟨(R u57 Z3019 57),(R (R Z7764 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5062 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u56 56),Z5636,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2281 76),Z6392,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z589 76),(R Z5173 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1601 u93 93),Z5769,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2454,(R Z6656 u104 104),Z2454,Z2454⟩,Z3528⟩,⟨⟨(R u76 Z790 76),Z5292,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6018,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2725,(R Z7322 u28 28),Z2725,Z2725⟩,Z3789⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4407 u29 29) u93 93) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1076,(R (R Z5540 u29 29) u93 93),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6248,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3071⟩,⟨⟨(R u65 Z418 65),(R (R Z5098 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5681,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2320,(R Z6442 u116 116),Z2320,Z2320⟩,Z3353⟩,⟨⟨(R u78 Z629 78),Z5215,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1655,(R Z5824 u117 117),Z1655,Z1655⟩,⟨Z2503,(R Z6704 u116 116),Z2503,Z2503⟩,Z3610⟩,⟨⟨(R u65 Z840 65),(R (R Z5423 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1853 99),Z6056,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2839,(R Z7496 u104 104),Z2839,Z2839⟩,Z3861⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4524,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1125 u118 118),(R (R Z5570 u29 29) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2186,Z6300,Z2186,Z2186⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z481 76),(R Z5121 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1381,(R Z5704 u117 117),Z1381,Z1381⟩,⟨(R u62 Z2365 62),Z6512,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3413⟩,⟨⟨(R u78 Z703 78),Z5237,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1712,(R Z5858 u117 117),Z1712,Z1712⟩,⟨Z2576,(R Z6808 u28 28),Z2576,Z2576⟩,Z3689⟩,⟨⟨Z887,Z5458,Z887,Z887⟩,⟨Z1924,Z6104,Z1924,Z1924⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z7568 u28 28),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29427 ok29427)
