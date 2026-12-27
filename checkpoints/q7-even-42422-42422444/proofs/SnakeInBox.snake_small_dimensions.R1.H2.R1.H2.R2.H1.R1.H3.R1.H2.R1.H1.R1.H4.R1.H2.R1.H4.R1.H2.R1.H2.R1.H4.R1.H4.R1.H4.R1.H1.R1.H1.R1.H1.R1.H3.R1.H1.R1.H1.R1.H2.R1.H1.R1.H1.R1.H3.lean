import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41933 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682626059) (lf 7231889380094826070054) (lf 90117)) (node (lf 1026915284114751620) (lf 15033172008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464460) (lf 136352327729216) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177905) (lf 1130512370872401982) (lf 16175177905) (lf 16175177905))) (node (node (lf 614411) (lf 10469212184) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 9371864818334892130348) (lf 4228243499) (lf 4228243499)) (node (lf 119311441748119) (lf 1026932871938129996) (lf 119311441748119) (lf 119311441748119)) (node (lf 137455329968348) (lf 792723697592205320) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10403111059) (lf 1008923970718318616) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 1117009263874179124) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364418639) (lf 9371981942711529554020) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408169) (lf 7453250294686092181516) (lf 3408169) (lf 3408169))) (node (node (lf 14832345243) (lf 125354795368476) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1130514567211335702) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 828752501456273430) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204357) (lf 126450682724363) (lf 8781505954281794551846) (lf 1204357)) (node (lf 1035927981061849222) (lf 1117019159478976552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 126457528238156) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1130525565817438282) (lf 2023635) (lf 2023635))) (node (node (lf 112710479093893) (lf 954857684640038936) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 100061598367796) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061472918) (lf 9150593983432754987092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3252619) (lf 101166881308680) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 1080990361923141656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 434221) (lf 1117018059967332404) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 138000520839176) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 7969669061156398088212) (lf 3473717) (lf 3473717))) (node (node (lf 1302679) (lf 8486466129995403804700) (lf 1302679) (lf 1302679)) (node (lf 8412670172895966150788) (lf 16107044922) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16108011748) (lf 1130525562596212762) (lf 16108011748) (lf 16108011748)) (node (lf 3539301) (lf 8191147084731138834454) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 9328869434) (lf 7969876242132420296752) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 1026915279751774252) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 14362165334) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 972854491231649800) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 1116992771199516696) (lf 647215) (lf 647215)) (node (lf 3557187605) (lf 126450682773556) (lf 3557187605) (lf 3557187605)) (node (lf 136903762043093) (lf 9371954913417183887446) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244301) (lf 122052099571720) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 85765799706652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 1116992771199549494) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504023779) (lf 1130496974353940492) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 747678907372978196) (lf 3227973) (lf 3227973))) (node (node (lf 105563720745104) (lf 963864884028997672) (lf 105563720745104) (lf 105563720745104)) (node (lf 1663051) (lf 1026938369496236090) (lf 1663051) (lf 1663051)) (node (lf 1080994217999302828) (lf 1130507971215212582) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3408241) (lf 8781650060673777647638) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 1144031962425442390) (lf 999917876880851032) (lf 188423)) (node (lf 130303739125925) (lf 94564040261676) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 126459138850916) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 747680004065902600) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473609) (lf 15301640216) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 15301640244) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 126450951569498) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 7969660049559096819724) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 9150404801462079504412) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 7822338321638029361206) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 138001058529300) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 882786896194338836) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 475176) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 1144039658134208570) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735759) (lf 138001058758704) (lf 140203907735759) (lf 140203907735759)) (node (lf 3219847) (lf 7969759141945038684196) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 136348770959400) (lf 7305703377987562766374) (lf 155655)) (node (lf 1368103) (lf 16643981352) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 105560230543424) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1130525565012131902) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 1035913683047514136) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 1035922479141044268) (lf 7449600047) (lf 7449600047)) (node (lf 119311441649815) (lf 1144026463994593356) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640382) (lf 909817289648668680) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161240211) (lf 123151745499160) (lf 14161240211) (lf 14161240211)) (node (lf 3959840795) (lf 1026938369496236084) (lf 3959840795) (lf 3959840795)) (node (lf 105785658223678075989245982) (lf 9372026979807314968678) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 882806691430170636) (lf 3162411) (lf 3162411))) (node (node (lf 14832345237) (lf 139648446742556) (lf 14832345237) (lf 14832345237)) (node (lf 11953940565911115702276) (lf 963875879145439290) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407143526599) (lf 1130534358420930582) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 7010510428015306260502) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 100064886734902) (lf 972868784883367974) (lf 1204359)) (node (lf 22542605918217) (lf 139646433312808) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998051014) (lf 117661971955796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056371) (lf 138004682096720) (lf 2056371) (lf 2056371))) (node (node (lf 7526974222789667537028) (lf 117653515960344) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 100062672109620) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882133) (lf 8855473099850629562452) (lf 66526426882133) (lf 66526426882133)) (node (lf 3482023) (lf 12348686344) (lf 3482023) (lf 3482023))) (node (node (lf 116558702747780) (lf 85765396955164) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738356244535) (lf 1144046255204073524) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556769360) (lf 138001997414408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424567) (lf 6125057704176870785044) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 8486511165991677591580) (lf 12819095707) (lf 12819095707)) (node (lf 12027664488512300269574) (lf 1008918473160097850) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076604459) (lf 1130500274499485732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 972878684648833046) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 9329000506) (lf 972874282441506864) (lf 2483134469)) (node (lf 11476942986) (lf 1144008871808237612) (lf 11476942986) (lf 11476942986)) (node (lf 963886882651390098) (lf 15301640282) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986798679) (lf 747678904554258440) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 125351036928024) (lf 1302673) (lf 1302673)) (node (lf 34638307680295) (lf 918839882200645684) (lf 34638307680295) (lf 34638307680295)) (node (lf 123159866687700) (lf 1035945569153761366) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162383) (lf 5534689831825006821388) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 963856087936040988) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 139650863194294) (lf 8265006136212335362102) (lf 139650863194294) (lf 139650863194294)) (node (lf 15504007331) (lf 1130511268005314572) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 7969759133148945661972) (lf 3227975) (lf 3227975))) (node (node (lf 123158188507280) (lf 1144008871808172072) (lf 123158188507280) (lf 123158188507280)) (node (lf 58829979607107) (lf 123151745499194) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574823) (lf 1130522264866586662) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359091) (lf 7969732114849716273178) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 139647037456474) (lf 909835981749305414) (lf 1368199)) (node (lf 130304007577741) (lf 94565114003500) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 131956831289446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161176) (lf 855766396733407240) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 16643981336) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 16643981364) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832738461) (lf 139646433312858) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 6124994649384040972300) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 963856087936090140) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570617411) (lf 8855392018564662329398) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 137998642053140) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 909808493958610964) (lf 3424597) (lf 3424597))) (node (node (lf 1351717) (lf 123151745237032) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 1144040757645852730) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436235982) (lf 138000521101360) (lf 131957436235982) (lf 131957436235982)) (node (lf 3408255) (lf 7305703376888051138596) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286731) (lf 100064886702132) (lf 891813892429758502) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1117010363385823272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 1080969471202246720) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 1130525565414785092) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000833945388945089052676) (lf 1144000075715018776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 8855446056262632734764) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211661586583) (lf 1117004865827848268) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555360443678942) (lf 101166210138120) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 46731190542357) (lf 1035951066443415576) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439015923739) (lf 123151745499188) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202699579599) (lf 9372063014101892137072) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326251) (lf 6051207677487115059220) (lf 3326251) (lf 3326251))) (node (node (lf 1302559) (lf 8412670146501176623132) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 13690830906) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 1130500273828397082) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 7969741119849947774998) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 1080963975456096310) (lf 828759099868315690) (lf 1335435)) (node (lf 1333088032240467976) (lf 94561892728876) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 101553901350691461298487312) (lf 126458065109076) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9224480056518695862450) (lf 666609712007053320) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253969) (lf 7113965592) (lf 253969) (lf 253969)) (node (lf 131954281685136) (lf 105557411708980) (lf 131954281685136) (lf 131954281685136)) (node (lf 66526426882073) (lf 9372026969911710318676) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178761) (lf 972881979022753800) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 1116978477548240924) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 954863182198292534) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305049) (lf 138003608223752) (lf 15101305049) (lf 15101305049)) (node (lf 3244351) (lf 7305649324896429572116) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 8855473069064303984668) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 1144026463994478650) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 1130514568150859812) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441003) (lf 7453367393773962166294) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 1138778) (lf 972881985465417790) (lf 10000375941)) (node (lf 26941055131661) (lf 7896026213243641315372) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522515988) (lf 16643981402) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 882786895388639240) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 963875879145439256) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 1026926274868150324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007636) (lf 9372026971011221946454) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293455) (lf 6272559594774731063308) (lf 3293455) (lf 3293455))) (node (node (lf 48929945329673) (lf 85769020932124) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 116560447045686) (lf 1581121) (lf 1581121)) (node (lf 195719848542276) (lf 1130525561656688652) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162443) (lf 882806691967041556) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 117653515960360) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 131948912263226) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 138001058709546) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375481) (lf 8191210137324945391642) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541666230281) (lf 1117019160754192486) (lf 8781623067663315697738) (lf 22541666230281)) (node (lf 1062946280693907596) (lf 116559775957036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775721031) (lf 17046683754) (lf 52232775721031) (lf 52232775721031)) (node (lf 16711884985) (lf 972859988789870600) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812111379) (lf 1080976068271767576) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 1026932871938015284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 8855464099248444571744) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178789) (lf 7453160222693544607756) (lf 3178789) (lf 3178789))) (node (node (lf 85772310036618) (lf 85769020981276) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161584323) (lf 9371909859828724056118) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 1130493676490096662) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178841) (lf 8781623037976501747732) (lf 3178841) (lf 3178841))) (node (node (lf 55528894341157) (lf 131948912001064) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 1144046255204073530) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 138001461477438) (lf 1974385) (lf 1974385)) (node (lf 9060024331) (lf 972878685588357156) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548899) (lf 112159514787892) (lf 999900283486847014) (lf 548899)) (node (lf 88859811120685952352403462) (lf 136347495645224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 116561923440716) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1130525565549002822) (lf 2007251) (lf 2007251))) (node (node (lf 95118293082253) (lf 6040125464) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494582086001678942224) (lf 12214255668) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 9150548947436481200212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9408965512754617893054) (lf 792726996127137800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 83418980732527781374738436) (lf 125351439925272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483357) (lf 136347495645236) (lf 483357) (lf 483357)) (node (lf 1144037465621446814) (lf 137999044263944) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3309873) (lf 828744804740546580) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839618) (lf 15033172026) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712081639) (lf 1130512368456482842) (lf 16712081639) (lf 16712081639)) (node (lf 3391845) (lf 7969759134248457289750) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 1138746) (lf 972878685991010346) (lf 1597603)) (node (lf 58827831877675) (lf 954857684640104492) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 139652204838996) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 792710503452475400) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 12214255640) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 117653516009524) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 1144031961552732246) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 999906875724562440) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279848181766) (lf 7822194192156302082076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96114251527134608856825886) (lf 1026920777309962294) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 1130485979237498892) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 828753600833699860) (lf 3440961) (lf 3440961))) (node (node (lf 12953297041) (lf 94561490010152) (lf 12953297041) (lf 12953297041)) (node (lf 1035941177349128326) (lf 1035944469373550650) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 1130496976098770982) (lf 16175177901) (lf 16175177901)) (node (lf 3285391) (lf 7969903249436533407766) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 112159514902604) (lf 111063023091786) (lf 13221666949)) (node (lf 97318390292645) (lf 11543199788) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785989) (lf 15033253984) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114783959) (lf 972858889278226440) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187857) (lf 14227767320) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 14227767348) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 1080987063388209242) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 7231790286609372577804) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442067) (lf 819740897981153308) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575609) (lf 126456051843126) (lf 12953575609) (lf 12953575609)) (node (lf 15369789637) (lf 1130493676355878932) (lf 15369789637) (lf 15369789637)) (node (lf 3375437) (lf 999900282278887444) (lf 3375437) (lf 3375437))) (node (node (lf 12013838499) (lf 12214255656) (lf 12013838499) (lf 12013838499)) (node (lf 113263389532298) (lf 1117015860944044090) (lf 113263389532298) (lf 113263389532298)) (node (lf 110621361578709332299202606) (lf 138000118448170) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473785) (lf 7010510435711887654948) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740061028098951421958) (lf 139647305891946) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907527) (lf 8486457149184428113996) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056413) (lf 792718200033984520) (lf 2056413) (lf 2056413))) (node (node (lf 10134659219) (lf 1080980466318344216) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 1026937269984591924) (lf 12886417590) (lf 12886417590)) (node (lf 52232909938767) (lf 9371981940512506298464) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 7969732107153134878732) (lf 3227943) (lf 3227943))) (node (node (lf 1946378261) (lf 112160655638556) (lf 1946378261) (lf 1946378261)) (node (lf 15235342531) (lf 8855464076158700388406) (lf 15235342531) (lf 15235342531)) (node (lf 15504007367) (lf 138001058545686) (lf 15504007367) (lf 15504007367)) (node (lf 3359067) (lf 8191048005539336503318) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565667) (lf 105560230330408) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886822541) (lf 123158187999296) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317723467824) (lf 134704671424600) (lf 202317723467824) (lf 202317723467824)) (node (lf 94560953106439) (lf 8191246171619522560036) (lf 94560953106439) (lf 94560953106439)))))) (node (node (node (node (node (lf 155653) (lf 126453166161960) (lf 7969759143044550311974) (lf 155653)) (node (lf 125355399856260) (lf 15301640232) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 9371900858127027437632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990128) (lf 1130514569895690302) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1155211) (lf 954848888546885656) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 8412670155297269645356) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 1035940071327088716) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 101166075904008) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 1035945568885194776) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 1144030862041055284) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664186958) (lf 1080990361923174502) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3424553) (lf 7969759128750899150860) (lf 3424553) (lf 3424553))) (node (node (lf 86322065875085) (lf 126454307012636) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 9372026953419035902006) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 137998776270870) (lf 16577781959) (lf 16577781959)) (node (lf 3162463) (lf 7969732112650693017622) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335429) (lf 126453166161972) (lf 7453367402570055188518) (lf 1335429)) (node (lf 126456052375686) (lf 1144040757645852712) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966972615) (lf 13691076684) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 1026915279751708696) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 1008906378532012084) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798001593970114710) (lf 9371954912317672259668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 891809487940616200) (lf 3318163) (lf 3318163))) (node (node (lf 116558702747794) (lf 1144040757645852696) (lf 116558702747794) (lf 116558702747794)) (node (lf 434205) (lf 1080990361923141684) (lf 434205) (lf 434205)) (node (lf 53332690018385) (lf 16845832200) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 8191029990041315360788) (lf 3506485) (lf 3506485))) (node (node (lf 1564831) (lf 1008892084881145884) (lf 1564831) (lf 1564831)) (node (lf 1026937276964839556) (lf 16643981370) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16644882660) (lf 1130534358689366042) (lf 16644882660) (lf 16644882660)) (node (lf 3359079) (lf 882806692101259286) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 126452897726522) (lf 8191237171017337569328) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1035922479140732972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 136353804124246) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 999876089398525960) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 475160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557072917) (lf 7114014772) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 8486529212276024311894) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260685) (lf 999917870841004040) (lf 3260685) (lf 3260685))) (node (node (lf 963857191810515078) (lf 864776894657495068) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140200686117023) (lf 1144014369366425654) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789635) (lf 1130500272888872972) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 7969741118750436147220) (lf 3342661) (lf 3342661))) (node (node (lf 123155906789520) (lf 94564040146984) (lf 123155906789520) (lf 123155906789520)) (node (lf 50032947060803) (lf 1035945568885194810) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 1130512369261789222) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 6125057707475405668378) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 126452897726554) (lf 1071975470918910040) (lf 319495)) (node (lf 130303739125901) (lf 1008900880973905964) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 15301689444) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 765694402843820040) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 15435874328) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 15435874356) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 1080990361923141722) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 8191020978444014092300) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 864776894657544220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 8412634131997808754742) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 1130507970007253012) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 7969876226739257507860) (lf 3342673) (lf 3342673))) (node (node (lf 12013887651) (lf 112155286781992) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 126450951569466) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452495) (lf 1130507971886301232) (lf 140203773452495) (lf 140203773452495)) (node (lf 3416479) (lf 8781415881189735350308) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286727) (lf 94567328546860) (lf 7969786164642314584102) (lf 286727)) (node (lf 56627600613411) (lf 17046683688) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465223) (lf 1144019866924826688) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 1130534361105285182) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 85769020735512) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 94565114265644) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 8412724216084984234060) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884563509310) (lf 90165322481672) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7748434236364146507923) (lf 125351037190168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959775259) (lf 1035945568885194804) (lf 3959775259) (lf 3959775259)) (node (lf 140202833862871) (lf 9372063008604333998182) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195179) (lf 909828289194442764) (lf 3195179) (lf 3195179))) (node (node (lf 14832345229) (lf 8486421093999130017820) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289283) (lf 105559156588602) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 1130493676758532122) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342687) (lf 7231871356900223533078) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335431) (lf 864791188308672523) (lf 999890383050244134) (lf 1335431)) (node (lf 26940786663433) (lf 1144046255204073512) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 14227816532) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 1130525566756962392) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 123151745187864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131954281685164) (lf 1080963973643681844) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106603545) (lf 9371981933915436531796) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 118759604551688) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 85765799608348) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 864791188308705334) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025212121) (lf 138002265882632) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473719) (lf 6493992585651732906004) (lf 3473719) (lf 3473719))) (node (node (lf 14966579355) (lf 9371954881531346681884) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 1026932871938015290) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830516477995) (lf 138001058660388) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539303) (lf 1071957876451164182) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4630618117) (lf 139647037456442) (lf 999895880608383024) (lf 4630618117)) (node (lf 1417261) (lf 819749694074175532) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 15435874394) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 792714901499052040) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 126450682773528) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 954868679756480564) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 9150621006130030886998) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211535) (lf 5682263784414951669772) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1008892084880834588) (lf 13745439023113) (lf 13745439023113)) (node (lf 139650863194270) (lf 864791191127326774) (lf 139650863194270) (lf 139650863194270)) (node (lf 1035953273856082082) (lf 1130512367516958732) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 828759098391920660) (lf 3260743) (lf 3260743))) (node (node (lf 123158188490896) (lf 100059182432296) (lf 123158188490896) (lf 123158188490896)) (node (lf 99739700883462732043010058) (lf 125351037190202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 1130525563401519142) (lf 62129856897071) (lf 62129856897071)) (node (lf 3391859) (lf 828753601236353050) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 139647305891930) (lf 8191264204709729747014) (lf 1630343)) (node (lf 130303739076749) (lf 1080958476085575724) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 139653412798566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25233924184) (lf 882787994900283400) (lf 25233924184) (lf 25233924184))) (node (node (lf 1450129) (lf 17046683672) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 17046683700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927826794610844) (lf 1144046255204073562) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277083) (lf 6272568601973985820684) (lf 3277083) (lf 3277083))) (node (node (lf 711654513434574986) (lf 85767947239452) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6644359235) (lf 9150539923744552026166) (lf 6644359235) (lf 6644359235)) (node (lf 65428391780423) (lf 1130525562193559572) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490133) (lf 7969903248337021779988) (lf 3490133) (lf 3490133))) (node (node (lf 29140078370853) (lf 125351036928040) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495237412451287052) (lf 131948912394298) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 139654084813006) (lf 1130522265537675312) (lf 139654084813006) (lf 139654084813006)) (node (lf 3441023) (lf 7969786163542802956324) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548875) (lf 9328607284) (lf 909828290939273254) (lf 548875)) (node (lf 88859811084653856798556166) (lf 126450683035688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 1116998268758081600) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 1130534361507938372) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017446539126980612) (lf 94560953106456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 9150593961442522431532) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653068487) (lf 9150666036628746534988) (lf 135804653068487) (lf 135804653068487)) (node (lf 1148555360443678910) (lf 891803990382395400) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 46732801155093) (lf 123152416636952) (lf 46732801155093) (lf 46732801155093)) (node (lf 532539) (lf 125351037190196) (lf 532539) (lf 532539)) (node (lf 140202699579551) (lf 137998104625160) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178801) (lf 6124994653782087483412) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 8486457122796149047324) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 14227767354) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 138001058578458) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 8781397859094644441110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 1116992772475125814) (lf 7453277332776530870314) (lf 1597579)) (node (lf 1333091880732491784) (lf 864785690750517292) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12396716473473078771728) (lf 14227947604) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2040053) (lf 738667307118723080) (lf 2040053) (lf 2040053))) (node (node (lf 385041) (lf 131948911951896) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 475188) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1026938369496268886) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 909834881834975240) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 774704901304713244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705583) (lf 963870381587251254) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958095064) (lf 138004682096648) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277119) (lf 7969732111551181389844) (lf 3277119) (lf 3277119))) (node (node (lf 12953313437) (lf 9371981903129110954012) (lf 12953313437) (lf 12953313437)) (node (lf 127008023044291) (lf 963886874261880890) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355938164155175485482) (lf 137999715794980) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457387) (lf 882787995705966614) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 15033524320) (lf 909834889216999492) (lf 11074117765)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 17046683738) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 891794094777597960) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695879) (lf 105560230330392) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 105560230330420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 1026943867054456922) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326223) (lf 6493920523659648335884) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 1080949679992504348) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 12214550582) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542244) (lf 1130534357749841932) (lf 195719848542244) (lf 195719848542244)) (node (lf 3195211) (lf 909828289731313684) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 7113965608) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532354) (lf 139646433181754) (lf 113263389532354) (lf 113263389532354)) (node (lf 69826438291535) (lf 1130507971483648042) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408249) (lf 8781623041275036631066) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79790579942186610048679940) (lf 1144040757645852683) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062944631225090188) (lf 117659287601196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775720983) (lf 136355548954736) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521802424) (lf 1071939182068416520) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127763) (lf 1026937269984591896) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1117004865827602484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 9371972933313251541088) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 675616915288408076) (lf 3195173) (lf 3195173))) (node (node (lf 86871821664394) (lf 1144000075715264540) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235326147) (lf 1008906378532306998) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 1130494776001740822) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227993) (lf 8781650059574266019860) (lf 3227993) (lf 3227993))) (node (node (lf 55528894275589) (lf 136347495383080) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793849485) (lf 112163071557696) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 138001998348358) (lf 62129856716849) (lf 62129856716849)) (node (lf 1138712) (lf 999900283352629284) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328869428) (lf 1071957877524906022) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 139646433181736) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 117661435084876) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1130534361642156102) (lf 2007219) (lf 2007219))) (node (node (lf 112710479126669) (lf 125351036780568) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494649641645491191824) (lf 918834384642424884) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8191327264458147414166) (lf 1080980466318393428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 101166478606344) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670547) (lf 1080989262411497496) (lf 117108525670547) (lf 117108525670547)) (node (lf 532533) (lf 139646433181748) (lf 532533) (lf 532533)) (node (lf 1144037465621381278) (lf 137999715434504) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326257) (lf 7010438369321756573716) (lf 3326257) (lf 3326257))) (node (node (lf 6375596055) (lf 9371900838335818137628) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 15301640250) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712081637) (lf 1130514567479771162) (lf 16712081637) (lf 16712081637)) (node (lf 3424613) (lf 828759098526138390) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 112159514787898) (lf 909828291610361904) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 963864884029063212) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933395) (lf 14362034262) (lf 5704933395) (lf 5704933395)) (node (lf 8523817079) (lf 882782497342062600) (lf 8523817079) (lf 8523817079))) (node (node (lf 253959) (lf 954863182198259736) (lf 253959) (lf 253959)) (node (lf 12282388643) (lf 6040272948) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438565912) (lf 8412724221582542372950) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326217) (lf 972886377069330440) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 774704903854850076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251527134608588390430) (lf 1035927976698921014) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 1130488178260787212) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 7231871355800711905300) (lf 3547567) (lf 3547567))) (node (node (lf 15100780689) (lf 819749693805658152) (lf 15100780689) (lf 15100780689)) (node (lf 1035945575395639430) (lf 116555346772026) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676941) (lf 1130500274633703462) (lf 15906676941) (lf 15906676941)) (node (lf 3309935) (lf 972859988790345750) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 1035945568885194763) (lf 972888582535184458) (lf 13221798021)) (node (lf 97318390292621) (lf 918828887084318764) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 131956428636256) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 999880487445102600) (lf 17114783927) (lf 17114783927))) (node (node (lf 1140957193) (lf 14362001432) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 14362001460) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 1117015860944044122) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 7305577262904345001996) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 7084369465202851627036) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575601) (lf 12214681654) (lf 12953575601) (lf 12953575601)) (node (lf 15369789605) (lf 1130494775867523092) (lf 15369789605) (lf 15369789605)) (node (lf 3391821) (lf 1071957876316946452) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 918834384642424872) (lf 15235063971) (lf 15235063971)) (node (lf 112163810721930) (lf 1144037459110920250) (lf 112163810721930) (lf 112163810721930)) (node (lf 110621361574202983892762670) (lf 1130522265135022122) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3506553) (lf 7305658340891777351716) (lf 3506553) (lf 3506553)))) (node (node (node (lf 106507) (lf 774704900767711256) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 11543593004) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 8855392030659290234956) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 101165404733448) (lf 2007277) (lf 2007277))) (node (node (lf 10403094675) (lf 1117009263874179096) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1035944469373550644) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 1080987063388291168) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 8191093036038052151308) (lf 3260711) (lf 3260711))) (node (node (lf 1946329101) (lf 116558702215196) (lf 1946329101) (lf 1946329101)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 15504007335) (lf 1130507970141470742) (lf 15504007335) (lf 15504007335)) (node (lf 3391835) (lf 6125057705276382412822) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565637) (lf 13690830888) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464516) (lf 125357211287616) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194349) (lf 138003608961118) (lf 16175194349) (lf 16175194349)) (node (lf 94567328481320) (lf 999889283538616356) (lf 94567328481320) (lf 94567328481320)))))) (node (node (node (node (node (lf 286725) (lf 9329000488) (lf 8781415882289246978086) (lf 286725)) (node (lf 1026915284114751620) (lf 15435874344) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097415308) (lf 963875880487796800) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974947) (lf 138001460625470) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 963856087935844376) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 8486466138791496826924) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 112157300310092) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826438225983) (lf 855774093314916360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161207443) (lf 117654858416152) (lf 14161207443) (lf 14161207443)) (node (lf 4228341803) (lf 117653784674356) (lf 4228341803) (lf 4228341803)) (node (lf 105784551419033653416149022) (lf 1117019159479009382) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457321) (lf 7969786150348663422988) (lf 3457321) (lf 3457321))) (node (node (lf 121506572230797) (lf 131951865233436) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953868503918561476612) (lf 12885426234) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781927) (lf 1130522263792844822) (lf 16577781927) (lf 16577781927)) (node (lf 3211615) (lf 6494001593950499291158) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597573) (lf 9329000500) (lf 8191237165519779430438) (lf 1597573)) (node (lf 1035927981061849222) (lf 131948912394280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 136353133035596) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 138003205521488) (lf 2056419) (lf 2056419))) (node (node (lf 112711552966797) (lf 100059182432280) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 1026920777309929524) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 8486529211176512684116) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 972874282441244680) (lf 3350935) (lf 3350935))) (node (node (lf 116558232961156) (lf 139646433312792) (lf 116558232961156) (lf 116558232961156)) (node (lf 368669) (lf 1117019159478976564) (lf 368669) (lf 368669)) (node (lf 1585320401457315920) (lf 138001460477960) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 8781325800401094754324) (lf 3359031) (lf 3359031))) (node (node (lf 1826975) (lf 1035913683048022044) (lf 1826975) (lf 1826975)) (node (lf 1630279) (lf 17046683706) (lf 1630279) (lf 1630279)) (node (lf 16644964582) (lf 1130494776941264932) (lf 16644964582) (lf 16644964582)) (node (lf 3408231) (lf 909828289865531414) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 126450682773515) (lf 8191246178216592326704) (lf 4630585349)) (node (lf 11544125578) (lf 94565113954348) (lf 11544125578) (lf 11544125578)) (node (lf 14430134467) (lf 139652339056726) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 675621309442588680) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187979) (lf 116553870163992) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 131948912001076) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930389) (lf 8855464093750886432854) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 1071975465952673800) (lf 3293453) (lf 3293453))) (node (node (lf 963870385950048390) (lf 10469408796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140200551833759) (lf 7527136373262611120182) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789603) (lf 138001058463756) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 8191102047635353419796) (lf 3162439) (lf 3162439))) (node (node (lf 123158188507292) (lf 1008900880973791272) (lf 123158188507292) (lf 123158188507292)) (node (lf 58829979623499) (lf 117654858416186) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 1130514568285077542) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457393) (lf 6272631660065350516762) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 9329000538) (lf 972885277557784644) (lf 581639)) (node (lf 97318390243469) (lf 1026915279751823404) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 136354743648356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161176) (lf 792716001010696200) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436219409) (lf 868376) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 868404) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 1144040757645852762) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 8781316788803793485836) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 10469457948) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 9371864823832450269238) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 1130512368053829652) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375445) (lf 8191237155624174780436) (lf 3375445) (lf 3375445))) (node (node (lf 15235113123) (lf 116553870164008) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 1080990361923141690) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788341966) (lf 1130512369932877872) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3359103) (lf 828759099465662500) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548871) (lf 94567328596012) (lf 855785095410728998) (lf 548871)) (node (lf 56628540153895) (lf 112156226453544) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 1035933474525855808) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 1130512371275055172) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 1080949679992307736) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365801) (lf 1080958476085837868) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 9150593979034708475980) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310388927) (lf 972867685371379720) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1220629) (lf 139646433181720) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 117654858416180) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025162911) (lf 1117024657037197418) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260715) (lf 101164465651724) (lf 3260715) (lf 3260715))) (node (node (lf 121506572181645) (lf 7896161312436369653788) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311491) (lf 1035933474257109050) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 1130494776270176282) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375457) (lf 7305658333195195957270) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597575) (lf 1035927979182309430) (lf 8191327237512327004198) (lf 1597575)) (node (lf 26940786647049) (lf 1144050653250650152) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502292496) (lf 123159530176596) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859763) (lf 1130534362850115672) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 125351036878872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131953275011216) (lf 1116992771199516724) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526963769431) (lf 1080980466318524500) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 122058139484168) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 10469310492) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956087) (lf 12214288438) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321437) (lf 16844980232) (lf 15101321437) (lf 15101321437)) (node (lf 3522871) (lf 828752501322055700) (lf 3522871) (lf 3522871))) (node (node (lf 12819095703) (lf 9150611967044938924060) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504384708614) (lf 1035940071326974010) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1630363545429098570) (lf 1130507971080994852) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 7969849206241004863510) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630683653) (lf 139647305891898) (lf 8191327243009885143088) (lf 4630683653)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 868442) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 101165002031112) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 7114014744) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 963875879145439284) (lf 65425170161703) (lf 65425170161703)) (node (lf 136354006221012) (lf 9371981935014948159574) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244303) (lf 6051198665889813790732) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 1026906483658752028) (lf 48929945346069) (lf 48929945346069)) (node (lf 1144019871287656606) (lf 9371810780636921724982) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876069) (lf 1130514566540247052) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7969786154746709934100) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 3892740136) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 126450683035706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574767) (lf 1130534359494672422) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424627) (lf 7305658335394219212826) (lf 3424627) (lf 3424627)))) (node (node (node (lf 22541129293829) (lf 1026943869671735392) (lf 999907975236288582) (lf 22541129293829)) (node (lf 792728653582860428) (lf 105564659515436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834291348) (lf 16107044970) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130777) (lf 891795194289242120) (lf 16712130777) (lf 16712130777))) (node (node (lf 1204243) (lf 1026932871938015256) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 954875276826345524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 8486529217773582450784) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 6493929530858903093260) (lf 3293467) (lf 3293467))) (node (node (lf 711654513434574986) (lf 1008892084880883740) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 8486466144289054965814) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1130534358286712852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 972858889278717972) (lf 3359063) (lf 3359063))) (node (node (lf 55528357437477) (lf 126450682773544) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920055308) (lf 136347495776314) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1144046262788341966) (lf 1130525564072607792) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3473791) (lf 855785095276511268) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286739) (lf 105562444922932) (lf 101166210482214) (lf 286739)) (node (lf 88859811120682653817520134) (lf 7114276904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 1144019866924957760) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 1130514570432561222) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017453136398098442) (lf 3489988632) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446953) (lf 9372026947921477763116) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 9372062994310682837068) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555360443547838) (lf 972868784883023880) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 46732801187861) (lf 1144037459110920216) (lf 46732801187861) (lf 46732801187861)) (node (lf 483381) (lf 126450683035700) (lf 483381) (lf 483381)) (node (lf 1144037465621446862) (lf 137998641561608) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211569) (lf 6272568606372032331796) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 954848890023739420) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 14362001466) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175128805) (lf 1130507970409906202) (lf 16175128805) (lf 16175128805)) (node (lf 3514795) (lf 6494019608349008805910) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 105562444922938) (lf 792726998274670634) (lf 1335443)) (node (lf 1400875) (lf 11543150636) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 131955623329876) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 747674506507681800) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 136347495333912) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 112155286782004) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332377) (lf 1035945568885227606) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 107757508788232) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 774704901707366428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705567) (lf 100061598400566) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 1103463281961631756) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 8191093040436098662420) (lf 3309887) (lf 3309887))) (node (node (lf 15100797085) (lf 1144000075715657756) (lf 15100797085) (lf 15100797085)) (node (lf 127008023109831) (lf 1008922871206674490) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 1130525563267301412) (lf 16175177957) (lf 16175177957)) (node (lf 3162479) (lf 7453376400973216923670) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221601413) (lf 1138794) (lf 107764488208452) (lf 13221601413)) (node (lf 3288703013) (lf 8412535047308448284716) (lf 3288703013) (lf 3288703013)) (node (lf 119311307530437) (lf 125359358771296) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 909808493555515400) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 1144019866924613656) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 1116998268757737524) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1035951066443415642) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 1116978477548339228) (lf 32437673631771) (lf 32437673631771)) (node (lf 175926223028272) (lf 123157516910646) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603336999258325028) (lf 1130485979774369812) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 101165002522644) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 136347495333928) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 1035951066443415610) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110620845065368920025317422) (lf 1130512369530224682) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424633) (lf 6272640672762163413028) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9739988966106397196292) (lf 131950724382826) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693858444) (lf 11543461932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106488855) (lf 139654083887216) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 738675003700232200) (lf 2089211) (lf 2089211))) (node (node (lf 3422773267) (lf 1035944469373550616) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 963886874261880884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001951) (lf 1035951066711900256) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162407) (lf 6051225687487578062860) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 100062672404534) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 1130496975025029142) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277145) (lf 6125012669280108625942) (lf 3277145) (lf 3277145))) (node (node (lf 88253503491431971867082756) (lf 139646432919592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886871693) (lf 116561118134336) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713616) (lf 138002266783818) (lf 202317723713616) (lf 202317723713616)) (node (lf 85771235524636) (lf 7969849213937586257956) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1106053) (lf 123154631229492) (lf 7305766428382346068006) (lf 1106053)) (node (lf 100066766635142) (lf 126450951569448) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893198023) (lf 13690945612) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 138002265931850) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 94561490010136) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645491159056) (lf 954863182198259764) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061571222) (lf 8412724220483030745172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 972870983906312200) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 1144039658134208536) (lf 117108525670533) (lf 117108525670533)) (node (lf 532525) (lf 1117015860944044084) (lf 532525) (lf 532525)) (node (lf 9371954918370892693662) (lf 137999849668616) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3375413) (lf 7231799298206673846292) (lf 3375413) (lf 3375413))) (node (node (lf 6375858207) (lf 963856088204754972) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 15435874362) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355549855972) (lf 137999044706330) (lf 136355549855972) (lf 136355549855972)) (node (lf 3457381) (lf 7305703369191469744150) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 117657073008698) (lf 101166881570864) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 94564040212524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 123159664394326) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 909804095508938760) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 963870381587218456) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 123151745237044) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498008) (lf 8486511197877514797142) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3178765) (lf 111056043720712) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 8412490002516081475612) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251522628260181950494) (lf 100062672142390) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024067) (lf 1130493675819008012) (lf 6913024067) (lf 6913024067)) (node (lf 3178821) (lf 7305658332095684329492) (lf 3178821) (lf 3178821))) (node (node (lf 15101075613) (lf 94561892663336) (lf 15101075613) (lf 15101075613)) (node (lf 1035945575865442438) (lf 1080980466318344250) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676909) (lf 134702523793446) (lf 15906676909) (lf 15906676909)) (node (lf 3342703) (lf 8191327228716233981974) (lf 3342703) (lf 3342703)))) (node (node (node (lf 882795696851353733) (lf 117657073172566) (lf 118759604551760) (lf 882795696851353733)) (node (lf 130304007577771) (lf 954857684640153644) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510599237829) (lf 136354475212896) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 1071938082556772360) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473613) (lf 737304) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 737332) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 1080989262411497562) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 7453151215494289850380) (lf 3227927) (lf 3227927))) (node (node (lf 50029859659795) (lf 100066027552796) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526449) (lf 136351656640566) (lf 12953526449) (lf 12953526449)) (node (lf 125909316706469) (lf 1130496974890811412) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 7969849205141493235732) (lf 3178833) (lf 3178833))) (node (node (lf 11476983971) (lf 963870381587218472) (lf 11476983971) (lf 11476983971)) (node (lf 113263322349706) (lf 125351439925306) (lf 113263322349706) (lf 113263322349706)) (node (lf 140203907735783) (lf 1130525563669954602) (lf 140203907735783) (lf 140203907735783)) (node (lf 3539321) (lf 7969741127546529169444) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 85765396856856) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 136350985551916) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 963882476483821644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007261) (lf 972862187813158920) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 1144030862041055256) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 116555346772020) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451407) (lf 1117015860944126048) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 828753600296828940) (lf 3309863) (lf 3309863))) (node (node (lf 10537361557) (lf 10469720092) (lf 10537361557) (lf 10537361557)) (node (lf 15235375299) (lf 9371981917422762115126) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 1130511268676403222) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 6272631657866327261206) (lf 3440987) (lf 3440987))) (node (node (lf 94569074278532) (lf 14227767336) (lf 94569074278532) (lf 94569074278532)) (node (lf 990904631520952460) (lf 126456722931776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192107185) (lf 138004682702958) (lf 132507192107185) (lf 132507192107185)) (node (lf 9328558120) (lf 8191327236412815376420) (lf 9328558120) (lf 9328558120)))))) (node (node (node (node (node (lf 548869) (lf 131950724382760) (lf 828759099599880230) (lf 548869)) (node (lf 125355869642884) (lf 868392) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 1035933474257322048) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1130522266477199422) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 1026906483658555416) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 9371909854331165917228) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415303) (lf 1080976068271882316) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640414) (lf 891802890870751240) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013756563) (lf 1144031961552699416) (lf 12013756563) (lf 12013756563)) (node (lf 4228341787) (lf 1008923970718318644) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424395685918) (lf 9150666050922397696102) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522857) (lf 8191147079233580695564) (lf 3522857) (lf 3522857))) (node (node (lf 10537312397) (lf 136349911810076) (lf 10537312397) (lf 10537312397)) (node (lf 11953940561512599404548) (lf 954868679756480570) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 1130525562327777302) (lf 15503777959) (lf 15503777959)) (node (lf 3277151) (lf 828753600967917590) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138823) (lf 131950724382772) (lf 8191264187117543702566) (lf 1138823)) (node (lf 26940786663461) (lf 136347495776296) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 139651667968076) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 138003608223824) (lf 2056403) (lf 2056403))) (node (node (lf 6346382602072256233604) (lf 426008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607889) (lf 1035927976698888244) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348821) (lf 1035944469642133588) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 111063023042568) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 774704900767809564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 139646433312820) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 138001863180296) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408183) (lf 6125012668180596998164) (lf 3408183) (lf 3408183))) (node (node (lf 10671579287) (lf 1144000075715526684) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 954875276826345530) (lf 56630687883331) (lf 56630687883331)) (node (lf 16644964580) (lf 1130496975964553252) (lf 16644964580) (lf 16644964580)) (node (lf 3424615) (lf 101165136740374) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 7114014731) (lf 8191264192615101841456) (lf 1409392645)) (node (lf 94569476931722) (lf 1080958476085526572) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 15033172058) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 738671705165299720) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 6040272920) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 12885426228) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 9371972927815693402198) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326221) (lf 1071978764487606280) (lf 3326221) (lf 3326221))) (node (node (lf 963870386419851398) (lf 954848888547082268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565935550622) (lf 864791190053584950) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007363) (lf 1130507969470382092) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 828755799856988180) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880251736208) (lf 1116987273641295912) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 58829979639883) (lf 1144031961552699450) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574827) (lf 137999850012710) (lf 69826572574827) (lf 69826572574827)) (node (lf 3482023) (lf 6493992588950267789338) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 131950724382810) (lf 8781623064364780814404) (lf 1237127)) (node (lf 130304007577765) (lf 1035922479140782124) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406036) (lf 15435907174) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25233924214) (lf 101165136265224) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187981) (lf 16107044888) (lf 1187981) (lf 1187981)) (node (lf 105015642742935) (lf 16107044916) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 131948912394330) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 6051207673089068548108) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897477251082) (lf 954848888547131420) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 7896161326730020814902) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 1130514567077117972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391829) (lf 8191246162823429537812) (lf 3391829) (lf 3391829))) (node (node (lf 8338730055520019054755) (lf 6040272936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1117019159478976570) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654084813030) (lf 1130514568956166192) (lf 139654084813030) (lf 139654084813030)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 94567328989228) (lf 882806693175001126) (lf 155659)) (node (lf 56628540203047) (lf 1117004865827602472) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 8855473088855513284672) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 138001863278660) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 8486511174787770613804) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 8486529206778466173004) (lf 122609976631447) (lf 122609976631447)) (node (lf 140203773386943) (lf 1071946878649925640) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29139004497941) (lf 1026943867054456856) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 1144031961552699444) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 1144050653250650218) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 972878683977744396) (lf 3309867) (lf 3309867))) (node (node (lf 990878240020267148) (lf 954848888949997596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 1144019866924613690) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 1130496975293464602) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 747680006884605974) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 100064887128118) (lf 8781623047872106397734) (lf 1204363)) (node (lf 1333091880732508196) (lf 819749693805723692) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12396716465226540220432) (lf 125358553464916) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 1130534363252768862) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 126450682724376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564863632) (lf 1144014369366392884) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287348761) (lf 1144030862041235540) (lf 53332287348761) (lf 53332287348761)) (node (lf 3383707) (lf 130854232637448) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 1026906483658653724) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576148527) (lf 918834384642457654) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321433) (lf 138003205521416) (lf 15101321433) (lf 15101321433)) (node (lf 3211583) (lf 7231862348601457147924) (lf 3211583) (lf 3211583))) (node (node (lf 14966579351) (lf 1035913683316555804) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504854511622) (lf 112157300195386) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1630363545429098538) (lf 1130512369127571492) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 8191210135125922136086) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630814725) (lf 13691347020) (lf 8781623053369664536624) (lf 4630814725)) (node (lf 3288703019) (lf 7822239236948668891180) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522516036) (lf 16107044954) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114800375) (lf 855765297221763080) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 139646432919576) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 105559156588596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007638) (lf 1144031961552863318) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260687) (lf 6124985642184786214924) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346057) (lf 1035913683047710748) (lf 48929945346057) (lf 48929945346057)) (node (lf 139650796011678) (lf 112162400469046) (lf 139650796011678) (lf 139650796011678)) (node (lf 55531981545509) (lf 137998105182220) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342663) (lf 855785094202769428) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 426024) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 7114276922) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 1130500274902138922) (lf 69826438324327) (lf 69826438324327)) (node (lf 3252619) (lf 972878684917268506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666164741) (lf 1080990363735162982) (lf 999910174259544138) (lf 22541666164741)) (node (lf 1062946280693907620) (lf 7822284272944942678060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 16643981418) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 909809593067159560) (lf 16712130745) (lf 16712130745))) (node (node (lf 1543675923) (lf 1035940071326973976) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 963882476215304244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 1026943867457142880) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 7231799293808627335180) (lf 3326235) (lf 3326235))) (node (node (lf 86871888846986) (lf 1026906483658801180) (lf 86871888846986) (lf 86871888846986)) (node (lf 13624713411) (lf 9150548930943806783542) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 1130488178931875862) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424599) (lf 8191327227616722354196) (lf 3424599) (lf 3424599))) (node (node (lf 55528894308389) (lf 7114014760) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793849541) (lf 139646433312826) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654017630414) (lf 1130534360165761072) (lf 139654017630414) (lf 139654017630414)) (node (lf 3506559) (lf 101166076264484) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548883) (lf 1105972) (lf 972878685722574886) (lf 548883)) (node (lf 88859811120685952419553286) (lf 131948912263208) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 9372026958916594040896) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 138001997496390) (lf 2007267) (lf 2007267))) (node (node (lf 95117487743109) (lf 3892641816) (lf 95117487743109) (lf 95117487743109)) (node (lf 91880723694654925561987088) (lf 100059450884148) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804653068439) (lf 8486466160781729382484) (lf 135804653068439) (lf 135804653068439)) (node (lf 1148555359906676926) (lf 1071947978161569800) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 83417800140907063963435012) (lf 1035953265466703896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483373) (lf 7114276916) (lf 483373) (lf 483373)) (node (lf 1008928926440472734) (lf 137998775795720) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244337) (lf 6493929535256949604372) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 8855392004271011168284) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 737338) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999717) (lf 1130511268944838682) (lf 16711999717) (lf 16711999717)) (node (lf 3375461) (lf 828755799991205910) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 1105978) (lf 7969786166841337839658) (lf 1597587)) (node (lf 58827026571307) (lf 918828887084269612) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839167571) (lf 136353669906516) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 765688905285599240) (lf 2007253) (lf 2007253))) (node (node (lf 253963) (lf 139646432870424) (lf 253963) (lf 253963)) (node (lf 3959857203) (lf 116553870164020) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 117654858448982) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 972885277557686280) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546404981246148614) (lf 7084324429206577840156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 96111964126363120197550110) (lf 1008906378532044854) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1130484879725854732) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 6494001592850987663380) (lf 3350935) (lf 3350935))) (node (node (lf 15101075615) (lf 9372026939125384740892) (lf 15101075615) (lf 15101075615)) (node (lf 963883583311200390) (lf 1026937269984591930) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177933) (lf 1130534359360454692) (lf 16175177933) (lf 16175177933)) (node (lf 3244399) (lf 909809593470238742) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 16644137080) (lf 972885284000301124) (lf 11074183301)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 126458870415456) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783975) (lf 81369229328392) (lf 17114783975) (lf 17114783975))) (node (node (lf 927828394321723526) (lf 13690830872) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107957911) (lf 13690830900) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 123152416637018) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 7010429357724455305228) (lf 3227925) (lf 3227925))) (node (node (lf 50029859676187) (lf 1144000075715215388) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691389105) (lf 125356540198966) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848296484) (lf 1130488178797658132) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342667) (lf 972878684514615316) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 100059450884136) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 123152416636986) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110621361578709332567638062) (lf 1130514568553513002) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740061023700435124228) (lf 136348770959466) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 123156845821996) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470535) (lf 139654620758136) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056429) (lf 747682203089190920) (lf 2056429) (lf 2056429))) (node (node (lf 5570256915) (lf 116555346771992) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184567) (lf 1008922871206674484) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701855) (lf 9150621011627589025888) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 7453178237092054122508) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 1144014369366687798) (lf 14161600707) (lf 14161600707)) (node (lf 16040911075) (lf 1130500273559961622) (lf 16040911075) (lf 16040911075)) (node (lf 3342681) (lf 7010456384819777716246) (lf 3342681) (lf 3342681))) (node (node (lf 88255274378863047984037892) (lf 105559156588584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793800333) (lf 12885639232) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317723713584) (lf 16845832272) (lf 202317723713584) (lf 202317723713584)) (node (lf 85771235573788) (lf 8191237164420267802660) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 1138821) (lf 125353654517812) (lf 7969849215037097885734) (lf 1138821)) (node (lf 126455045701766) (lf 1080990361923141672) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 123158993305676) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1130522267282505802) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 11543085080) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645356941328) (lf 963870381587218484) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9076770979996205891734) (lf 8855446078252865290324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 1071950177184858120) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 126450951569432) (lf 85771907383428) (lf 85771907383428)) (node (lf 532509) (lf 1144037459110920244) (lf 532509) (lf 532509)) (node (lf 1144036915261587614) (lf 138000118136840) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3391797) (lf 7453160227091591118868) (lf 3391797) (lf 3391797))) (node (node (lf 1302683) (lf 8265105201110486532124) (lf 1302683) (lf 1302683)) (node (lf 1026937276495052932) (lf 868410) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355549855972) (lf 1130522264061280282) (lf 136355549855972) (lf 136355549855972)) (node (lf 3506533) (lf 7969786155846221561878) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 9060433978) (lf 1071957878195994672) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1008900880973856812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 125358687682646) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 76971182751752) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 1026920777309929496) (lf 647199) (lf 647199)) (node (lf 100067571941522) (lf 125351036928052) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709622509781) (lf 1008923971389489238) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 118753162035208) (lf 3195149) (lf 3195149))) (node (node (lf 118209782210711) (lf 819740897712701468) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372703) (lf 1080963973643714614) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913024035) (lf 1130494775330652172) (lf 6913024035) (lf 6913024035)) (node (lf 3195205) (lf 7453232284685629177876) (lf 3195205) (lf 3195205))) (node (node (lf 15101075601) (lf 11543085096) (lf 15101075601) (lf 15101075601)) (node (lf 8486466157489704943750) (lf 117653784674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906480301) (lf 138001058676774) (lf 15906480301) (lf 15906480301)) (node (lf 3375473) (lf 8781623039076013375510) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 1144031961552699403) (lf 130854232637520) (lf 73735)) (node (lf 95119232770189) (lf 963864884029112364) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 139653010145376) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781943) (lf 738672804676943880) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 15033171992) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 15033172020) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 1144039658134208602) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 666609716033650700) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 7822239228152575868956) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272048) (lf 139650191573046) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 1130500273425743892) (lf 15906676933) (lf 15906676933)) (node (lf 3211601) (lf 7453367392674450538516) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 1026920777309929512) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 1080989262411497530) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 1130534359763107882) (lf 132507192058063) (lf 132507192058063)) (node (lf 3187075) (lf 7010528450110397169700) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352267) (lf 819740897712504856) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 139649520484396) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 8412679180088710447180) (lf 119311441748167) (lf 119311441748167)) (node (lf 1941725) (lf 765702099425329160) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 117653784674328) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 1080980466318344244) (lf 16644513974) (lf 16644513974)) (node (lf 69825364451359) (lf 8855473108646722584676) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326247) (lf 8191102043237306908684) (lf 3326247) (lf 3326247))) (node (node (lf 10537361549) (lf 123155772080156) (lf 10537361549) (lf 10537361549)) (node (lf 8338874188302428700867) (lf 1144014369366818870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 1130512368188047382) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 6493992586751244533782) (lf 3473755) (lf 3473755))) (node (node (lf 125355869642914) (lf 737320) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062962225558880396) (lf 12885770304) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194289) (lf 1130511271360757822) (lf 16175194289) (lf 16175194289)) (node (lf 100059182333963) (lf 828755801064947750) (lf 100059182333963) (lf 100059182333963)))))))
set_option maxRecDepth 524288 in
private def p41933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103c2f98d0319c62f9411c82990e261a7436486f5018646c48dbc15f1b1946d633a8dc71c2e46c420c86fd0d461d341d583af06ce11bc70e841f0a3d46ce0e68248a363074c10951af86ce11ec1d851ad8cea468a8d5c56d075546a688380350491469e0318211224e07341248dcea33b19d4163919d069146960de851aa347125428f519d86b237828cdc415083246666f390c91bc945f62d4836709aa0f428bdc07f04a203740055179a192386214dd17b22ba44cc8a2829b1ba1351636e8132952b03b407991431b1d0a6e8be914922f645148ae867503460d2c1a782e705363512548c073000604ca546d19b01850a6e6bc8251050601fc034917903260a6a407d19d081e34b214dc06101ba09441a8828300fe203c54680d7080e0a6a546c6770cea032c0df86031bee146c2f98dfb152a2a342788a90901f022440785a91be945e61a88d93220e451c010803502ea07f46d580dd009245e404782970d7e46063f08714a2fb45146f0517b80d245ec0ea917d0346460260bd199018530463e786dc981f19d460b8c110b9e303a8d0c6dd233f1f3c36651998d9e462685a8132a303039c8bd808322e601a48a4867506960d3c06b835105ce459c8c4824b232246646f0827d080e35e4030919f01c20a6e06186c90d3a1c4c8c0829aa33f0184203919d84fa463c69680c30be6466e368829b0e331a8c38c51999af2064c6c95197a32a36840cd8d6ea32b064c0cb8d86a327001c1d5400b84fa0a5c891871300160184032869d1aea35fc38490c9047e16a46c0519180fa01fc6c7518f81ca0384696518983aa014c0fe517b810645cc03491490cea068c1a5834f06a20b6417380e701ae459c8bd91891ba235e46f08d930506064c03e840700c2448c0728df6a31b36440c98d76a31337848c48daaa317020c0c3911aa31309346e846d98fbe1b628c3c073230b030c88fd11f0d61460e23d813aa30317cc6fb517f80d245f616c821c8dd71ee4375517b8cea0d3c16c8dab22f337841168d22a2ef19d411c89f50b9e27b28bac1a3069d45ce0ee8248a2e315a41d8516f8cea0d5c16c8348a2db0b1c1a89164a2d709e403186750186448c36683510d420d2437c82c7042144e689c86f4a2d3064c099516782fe451a8b2c297218208428b1c7df0de945868a5915ca2bf1f84373515d8cee456e138915984ea45560439154a2af09d48aac1d70491424e1ef867521920fc470d8e131c520194205836322a238bc20f851b0a3e14842379092a2a71f7c3a25151881601940cb80c30d921b3434e86a10eba1d2421684ef0751453e373914d8fc21b2a8a5c1a30cea0d6c1a55149a28a37f28a3c08502dd4456314861d00ce01a41789114a28b19d40d183590695450e0d49106a28303e40a0513f8dbe1ee437d513d826601cc89dc6d922731f7c35851378fc21b5289ac7e70f9144ce0438244a14f022485351318d461bf2897d0c9094544b63f4912b8fc61eba88ed11d1c5144a616d8140840f1bf406186a30da107fe0ff8023040d44960429124817702f405d912783a60842892c10102e5448e14b912181861c4c88fc7df0d91447607282970e261a7436480c30812102c88b511b80a2029a88cc4170826445e70d90c91c45445633a80d1069d444e8868db6a22319d4064834ea21f01a4886c1d504391f163f685f70d531aa43e2510b8c761abc3445109804a00e40fe5107810a05ca882c49d093e108c28c507f8c7641fa396c6270c3a0ee41dd842309391ab6356872ca20718dc26086728fcb077c0f086308d5711443b586690d561f6a357c6af0fc9440631d868aa1ff1f4c38fc7e30e3d1abe35787d10cd143f632a863305ee19ca87dc63b0cd143e6856803aa1ef1da422850f583ae014c10050f38c8e1a2a392c7e70e4943c629287670fc61e3a877c43908a143b609882d0a1d70ad410682ce8f9b1f3430847698fae1da2874c6750c9e1a4a873c7650ef31f9c3bc50e58ef21f9c3e846a78d4e1ca4168476d8fce1db2871c2a701ad438601a80370a95437e32684af21bb04c423e50db8c4a185c84550d989ca16ec1c883faa1af1a1c2fa87e50fce1efa86ac6650a4a1e463ea87d70f21434e21b844ea1a3008401b839aa197108c86550cf892a123408550cd81fa047a1eac37507a9432e241909ca193022420e837507b9431e07c811ea18b047c01a8202a1870a64860c6f5217f1f7c38950bd884606bc24a8516a17719d434050b9819603540e150b780d60ee432e83b6a16b1ee436f50b3877242c62bc85830c6142be06780d3007542b60ec81db0c6142ae035841d076d42a60448d31214f107c1ee50a58c9e194c28a50a38ce21342850c42701ad427e27084009ecf187c315849c9e473dbc79184751ecd42760d28516a137102421847838fbe1e0a0e5c4e1080907160e580c903894266319864f0ce5425e2d385a10ca219ca84ac0eb06ba0ac2849c3a9085a42463a284a18fbe1d721eac089083a0f5224dc4a10c42126a847cd2b09aa34c2846c1a5038614b4340451980d60db41dc45158a32035428a46198b7e189c30c908b89d21a02844c6670aa6421e3e987998fc61e62842c5bf210713843405081878a137283fc6670d121f4483ec7e70fc905b6084816ca0f7190433450798882110c01d507783ba089283ac4ef087a1362839c20d045d) (ReplayFast.packedGroup 6 0x452c2ed8b4b0c521874176867106052d2e92682dd1b25176e4e9925f2296499403780711b2a017c4588d57169603ac15882a90be2092c2ed81c9038214842978175030e36746d08d3b081a10cc03d808f199f1d8c602c7370d8d176e6b781990c3a19d431380cd034a45cc6d08d8f23220a042ed8d99094611ec6028bc50656333a2edc069249a0b1c8648d9b0826030c36586cd0da21f843e787890e161d4c36e87bb047e073400c8015043e0f4409d85690b1e13ec2ed8da2a4cb3654469c67511a5497e8a58d9f1162355c4e986790c2a189c6ca80eb24be36345a58229050a03e46c58057024a047c23281750ac607fc101824b04ca09640e68d3b1b1e464406d803f047e023c931c70f0d8b1e24362525f80be493492f926124c601d40a78d9305ba35ba931c6b50f9e1d8435887df0f6a01a44588d570cee0ac415485f10bfe36746d18289081e175c21985d50d0a14842b48da1043e06940ea81dd038e061c139526181c6367292fc03f008634ec6c58afd81d20994154499585b2452c4ca4971862a25c2569c08301d209948ee4925a2963642458cd9311623462352c6a50ec522c64928afd249a19d45618b2715a622c4195814b1b2a0b6c6b749259b26346457e830324be05443388d9e91a72494466832b11a52bf657e8d18a4bf0c544664afda49a364c4e98afd24bb233418a88b095fb052c6b782dd06ba26566c6822b1b21222e44588b115fa04444a8488b9116043c0898994911723dc08a888aa4a7361c3428d888e0b1f1c382511f8186447c03a524d973e2aa45cf92530cea0cc492646ab887212dc35547918f22149a92dc22d1b15494e4e9924f24b636546f882f906ba2b0c33b8de324a6067c8b38dad04ea07ac534525b8cea0d248db83591b25496633a835706912aa618a8aa8a4af18ec33352558346452c8a19167006a00848ae81fca4a7021433b828b033e05cc8b38035004207f41248270a4a3161c111477b8fc61dea927c31515c9493618a8b26a497149c3c886688fab1f5c3ea52498da2030a923cd95222a35ea6bccd79248b44546c947678fc61d9a4e9c9ef062a274a921c2491ba542fe38490bf052d49066d18d910cee367430191b38be62faa60ac063224e08448d98d8e969736346ca86290c3a35bc17a82cb16962cf25bfc3571b252d2e33a8b4b06520cc460a4b4b8cea2dfc1958b4aa47f17c42f3523d8c8a13cc345523b981e380a91bce03082a382a916c085048946de0d4834ea24b07341235115834e44920c1c0850305423e042803f0082351c6b1818381f6060c0b849c981ce462a36ac6d50fc21aca27ec4fd2459270e6c785a91b3513f614584fd053645144e144fda28a48dc27e89c39b7e08ac69147f9a11e346227ed133034618743148675069e451491b82f1224a464491a834b06a244544e489bd13861fec3fc923b0bde17ac06b85690be203640dc81bf236e249c28d84fd02b6368291dc4070842109c91c912301ca389c70e84d51b3948e60af84ff1b4148de33a81a3069e451488a913305ce16042f385ef043e17c42038427006a450c8c891970cea0d3c173834b06a235e40308dd11bee09dc0728a8ca46b09dc13c8db8a307109c28d4a9580c237746ea8a950336460a919c3670035481620b8413240948c61168da4a45f03ec8a1522d937a0c544dc522b862a24d288dc0c9019a446a894c067035a44a28b5c6750bce17bc2f884071519430e13c80630cea074c8b584070bde17ac2b485f1218646c2522ca69062a29128c4c28b240d174e8c480630d9e1bec06185d3043148a611f92118186453438551f58fbe1c228bbd21123ea3502350cdd72192375234ec06304fa030c36686a10df21b2434e87130cea074c8d8912722d615a41639177069228a41a885c90539489e04382450492092c0e6916aa44b105420c9223981e3872910c1d30ada086290fc0c3243b467c893521b8f9e1be290ccd751aba347c90bc14b0265485607080dd1a25484e113822b1a35484612b82511b4d482e33a920aa41f1f3c35a520d9a56432469451f380c608ac8f952078cea481c905c1ad05b60d3a904c5a91b89481e14d91f0a40b37148648dc2a407103c6e3520180c2030c8d0813aa3ff19d4237847b0a3e372a8fec0e5018547ee1b78404a3f303541a74c0fa192385a606c675181a303c2e48c14a3ef1c2c8c08298a3eb093469e51f3808201ca8f8c6750c5218740d1914505e20d3a8f7cdc50ada38528f6c7e10d7d47ae8908298a3d30b1c89351e79b1a366c2b690c91b3147962448532a3c741f43cb51e19c2e46b471351df8aa644d630891350f2d477602980a6a3b71f84385519fa33e1be28ecc063236146b621191aca3af171c67251d59b8a34ac8d880e12185474e36487df0d79474602a80aaa39f19d45f485c717c547366718be502b626c28e5c03f0d4601dc10986b100321a743a283aaa393105420c8e14a3271d3c352c0c30d4a1b4a351c6f50dfa1a7435186b10e9a464a8e3c6a1238b1b3406151c3a31e09f48c88d8f1baa376468f84190be6338c5f2815f2383030c36486cd0d3a1a8435887492327464c03b51bf81860eac36691bd8f9e1d228dbc1ad224a19d41a5834f06a20b1c14e87130d3a1b2437a80c3042e46da8ddc25f048946e637e87890e9946d603180651b85340e03f827d236a)) (q (ReplayFast.packedGroup 6 0x19dc95082f513b64aec13c827f24fa374c124926b0072351c1ee8e050802380c1f184d514194aee6f8924301e60d44095805f257a084c37e87890e9a4afc70184d525754afe06a80cd21920f74700836108f6105c1d852bd81aa034430e86750c4e15a42f78e0b0ada38041de849d05fb19c417e52bb80fa064437692b9863e05923e5c7e30f9618424edd24301e601f40c8805f13b6084437e87890da21b8409d847b1c02432470184130186038c70249db81aa033433c867704f209fc6f18dd3049249ac01c8d4707ba38142008e0307c6276a950c12b23e14a368f88e0897132ccc09586290c3a0c9c17a8b888d8b01f414280cd00be0c3c0ad8ddd0492091493581cd0496354410880db007e023c36286fca42301f414281910192017c11582291bda36d415482b118262bf42ff824b1bba35447178e2703a60c3c06d840f242208f2902c1d3061e44be125823c981706946d04b89859619d4596832b16bd2cce095819f01aa0334314861d0cea189c6c691f1034a0bd46e08dcb17122e3c26a8dc521920f746e184a3007211ec1248db9061e2ccc1968bc6971f19d49468329065a2f4a5c4c1a51b96481409591f11b8218a430e82f5033e363403e819101aa033402f8675254237342f585f1171236e412482450072092c1ee8dc509aa2d1c1518dbb01c209ec5464b478cea2d1c605833117152e260d28dcb025647c46e0819f1b1a187433a8627061e4ae45c78b8b09aa13ec6e2912f17114ae609591f11b820a0406a8675254237342f585f1034a372c90281b3257236ec1ae8dbea573067c6c6807d03220324066805f01c22a341258251049a34fc8ee8da4a54306946e5812b23e23704314861d05ea067c6c686750c4e1a149508db9061e2d0c5e984d5119e371409890c909462f1a950c1a51b9604ac8f88dc10d0a0a24902819f1b1a01f40c880d5019a017c33a8249048a00e40eb824b07ba36946e284d5181636fc1ae8dbb01c24a8295bc057023d4ad602f8229008601ca959c0d50cea17bc2cc85eaa563483c38b5185a30a01e2921c0cd039a074c92152af88de148428a52ad8ad217ba955cddf182636da954c05f00e94a9e14082771bc54a9606a86750822105470c8e2f2547163c2f752a1845a448a94fc03f008234fc0c18d5aa53b0a246ef529b81aa033402f8db121920f746d7836108f60ea28b8cd572532369a112c0d501a2033470190c907ba380401c836108f645c4112529981a24432889c2c701a2444a94bc569043d4a560c880c90d0a176419d85f106a20ac2949c0d5252319d489ec5810bdd2a4602f8a910f121bf41088015000a44f2548c05f0d721b84548528f883644628cfd19f042d4a3633a8b7706562cd2945c0c306764a2636792878f721cca8fdcc131ba6035406480cd0cf219dc1588afd0bfe382c2d48e0307b247ec1ee528586a24a0e12582a8a50349ac69c527f8826105c6c090c91afd48ee209840d082e48ea93ecde3059635da47bc675236d1ba6079819300fe0c3c165816311ee3044374514d8036030c8a6869e8e1f1e24387527b8bfe179a6d4cda922aa373a93cc67503a649e419b833b061e1a149348da2a4f319d439887350f9e1e2437c86d10432030c2b4841b0bde446293bd2771b45304e0eb8c12a4ef0c3c6ef5265832a01f493247418f9e1d0293ac1d704e149ce2ff9094a4e303e4894526f8e6e1d3a936c5ff056149ae041825b048949a62ff85eaa4cf061c8635265866e058c39a87890dd9497618a8964a483474c06151a580a6097c0eb81fca2ff1b2c061514f861e030c8a781629b3f0d741814d61818610cc25086c89ab3373c1878de29aaf021c8b94c13810e09641234bed83aa45fa5e2c0f900ce06b40a04a4580be036c5224b0d82963582522c08f00ea274e90786c091ef03cc0994847861e08f23eecaeb062a2e9226dc43d09de136a39cc4ef19e5185633a86148e0710e4227422f80fe08f20b7c9d3249a23dc52285db02de211c5e2822e86ab0c4c5ff422fa22a0214314861d0cee067c88391670052458417782f5041245cc138828b01d60d74158821f0b3208bc38387030e761f5c3ee873924ae304c5f6832b06a9211e0b785db010a067c8839167006a211a0b7c5db222a23dc5868d71010a067c0b7817d1ab2052c92e4b0d8bb6493458681fd178b4454314861d006a07548a182f4969705440a78d54961b0214010819f02e5291633a8b270cea265618a8bee91ef274c47b81eb062e2b0a47bc5db010a07a40cf9167220e00d44238a4491630c5453448478cee0924139461583520d2a2edcd190bb636444588d57249a274c33c86150c3a19d4313822d0456364c6c58d8d132a015c0ea82dd1b2a080c6b7856311ee211c6cf8465093a127c0a78129034a108c8d288d2908f364c338830306a2493c4e9924d0bb636446c989951b2a08ac6c682dd1ade06641168d8b1162355c02b81d503fa092c13d80e100be211c920858122d523de47b8bc5062a2c3247bcd9311ee19c426786750a5e368463884fb189923de2ed8d9113a608b46c588b11aae015c1158d8d03aa364c1018563249a0b746b789951b2a19e430a86271b3e11940a7812911ee234c48281bd094e244a2edcd190bb62dfc2ed924d0c5218745a5835d05dd2d2e2ed924d0c5218745a5925f86ba0bb22edd24d24be) (q (ReplayFast.packedGroup 6 0x4a36011821ea517361c6b58d5101e605dc0b1528988f63602940c6c51aae067c93fc16f24f3270c6d152618b520f4292dc191034206946ba8ddd08f61a1426a8508a4870a0494e523b8d9a1f3c3a483610072017c94b83aaa4530b1c10e5211971247ee20c840b1c51472602f8675075e0eac23783670a2a47228e0c3dd1bad466e0d281a31c1145ee8b78dfa9817483c3b0400b8d8a002c6058de325260a6a605c6c50016302c8cd92931bdd302e3628d570016373c140819f1b220c3c8c8819101aa017c06186cb0fc21b9c3858c0b1bca43246f3911d1bde45c62d48243048200541928162a23b19d4951511985020c3c00b801902d20f241214c0b833e002c6c886c51aae373c1879293181637ba889c0390439302e1d2861d0cea189c0d081a51aee128c6f68bc788f61a145e3400b8d8a4a4c005422580be4702005c19f0d8a355c8c8819100be0a6c5a6800b034a36547058dd31c1206846058d7b018603cc36582250fc21354373830b02d1002e88e86c51aae0a6c5a691130016302e20a917a80170694362829b1aae2d3488e9113033e46440c8805f01861b2436787df0f721c4c399800b0d0a302c6ee830f066e0b1c94c91fb1b69002e0cf86c51aae464414d8b4d0322017c06186cf0f721ccc0d0911d0672002c6ba830f1add002e0cf86c51aae464414d8b4d0322017c06186cf0f721ccc88e833b058e0ce436487df0e261ac40d091130cee002c8b89299008608b4137829700e645dc0a589c91ab9002e0cf86c51aae46440c8830f02de08e494c925b0015444e0cf86c51aae46440c8805f1bbe49dc0d28e2f2232030c36486cf0fbe1ee43898733066e444c8fdc22d049a0a5a88ec05f033e1b1414d8d57169a0d4c88e51c981aa033402f8e2121920f7470c8361075545ee20d8419034a28328bcd0c91c4144766ab9191032206946ca8e09034248ec6bd80c301e61b2c3f086e7044a135495c4225832248ec06186cd0f9e1d24701822521920b1c7008da788f648026a2c7cf1a8935f68e48e1b0822388a60ace09035e35ea5c4d2930d892dce36480c2969b4a9c13d8dd28d8b06843624b33a322363c0e98206965715fc6f24afd95fa0a1c1448dc095fb37341428e0a941b45e471049db860e2f4a4adc56d1b8d20ae2d48bce8d8b0694362819f0322033402f8d6f1ae6361c03e882b24fe256c6ba82490072075c6b8822913b636241438a0d040e038406d92811aed283606a80d10ad215b41dc8d7e93b71b140cf8d6f034a361c06680d512b635d41248d7303ae35c4114927f105601f40c8805f0cea17bc2b48a0d040e0a148f88d7a840f081c109495b8d8a06946c3927f1ae620ac0cf8d6f00fa064406a805f0cea09fc4ad8d890bde15a44ed82130dfa1e2436880c3141b038c6c149db845630346bb495b8d8a35cc13f81a51b0e49fc0cf8d6f12b6360426a89d78b520c2c5e7495b9056067c6b7807d03220354066805f21920f641ee8d7f07be00dc012836106de15b46be804507561d143a387490fbe1f843e7873d0d3e1b341c2801b0186112c07880db1aaa34e40c38120905703340e681d3049235d2362c6290c3a04ac5998a0d13b60c9c16582f510562bf44eb895b01b6069416586c501e60b2c14280d5019a017c33a8b2d061e1cc410b82110ad207340e785ef049236a46d38ddf1a821a1456981b316991cc60c886fd0df21e243e786e10e6204ec19d84f309f62d1c0db8b7292b70b2c4158afd01e601f4142819100be0694362895b039e084437e86f90f121f3c36886e10e62030c09d850106751b166fd8ded06ba2d1c3628b2a93af2ccc50689db059604ac314861d064e0bd44158afd050a017c0708b89182a0694717807d050a44746ee830f13ad44760c880d5019a0924122803904960f7489184151c41305602f8285059620ac0708b8915fa01f40cf8191019a2cb460a868508364a2a6d5d2890185305688e9277049609125c4c0d50cea17bc2f585690be22d265c4821695fb0a140cf819101aa033433a8c0b182a1bd437c87df0f9e1c4c398833b0d0a368c2f585f1181a3644070829c90570b2c142819f0322035402f822b04522bf46058d931b22362c1ae8c1324c220ac93c8d8e95fb08a411582cb034a256c9088dfb06ba37b24adc675165a0c3c6d489f706ba2d1c5a6815b09e2256c0da8b4893ef37446098daa93b72ccc095819f034a4a349508d9500fa276c11582291be2378c1ae8afc93b7067c9508d951666490c09586290c3a0bd40d2928d141a017c4ed8df122f627dc7058c0d24fa03848fd4c0d81aa302633a926893ef067c6ca807d248604ac0c8805f050e106c606927d13ee084c37e87890da21d3406192bf01b6380c6a384d524d630248eec5a91ba527de2b68e012192380c26a89f6981b0a1c02f80e101861b2436687df0f9e1c4c37c829d042617c42e28569181945ee0cf8d9500fa490c0c880c9019a017c0d9835d24fa038413c91fb1c16106c891824b048a374c8bd824d1a8e47746d651fb84f2035433a85ef0bd615a42f882131713430414e4a0d8256067c5c481a5141a47c46ca4a0d80fa2e241a88b3302564a34506822b045247c457ec1910192017c9218de31b5a0aa41588c1315fa17fc8fd824b1ba6351c705827f01b6106c9144a0d82562e249468b3301aa033433c86290c3a) (ReplayFast.packedGroup 6 0x640e983ab252e37126a6c1750cf219dc1258d4d014e02b402a83fa9a9b387420686790cea19dc2008d4d011a2ec4278842ca28b13540cb807d02c24b3c96486a082c338742068d48804f057c0b08027246638248a28dfaa5a317c414e52cb805a035a013c677004e022421083d90cf20f741b78405005a4b428e0c24d09f9009e01384d51c0645146fa402789aa0c3c965802b004e00b4069824923814b569058dfaa43f389c03e840925aa377413f921ea5ab389c204807d244e4b4e8a58deca46701f41878ddd010e45cc96782491b9638840e681d7050a36d411480431c4e017c33a80e30812081c06185690d9617bc3f084250d3e48cc70c52d180164b02966ce03241637d2965c4d502be01f418792cb225e021c8b98249039a075c96692cf810e092401c842107b94b3602f86751c2a38746e28db1084a038c2068285045217bc2b48206a5970c3c0af92c9882e135403e800b0cf219dc6a492c5811210841ec83dd25870dbc20292c181ce035a6a4c05f1bae3874043917301c63522940c2491bb1454603e80e322a135261248dc503ae0a146d88b89818608a402186c58d9a483c03b400b833e002c0718d9d0016038c36280d5034606945c48c0f2502466c9608d491c123884717830f1055352696092810016038c5c48c0f034619d49618bcf17a64b143428d48a58b0354362800b01c62e248cd8e28a587068c00580e325820c3c70252c181aa1b1400580e31712466c6ab8ddf0346374c0d28ddd0d0a4a04951c67518a54a065c4800b01c6303c70e84d50016038c0d28e26a337447470b4c159c5e11ec6c44bc78c4e18741d284a30cea374c6ba8ddd1bbe11ec3428cb897132e2431381a50c3a06841d284a30346002c07186c51aae37646c18e05061e38a471380d18cea2f1a005c6c5033e035400580d11b32432488e928081a3002c0cf86c51aae46440c880d500be03440d081a3034a494c8cd80c30d961f84373870b0ea64b0c88e92c102ca4a8c60a52c1a586432496492c1258a4a72960cd892582382a964cd75258b03cc18c8168a58735fc6ea8e01258303cc952c30f02d14a8e0b2816701e60c3c6bd52a1881e303a94ecd7b1b0244649305285a2de3742889c6d301850346005819f0d8a355c8c8819101aa0344066805f0342068c0d2917d24a644bc8cd830f01861b2c36787e10f721b9c38587331712444c864928525164a740798162a53b0c3c94d8e210d0a0c7c19c529b861e16a41928240a517361c26a8d80a50b38bc26a9116a227355c897830f1c36386426a86851c2a0cf41ee82c72225496e6c484151b0147266ab8dd5223a4722929d25305020a0c700911d1c15494e6ab8dd31baa44749215211881238a28e4c6a1082a377a88dd2432235466e06a919b251e38649529178a337447470c840d1c2d45f67008e0921921354701512f8d4213546ee400b833e1b146ab91910322017c5c492110016368c6c792c10506030a6a4c5a91c0530560798d74801730540058b89074a1b146ab861d0c4e068c0d2919b1ba6382c6a48d7b094611ec70185a909aa32da88dcdd30506382a60ac00b24222e240cf86c51aae46440c8805f025606b460a8dd31c160a0c06186cb0fc21d4c6a4917d1c0535260cf86c51aae4644908819100be002c5c48e0b1ba60a0c06180d501a2033491d400ba4222e24005819f0d8a355c8c8819101a2017c193924301861b2c36686cf0fc21f3c3dc86e70e161d243c392c1034206942848d492236058c962801501e203cc11e8d5504964b0c4e48d7104a634e288dc1a503421b146ab819f01aa033402f9277061e496c6ba8ddd1bae11ec1ee8361075114268c886750a122f4c0b480f324a5142693b830f1aea3774342847b0a1135260ba819f0d8a355c8c892110322017c5c4924301864b040d281a10d9e1ee439986cd0f9e1d2436587e10e161b9c00580d102b64b146a4911b225e4724942824b047a4a6c0e88d70a50b035406480cd0cf219dc05380ad004a01541ee83faa393189c30e83a5094619d49458d53178e34e2897cd5724862b4c886928b1aa60b1c342833ca237189c30e83a5094619d40458177251635b45e38d549a93034406481910d8a067c6ab9191001648445c4924300be030c96081a1034a4b1494286cd0f9e1d2436587e10e160c9c06a80cd0cf219dc96191c9254244bc951929b0496446c6a4929d08014a6e0cf86c51aae464411e824103a236dc6da85a92535472606886c500160c9c6ab81a12586032433b808b04e647240db82a8a3930344362800b064e355c0d092c30cee022c13991c8a58f118426451c9833e1b146ab91912422064402f8b892486030c36787b90e661b343e787490016032406881c525260d442b48339075e13ec8e452c58c4e18741d284a30cea377c6ba8bc71bb94b0e314861d03aa443410f82ef06ba42542cc8302a58348445c486c501aa03440669281247748ec1ee52bf87be0f6295ec14b00e94aee1ef842ca573052c09a512f9aea34e46b8911b03a244ba951c0d5019203341ec80a91a9a13546a852a18d8a355c5c492432422002c0cf919103220324068805900a235049428d48a53b0dbc1ee52998ad24a4e11182a9058e0d4419b528580be030c36787b90e661b343e787490d961f843858363075615a410f8223039a0b1c11e9285066d)))) (q (q (ReplayFast.packedGroup 6 0x47344da8e28a5974b2c1ee49b580be26d28e6c67517d20cf48e3c20d13e926d604484fb09e20ea4216836107be0f6a4d7c027136a26bc6ab928b1ba526be8e38027136a382c0b0800b0cea424c4d78afd04fa0a1c1a58dbb13670d5c6df49af8112092401c83db07be075c122824b0c3a43243128593251e065c03e805f0cee030c36487df0d7a1d744db92d707e249ac0528603136613c44d791cd08624b966e3856d1c2d26be2e385c9239e056c4d74e0ba292382a8e3c9b502c24324013928f032e01f402f8ddf1b72374c1439093238e1b740058675069e0b1c54a8d75241637424d9c6790cea19dc2028603014a26cc0ad8bef17d217145f849b38cea26ca971c05f1b9a37bc709822b008a01da4dac027212626d4970cd571bbe1a14183912f8cea2e92849c0e101b6038c6ec8de924d6353a4dac027064e2bf430e8161219218942c98089251e065c03e805f0cea19dc06186c90fbe1af48498685225e0914124824b0072075c1ed83df136a056c5f78be90b8a2fc4301926b25ae26de01f8092936b0f7c125805f01861b243ef86bd0c3a18942c986750cee025496b926b014a180c4d9c9b7136a17144d952d79a7e352c69e92518ada08a4112512f8d0a009c30e8161219218942c98675225e36e42b6830717d1424e044807d0016377c1228249049600e40eb83db1b6e0f7c84980430126354a708ce230c4a187433a8e10a43f08ac34e4e118b2647bc5f4416189aa387407180271c464a3c0cb807d0016017c0b08e111bae0a0c06186cb0d9a1b3c3f087cf0f721c2c37c8733243e01a49288e032517452c14d52519c3a388c33a8677061e1a1442680d701d6180c6f385f317e1487e141800b0cea371490f8e03069e0d2c16391e4a43f37140e98283032e01f41878685047a0c7419c4e1180be021c8b982491b8a00ac01c81cd03ae0a1c6d88229040e15a41dc91ee82c3135470e80e3004e388c947819700fa002c02f867501a6032c21483a502c2375c14180c30d9a1b3c3e787b90df21ccc708917d069e0d2c16391e51b8a0b646fa51e580be449c1158df506ae379a708c4d51c460a0c0cb830f0d0a0cf41639251061e065c1418685067a0b1c19c835109aa19e46e282cb2516051c8f281c882c3034c067802709aa388c947819700fa002c02f867522e609246e28035039a075c1438db1018608a436687cf0df208441638141069e4a2c1658e02804f05840138089219210841ec83dd1c320f7c1b08e2702bb102c07186750bd617bc2f88569085e42440ab402782c23884713840901c6002c02f867502ba17ac2f880271bba384405e8195232a38241a7834b22960b1c17383511bda372c860c22b053a43048934e118cea17bc2b481611c424b5c704921f1c224b7e204805f06ce0eaa96bc6750bde15a420480e300fa017c14080c30d961b343f087cf0dce1c2c3a4911902ae38462bf8e1882af017c1d540278cea17ac2f881611c4e038c013807d0016017c33b808722e609141248dcb049600ac0eb80d71b6a0a941148ded04ea09e48f5809902ae24aa0aec1611c42389c06780cb084a38641b392d71c1205746ee8e1125ab4b548ca52dda24e1bd435192d18fbe15a438992d10bcd384600586750696058471083670812038c013807d00be487c1d585690bce17c470882771bda4b6e1ab8dfa9c23102406186c90d961f7c3f0875d0e16384290fce210812038c03e805f0e921f3c36680c304ee4b4a0aec00b0cea0d3c1638e2701c601f402f91730492372c0e681d71b6a08a402180770d621f7c34d801b02ba487a96bc161084a38641b380cb019e1024071802700fa017c33a81951712377414080c30d921b2c36687df0fc21f3c3ae870b0e920eac2b485e70be2384621783df078a0f841f182411c2235448e8c24b23a12e2602f91730492372c0eb8285171236d2966c0e101b6350a384c0770d621f7c38492c5849e08f2362c6c501854b0e06186c90fbe45463ae842ea28b074c6a6c22b040d058600586790cee45140b080891a99058633a91450bde058426a8e03259a16048f8514582c2454426a819700fa002c33a8407084a108470a8e03259a38741a7928b01c60b1c079847b240209dc8a2515189aa065c03e800b0cea4b0c2f585ef258a02241ec92cf07ba0f7c6ec8dd30d4200b41b0834b21c645446e7858124694b1600586751c0638746eb834b01c610340439173048a37141518de70456489a961c07d019e101c2108e031c3a375c0719173049237140eb8db10452489c8a2d14b1bcd058600586790cee058404484211a9b0f641ee802d258505860b08281258a13540cb802700fa017c33a928b1c3a03cc071840d01861b2436586cd0fbe1f843e7875d0dce1c2c3a486f902c635342f585ef0be215a496c8e15223a371416581d30431353670e840d01c6033c06980cb084a38549198d4d0479058626a819700fa05848a28089084200b41ee52c580ce009c00586790cee451414092c509aa065c03e805f0cea3874071840d01861b2436687df0f9e1d743a492d70bd617bc2f8856925b215fc70a52d9881a038c02f843309de0eba96bc07d09aa3874071819700be103406186cd0f9e1d2436587e10e161b9c36487df0eba019c00580cf0196109470a9233047a35340b180ed002e4b261d4929788de050a919c05f039a) (q (ReplayFast.packedGroup 6 0xaae043805f01861b343e787490ada4b7c1248de9039a35320acc08700fa017c06180270016304c93582450492092c01581cd02b24bc41558e14a5e3108c69ec0eb01ad0aae36587e10d3e1b243ef86bd00fa017c6d78d4b00860aaa0acc07d00be030c36587e10d3e1b243ef86bd1a7a010c9778dc51a7e0d9c0ac52ef80be15b411482069a7b1b2c3f0869f0d921f7c35e807d00be36c469e8367007e05660ac808ea3770a2403e819500be030c36687cf0e92002c33a8dd71b724bbc6ea91ad084646ec6ba52ef8ada4b7c6ec52eb804e36d471192111bbe021c8b98dcd064e2bf40ca807d00be030c36487df0d624aac6f78db7845636da8ddc51f01e60b2c23792009b6f021c02f8077007e010c6a991bb1b6d4aae36687cf0df2377c04391731b9a0c9c57e800b00be4aac11481cf049208440158035058e0b2c0a08d889b6b19d4213913d084e212c9458db525cf48e496a52db85962a4296ad2d31c2a102470b52d38822102c70e528b84f60a146dd4db59096109c0ca807d00be19d406186cd0f9e1d2437c8db525164a6e956917ca517109c91cc6750afe17ba8bec05f1b8637546f280872127092411581cd042536d633a800b084e147c237805f1a920d9c1d4484b8cea0f0e213926886a703cc0b0c2cb2401009e013816106a6432470c83c322fa210c70492d51c5e36d4141841900fa017c0e9884b0ada4a2c1034843a2fa01f40ca830f10852fc633a86770be6180c5f885cf17d5210e8648e2f1c321064141805f01861b243ef86cd0f9e1d2437c884300d21b3c3dc87330d961f84385875d1c4e424c0ab8569043e088c0e682c70486173c19e5093850602241b0801907b6090c1ef912f0b8e10ba421ce2f0506386420c800b00be189430e8dcb0b26074c2b6821910860ebc16382cb08de051c6c343c3804e058471783532192386420c807d1bba424c1e18e09032a48e2945c22b1bd948e60448b8886a705841a9917d81c6389a8bdc593135f15b45f14353804e05847178e21082a0d4c70483c31bba16a44d78db59b9645ec14d49af804e058471783c31bba01f40a98675109637b41158a290d3a48e44f7484b801619d496d834a8787002c02f8675010e45cc8998dcb04920d3c1a5824b050e07340eb82c706a236d411482110dea1f7c389829725a50d4e01381611c5e105403e805f032a0a2406186cb0fc21b9c38583531aae37742d4830f2536090c00a816286a7009c0b08e2f082a01f40ca805f0512030c36587e10e16372c1a98ddd0b520c3c0e9824286a705846e580271c5e105403e819500be0a2406183c31bda08ac1a985f31c4d0d4e14480c30d921f7c389835305390f0e04386cb0fc21a7c36487df0d7a058403e805f24d609141248d510496073401f82ab936e023c1e1815982b2006a0b0c02702c226bc42582ab22fa038c9458e04a2fb26bc013816110960aac7058283251e065c03e805f01861b2436686d10fbe1f3c3c4875d0e921eec973829b1bc645f470289b5936a17cc19c85d6a5cf009c947807d032e26bc0b0884b0556382c141805f01861b343e787490d921f7c3ae830b243e432433a92eb17de4bbc19cc08900be4b642e28338a5b3022402f92d8a43f3814886d16f1bed0ce6219842f09de0f7c1d4836107b50aae0cb807d061e0aac0718e290d0a19d44fa8071119d0aae1408235251e017c06186c90d9a1b3c3ef87cf0f721d743a487330556487c342833925ce19d433b8603221a37a2973c67517de4324044928f00be19dc3018bf10b8a17cc6f292d982ae0ebc1b084ef25774aec1ed521fa51e0a0402f80c30d9e1ee439986cd0f9e1d2436487df0eba432433a86771c3637bc71489b50c060ce4886cbf1052a27d2155d28f00be030c36887890f761b3c3dc873300d24b64342833d06720b1c1a8921f00d219dc2ec85f1056203a4886827305554b66947805f01861b3c3dc87330d9a1f3c3a486c90fbe1d7403490c91c3638a44da833d06720b1c1a88be9243f15a41114be980be030c36687cf0e921b243ef875d0112055c96c83610be20f7406582b09097212c5f491c781c2038c702914b1bd12fa64d780271096382c141861d02c243243128593251e065c03e805f01861b2436687df0f9e1d74973921f238e382c33a92f10ada0c2c5f452f19b82481e9038dbea38f1be43a489b5238d487e7058e011b86487c6f252e7804e4a3c03e8197135e212c705828300be030c36687cf0df21d2436487df0eba18740b090c90c4a164c33a92e725d60c2c5f492ed25df452c70052ed8ada452c6e052eba192002c33a89b525d338041a583571be54b9e8e38e16a5cb002c33a89b39b8226cc1a551cd858e0d3a8e3c2830016017c33a8dc71c0a074c2b6834f058e0862425c0270c3a058486486250b2626bc0cb807d0cea0c3c14091cd0d0a2fa442580e325c9212e342867517de187486486250b262fa42e28bf10cee180c947805f01861b2436787df0f721d74399833d06720d4434286751096022400586790cee471c1ec83dd01ae4b5e1b780e90809471e34286750c3a4324312859317d24a3c06591c70ada4b5c6e351c78cea471c6e152d78cea2fbc2e2800b086614840e451cda39a038c71451cd9b9a0a0430e90c90c4a164c947805f01861b2436686cf0fbe1f3c3dc875d0e921ccc8648e1b251e) (ReplayFast.packedGroup 6 0xd2c1ab8dd082b302cc01384271c16107c2038d4102b234fa386c0b3004e109c705841f080e375c6e28159850e05621e1c03f06ce0f8c04886c10d7e1f3c3f087490ebe47ea059c02700160f0c06c80e101b6038c6f480b5061e353c04180b30e1215bc607870c91a70b2c2d48b3c8e1b1c2419384ed0c52187470e91e12532371c17a82cb18122cf42d48e288e13108c70b40b38786036c0718d4f010603846f480b5061e036400586250c3a0e94059856f181238a42c98dc70ada2e722b7c06901ad02ce013841f016502d66a7926b1bb102ce1e180e301b6038405a80b301b20654013805f0cea034c21392af1c3a37a46a7836724d6376418785a917de1c242b787e10e8e1cbc1d585690b922fac94989ef054601c4469456f8dce1c2c2b74709874a189430e917b1b8d0f0e013909305020c3c1e183c1083e1c347078709181e384633a840f227a445a384c089004e107c1ee836f2192383403e8dc31c2230246f2822b03a6011402f87089c230f049504e0f8e1a009c33a83c3083e424c20c840b1c5244f4466c089083e0f741b78361006e00b4604828100fa002c02f8dc71bd2383c0e9822b008a01dc35887df0d361bd400d912701e60b1c0a08d828e1b009c33a800b0786107c28d85210a3e11bc04483dd06c20f641ef90930502065403e805f01861b2436687df0f9e1d743a492f5085a303a1e3c08907ba0dbc01683d90cee035c07481ca8787424c1878195004e01f4005805f0cea0f0c203851f08de4b4c1e38e15235a120c6c08e1f01e6053c09a86df0f721c34466911d1c46103c70e48cd9b02101c14083270c52187433a8dc505ea074c165824316862a442e8822b1c4630246f343c7804e424c1e192d3061e10241e386750016101c28f84ed0016385c24188cd2532053c71243c3a1260a040ca802700fa002c02f867501861b2c36687e10f9e1b9c38586dd078638442b78e15235a108c6c0851f01e611bc2418135029e387a708c3c321260a0403e819500be030c36687cf0dba009c0058675171a147c2378e2d2522372470883531c2a46b46c04e2d8cea002c5c6851f08de017c70d9171090603cc09a814f1c593846013867500162e3428d85210a3e11bc849828100fa065402f80c30d9a1f3c36e86cb0fc21c2c36487df0eba0c3c2768dc903a6090c1e2835322e2384491985e50be2426c94cd1e11b0548ce02f8569040e08ac59551719c3646b46c44353832a01f41a94e11971a0c9c00586290c3a302470d806b235a4bc417a8d89059620a25c6c423084e386a1e1d093050201f40ca805f01861b343e787490d961f841878027001619d41e1851f08de0ea438586e700fa005c00c81630f5f0c9411e43c3a1260a0403e819500be030c36587e10dce1c2c1e1856f0f5e01a436687cf0e920c3c70e9233047a092c5c6824f1bcd2e36065806900fa065402f80c30d9e1ee439986cd0f9e1d2436587e10dce1b243ef875d171a4a640ab4b8d819601f400b816302ea0ab42f892ff21711ebe1e185c3074a424c140807d032a017c06186cd0f9e1be436587e10e161b9c18786250c3a164c2b78dc51c2247bc0e98207043208ac1968de71bea0d745c6456f861e0a040ca807d22e10f0e013867507864bac711842722790f0e1e19093050201f40ca805f01861b343e786f90d961f84385830f004e13b433a92fd1b8a379c0e9822b048646c429d85ad0ade1ebc3f187e90d0e27d21e1d093050201f40ca805f01861b243ef875d004e002c33a83c325d6388c21385eb0a3617c470e92ff8a4210ca975c06921260a0403e819500be030c36687cf0e921b2c3f0870b0dce1b243ef875d061e009c005867522324bac96f91fb075215a41ef83c507c611bc94688490482147c12580cb084e02ac6a943c3804e19d497e83c31c454bf6849828100fa065402f80c30d9a1f3c3a486cb0fc21c2c37386c90fbe1d74187802722324bac005805f0cea47ec1d483c508de090c28f81d3084e3732975c00b00be19d4957851f08de0ec42b485ef1c514abe2138e28a3f7017c33a83a9255e10b2849c02721260f0497592fb259e47ec950d2a1222d4bee1e086a125f3102c6ec52eb883e02241ee803904924baa97ac05f07514bae33a800b083e146c290808907ba0d841ec83df07821a8497a87450fbe1d742168dd8a1274bac849840f082a3872849d2eb05120654013807d0016017c33a80c30d921b3436787df0f9e1ee43ae87490dba1ccc8498d571bae4bdc6ea91ad084635d428f80f308de120c09a814f1bb54bde6ab805f0cea0d9c97a92f71bb2373c2f98433255e0ea297ac00b00be19d497a52f786ce355c034828900be19d40658dd925be0ea42b4846f0a2a14841118433058e17c42e482b106a20cea849d2eb0512065401391bb02b2424c0138195051201f402f80c30d9a1f3c36e92f71b93002c02f86751b8646b42118d730a3e03cc2378483026a053c6e452f78512017c97b80c29bd7017c93e8deb1aee053c09c52f7810e002c33b82450492092c01581cd03ae09d497b842325814bde36487df0e261bc41448de51b5e08ac02181f506360a5a849c087051201f40ca805f01861b343e786f9074a4bcc6e291ef2126379a979c07d00be030c15592f31b754bd628f846f07514bce04386c90fbe1ac402f824903ae3694021822d00ed))) (q (ReplayFast.packedGroup 6 0x4bbc6b9469d8d9a1f3c3a486cb0fc21b9c36487df0eba065406580cf0816009c03e800b00be0ea41b0801707b605941ef8175085a14840e143ad832a034c067840b00fa002c02f869d08de0eb40618281050a372c6dc847b049235cc01a81428e9f032c06986290c3a051c92f81c88d3b10840ca80cf081601f402f83d301860a041428d491b720d9c9358245075234fc125874f07c630144db43d380be1b2c36687e10f9e1b9c3a480b307510eb6210840b0cea1b2c36687e10f9e1b9c3a480b302ae05662b4927a81670654013807d002e0d9c0b4830f1a91009e05991c70cea056401383ad169244f414d43ad87a602cc5f7402787a60eb401384ed17d62f946b0807d0016371c6f48e17253208ac86481931c3a105434e92271bb135868a58be597d6170c1d680b31c022f94864923697d70f4c1d681590166382c6048b491b8e37a413c85cc969302cc70283d382b202cc1e992911c16103c5f5829b1bc609f45a44beba29602cc0ac83ad07a64a44705840f24a62d221e9c3ad004e19d400581590a36148428f846f016619dc1e98e0b081e2f948a5860313de28748d68beb0be635840c9815f1ae608ac4f84d618be6103c03e805f1ac1381e3ae843297d701f40a9918d1aee03cc8ce9200943b19dc30186250c3a19d46e18de50b2608ac2f98a1c97cb2bf45a4c3ad004e19d400581590a3e11bc059807d00be1c6e70091ad090635ec70380f30326053c369c0c3234204d21e9c3ad02b219d460483d30bde15fc59582791b850f4e059815918120eb42e68e0107a643242048e028b9b002c02f867506960d3c2f585ef06a20b1c2f885690afe2cac6e1822b16910f4e1d680270cea002c0ac851f016601f402f8dc11c02378c11591ad090635ec7038193029e46121d6c159016617341e983ad25220a6c70243ad87a617340ac80b3004e01f402f83ad1c1610644ad89ef0e921f3c36680c302be18741d286250b2619dc6e386030ada2ec21d6c1590b9a0f4c01386750016147c23780b317ca002c02f86750bd617bc2f885691c0a371c6f486d3069608ac1d683510e352f966e382791bd11c6e3a7829d0e6e1c6a369c36106ce287c70e43d38b9a009c33a800b02b2146c290851f08de02cc03e805f08160f4c6ab8df71c160a6c6e98de3050617cc21987610ec61f3c39b87490da60ebc061815f17e10f4e20585cd004e19d400581590a36148428f846f016601f402f89b31c1627bc5f2815f018637d41e94be58c3a0e94312859317ca2faa4d9c05f1bed173605989b30b9a487a712c2e7069d383e6ab8dd88b9b002c013867502b2146c1e380b30b9a452c70145cd8166017c0ac80270cea002c28f846f0a3614844d98df71c16102c03e836707521d143a487df0f9e1d743668433085a0f8c1e285cd0186057c5cf45cd9aae19d414185cd1a8221e4074856e9bef102c33a85eb0bde17c4512c569144926ce05989b317df452c702495b88320e9433a800b0a3e11bc02f895b06c20d9c50f91ef075d287e04483dc92b7106433a800b0a3e11bc02f895b076126ce05981591812382c976805f02b2009c33a800b0a3e11bc28d852101660e946048e0b13660f4c20c861d0c4a164c03e8a1f17d710648e78a25875e424421943d388320e9436486cd0fbe1f3c3ae8749085a0ea41d783df06c20f4c8f749b381660e940ac8c091c16106430e86250b26009c33a800b0a36148428f846f00fa017c1b383a90e8a1d243ef87cf0eba1b34219842d078a26cc50fc15f01860a1c97249b38be219d45f785c91761056605980270c4a187433a86770846109c70581591c021c244d98de50c060a6c2f98dc30b2608ac50eca1f144a173c51549b3801619d4059802708464ba40acc0b3004e109c70584230c4a187433a867702b238144d98de90c060a6c6e385930ada08ac50e8a1f0b8e288a4d9c00b0cea02cc0ac8e0506960d5c6fb41598166009c2138e0b083e19dc0ac89b30c06383c14d8e031bc616a42f9830b17d5383e01384270cee26cc30180b31c160564141841f0846101c03e815300be189430e86750b26340c2d48df50186057c5d88bef0b922faa681c00b00be379c6e291ef0456340a6fac6cd0f9e1d2436487df0eba017c33a836725be0ea42b6846f1b7614542f992fe936702cc013841f1366383c701916f1be9383e70780b3004e109c70581591c3f16a45cf4e0f861605624d9c0b3004e056420f800b0cea383c4d98e0306960d5c6fa49b3804e109c30e84230c4a164c0598e0b001619d42d48be30ada26ca707c0b3004e109c70581590506107c203807d0016017c33a815f01861b343e787490df24b940e9856d25be08648e68e0282b3009c21380b302b2383c6ab829b1ba5383e01384270cee056430180b31c16107c2118407019e054c312861d0b261c34122824b175a057c5d88be58ada2fc46dd4bb1a39e2f925d6c9ef00fa017c9798de71b8a08ac2f991ea93df09f41438dba8e1b017c6e78db9045615b48e14159816605646ab92851ba505660598027084e382c20f8423019e002c312861d0b2605644f7870d175a49ac8a58dd2975b02cc8a58d468e1b19e433b808b07c6100438649ef8cea375c8f78e03048a473c1a582a317c91c3633a8baf1762173c5d641598166009c203807d001619d40af815b0e1a0f0c0ac926b1ba6) (q (ReplayFast.packedGroup 6 0x106420a917910d11c262038c088de306541d6807d00be1bc43848c0915fa030c36687cf0e921b74714895b1b921bc41d68709032a01f402f800b18122bf406186cd0f9e1d24714895b0cea147c23784ed06a64a62384c0270c4a187433a80cf0846109c20f92af0e12371c70e85930ada33845e68ce50b520cac2e391bb180e338c15182448de30eb46e3819500fa017c1d686f118122bf4061874f1c52389c0358027001619d46d7474f95fa009c00586250c3a19d42c988690e9e15b44318ce1179a339418786850b8e37748b78ce28e9f1b2c3f0870b0dce0654013807d1ac11bc60ca83ad004e01f402f8675019e1d3c57e80c30d921f7c35e86b10de2389c6e38e290d0a2f4c1878dd9016a304c1248245007e36cc0118035039a092c11492b503ea023c0878175023e35a26b0d2ab061e074c4fbc7af02cd1d3e0698195075a01f4005805f0c52187421084251c3a389c6e38e1706ce0a1406186cd0f9e1d2438d91af0762360c23785ff212a0bb40a3471b8cea05621d6c9f70e9e37041d6802700fa002c02f86751ac2147c28d8c0908de148457e8e0b0e36189430e8675074a14242b685930e8a339467087df0b8e381a6b0c02700fa108c213841f1c02382c701856d06ce4b7c7068d4b8e8e35263f087528e9f1d3c4fbc4070816103c2048c09222d1d3e0ca83ad004e01f4005805f0cea27dc28f846f18122bf406186cb0d9a1f843e786e70e161d4c3a486dd0a121d3c7168dc900d643248d68353253a46ec0758c05810e035a3a7c6750016147c2378c0900fa065402f80c30d9a1f3c3a485090d961f843a9870b0dce1b243ef875d0d62146c2908dc31c3610b41ef874f1c2a2fae04483d88e9f009c03e874f07c649846a5926b1ba9142602f850893ef06541d6802700fa017c2118427083e2bf406186c90d961b343ef87e10f9e1d743a9874913ee370c6e28dcd06ce2fac8fd49f780fa065402f80c30d961f843a9870b0dce1b243ef86b10c3a109c31284230b26107c069802713ee3854602874f079527de03e819500be030c36687cf0e921b2c3f086e7004e002c4fb830f02d22f34076801701e615b41d492971b1127de03e819500be030c36687cf0e924aac8dd856d1826089496f82291b610eb6013807d00be0eb46a48dfd13ee38246e08e01032e43247018c0915fa382c06186c90d961f7c3f086b10dce1d4c6b08e0c9bfb10342048a0c93ef35241d68027001619d46048afd10d201ac4fb8dcb1b9a36be342886b1a7927de03e819500be030c86486cb0fc21d4c3738195004e01f433a89f721260c3c5e9816702ea36bc930913c9b5f002c6d78dfca127432436587e10ea6009c03e86752556424c88c49f78d961f8437386c90fbe1ac40ca802700fa002c02f8007002e01dc0b4816504520c3c0ba89f71b5f03ac6d748698c4a187433a8e191c36164c3428ce517a633a443485c5061e33ac8b78dd4a2e3017c06186c90fbe1ac403b8005040d45be0438245054b0a9406b509181d6070a6a4c3ad004e01f402f84071a9238247008197219210947018afd1c16030c36587e10dce1d4c706801702d20c640b24e0da4c20f2c6e983e324d6351a6b0d0c91c06009c03e805f0cf219dc1b08007002e0d9403b81651bfe08a40ba8dad0ac6016c56984010739352620383ad004e01f402f81951a922bf40618d611c1a424289ec6851c4144667108ddd079649ac1f18d509c271b2c3f0870b0dce065403e91172556446470950918cea372c6e689db8d0a276a706d0c90d961f843a980270cea3834709909121271a146295091832a101c067802700fa4242709c6cb0fc21d4c3738195080e032c067802700fa445c95583cb061e0f7c1f083e302ce384c6a9817500aa02a2848cb891c4249846ee4e0d8d961f8437386c90fbe1ac40ca80cb004e01f4005805f000e005c03b816902ca08a4187817513ee36be1ae81c09ac3009c33a8e191b86386c3428bd3061e37546098daf0452286a6a4c195080e033c03e8421084a38546e1828501861b2436587df0fc21af4373870b0ea630141e580072232375493582451a96092c0494c05850a032c067807d07be0f841f18e0d1a9649ac02a8dd5240a02aa3a7c19500fa017c003911900ee37541148c131b5d0eb6013807d00be189430e8675074a102c1d68c0915fa164c3a78e091b82382c0cb856d0186339467086c90d9a171c3ef87cf0eba1d2421984f30a111d3e1d68c0915fa102c03e800b00be065406186cd0f9e1d2428480eb0e9e2f9604492ca8e9f1b343e787490d961f843a9861d074a18942c9840b004e01f43a7815717ca47bc2b683cb17d749841f18db924d634fa5f2c02725562d261878b968e9f19d41b383a71c42388c34ec68519c914261d283a9075e0d841b38a1f23de388a1d6c40b074a009c03e805f0c4a187433a83ad1c1237040cb85091c162bf42c9856d0186339467086c90d9a171c3ef87cf0eba1d2421984f3075d1426205802700fa017c33a84211c060d9c284815925bd14263a387490fc21f3c3a986cd0796030c1f1827f1a8e49ac6e943ad88160e9403e800b00be06541d68afd0852030c36487df0eba1a74237850901a6033c0a1874f006e148495d450980fa065402f80c30d9e1ee43c386cb0fc21b9c067802702a6142460a8b891826092423d8d71039a) (ReplayFast.packedGroup 6 0x2e245d68db71b992e261ed83df07e210bc2f992e28e1b0e9430e86250b2619dc301870d1bbd1c5e6dd8da924a237ba1d6c1550016017c33a8427075a02f40cb88691b9637b41a5834f04560d4416386b525ba377235ac0cf049209140e6824b22c90eb6213815500fa002c02f8675075a0d3c16386b51b9637b41158279018648746d746b582aa1ad411a8717246a09fc6dd47178d6a002c33a83ad069e0b1c1a583510842055403e805f01861b343e787490df21c5c1e891e51b890f4603e805f01861b343e787490d961f843a986c90fbe1d74013867506ce4b7c1e883a90ad211bc2f3916b0be208e4219852110c51c5e02f8de706ce0ea46f0847b241635da35ac00b0cea0eb41a583510842033c0aa807d00be2e241248245006a075c1258daf1b6209e46e28da5008608b403b86b10d6a1f7c3e787450e2e4b7c14f8dd18ad248fa6d8c0d302aa002c02f8dbb1bce36a41b38043045201dc35887df0e8a0ea4237847b028635da6d7c0cf001619d41a5835117120914125842100be030c36687cf0e921be46d6916b224615a411592df1b8936b60058675069e0b1c0678dbb1b5208a48d34b8980be19d46e78db904f208ac061917125a21b221d6c427019e0554013807d075a372c6f68e0904562e246ee83c7861e279a1d6c421019e055403e805f078e0eb412481d7180e37046f18dad04f208ac02186c4980f0554013807d00be19d494583d381861b2405983d30fbe15a43ae85e70be210cc5f7c4f318a50f1e21080cb019e055403e805f0cea4a9c06186c901661f7c2b4875d0bce17c4219842f10ca0f7c6e08e031bc60f8c1f0822b23d6351c8e88dfe875b032c0aa807d00be19d46e78dd31b7209ec11580c322e21b242b487df0bce1ac438985f100ee0a6401f8041049635048c58d5c82ab002c1d680691aae055420386f117de47248cd928f180e382c20a83c6980f4a3c013800b10560c3c70b884125e12fbe37884070822105c1e3c6751c4e38741e3851a8de3101c33a840b081e10246fe91170a3644741e38e1482ab0554378819517dd2d2633a830f0d0a2f4a435ce291087109470b46f182aa0eb488686f08f5f030c6a486ca8e67109c71346f182aa0eb46ab802700be01f470287af1bb105561d68069004e01f400586750e661bc40ca8193229603ac4348d7b01ae147c24a8083011221047008d471c0605541e146f1a2961ccc1d68069004e01f4005805f1086494c06186cd0f9e1b7443592911692382c7048e0121924bc43788e029693355c0348027001619d4415851f0a3638b41e389d7061e2f3c42085a925e238524ebc46f00be375424a84831aea376c079814f026920ae70c8ddd1c5e4324187882b1c4121ae1d688431aae009c5a4886b13ad2d263998c0890871ccc1d68d57004e01f4005805f0cea36bc5a4911b01861b2c3f087531086374c7058e0916ea146c1e38e0290871b343e787490d961f843a986e7075a355c013807d0016017c33a88430a3e146c23783c70752301c00b92a49087009c03e8e2f1bba210c5ba8e2096930eb46ab8db1169238226d8c00b00be19d428f851b08de14846fb4b49804e2d246ee4daf8e660eb46ab8069004e01f402f8daf2236030c36587e10ea621ac6e98e0b16ea380c044923a90d71ccc1d68d5700d2009c0a9800b0cea03ac06b884110d61a1493b4daf8e660eb40348027001619e433b8daf01d6035c04180891a8e100470183e310b136be1d687330cea17bc2b48069004e01f4005805f01d6035c044884110d602cc19980c28e67452c3994d61884a37ca5bac36724c1276e1d4801706ce04ec6c048638cea2f4c5e484f3177d1cce3998863032a21a42118e0090c71ccc1d68d5710c6009c4ed89d79ba6380470590c913ae380a4edc3ad1aae218c88d807d00be030c39980270cea384c4ad89db061e2f3c5e985a90b9e2f342c38e19083e38524edcddd084637524adc67513b51cce43183ad004e01f4005805f0e6606540c988691c1635ec20f8e0306ce38343aa87cf0e92256a399c3ad1aae218c88d802700fa017c0618b750d961f843a987331c12382c20f8e0306ce3832399c3ad1aae218c88d807d00be030c36787b90e661b343e787490d961f8438586e716ea032c03480271ac20c3c0b48017002a055c11e856904964a4a6b0cd571bba107c603c6cf0f721ccc36687cf0e921b243ef875d1aae4aac97b8dd696eb218c1d6802700fa002c02f80c30d9a1f3c3a48b751c16301c4adc95b1be1301e27683a50c3a19d431384a31af611ec65b83af0b9e32e25bac02716924b841d6495b80d20b7410e8223006a15a40a4846f075d218e1d68d57004e01f402f8427084a21a44318e011baa1ebe187828101861b2c3f086e70e16059c0b480150f5d21a60ca81971c11218e03e805f10d2030c431895b050237c24adc3ad1aae218c6e8486990c6108421383ad1aae19d436480b30fbe15a43ae85e70be210cc6fd84211ba237c4432c0270cea0f4c18784f317a5218e065874f86ba49b2059c6cd0f9e1d2436587e10dce4b7c0ab80b31c050eb68a583ac8e13467c06145d184fe449a1d6c3ad0ba23812378c08723ba21922e8c3ad004e002c314861d0cea1bc4203870918121d3c70b90c9235a0bd492d8e2924060b2c5bb85d116e91d3e20c8e288e13101c384928f1c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac46ab81550cee03d430180b3004e054c38684231056256c433cddf24ee276a386ce1b1baa17cc1878bd08bcb08ec0aa867701ea180c0598027075a108c4348027016603d40aa86770c0608ec1d690c915fa033c03e805f0bca382c6e08e030be608ac67391eb0b52092c1228dd28bcb009c05980f502aa19dc30183ad0846033c1e88249048a073412585711b9a14246e5457180fa017c06186cd0f9e1be4013822b224608441638b8e87a3055433b80f50c0602cc01381531056142493b83d08a1319d42f9868519d50eb6312861d1c36164c41f423b82aa19dc07a86030166009c03e805f1bc637946f7870d032a0a240439173018636ec36687cf0dba08ec28483ad1bd9142600586750a3e125423784831bd50eb60138685254508ee0aa808722e636ec11a8289032a009c03e805f0cea108c1248da91bda07341148685040e33a42e28cea81eb02cc005867501ea0d3c11d929105b2358211dc15504760eb42e682792472370a1d6c00b0cea0d3c163807d00be109c2128dc31c3208ac13c8197244e030c90e8dd481eb02cc0aa802700fa017c1d680f51aae4a445a68427084a21a47008dd501860c3c36587e10dce1c2c0b48015258903d605983ad001619d428480f5032a064c4348e0101ef468c6bd40f581660eb428480f52472380207ac0b3075a170c0aa802700fa017c33a827b01861b2c3f086e70bca0c3c5e78bd302d2005407b80f510ce2f3429d86430ae226ce3e587a490cf15fc9198dc28bcb055403e805f01660eb413d80c30d9a1f3c37c85090cea48e494d450982aa009c03e805f0cea033c213842510d2370c70082850456030c36486cd0fbe1f3c38986f90a1215a42f385f123d60a741258b8f048a0b1c8938dd48a13370c02f91b122f90eb60aa823b9bca109491c40b382aa009c312861d0cea19dc1d280b30c0608ec14d91490b2620fc5a48dbb0ada475c670423b82aa19dc05986030476009c005805f0cea0eb46ab870d0a1206544348e0b0a3e146c2f9883f08de1484512450981660eb46ab911b004e055433b86030e1a08ec03e805f01861b2436587df0fc21d743a985091c16374c2f98b7510ce10bc95f8e028a1302cc1d68d57223601f402f80c30d961f8438586e70d921f7c3ae86b1004e055433b86030e1a08ec0058509061e276a284c6751bbe17cc67584330d0a148428d8ddc875b055433b80b30c0608ec1d2802700fa017c312861d15fa164c1d680c3032a382c41f8de2875b0e9430e86250b262bf433b8603001619d436486cd0fbe1f3c35887490df21424237851f075a20fc60a80670bc920fe2f98b488bcb11bc005805f1b9a30541158077000a08441638146875b0e9430e86250b2619d46f18dbb1bde37b4342856d19c902ce11d80270cea170c05983270bd617bc2cc8c5320fe3142059c23b2522002c33a80b310d2147c28d846f0a4226ca059c23b02aa01f433a80b3254e0eb41e8830f1b8208ac956917087a3009c5cb43ad80fa017c0aa92a701861b343e787490d961f843738235004e002c6ac883f02d203b400b80f307524a5c6bb40b382aa0eb4059928b04f23702059c3ad047601f402f867501860f4496792ad01650f4603e805f01861b343e786f90d961f8437386c90fbe1c4c35880270cea36e46e9822b22e201dc2b48003000a17940b482110be20ca414e43ad82aa378c6e792cf1b6a301c6f6423b82aa009c33b83ad1aae08ec14d86030e1a0f440ca88691c16374c20f85f313df380c2d48ce687a3009c0aa83ad1aae08ec14d86770c061c3488d807d00be030c36486cb0d9a1f7c3f087cf0d621b9c385874907a20c2c4edc02700fa017c0b48bd10006005403b829304791c3633a8d591bde2f3c5e983d38b8e2f421e8c6770c0619d46e98dcf1bbe17cc6758ce70d0a173c6ee92df083e375a11dc3ad001619d4213823b10d238948ca423b8842109c1d68d57074a0554013800b00be187433a862707a60d2c1a78351058e0b6417384a30e1a0f4413b8865196e08ec5df43d182aa01f402f80c30d9a1f3c3a486dd13b621946fd83d1251121966f6847b1aed1c361d28ddd1bae35d41b38a9508f61b8c93783a887a7108421383ad0196034c0678155004e01f402f867507a64a9c06186c90d9602cc3ef87e10ad21d7437385e7251a17c4219842f07be1c347108e0907c60c3c6a8816702ea02a2386c6cd0f9e1d24013805f0cea2194701836717de0ea21e9c421084e0eb46ab8155004e01f402f86751ba637746e7827b07a50eb61d28155004e054c312861d0cee0eb430185930e2e1c340ca81971c162d242f98de31b7637b44f7856d083e33842d48d02969319d46758ce70b9e338a4f7c05f1b7636a46d6856d04521a8a386c155075a1c5c03e800b00be19d4061870d0d9a1f3c37c89ef069e45241639221240d27be0aa83ad0e2e1c3411a807d00be030c1d2861d0c4a164c33b8603004e27bc5a48b891b9637046e6841f061e37d48f78bb096930e9430e86250b2636ec6ac8def0ada2f324f7c23502aa1c5c01389ef171237045a48dcc971301f402f80c30d961f8437386c90fbe1ac40138153045645c403b856d0006382c93b816893df378c5a48dee8e2f2bf44f791488e1b19dc0aa80cf02a60eb438682450492075c13a824b007201f402f80c30d921f7c358875d0e2e) (q (ReplayFast.packedGroup 6 0x37746ba8d5d0dbe231e23d92b882b31bc46ab8027084e0f1c20383c90cea363c14081588de3009c21383c70842101c06783c90016231c6e2870d1b363884142807f0de1231e0138427078e101c067800b118e05cc01a824913ae0a044edc2851b71275e1e4867502b1231e0138427078e101c1e486751b1a0a140acc159016502d61e48027001602d46ca808502e600a469e8027248e3654042800b02e603ec6b1814b211e05bc02f84070842109c2128e031c12231c70043d3810a05cc0148d3c816b0f2405a8c088793009c00580db01c6353c8b38d9c816b009c21383c7084a108420380d3019e02d4140807f0016017c06186cd0f9e1b741e4871b07a63674399911502e6360c07680fb12b711ec95c8d688e37009c005805f1b3244540b98d7f006a03b407d8d65029648a409943d3804e002c02f83d31b36388488a81731b0203b407d847b2572359a1e4c0b500fe0a040138427078e101c02f80c30d961f8434f84250842033c1e487170e3638721e4c07f004e05bc005805f1b32370c70a817303a60f2407680fb003601046b24717804e109c1e38421080e033c00583d31b3638846e286f1a22a05cc6c080ed0596369a05ac027001602d438b8d571bb2363c3788085119a03ac2b748cd804e363c88a8d75010a002c0b980fb1aba052c020816f00be108421384250e1a37743a988c7879201d623d807510cf0ea4421d1530d6120ae013800b1b2a374c04291a88e2f302405a8027019e108421384250e2e1d4c38683c7050a1c6a05ac0db01c602d238dc081080e009c02f80c30d9a1f3c3a483d31b3a1ccc38d9115235e360a3a9c027001636648d48dd48e2f009c0058d8d235236e2386c0270016366c8d48dd687a7009c0b783c507590f1e0cc819d1b0e44546d043ad8102017c33a80b3018615a436485e70fbe17c48a840b380be02048c992de804f02cc07080e31bd2452c01341559b82382c312861d0b2638042b68ce0804f02cc07180db01c2009c6f48e05016a0c3c4f380b3004e01c446340b381660f4a07ac05f218102ce0aa80b301ea0eb41e38407017e009c03e8de92522371c11590c313ce08e450a43c7878e37a21d6c3d3075a03d420380b3004e002c314861d1c0a4a441878dc70e1a385c8648e1d08264a648f082cb05ea2cd2386c0f5080e4a440598411082e38744668e268bcb2e3c5a343ad875a0f4e07a80b3244a38a21d6c0f50476374c97c86a10782104c6da8ddc8477101c96792e681eb055401383ad01ea17948a4829b0e2e0f4c11d805f0c4a187433a89e7143628542e782390b52171c50991d50deb43242c946b580be08ac35a45e581ea0eb4059800b0cea0d3c1e982770bca0b1c03e8dc705ce4a446c188430e6603cc0c98da68bcb0eb41e98277001619d407a834f058e0d2c1a880b300fa017c11591270dfa1bd43c487df0da21c4c061829d032e17c439985ea87a703d41d680b3078f002c33a834f058e0d2c1a8805f1bb2021c8b991330492371c12581cd045609e48b240f58166381407a83c701660554013830f0cea2f4c5e786770c060f4c71440f581ea355c0598dd8878f02cc1e3807d00be0eb40aa80f51aae2d3406186cb0fc21c2c3738e0f1c0a02cc013807d061e21040b48167002a03c40ba823d049609441268d691a9e36cc94880570196029a2e6d2091b9915c604380c30d921f7c3898709040e0b1c0e68b8f048e092c14b43d1848e092c8f543c7832a381207ac3c7075a02cc0138dc701ea38121e3c3ad0166371c6ec8e05050a021c1248245032a07341258570875b02cc0aa8de881670554013800b0c52187405984070182102c20784091bfa445c70885cd23320f1c86491ad1c0637141d68db4878f103c2058409222e009c6e18e011c2a08ac96783c725f50eb617a8d8101ef0c3c1658b3481eb08ac1e340b382aa009c33b80f50c0603dc14d9149016617cc50b823b8456481a059c0b302aa03d407b829b2292287438b807d02a6002c02f8dbb0476030c0cb918d235a37b211dc00b00be19d436687cf0df208ec6e7808704920d3c6d481cd058e08a4108423ba192379c01385a9189903de0aa867701ea180c059802700fa002c02f86750476179407b8d572236256c0ca80c30d9a1f3c36e83ad0be614245e8882b061e275c28f43ad81ea03dc6ab911b00fa017c01380b302aa19dc301823b12b6065406186cb0fc21c2c37386c90fbe1ac40a9886681ef179411d81550cee03d430180b3004e002c33a83ad07a206540c980f710d10f4607a8afd0476055433b86030166009c03e805f07a2382c6e0895b0be620fc11580870ad247ac103824b22490f4607a8afd00fa017c06186cd0f9e1b7436487df0e2608ec0aa86770c0602cc013867507a217cc2848ceb17a20cac14e822b1b92372a1e8c3d1010e03d457e807d00be030c36487df0d6202cc11d91171b9a08ac03b807d00be030c36587e10ea61b9c013803d000e000c002803f079605942b88d5307be05d412580ae87a303d457e807d00be030c36687cf0dba1b2c3f087530e161b9c01380b302aa19dc301823b075a43242f2800b0cea0f4428f8dc91c5a46ec24a846f06a64a722f2c23b02aa19dc07a86030166009c2f28d572236256c0ca870c92b7382c7008dd30be643244f7470d80fa017c06186cb0fc21c2c37386c90fbe) (ReplayFast.packedGroup 6 0x3ec0769115004e05bc02f8081082a16a46dc8d5d1aea052c16581330dbe1ee436780c301b61a768b38d408877009c1e38085001605cc07d80ed222a017c6ef8e2f138601fc94786df0f721b3c43580c28763009c0b7800b00be19d46cc8da31b1a366c199806b010210540438c1324d645bc9788d8b1a760f1c6d081cf0452036c3428207059b171451542c980ea2bf405a80270016017c33a869d0a3e11bc3a983c101120f641ee83df007200dc1b0836f220e365c6d18d8d23ce011420c83b10e8a1d1c3a687df0fc21e2439e869f0dfa0e1c1c28249004e05bc29c805f2322363c0e991b12442006c11482cd059210ec8ef4753816a19d4005869d0a3e11bc28d83a500ea2bf430e86270ea64454439c52f093d1d4e1d28d7d004e017c6d18d8d1b360ccc2b6836718260ec46c5874d039e08a43c486fd04251a7630e80750c4a0e942c98afd016a009c005805f0cea0f1c34e83c101120f7401b8361220e368c6d091e708321a141d588730e921f3c36683c901851a7605a800b0ea60f4c34e49ef810a002c0b980ed222a009c1e38d89182a3734165920110d7036c378475380ea009c1e38afd016a002c1e980e3074a35f40138da31b1a366c2b680b28667009c93f40b580ea009c0b780b508520f1c1998d5724861d4c4358dd90b52488a3a9c0d31aae1a7488a80cf001605cc01a80ed0852101c10e82c70792389c6c18dd908f601fc900469d804e3672199c027016a10a41e380cf00ea002c57e83331b3a44540b9803501da03ec1248c0f0792275a214c0cf004e05bc00592af083e367470e81730b5200d494043338c3a01d431283a50b2602d401386750c4e38a46ce8dc71c4e15b488a86851b06128c23d8ccc82b3187431283a50b26377434e8332816b101c06980cf00ea009c005805f01c602d43a983c713de355c9218159222a05cc01a80ed01f6087c21483c121921a846bf8d6500fe052c0618a13843a1b341638d448853161c21449ef804e02d43a983c700ea2bf44f7475381a6033c013816f00162e34978841f0ea616a470a49ef81c6101c067800b00be056488a8173006a03b407d824913ae0f0486486a11b8635fc6b2807f0596052c60b49d7880e009c0b7805f10be01fc06186cd0f9e1b744e185a91b8a36040b08d669387017c6c48d6d02c2373242fc407019e017c3868db91aea020416580c3234248620acc0e3080e033c013816f00be36646d190c91386366c609926b048a02046c58d3b0496030c02183e323a6024a05ac0d3019e01d4013816f0016056488a8173006a03ec1249243012a087c2b480b5083e1734399c0e3080e033c02f80b30e1a1c6e6c08d670ba701fc020814b223d02d6314861d00ea056488a809501a6033c0058173006a0e9410f821d05de0b1c2b48249248600dc0718407004e017c1e3842907b60f7c05a8bc700fe030c36487df0eba10bc2f89094816b0e942148027078e033c005815902e600d4124924301f603b488a80e3080e017c05a807f01861b2436687df0f9e1d743a486dd25b2361c90b8d6a816b033c005815902e600d4124924301c6101c01383c70c4e445430e83a5094610a433a8ddf1bba35d4342835d08f6217c5f44095819e002c0b98035049203ec0769115004e05bc314861d05ea025420f80b50b9b06646c48d81067316a46ba40b5a486038c203802702de017c05a869d00fe030c36687cf0dba173402f856d1b1235b40b0c2cb242d02d61d2861d0c4a164c0718407019e017c33a80b31c4637143868d811ace074c03f8160812b4454314861d05ea0e943128593019e002c0b980350492490c07d80ed006e451c0ba80e3080e009c0b7805f0c4e0f1c21484a307b60f7c19c80b5178e01fc06186c90fbe1af43ae842f085a14844318239012a174c2e286f1a2ce354a2e9c67519ca13cc65a4339804e0f1c1d2861d0c4a164c921805f0cea38bc6ee8dcb1b0e35ac03f856d03a60586165814b0ba62df205ad24301c6009c0b7805f016a1a7403f80c30d921b343ef87cf0eba1d24216833909de36240b08dcc8d3b377c2b68db8816b0e9430e86250b26490c071805f066601fc05a43338cea377c6dc8d750d0a0b2c5be4159804e05bc6d181591aae363c4e1841f1b421a14182912e82b3009c6d18289074a038c203816f0c4a187433a85931b1a15b419989c3083e36840ac869c8667009c02f8c1324d6362c69d8229239505660138da31b1a15b41d2861d0c4a164c14480e3080e017c33a83c7085236843428873016b030c36486cd0fbe1f3c3ae874925b101d6013800b079202d46ca808502e600a469e8027248e3654042800b02e603ec6b1814b211e017c2038421084e10947018e091c020d9c03a40b58cea49a405a83c9004e002c30e86750c4e033c2038421084e10941e3871b02b236743998e1d222a05cc0408d83094603b423d8cb9177e0ccc378471b804e109c1e38425080e034c06783c90016017c3a98d9900fe0a0488a8173018635fc07680fb0d9a35943e7814b0dba04cc38d82cb1b8505660138427078e10942108407019e02d41e4800b0c3a19d431381590e1a366c710807f050244540b98d81094603b423d8cb9177e1bc6198920082b31bc46ab8027084e0f1c20380d3019e0f24005805f02b244540b9803501da03ec10f856925be02cc3a582810f72))) (q (ReplayFast.packedGroup 6 0x2d6013816f016a05646ab8333222a173405a81591aae0ccc042800b02e603ec076803500ea0eb488a924301a6017c0ae8d811ace375c0a5807f0556030c2038e111c390aae034816180be284a0aec0b502b2355c1998085001605cc07d80ed006e00d403a83ad222a490c069805f0102057419480c282bb009c0b78d57055601a402f86cd0f9e1b740ae85a9245248620aec6cd0f9e1b74034805f1ada386c0a5813508de161c1dd415981a602d403a8027001619e433a867715fa0564042911502e603ec0ae8199078e35dc6c48d7f1b02108c28f91670906180c6c184011a7236142f983e3169623c20aec075016a034c57e8159010a002c0b980fb075a44540ae89dd2331057605a8afd00ea034c0ac8085222a0eb40058173006a03b407d815d0c52187417a82c902c20ca620a921082c348b41258081010a002c0b980fb01da451c0ba83ad222a017c06186c90d9a1f7c3e786bd0d621b744e1816106524a7c6b98d5b011e052c69f807304be48c2194c08100be030c36687cf0df21b243ef87130d7a092c013816f04560a6489185c5171e081c10b83c5000a073c16580931ae2097c69c416180be35dc6af81611b750b26042800b02e603ec0768037005244543a986de82b3009c0058da3066636446cd8d991b1a020420a815903320f1c8d68d6e82b308ac0708087004e05bc02f80c30d921b343ef87cf0d621c4c37c81591ade0b2c38482110b8a07341e8415984560384043802702b200d4123824b053217cc6ce4159801601ac02f8141058e0844002807681a702d403a802702de034c6ab8333222a0eb42e68333010a002c0b980fb222a490c1d28d7d00be0564164871b1bad0b260059115074a187433a862710be490c02f808101861b243ef86b1004e05bc88a8085001605cc07d914702ea10a41d883c30b521bc20acc333010a002c0b980fb01da44541d28d7d004e05bc02f81590102030c36687cf0dba0aac16485a9182a4ae46b642c980be35744638ddc85570ce46c4415980be375c6c08d671c4201fc0a5847b0da5034e1d280b500ea009c57e80d3222a05641e38863012a10a20acc075016a2bf40698085001605cc07d80ed006a187488a83ad074a19d4313815d10be02d457e807501a6021488a83ad001605cc01a80ed01f605741d28d7d00be0ca406186cd0f9e1b7439980b500ea2bf4069911506520214005817301da18a430e82f5075a0e946be8159055648b412582c88653189c30e83a5094618942c980811c46360471091ef08f6216a164c22b074a1874312859300be27bc89191eb0ada473c19487088557379c93e8d7710ca0204900415981a6021488a83ad001605cc01a80ed01f605741d28d7d00be0b240ac843b1bce01fc0e991ef1a99057612489d681a70e9430e86250b2635f401386750cee368c1998d911b3636342b680d30c0636745d885f3066a3422069c081004e364407082aa816b02d494880d3016a01d4005815d010a44540b983ad01f621ca435cd7f10d63592439d28b0cea17bc2bf8b2b1b86218c6bf88731ac9057601392391b31034e05a9291016a034c88a80750c52187417a815c93bb37146c08d6710e708ac435c2cb02962a42431c0270016187433a8627078e217e28f88730a350eb6005916725990b261b3841101024a2c042800b02e603ec076911500be030c36486cb0d9a1f7c3f087cf0d621a7c36e86f905920eb4399cd731ab647fc95c43ad810a002c0b980fb01da445402f81d3003601046af8d5504560b2c89342c9810a002c0b980fb222a373c6ae8d75075a36e20aec085001605cc0148035228e445433a85ef01ae09242b480d902ba06ec28d415da5160e94013861d0c4e0f1c251815d1bce37146c08e21045611ec16589dc82bb017c0408411016637646e391451bd1034e05a80271b364a4403a80271b2236341158367004e05bc6ce815d078a27fa05ac075004e002c02f80cf01a6101c213842507920f1c05a911502e600d407680fb04921bec1648de51c2a35fc6b280810296030c36486cd0fbe1f3c35886dd23e604cc9148dc2859301d4067800b016a05cc01a80d305921c5e2c0821e8df74a9c5a68dce87630f2402f8d5d1aea010495e42c9819e002c03a80b502e600d412480fb01da44540138427078e0f24203805f2516217c03f80c30d921f7c35883b10592379c6e28d81075a359a1d8c3c91b8e360c6b48de9075b052c8f942c986ce101c03a928b004e109c1e383c900be033c00580b502e600d4124911501da03ec42f807f01861b343e787490c52187417a8627084a128c8a3816f0e661c5c1d683a90ad22e3c2f283e310ca45ac11c9167037a218c6a840b5804e109c1e383c9084a101c06580cf0016017c33a8d911b3636746cc827b01020eb405980c307be0f841f185690d92365c69d85e70fbe015405585f10eba092c219916b0a420d440e44075804e05bc005805f00ea02d46ca92471c1602140b9908f006e03ec6b1814b059201fc14185a91c060f74203841f079238240cd911e859320ac05ac075001619e433b80b50592355c1e9833301120f641ee92d70add0b2605a802700160b241d8808921920f746cc803702e50ec6164807515fa02d400583d307611b7e02f8d891bbe373470d81990596074c4e186df0f721bec10c856907711d4e042800b02e6) (q (ReplayFast.packedGroup 6 0x5542b6815f17c501d603a8d9510960f1a03ac84b10d1009e005802701a202ec04a80f71a4a18a430e82f500ea19d418780f51b8a3604711806303a603cc1658b43167a1a142e78e210432108c28f86fd08de1e24370813a81eb0c3c314861d01e903de0058d250c3a03443128593012a02ec314802705ea0c3c07b8dc51b02388c8f782cb167503de04a80d101760c3c314861d004e03d617a800b1a3a345c4698d3281a71a145bb40d180163464013809510960306314861d05ea002c68e8d171a4a1fe407b4027812a009c05c80bba4f2176a05cc00b0c4a187468e8d251a5634cc18785a9179e1fe48d68593135e34a2013cc0900163464213800b016a009c69840b5801634aa013c09500ea464401387e10e8e1e1426a8425236a101c0758067001618a430e86751a4a34a4187836717a602d4282846f028e1d3c17640b589e60ea2013c4270e161b9c26a800b1a4a0c3c01389f6812b002c68f407580ea0a0413f8dc080eb276c6e94027802a074c0b48dc509aa372a005c0752296002c01380c100e9002e03a80270016355c04a833522ce457405a84fd24aa45da05ac02700ea0cd414d800b012a021403491470cea0d2c1a781b901ae109c17380b51aee066c6f6409580ea009c0058675069e0b9c6ab80b5232e0584199402780ea0aac05c8089012a02d405880bd00ea009c00586751b1a364405d8d8f06960d3c1248351058e00e435a83dc817702540138d911b1a08ac05c90c91b320f0405a80bf016202f403a805f017645248f386a3236102ee05a80b1017a01d4005867508420d2c1a785eb06a20b1c2f880f48173034404a80b5016202f403a80270016017c33a8d8d1b2208ac05c808722660924125834b069e07348b640b98456009c6cd80b5016202f403a800b0cea0ccc6c7834b069e0d4416380f5017617c437e85eb0bce1e2421285690e9a367496f8d98816b01d405a83c901720cd4060c159053502e606880b5012a432403a802700be189430e8d8d1b323644115827901a645242c984190ada2ccc4009226816b0f2403a80b5001619d41a782e70696355c03482c901820ce40429147245e05d419a829b22ce06e48ae80d7075a02e413b84fd1aba2334146814b113102e605c802702de357c6e78d430082052c11b8a44875b35dc13b8d74867301d40138d8f04ee2492164c075016a002c33a834b00d2017c1648085228e05cc91780ed0372035c2038339018601fc040870c867301d40058675069e0b64163805f0d9a1f3c36e8339161a04ca19cc075001619d41a782d9004e35e219ad14b00e90b2603a80b5001619d41a782d9004e364a05ac0750c52187405a82c9222a0eb430a88f706ae0bc2164c0e100ea009c49240b580ea02d41558075001619d41a580271b1a09e45bf8d90855744548f840b5816a034688a91f100e902d604a80271b22366c6c680b50812367205ac22b004e366c04080750016017c33a80c3244e1b346c787cf0df247a41a7409580ea009c00586290c3a19d41a5834f06ae49141784075804e002c02f8075012a36546f19247010a44540b983ad006a00dc07680fb016a380c86483dd07b638042038421083e0f7c41582492236382c704807f03360cd406140b5804e02549238d95010a002c0b980fb1ac6052c0768029006a01d41d6816f010202d46e08d571ba61bec2d48e0b01a205740cd8e0902c3109c948415d80be058406140d1880e104488e8e00816b02040138095248e3654042800b02e603ec6b1814b228e05d403a83ad211e378c8f986b30fc21afc70291671a8e0f8c048409580ea009c005805f0cea02d404490c9012a01a46ab86fb02b2034405880bf078e107c28f8a1f07b2218c237836107be44546c88d991b460ea46ce874509420ca2068d0c901120f04013800b00be187433a86770c4e034488b91991b321a84070911502e601fc01b83dd07b6101c20f83df0186385c3018a0d09461b242f985090d0a1f7c668875d09de10c2068d0c90112002c02f861d0c4e0aac0ae914702e60eb401b80ed01f60f741ed8407083e0f7c25180d105920cd4061807f00f61a7219ac05f0d921b343ef87cf0eba1b741948d8312b6389a194c5f3085d0b2602f8ddf1b12174c6b640d182ea009c0b786751bda35dc4328d5f1b9e37bc34280d10082052c03f8239148a2a1c0528d4282bb009c005805f0cea36446b791911b46038420c80c30d921b3436887df0f9e1e243ae87490f76057450f8361075211bc23d851f1b410aae013800b00be44546c891911b46038420c80c30d921b3436887df0f9e1e243ae87490f76057450f803706c24b220aec0271b4610646c880e10cee107c6ce86031b4226d4284415988424a4204ac0b5219201d4013800b00be19d404a80b1017e0f1c20f851f143e218c237836106de44546cb8d911b323634022822b10ce01da04ac075251602d486480890782009c0058095233236646e180e1222a05cc11580fb10d5025603a80b52516034c8648089001618a430e86750c4e056488a817305ea00dc1ee8095083e360c6e38e291c4e128c165868508f62dc20acd28b01a60f04013805f1b4636446c691e70832038411591710d46004410940d3a192009c005805f08424b3c50f803706de441c6cb8d911b3236348c8804501c208ac03b86b10fbe1b24061840b1b39) (ReplayFast.packedGroup 6 0x17c03c416380fa058a108c0630421024e03d8092847f01fc11f416580fa05920b4c07d02d10eae03283aa811f01ec04743cd81020f321d4c06507510ebe03283ae82cf01f40b3421580c6085210cc0630431084e0318212842f018c10b413b80c204ea09ac061026904de03081368273018409c413380c204ca1e5c08107950f3e04083ce812301ec048424380fe090a120c07f04811d463eb87cc8e9f1f5c3d347498fae1dba394c7d70e511d163eb879a8e871f8c3ad473f8f9e1dca36bc7cf0dad1cee3ef8b728d371f7c34d47378fbe1ed239ac7df0ea11c1e39d87068e671e543c947318f2a1e0238dc7950ed51c5e3e387b28e1b1f1c3d4470b8f8e1e72308c7e70c211c263f387ac8dfb1f9c3d146fb8e6e1ef237cc7370f151bce39b87768de31cdc3b146e98e6e1d0a373c7890f751b963dc87868dbf1ee43ba401b8fc2006a36ec7e10e7d1a7e3f086f28c231f24308401b8d3e006a34dc69b00350cde187819505020cda2e8c0630ba11b46079806122d11b3e32991028d9b14bc86546cb80ae4332057c083015d02ae04180aa843b01a410e43d781120f5a1edc08907b508860348220843f01a410f422380d2088a123c087048d1a6633a86988d2f19d434b46938cea1a4a348c6750d211a5633a869488cf18dc23343b980d60ee20a0c0670281051e03381468293019c0a440a9810602a2053c083014d02b604180ac828b019c0a2414380ce050a2b3c6350acd11b631b846c88d318dc23444658c6e1192235c63708d519ce319867282db02140b6416b810a05aa0b8c08502e10eee03583ba877b01ac1de43b780d60eda364c3c102e5092604382488d7f102c6fe43c7832a0f1a35ac00b24191a861ba90aa8d3b01a483b4615801634c22f2c00b1a5d176e0058d2c8ba7002c69445cd8016349a2b8c00b1a3914260058d1a8a0b002c68b44f980163452250c00b1a2510ee85f823e885306841eec06722810f6607380830152029c84281c287a7019c0d0814087a316fc13743c9a3021c2a1e1c5bf07f50efe2b1839c876313ec27c8dab06790eb60d2852f03850ce629781c4866b01ac1df433388be04a2148c7890e6908de39b875682e7452c013416f8d7a05863ef86e481eb01ec06e82570092023a013c0f5004e002c6958d250102067c8a3817d02ea459c88a800b1a42345c90a8d131a2a09ec0308199008e058404786bf0fc21b2c11b8d2c82c3002c1258251245a347a07ac0f51aae01a40139115010a002c314861d033e459c0758075228e05cc1e9817d006a101c10e821f05de0d7415485810b0e092c88d8d291a56345c6968d131a2a0194040819901be011c1f180ba81eb009c88a86290c3a0bd40058d25033e459c0a9924d222a03d407bc00b1a4503d61ae85e5001619e433b8d1d1a56345c16583c5080203d45a240d383de4222013c0d1004e01d2060c1771269009e069830f01ee009c6ab800b0cee3484060816f02c2279c5c5829114c209bc164c1d50489058600581610ff105be0138245004605ba060c00b1a4234ac33b8d330c0603020b7cd5702de039c041800b1a4201a433b824503aa346c137824d014e29840d990a10ff10916034871682df002c6908d2b0cf219dc1388d1304a229a4530840102dd03de07b80d3061e002c695800b1c3e34ca07bc0f7004d08ee0d080d681ef19d42c0927a81a7009c061cd570129009e01380d0817320fc2b6815f1761009e03a800b1a56002c68e807d032a009c945823b017219dc30182ab082a03dc14680d300c6105433a800b0c5218748c78d2d018617cc36687cf0e92091417a8d1705962cfc1958b82848b002c0318415034a46b46948367235503d633a80f506562d92069c087001634748c78d2d00c6030c2f9880f0d92092c3ef82470e26075c909829c8183002c68f8d2d061e16a48d940b9804e08ec00580b91a3a0aac146824500161fe469886850cea286c8d29212817302e40d080c0817308ec314861d01720bd406940b9847602e404a42ab801634ca122c0870cee455c122423b8476009c15580870492075c0e6928b0c52187433a80d5034217bc17a8569051a06940d0800b1a3a1fe469892131a2e018c5c7821301e60b2c398423b8cee009c1558087048a09240eb827501ce00ac945819500fa08ec06b8427084a46d414680870492075c122824b001619d468e87f9231e484c2b88dd123d5030606080948557002c07b8d2a851b002c690423d8d9e030a07bc02701ed08de20491fc82df0f1452d40f7a516065403e800b1a3a34b468f8d2100c60394204830f03a6030c36587e10dce1c2c11e824b04a209346898d1b0106014c4e480e71a2a029c078817502c5009e0058d25004e069407b415580c61ba207bc6290c3a03dc17a815501a7002c33a8d1d1a2e34cc3fc8d310596034a0aacc0d004d03de0d0802681eb2cf459a83c5165d009e01380d180163462013c02700eb002c692402780fa01d40138087048a092c9358c13032a002c695800b1a66105468e806301a101d60058d19004e03d4212800b00ea349207ac087049200ac33a916f0bd501d603e8075004e021c122824b24d6304c8da92d5001634ac068c00b1a3a34b468d8d13050a01241f180df0177490404940278c4a18740138075017606540c988691c0637046e98e0b1af646b42d485931c02)))) (q (q (ReplayFast.packedGroup 6 0x139c34083211b860c544064dc3803e00c46e185bd040537361e285ac9b8b37146e6830f1fb23a141158fe69b9b3f7c7be82cb1fa9372e041802f003e021c0428125031e19fc1388315064220326dbc3c509b136b625a90ee905336dc41447f59b5a1fd43fb4dad863236b26e4c64d21d9371e21b84ab08a137160418087010a3bd47e282511f8d370e041808706ba09b26e0c01f006207f2168c12b05a115de2bb863090f316e4138482f905e0cc443c4dbb803e00c410146a78d4e1faa3fac3150fe936e601f92a913a61d6a6dbc315102136d601780cd028136ce41a831b102536c632986729b5f03141564dad8646204a6d5c1dd043d079602a80aa83c7078c0f286309b5301fc13b92489b4f075410f4da58a5e14726d0c0eb06ba0aa26cec56d075d365e04084130e75365629185069b2703a412d80aa9b2306a40b54d8b8c861a226c4c0eb1b0f068c06b4d8581d6360e0d280d69b0310941de4d7f834635f61ad83469af7421c333486780b6219a6bcc3e307c23b626b8cd71060135de2fb8d758d521f626b8c653034635c2543ca871aea052c0a88fbf0b523e626bacd75029e3c542d48f249aeb3d242d48f709ae73b840a78ec89ae3072426182f985f219ca6b7c4250d2135b60738ede8f5b16a43d64d6b807e0f8c0484d6989aa0f2a6b1c2511ac51c4637d87109acf015c0924d658d7a023a6b1c08f24c608ba6b0c19301e6058a5d6c4150b520a0c06f83e301221af48fa8735079a0f3c0068019175a057c1214d5f93a6023a6aec0e308121b4a6adc5a90bad356607780f31d951b5636a81189aab010c0228f110f3a3c726a9c107220d35461b6805507f202ac2de83a09a9f006c35946d380c21b4a6a6c05b0ac6080a6a3c05b007535162a38d438cbe18c26a0c2a10b7e027413843c984ee0a5c1e4822e9a7f159c2dd85bd015d34ee13b81d1049a08fa69cc5f3053934ce21183bc9a0710746814d3183520d1a398c7310fde1dfc38b85c70b5a18143434d2f84d234b607480aa9a5706243404d2984de09c40c5817f0f9a034404a830f00e9349e55e832114c5349629b85529a471bf43cb4d1b886e346a690c7990aa5347e29b91de9a3b1ccc3f74d1b894e48f42288d198ed21faa68bc4df0d01345626f84649a2703ec0b54123825200840914d098b8e1a22681c375077133a62dc85a099c315441d1c7450f610e661cc80250745334602a83f106de0e6a65cc4f10a4d32de3b387990aa2182c2274c158c6a1a02607c6610945303621f8468980f10fc2334bf18722159a5f7d0f70ef92fa636e875e97c71f4c3344bd3823a11aa5e7c5450a8600ea5e6c4b3089e0e042024845837606d406b482190420c544224bc78546180a5dfc1d7048d2ec633287d50f610fa621583e8975b020420a873a971f020c9604b8d804207f25c5c36d076d26ce4d9857297130154054433d861e0cf20e5cbeb143e0dbc0e54b8380ae080a5bfcb8303262dfa5c1cb831eee066c7e84b83833206540ce8f7896ff065c0ca8fae96fb47b43a34b778756210c03b416d8846067c246816d0376145a5bac6d90d792dce02283ab10864aa25b8c10107a52d960d3810102d52d362df84029697032c2f54b498cb21a4a5a3c0fb033e05f40b54b4586da12544314b4381be012c1f380928f5b09340e887ac966706841ad81c88b1b1634206841720d11636837840b20d5162601b80fd01fe0cd42c4858d0c612cae2a58630961b03ac4e4818700a209a4054812915fb139454ac6370d012a1e543814b02a23ee2543cf1f029e3daa522c083031d28ae2738680944b142c29942e185ae0b841bcc37906ee18c250ed26f0751286e03f8281229d284e89c8212941b10fc23247df83461f7a4fbc7510efa13624f7c5e10d21279e075835b0551277689c8210822f0c8408b49db80ce06b406b49d78cb2142c34a49c3807e0f9c95489b793a602424dac6bb0de210ca4d7c1af0281256e1ab8346926b06b41ab82db068d1f3e13f81d300fe018c8e2921b0f9d24962ff82ac8477019c11d48f785064712478c5b70d01234e187819502c523362dc8272918f06c4850489986c60ea2439c46f028521ae2b483b890d3050c01b83b690cf0dc41cf485f884e217a432c2e905c618c2431c423076d217e34785ec8f4f00fc06d87a690b70f9c048484b89ca119a423c39d0072080a41fd0ad040520ae01c839c901f1cec88986b124de01dc400c00707511fe631986808fcf11ec09d47e382ea047a3f0c36d06691f7e0c381c08faf00ac0fe47cf84220b1c1a347cd84d61a023e4c4e50d01081685682048f8f483c03b47bd884a14623ddc68f06951ee61b183aa8f6b0d6417c47b38cb21a423d6c27723ee08fa3bcc77909b11ea61b6839e8f4f023c931823e8f47062c340437186e60dc4318479d80a609ac1fc80aa8f37065c39d47958cb2142c34847938e6614923c5c2f302850f66028818707b10bce33082ec85d70bac31182f28f1346e41d5415d80d205723c3c41b252910ee13b843a817701ec05d420780c6081a3c2c06b216502ce20880b28d470194351478180fe211a3bbc0e308591dd61458bf08ee702045ba4353850a0d4a3b7c06524411dae03d8a448e5b01ac396476380ae43120abc40b02ad1d6e03d89b68eaf002c3fc475380ae07f203bc05f00ed01ce02f807280f3) (q (ReplayFast.packedGroup 6 0x445e065824700720f5a410c56d0b262082886c42309062e2a881c42b0a49371e0898dc6a1ff07bc2a9482f905e10a287bc5c30ddb0d0437650ed806a008410150cd81f2008401b90cb873e3a141ce50c583aa0882861c0e10d4535c61ac8d708d472ddc35150c1884e06c4347851a9b6b074c6da50bf80ae049a859c4df08cd42ae8498c6b0b8a31c2849c5c90b8e319a847c38313f524be01f892ea10b0424883507784b241ce2b1906f83ae0802689c1ab1a2541ae06f840f0175384e2a4803a8d5f18ec3574d5f86ca0f841e5493d8afe37c2497c0db1abe01ca3ebce1304561f5a494c41f0a35249e4938929126607bc49e492983d607b44a64927924e24bc0f88928a0d303ac0e081c905520ac42718f24a06b00941b78df6a06703e416b81408e53172434487eb0e521d3c167860d0ae5185e30f86170c4a18ac37bc7e5043d1a7e34f86f6a04301540534be987ce012c06f840b06c62fa444c8747237a1b743b08385096a10b25f4c3e70096037c25584af070a2fa4216501f80fa03cc0c9914ca03b12ac25784b1194140261b1840b07ce012c5a180bb0d8204bc8de83a89e2b3c543334dfb8ada37ea7f3c4e508d53f960bf80a89fbf16ec31a8fdb89c242ea357c6af0d0d3f6633885a69fab07f42b3422f845e1c3c6d44fd1858e34c27e6c19b08f604d27e2c19b02653efe16382fc8faf08a47f4401d803a1f5a7dcc07f03a6006a7d9c66105e905be33884cc809b01340b748f189c223c27d7c62b08d53e2613c827f1d313dee12b80929ef31f643354e2f87ee38ba7bbc6a508613dd607b86809ee318fc3344f6b83a6081a798c27f23b11c5634f87149e4b16e43404f1f818e0ac278ed1c101293af62dc85a69c7f3af41f28e3e9e2b18443e84ef58e9646f485a91c5001e04d2779c62b0c3e127a777c5a70b4a15042b34e8589ca301a717c3f90d0138b62af86809c5318ec3434e278b7e02942024e258f2219aa711c36707952dde00c800516ed388602292a9070e1b743594e1f8a6e154241bc315106d387635891530751386e5be80909c3316f485d4e178b7a1a02107d2b50d62083c39d4e05856a381270ac4751ef52dce1b18b729c273f6c11690089c2307bc68f4e0f844e08a47524e0d864e0bd2704c22b02a23caa703ce65029a392a702c5371a4a192c89a413b843244fc09d47ef88be1a023c9c7930fdd1e363c690de9c0709641544e01845608a47f2478d8eda1e323e4c5b70f9137fe35b874b0752001c95446a38d46084a6b1c62b0c5e079a0b7c0df032e05dc26a885b02de358a6fec1cf1bf70a1c1094df7824a047c6fac4e708c937ce21687c78f8e1d82016c025005a00cc01c907908d11d5620483e107960e143a087549be310941dc4def8b0e369a6f6c0d5019607226f5c68f0bdd37a61f88de786de0f5a6b1c0f102ee0592376c65b0d25058e13e80dd2389000e18782510dda058c00180151ac51bb637686eb0e1e1b0c3c08005011d05a626a81689ac709dc6b14de5832603cc09d4de380c2066c9244de186fa18c26dac27f0431338602c839c95f3066409d49918a1612fc299477f8e2e1dfa443caf919c2221c089899099c3043c08a88f295f322b44a6811115f1284e7988f3308ea3c4243bc067028600bc06b487580d2087c01880d690e3177432b869090df10fc330863090c31834162485d8a721542304c65b06821a52302c6090e16154c302860d0cce43fc16246098e421f6416286090ccd1cc60d18c048c0f13c4398860b0c0e20ce2d6912d0d0d20c633a85e722911cc62788731104920be33084989053171c413c53919c216b2412c4f109b1208e29c87970e1216b240cc5c50a7616b2408c5bf014a09c2403c055015d1ff63fe8a1310711ff641488390ffa0c5441147fd90720ae440587fd104e18cc0188819010600bc043864b041a201c2de881104e60afc2ad8631086a21542e2853b1365201e403880a9023202c43c80cf0bd21fd441c87fd104e00c410e8db5019a00cc04386530c9e0cd41a7866d104a20bc40885c5200920967c49021203a407c2e2847510b920460428331061e405c4308f7508ea3f32403c8790b411ff6018821d1072202c43c87f5019e022404180870b3e16f42f4827104e60a2c0f487fd1062201c4378875041a20267ff90130b52406a3fec031043a1ff44388833101221dc10685c520351ff641286670fb21c1418a8811104641cc3fe47458e8a1f0a509c3150ff9204e08682c4901b284c03b480b9016204c4064ddf9bbe3bcc1f08eee9bbf0f8c1f28fb29bbb0afc3184ddb898636c2405c3171015376683e86889baf1c6c2274dd5810600bc00f8085024a063a6e9c5b50d01374627484008feb1fd417f480b862a202a413c879062a209a6e7c083010e09c413685bd1b75372e385872090f3020c04382a310f1371633f827090270c844094dc389be12fc6034d29882a20b62ec86e724912096320863d1059207e0448083080120760f6881b8a72154a40cc0cd011219d41a780268feb36d40448083003e021c0188633043a1fd41ae8359037a009c4148dcb10261ff469481fd1016370c0f6881f104a08e440e868109d2206440d83c51e02095c819481d903a021c2dd85b51032209c21582932069370e0438dc49a530d641ae80871b8634a26e5c08906b2009c1ae86331b96) (ReplayFast.packedGroup 6 0x2b8418d8bfa94db47545368ac6a3ab0c6c8ea42f98c9e0be23a4c43d09de1d2426d529186f20cd2947c3830e0646442ab49438706250a946c49d093e108c28d528b80a20492944cc29095e2362942cc3d0956237a940c5c309da474a93fc4270a2d49f65a485170d2d49ee08281448f1b1e3429252798cae1a4a93bc41f17d549ae14985f6a4d30e0477752198b8e4862931c3c107020fea3b4c77d0ed21c0a930c42b1869497e02a818ea1bf10f427790dea4bb13b42d685c323a520661e28818a4b7107c1eb52558c822a9a929c5c30d211a6e34d873d070d49462b3867f249b063c07380aaa10310e48405247885649162e385f4a28b008c01c839a9a8718d42a08d42959745144744a6f94de2b2a91fd0c909311a263238688a28b12d462e4ca3994612e447e47298c8e1ca2892c2b50c820b3a565ca39063a2b2a650ccdb0872328280ecadf224a2b6264cd23f228a48cc47d901d193148fe6168c5d095230f291dc14305d548e625c88a6964f10ac56b4b17964e13c458b523797d6478620f842123a5435e8f08a369637190431f8a9e961f171c32390d6960b2c1458d84ef161d2c1627984f1160922ae2678464915322a445584b1160d22a625c84ad115148d6213909ca46712e425688daa463031406681c8a453237c2588c3ca44f032c28b4a45810a29126aec0811ab9489606582aca35743245f591ab0945488e0c780e70391488621386929ba718d46e9521f8b8e38a2303c3c50c0d48762158c4e98db10ac63652199aee495a90bc43f0982119290ac425076d484627d868689bb054c26e520d8b76422a3a4c77d0e92437a905c36f07b5482602880a6a40f16dc3fc520586422a22547c321151d32ce2788cb2a407197c2a48630814313940508393080947fe80a822b1d5129b61908a6c997713ec65d51fda10e19928fdc65d0c613f5602d805708d50df62da837c978f16d45f583db08422f1c1be4dd78b722f1a6bdcd7b10b9250e42e8dd70f3d24de49b8fd5128524de18d8323126d41d683a8664a3ef044c22851f580b60e7a8f9c5cf0c861a1a8f8c383196d42260f69088a3df2b3c18e8a3ca3d3039c05351e7822222da8f2c4e10a65251e51c8325128d478618e8ac8a3bf13cc34351dd8dfa1f428ecc65f05e1475e0898880929b0c6c4a651d5863a28d28e9c64f0d2124de1908936928724cc18e8942a3a31a442e185aca39f18f433351cd8b86180a6f0c37b1bc10df601c802506f93f5618f8fd4a3970c8449c4a6f86360c845374fd5864a28ca1bec37d06de3f528e4c39b0acd471e02980a8a3870a2c13751c18cb61a528ddc38321a546e621c8f14a3670fcc340482f905e126a8d8c6750cb218c283ac7d30ef641d28d7d077225b0c8c92e4ad5863225124bbc97715a9447e044803b023e447a1a6c0d50699439687284dc996713cc6594b85970a44b25e9c4e507262f4a5c2c31b062a2e128d6c315173d46ae06a8140a35300d412451a786262aea5e6c4b3179a19aa46ac31b11a9468e2598c5ea3430ad4162519f888a00ea355c1130d55300e18d8c02a33b13a43fc519b8c8e0cb434451998c82199a8cbc037004a04925e6c4e90fa61d9c5e6519589c21fe278ac53b0c7a3c528c9c4c30ca612622d9c53b0c8616ca8c8c71b0f3d2ec631e8bb11031455e8ab87ea98b712cc62d497786460c6c4bb4ad592aa0c7c56a518d8fa619aa8c5d12b23031f042fa50ff8c8617243434cad8a7243fa653ccad0b92329a634c5c70b9e31a28bec5c70b9e32a2448c115022622428a0c4b52281209621c8824a2f7111c3184cbd89f632f28bcc447027a303a8bbc0e5258545ce29c80d2a2df0094101516d8842180a8a8c2a104e92e1e8a8831506362e1a8a8cab706262b2a2d9d1510b6532ae2e28caa8b6714ec2e785b2a2d713cc293495192e22542849d09318d945a62e3910a872b0e548b3c1fb0acd45967a78f5b0d0a3d628abc7d524ad45463a887b09b1717246c5514f833e035a1d1c3a30aa545362598c6492c7258c56151498c9e1a528a2c4b3094e310a8a0c4a711b544f60eb820297ab2f542e78bda9297252c4b6c323062a25b24a5cabd0632252a594cb2912cf0c5419189669653251c18c8ab696472c8c2e78b2892e30c8c4b8496386360c8c18a8962a27318ec3208aaea25f2afc18c894c958744bc18f831312812546561831912a144be4a18319156144b6563912786262aca892c4b3096a22d2854c19f038541de4a28319156537ce0718df2800709ec0014d55808235521dfc05b077d286e0ca8a1a887701fc21d4fb98842287a6ffc0e31bfd0f6633b83d88eab0d943aa416380f6058a69cc0e51a7136562068d949ef706c46a9433d85020cf22c4c4250b1102ce07180b2966703ac5994e2780923dea6d2c0631f71181e2e3860682d3065c0b4486f8c6e21ba6cec4191b39216e06f885a9b4706946d247df81ce1f7a4e1c0df13851e0614087808eeb170c3ba477388221dca3b7c2830edd1dae01f876a9b37016c83b4d5f8812357a494c1ab125136662748e269b1f06840a1475b81b61d6a6c6c00b2151208603e80811b3643246cc807f1b1e355c6c692cf1b46189430e8820a23b05c401b914701aa287c0d48026a10b06ac84246178af6185a88bc3f504c6445c88e80aaa23f0dbc235511d8046091a88cc56d0d45))) (q (ReplayFast.packedGroup 6 0x11042354bd782aa29b25eac6851fd92f2632e917a975316d49a2430781120c1a5c6cb8d206e3c141298fea971b2e3412682571e052e3677c82511fc12c7614680271e3a142242dc1a7028508e606582a882ab06f466885b502aa08e41518b1d1c2508e631a85b509ce1a040ba81b90366128411c885b051a13f4013916d06fa287a27ed13309fa094404a485b80f6304c8a5802700ea0f049608be524861ad4203841f0bb601941e380df0ac645fc2e691ed056f012c42d42398c4a14245f885b3004e0d6c78e828c82ab33442da86350472055434082b70546457215bc1b309a20adc2f2828d09424b5c1288bbf01290ade30e8627054e452c01385e521922f9464c841f0931055611c8cd10b6a2e340aa85950b6a0ada0aac239030206240d9817506ba0d6c99b83510d5e304c2688155058e3f3c81c8f57264241420aad10f02823aac7e7901720723d5c8288fa9029605525c6c2a3163b07e4544c24904e11abe01a8b8c847333442da86351c2608e434084d10bca128428492d704a644cc04a430786de00ea11cc18109d216d46688e13266e16d47098a7f0b6a384c3578595060e17fc8d58238860f2f1c268859504722a2499790fb0fb61ccc29384f10d0a2e5c1838fd295134ccc54446af8b6a16541ae82b7856e29fc30185c30d5e2c5e9998d268d5f1abc7d68a7c8d5f1abc278930f15660c5c51e4a93973212cc5c94a8997522f245ea907117ad16ce1ed854306de159a11cc239056f328c80e934914c508e653f82b70b6633f45ec8a9304722c722d9d33522150ade99790fb22161f4483e910109e22c5c1908a88847332846468cf719b608e415b85b294c70c845315349a61e4cba9a3d1f90bdd4d16011803923913eb61908faca68703bc09a4e13854609d22d9c3c50b6533465c286350b6a334427386810c4a384c5f88bc72683009c99fc35901ed384e5c28e1319a14cf621284a29c27139c0c38e12a65f29f418b8ba299a32e14997818b19a14cee1519339849209ba99bd01d06424b5a99acbd526670c5418b8a3ea61f0c54190930f14c213c446a4cd18b6a18d4340862501ee159c668932c9e3b44cc78e532f970a06f499753318b5208fa997c5b50c6a1654997818d0d02189c30e84d11ace179401b80f919321cb424f532f970a062c70952e7a5ce2c72709d1a500a616d431a868101ee025470981fd014a2f1c996c359004d384e27c835102ea07542b8827f265603441ac82ff00ea0b1c709532b807200d4883914301aa4ca650f8026a64f0dec1eb532585e20bb40d68142a64710fc2674a8b8c4e1a02504ce0114112a2654585cf15114c861408e13861e384a98fc42307714c760749314912f0c3c44b478b8f160baa83fd1cd20fd4c6e8b68bea962f2c5c27885cf16293d765a88b5509662d72480c9011eb94be632f930d0c6148ce02092a89d070c5c4f94e01a5f23a0c7008fd6a45348cc9144bb595ee0c545da531985e24c5e0828630a62b4bfc301531389d2374a986c2bb26194c4606a83b8a61f299c2e78a6894c70c5453152ff819617ba96bd2d715954be697f92f8a61b0af401d530ba616236425c8c2ca61712dc25988dea6130c0c07b530789ce16d431a83031ee94c160d29222a607405c7f882291d552b2e5658c36a60306b41a54bd597aa2f5a97fc22d044e3a4297ec661088e0af431852fb89ce41e401d811b08cd27d618a89f4a5cb2e8c8d1c31515d1328e63b91a319453ece860851b0a2a06bc7d9528992120c6c80e4fad963a2c6427892e49d6312cc598490998022fd42598bf892033eb40a58eb091ff23fc48484fb120145068a09288921b24342778906a5f3401c7008ea0a5ef0afc1b852f580b20492979c0a51ba1303e09f8c0ea5e3195497552ef89c61fe2976c0fd01fe18c2975c2bd05d94ba60d2851c969b13a45a652e7862a2f62972caeb11aa2ba2567c67120a92b3656784fb15994b8e18a89f2a2af487460e48d5a2ae38a245bc8d5116d4b862718680a5bb0264150827091a32fd42548bf5096e234296ccc3711d212ac62152d794e212dc44f52d5986612dc47252d38642229a620cc3309523102968cc2b095230ea966c49f135e1262965c235259524be12b892ea0e30f1483852cb878216c2964c36d07754b1629c85aca58310845f2412b8c8a04aa86ec4fb21b935de2e38d7721f5437621e90dca57f0e0c61252bd8a1621c20ddc1bb13ad46063cc91808377376c0dd8d70a547193495152bb9a921d7a951c53903e20ad49514a7f94fe0c8457552b9870630727d1c6711f454ad62878696a4cb139c23351ab864e0d7a709c0f124c9383693b91aa938b1974318868b8a8e384a23ec321138904ae3b6907d087a13ec23e868b02563832957c4b11229422629c90889ef33de42a952ad856a191c3a852ab8b6e101212ac5c704a93de63858f78845f09dc11752a781ca17cc13e91eaa10f1994843881aa54b06e406b47798ef21e5a6eccdd90f7d4a8e308879710354a868a492970a2d1d162f185a084ab07b440d874504a9478e2608c068d0f171c34391e31035481e27492068747139c90b42558a7217dc127825507464a7294fc14b1f3d23fe27884f311fd4a7629c85ae912b07b444a529b8a76192c2e29299841a15ca94bd0e9084e452294ac4211bc2287a3bfc77f0b594a4e01c8448a3ab) (q (ReplayFast.packedGroup 6 0x44c43b782c700da15f48e2406d80da369407683d28afb2dc47658191032a051c76b80eb1ae115de2be8576a7cb16f477753a5a0b6180a565d30b1595327621f93a4956312dc25c8c9c863b0c5c18e8ab0a7c7121c23f86308fcb123424987e49ddb0c5452d4ee79dce094c1268eec9dcf3b9c1288f7e91fb224447e53e1804602a413653df827e24e6330849c914322849ef8939022624ca9efc10f022228e2450c8a110f6045444e53dd887a1dfa9edcd791ec13da69ed8f6907ca3b7a9edc3e707c23b729ecc0450f8f038c3e393369b73036c6dc53d780a2049a9eac3e1266e16a43af8d4907994f4e163876ea7a30164093533787c24cda9e7c0e30866302c95453cd999e10ba9e5cdab1b4e09ca6adc2831ab5479e3698e091327005c1d449579112264c089894e912322448f3895697df10e45f784d89a33346438153c987de4d3a40ac313062a2052294c42b0a514f1e2dd84e50722100a466c083010e23329e2c4ed0c111dfe1e2877f09b14f0e6e781fca78316fc84553bf840609b29dec0cf019a131426085169c6f38dc9de8e33049a38e29dec25104a63a0274cc461073d38de71b8e7f04ae3a629ddcd0308010afe01c8037057d4ee62dc87f8a76f139c8854faf89ca0e447d78bf0a3fb47f442e4829880a10041c083c1105130562de8c14a2cf16f41cb9166a76b09cc07480a8a76715140fc8bf0914b22949d8c8bb022a21fa9d7c87910154eb6077819b02694cf699e8690a75705d470d47ab8bde180a10ac1cf04520852356c6ad0f55210e421924aa26b44d42a8473da2a61cf270dc0df24960f8c70d53a983324d0a9d3c0e3220126660eb931292ab14444f749158c6a18dc3d4490d9332044c4aa48ff91fe243448a4d3981ca34e29d2cdf109454a663259298a747067c84851c3846a470a9d0c09904e928ae31b8a2aa73f120c350437b86f6287a0d6c63705da0bc40d6931910de050a567cacf20c932de65b8be2a3a314e41e2885d0ef21e5c276870923a120ae011882aa73b16f413a539b89ca0e442325399884e36129cbc6590a261a52167c20d059d0a5e02f82968e2b19dc1378b1c852f01840328e6c83eb038413b81d10086093411682970e2a07d29cac1d5170538a62788e28a72718fc27790d4a65f139c997539194ca28c40f789bca71f4ca41b78026a71b0164863538b8c7635ea3bcc4390a720e0c2a883c50ef14e266e184df097e4e1e02c8464a70b10f46db45af8b8e16ba9c1c4e708d5446620c9118a703036c03b537f8bce17a42138694a6fb3fb434a537b89ca11b28d5d1ab0bf129569bd8aa503d629529bdc1ef03da28ba42ac5a910a94d8e0219362a6f3010c95453778446087c16f87e4a6eb00d408f537380660e729b8c0f302694dbe8568b82952b137c54a536d81e605929b5c1e3048d4da6378842ca6cf016408f52b1a5620a5a9b2c6630b4d4d8e1168072a6c34474068535f86ce10441d5535d807e4aa29acc02126b14d6e18a8a6aa24306bc0a34d3984fa448469c43c983a209341e45359806e0e7297bc039006e4bda9abc07f04ee093489146e98dd21b1a4bfc98912fe13c44be535583ba0872911c1a12445216e080885aa6a710741ba83349b1710fc24e47c58b92362c14a87c4a6a3185c6d38566a69f0dbc92d534d8b7209ba9a5c0f902894d260d68146a68b1d9c6e35337881210ba99ac5c72302206a999c5c71af64b141f085f4a65f41e423245018a0208f23f6c70d0fd94586223849e8e2f14e4385871722c2154a8c5d18b0b5948fe853923ea627016c18350c384f2430a161c7990ece155c161845286530394194424181ca16a4141840900fa45fc8ed830b04811b1602f86c4a61f1f9411047fb810e020c13687faa60f161c28c4cd182ca334495452d7882e2262925c41106ce0ea23f3c19b0fcd414680b82cb20a120de07080768d4f1914353923c89b7056c26d42cf85720b3a40bc837102d490e259924aa35735d43334d4f9a9e01da8bdc799225634948b0d29d03d208d413751518b7a3ebc2b34dff83c609222c7c58f043d19ee2058dfe87b319ec1ec4d3984fa34e219ec19506792d360528b4ca21719d46e943958b7e0e525f8c5bb17e1389e06e8e268fbf0d643ef503581f2363a4c8c4df132140261bd90349deb0184804420f80c6083a3c3c2890f0d34a60408d28982f018460b4e0980c23bd21ffc2291c110ff61ff867f07f91e262b687891bf5440602292a8a1e70a8406b4aa995522cf2868c05921a20482838c0590735418e33a8f24a0b7178406b50379fda1a546c2835e9fdb0d0c06b4fd39eae3aac0a58fa89f5b13c48794f1d81324542787c0d50bd5100e041808908053c1609e849f263e1272781c13d05e1349e31086230215000e06e800299fb0cac559485390a612e43f94cd1a2be1aca3d3c443220d05560aa93070f4d32861ed80268f4f16543d34bd7a2c2009a3d3c15506061e9c07b93128f4f055418185b50c6a1e9c7ba4a89833e441a3d3c15506062f5c1258cd10b6a05d42718ca103f22a2412c8da719fa13443d34cfd9bda2faa650c5b519411e9e2ff92892072416c80b8f0f1d56418c13f81d30b521e9a67bcb9719b70c5456e4ca397d6009a650c825175315145d4437f888a0dfa412c24904e51da63b48824991b0c5454944fd851a13f42504bd9871e) (ReplayFast.packedGroup 6 0x92c2d48edd12523dac1008ecd214e07b477186990d0a2f823f2c07d0ede476c494917e8b230efc3f2458b8b1616443185331806a087a3f2c03504391dbe3b78035043a1dbc3f28ee505121e1a3f2c76f006a09123b7cecf04fe46a476846a5833a1dbc16d8ed689ff01c40a141e182863b220efd3311a6e34d43f28ee303be07849f18ee103ba00e41dc8ee51da20a0c03f82fb083a3b742d48e310a46103c02f8c590f2a42ac6388c4d086613fc352533180720eea961c5a91da149ce82d80d70562109c3045171881e0a248e250959dae066476481951d9604040389106906f08ac41b4225844a067476b93ef20d301c469b8d3520d1089617d841900ca0a0c03f823d0e76444c85a86b124de4254112856d1d9e369c1118ecd058e010c03b94111d9211ec4c987e6844b01fc1418419212a019417d92492262444c9378071044a50941d78ec908de504476793d3028d425603282fb222649bc0388d370ad20894a1283af1d9211bc0a18147057a04149fc8d4321da3b32704c283266135662b48d591d9e088c15882ad279616f42cf82f71da935662b4856d1dca109c2f441a99c120ea2038cedf00e21034a13413987be0f52038cedf05f606a409c8ecf032206840cf81a31c623b247658d591dae01f414282cb22e2305c1158ed500e23b4c9398ee485f7038c71841a99c6215a417d8edb1dbe04e476780630322035484a83b91a060d841b68edd1db202046bc80450352471496187410be20e1c76a854d1fb1425609c8ecf050a068c76b41a9a12a04e476780630322011488081a90d62083436c873b00fa003c7658133034e3b22a04d2a9000e0eaa17dc2fb1dbe102c09c8ecf033e06940d18e311d963b8c76b80e308f60d4a8c3cee51dba0dd449e41a9a12a04e476780630322461c03e8ecb034e06a43ac8ed6a50f340c76e4139834204e244bc40d1dbd1e1e9f68ed68b1f161c10f413982723b947648e3100e2163a09cc24503aa07747688139033e068c7658ed7061e508c7688ecd1da609b412689bc8b1f068c76b81a51dc6067c765858f043e08741228569058e3b94368841b05121b84a0e82910dce03843c3458f83463b5c0cf8ecb0272077444b8ed0827304e4718858f1d9201c47728ed5250e0b74887458fa8120b1c718813900e23b94943819f034a07546d38d591dc6163c2b48edb0fce11ec20b86e324de0ebaa04c21d03aa04e47188071250e3b9209cc1911c6204e46d3821f1b56088c76692871da20b1c9fc8ee500fe0a0c7648edf2812038c0cf8d59182d04e609c82fb83423b2209cc5811dca161c76d841905f604e4a13c1a51dc50bee71880c9043a0754766822d1da63b54a1382b10b320beaa13ce311daa08b41ae8ed282733b6c23d856903220b1c09c86e324de5092943cecd045a508c7695095834235ca038d28700be06840cf81a503463b247658ee31dae01c476a8ecf212a509c0718edea84f0a24342807d0322035488983530df611bc23d85d91db615a41de528788364a1c77181af1ae54a1e20c841b082a3b6c771939f1db91e1e3c38ed280e3068c76b81a51dc61a1476a85c300c24a1c34b80711415509623d83aea50f068c76b8289034a3b8c342841b033e3b2c03e8191047a444c94386fb212a17642b482231b560b1c19e8ed0a12b17c484a8ed30be63b7aa11c0d50bfe16042f45421a6aa01fc768541f84b20ab2a0ec0f300fa06440ae541b858e0872a0cc0e30d89505e2128334a82b03ac7695413a20e3b2aa08cda704464fe4766540f81d608ea00ac19900c20b2c09d91c52402486c00a82188277003c008813aa81b4fa4767513f843244fc6f251778be645daa05cec905cf0b9c76b531782064c5aa04cd371a6a1024205840d1dba3b6c77187e526a5501e0a08ec8a80b11bc23d8148a807066c0cb8ec916e23b2aa00d3ed0b021a729ffc4951dc54ff603f828123894fee2bf9352a7f308a476a82dd1d9d351e1b88d46a7ef06bc0a153f59da608b4072827d0be636ac14c824d1da1093e1278432a7e735b4718822d27e3010c3db53ef86ae3b520a4c1491d914fae84a8ed49447068c83449ef86ba3b523dbc0e300ed1cde126822705311c469f38ecf01ca1cdc3ae87b7237a1064219824f0ad2369a1dfc2dd1da9093e20c815725be0ebc1278edd09ea0efc771423f850608fc38885d486f70ac4154825927d63b3c766862b0c420dec06a8421083a107c7728edb0b263b8c4f7856d06963b5c3428a23045238c29f6c2d91da94fae1588dab0b320c0c76a4f6b80fe3daa9f4cedf27cf38c496dc0e5050e08ac88c4da588163b7a546c0e51dbd24a62078ede901b09e4031820723d607340e9824b048e3b423c4c001002220323accec91ae64b6a2d8cd371a6a1a021dfc40b077e1edc39b91bd0eba0eac194836107be496a1dfc19104fa17cc072840b0bb21a0c1df83ab237a1d84194843307be148492d8929006e3b2c0ca81931dae3b241738140877f0d84853436b8ede3b52127c3631db2004c1b0827d0be6039420580652226492496186fb0e1e0f7c12785d50ad215b476783bf1d9a34ec6d58ed0849f0d9c1b1836b0032004c072840b00ca0fac3ac87090b62093c5468313045d1dbe0c883d302023b2c0ca8ed70afb0d641a3406d883215b40e9807f050e018c3c483ab04561d1c3a691bd1da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc03781991dae14bc19c8e311dca3b7c96d8ed31b0a0d6c6f6406f847a05a4764815d1d9e086476a8131058e01bc76b80610ede01c48e2920f074e04ec3c0857682770574767813b1d9605a476480610ede00d47b582071da2073c1238d311d9a304c125835122463b4a1d3c20d066f01e4718421980de3b5c09b8edb02d23b2423a8ee108de05bc771833706723b92037c1371db605a4764815d1d9e01843b780ed05960bf48e2917f182e483c90d8219074e01bc105c5911c6101be0ae8ecf02d23b2403080ed0416006c0378e30843305a4764876f00c2471490d91bd02ba3b3c09b82191db50cde0ae8ecf026e3b6c0b48ec900c21dbc2b686e1047b05bc77180370102429c76e415d82ba04dc76d81691d9203b401a93310ad20ebc3a590b5043a0b1c57c878682bb3b7c0b78ee3026e3b6c0b48ec90ede00d423784751dc205740978e310a5e1b4c76e857d0165057671881691d9211bc76f90cf0ede03b401a833702ba066476b803504791b4e20f909c866f05bc771803700e202040008edd2552107c1eb86bb0a2e0f7c3788521085905be01a816f1d9e506c0b78ecf02d23b240cd81371db611ec3b780ed219e480403f83368afb15a410f416f82de3b4c0b48ec9033604dc76d847b0ede03b403890cf05fa480416382cb1afa3b5a17ec03505f905be7188a8d006a05bc17ec07f0fc905be0b48ec90ede066c76a81371db611ec07686d3240235cc16382cb1dae0d6417e413b827600a40178071219e34f44698ee502d23b240c9807d026e3b6c030876f080e108421391131dba3b8c937836708f60ea209dc1691d9205bc767813b1daa0b2c76b82c700e215f209dc1371db63694769813b1dae2a344698ee502d23b240c9807d026e3b6c3b780ed240211bc23d84751dc63b8419cc4270d1e368a09dca8d006a0ce409d87e491a7433c09b8edb02de3b3c46993e91da5234e0b48ec902de3b3c50a8ed505963b5c469807112b5285609b8edb083205a476481930ede01f4030911324de4924898816f1d9e15b410c48d3826e3b6c20c816f1d9e15b40b48ec9032601f4030876f058e433c370d249222644c49378219843200641d5416f82de4cc219cc13727c505be01a816f047b4fb410e416fa19e15ec2c0823d026e3b6c772841902d2054c6938ec9032601f43b780ed006e0084014802f006a34dc69a920108de11d4770821d057a4be4177907902dd0cde6ab8ed0827704dc76d81691d9201f40c980ed0ede480423a8ee108f63b8c0309249052245fc8af88d3066e05d41a88338826f04ec09b8ece8aef256c769413782d23b2409b8ed505963b5c1ac81691d9204dc1658ed7058e01c41a3413b8b0e00dc09d83b8842f17c42f9885f1dc9085602282fb0f8e10bc09c8edc827704dc16381691d9200dc01a80cb04423b3c1658ed71daa35c41dd413782d23b243b780ed006e04dc2038423083a3b8c76e8edf0336020417d920108de0eec09b84231dc605a4764840703363b7c17d80ed0ede107476e8081240211cc770846f00c2492489885691c623b542c386711d9e133c2668db5042e085429884431da208ac766846b1b363b4a09bcedf1c6204dc2bb8ed2826f00dc1db813b1dc6120c0b4876f026e1b8485a8d7322621adc50a886b1d9d04ee17d8037077215a41db844708de05a4764876f01da34dc69a819b081a480403e813b1d963b3c083858a942b2a3488093071db116462c8807690d708ac41b8591800a084209bc1691d9203b423784831ae604da2bbc029005e01c469e423d806a506a0b4c1011d9600dc0b48a151db608f40cb8ee3092a0eda11ec02f005201c40b480d71ada15dc772940f1da617cc207823d01b2164476781011d9601f44068a151db605a401b886a942b15dc772823d005e00a4038816901ae1644767876f01b21b9688c8e308aef1b940b48105020634dc69a85770bdd1b9611e802f005201c40b480d701b21b9476b85911d9e018c0808ecb00fa1dbc01b80350d1e3b8c0cb8a1f1dba104c6cb92490e2644c41248ed11ed617442b482c70bd20d1c2f8835121c60a7476949359da61e061158e3082d305a411ec5911d9e1b9476b8e3104563b5449a8ed282d346a476881011d9605a476d8423083a10947718edd1dca13542d48a1482d33b7c2c88ecf219e46a4768840700c60404765807d0ede03b43c08ee5084e10847718edd032e08f4375830b02d11e060e9840702023b2c3b78dfb0ada1bfc7b5926f032e1e0477183671f73107c76e478182ae38c2372c6e5020a040c69b8d350aee00dc37290cf02023b2c03e876f032a164476780631f72492438780ed006a092476881d314360c943c04fb9a7a63b8c2098fb91db94f4e9e993e39b4a3b6a9e9c495282d1b9637290cf85f63b7a3f2c2491da11b9677281011d9606542c88ecf00c601f43b787e5219e08f48e286e5237a4f4c23793e31b3a3b6a9f1c46f02023b2c0ca849509123b8c77086851b2a3b7a9e9c1011d9601f43b781950b223b3c03190cf249244c401b93d30ada0eec76d53d38b223b3c01a807104923b446da82c7028d433e08181010836106420a8ee31db63b7486793528fcb01c43f2865d0cbe051a3f2c5691dca04047658195064e16447678063020a040c3b78037004200d469b8d350c6215041248ed103a60c3c3f287810486) (ReplayFast.packedGroup 6 0x2cc76e841f17c900f65468e310f6e00f400380450086055c76c8ecd0e9a158c0ea87190402092c14c40698be6102c7188a8d0d621aec8a986f1049d00ae0148edb003a0a2c71880711b4e3b34021822d0f6e1ae438c93f5043e0b9c43a40298b0e077c2c38071084a21d200eced3003a3b7c0148ecf0b0e1b82014cedf1da60074035807102ba00a420482248053081c0ae80291da209fc03f8e311daa3b7c17d8ed3003a01ac034805f00e2471490d8db5058e00ac772926d0fea035a015ced302ba007403580710056089676e808901ad00ae769806900523b4413f8edf05f638c402f820703a600aa103c15d00523b440e98ed51da60074035806900e202fc84a835701ae49b415882a901123b942f8824b1dba16a411f415d80523b440e9827f1c623b5476f82fb1da60074034805f080e108c20e84251dc63b74772802b00db1a940cd8ec8805716a403f911324921bec38785d51c1217c412582ac805338c40148ed504523b34769835d1c0500a676f82fb1da60074035806900e23b540158c050052101c211841d084a3b347718edd1dca073c0408dfd050e44c4036820680573b5476f82fb1da6007403580691c62017c0388ed100fe09fc79891310056035c203842324923b8c036c6a51bc63b22015ced10112200c76e857f1dca16a440240299dbe3b4c00e806b1c6201c4602941f1b3610742f88ed927b23b7200ec0291db601a471880711dbe0bec205801d1dba4b7c8de876100563b440438c050ade3b3c03682250be217fc2178ee51af20a1c27f8d9b04523b32036c0671d9238c403680b3050a0b32036c199059900ae76d80691c623b7c00e8edd25be1d34898802b02ba3b3c13f8db500da02cc11cc2c706d63b220aecedb00d238c476f801d1dba4b7c3a38d49005201c40ae856f1dca021414185a90ee63b2c059815f109100ae00e8edd1db63b7c014807100563b3c0ae856f10aa3b92015c0691c624b7c3a391db03a649b477292831c11007676f801d00560ac20a4c2c705960522112c0711e3e3012015c02900e202242b78ecf1db601a406b802b00ce3b243f2806d881638c417d805f1daa0d5c76b909505964ff490d8db4803b00a403880890ade3b3c76f8edb1c6217fc772828709fe08a4766806d05460074871406d8bfe3b9476f86011a6e34d43408e31050e13fc1148ecd1c063b441128ee31daa102c17d806900e24f2476c836316e601b46b9852b039100a676d80691c6234dc69a840708ee19fc11c89ef24da0ac47728edf0be209647678617279611e42c2859506763b7420f8ee3044a3b441bd80290c610cee71882fb00e24b7c8de876108664cdc21785211db20f7c1cc84e7038d096612584071c620a1c27f82291d9a0964768822503a60cea27fce3105f6446223cd355221e09ca11cc9ef047111de2d8860127d50cee11f8ee30b523ee2166c35b1dad01a603490688523148c4da87b680d301a47678569052217c42ff82a31dca3b7c143856d1db60bec03889291c62017c23b8d0308463b74771808127de3b5c342819d22261bec6ad91331da10a460348ecf0ad216941488edb0ada356477293ef2292179a148c5690b4a01a47678edf00e2340c23b84230522109477242919dc63b74204808105f60d44718805f0b860a1c8e993ef1dae1a140ce924905220cec10682cd145111de03580d700660ee2034cedf0ad236ac768807100d23b94141887508ee3b6c718840705f60894771841f1dba0d9c2d48e311b4e3b34021821f039a088c02f8d371a6a281c9fc8ec91daa407c9bb90851d9501a643a80cf044601a42ff92730bcd11de3708ede874f4ffc764430d802a13fa105c40b0f7101be76d8ecf04f2019417d8407002a01c49f38ee50842109c76e8ee301020d9c03792490e76471489886b1237a0ea4a0282c7041501be00a807103363b240378e3124961d3493791310d760e9c2c842e79dca108476e84271dc60d9c04081cd00ca0bec203801500e208240ea81dd1d9a3b4413b824d0dca49248e2822f0e1e46f469d83a9075616aca02847908ee11ec4d98ec9061a0b9a372d40303360674a0546e18dc210940efc1df0b1d1b86075807110e915f602180d900ee08b4a0a4577894a00546b991291da90fbe1158279151a0054038920f243601e44358d73074f0b1c0a042fd86da2a3421985f3127a3b9211ec22b04f22a3402f85690f121cec20782198afe3b920b7ced9008a08ac10b87c7250d05a676481990eb105762c0887482770db449e41378b7e0ab2037c01500e221ca014c2d51da9005609b8edb1b4a04ec00a8ee505fa05bc77190cf00de057476781371db605a476480610ede00a401793991c623b4c40782190e9a49bc89886bb10d604b403c4219826e3b6c0ae8ecf005e00a400a8ee502de3b8c9cc8ed3027638c4861856902d23b243b7806100de433c17e880f03323b5c42f85fb084e00dc92583a91dba0d8c1eb8ed907de16c209dc0151dca0574767816f1dc600a401793991269005610c816f1dc600a409d8ed300de05a4764815d1d9e433c3b781371db615b400a8ed7005e36141ad80eb1c62107c11c82b11b3a08a476e85f10e9a3b3437382592586175210cc1371db6057476790cf0ede1b9209dc1371db60574a06406fa19e04dc76d81691d9211d4770846f02ba3b3c0b78ee30052)) (q (ReplayFast.packedGroup 6 0x3c00080cb018e031471880151a6e34d40b680b31db208542f98219042d02ce02d836d007607348568213092615a43f0406f803a036419b4067801e019c00e406b80323b2400e80d91c6201f405b8ecb1fa22a42033c0d91c62017c8c2400f803a38c4115941480030074a0a801d01b238c402f80191d923b5c0cc800f238a486c39d86b100023b3c165886a8003000400c8ec91dae0664718805f003a0364007873b0d62443c0598ecc801f000476b80191d920074063801500fe02040088ed11dba003c76681d726263b6403580670d62458c037910f1d9d01be165821080d738c4115821d1d9d019e00e8e31029235b2007c00100323b2476b8e31045a003c76782cb0ffd003ea1080019dae0004767806700d63b6400a807f1da207740408edd003a031c9898ecd001e0b1c00c8ec9033203640658e3100563b4c0378d7301661ac436c8af908de2e2c76d87e71dc604b629786d281674fcc00e406f826644ec9b1406b803a505403380811dba01fc768801d1ada01bc8a981dd1b56163c035406f803a032c69b8d350eba36ac76a85810af6197c16a8ee50c620ca41ef932680cf00647648199003a0364718805f0e76471435891bd1dbe00ac0338ed31db205241168ecd1bde369c035cedb0ad2082a033c0191d920664718805f003a036439d86b1018e031400a8d371a6a00ac7698ed505aa0b7c03393f31d99019e0ea8d46805703ac00e4001858e00647648ed70332007406c80cb1c6235b40758ed3045600ac0338ed917163b6c05980010022277441b4067808a052436286b10022458c108402b803a00647648ed701b20054038846f06a6504a00cc01d01d60c3400c8edb092a3b8c2448ee11c623b4c0158ecf003a03641f787611dbe1034291842d08660bf46bc85f3230d0066186846f00ce1ac48a98ed300563b3c13c8e310456458c00a8edf08160ea400c8211058e0f4a033c01500e205047188ed300563b3c115830d08de007406c80c7018a005469b8d35058e19840338ee3091e15f403b8ecd008a04b48568d471db1019e13c8e310456007420b8d6d0f6e21ac0038a1d0dfd00ae00a8071077e0502014c569075d00760338edb02ae0074211802b1dc500760338edb1c6200740148ecf0456055c0b48ec903323b5c03881931d960214035819b1dc6231c7728edf0be63014768806f04f22a340ae86b10d72458c38c8f3105321cdc2b4824b1d9a442419a416980de0c320aec06f1dbe019c76d8e31003a00a4767822b02922e2c76c406f80ce3b6c0358e31003a00a4767822b151a01c40ae8ed7180a3b4403785691e62458c358816909123b842bb807882d301c40338edb00d6055c76481931d96021406b406f82ba3b5c0ab8edf00ce3b6c718801d00523b3c0378ec903363b8c28c816e80df3b7c03780671db600a4767801d151a38c424484951dc23b8c2918d0307de3b743b0842d05fa35e20aec15700ce3b6c0cc819d074d055e03780671db601ac00e80291d9e09e4718822b151a01c40ab8ed102ba3b6402286c501023b7420e8c0482bb019c76d836d02ae3b4404380671db601ac03880d71dbe01bc0338edb1c6200740148ecf04562a34212841d1dca3b742f9808102ba0eec2b4880c82bb38c402f801d151a00a4767827900ce3b6c20e8edd0456108c7718d970e263b7c2128ee50be60a741a8807108de057476b81690d060d2a0b4c46f003a00a47678279151a38c402f806f00ce3b6c20e8edd0102444c37c822b1dbe109477285f323d6092c2118ee302ae3b4469b8d351b2a3b8423f848726d5057600e80291d9e09e45468e3100be01bc0338edb083a3b7404091130df208ac2118ee31b2e1c4c76f84251dca17cc14e83510d0a141c2908dec82af3b7c03780671db600740148ecf04f238c41158a8d00be01c403f81d31ed636a48e285690e1e1b9c90781491db20db46818df11dba3b942d485f31a72090c2eb835106561f3c76b4149808a1eda096c01500e2050416b8ed480df3b7c44b8ee3003a00a47678279151a38c4115812d00de05a476b80671db601ac20784091dca3b7404488c680df01bc0338edb221a120c76c8edf1c62011405f80671db600740148ecf045610243db8edd0d6208f49a9412d80ce3b6c00a807102861254037c8971dc501b6163801500e204b4a034069802a01c4237812f03c1019e76f83a5003a00a476782791c6208ac546807125b601bc2058ee50d4615a40348ed1010e035c0338ec900da1fc4059c05f0e764714362880f0d62486c002807902620842036c19901663b5a034c0291d9e38c400e822b04f2102c54686a30ad24b6c77283a500de01a476b806d01663b244ed80851d96065c6f58ee2816700540388d371a6a064c0cd8ecb1dc6217c2fd8681030205aa036c0291d9e074c03f840b1c62007413c822b151a017c00a80710e76471440786b1243611bc03c821102620782034c0291d9e074c03f840b1c62007413c822b151a017c00a807100d24714407921b08de05241084069881638c400e80291d9e09e4115801500e20664764806904221bfc8b186b1106e001c0a1846f143901a60cc8238807b16d4301402980523b7a015c06d1da900a600e8e3100e200a476d840b005615a42c08ee504fa17cc034803d045a3b3476a871117da443c16e85d91dae3b2434281991dc6) (q (ReplayFast.packedGroup 6 0x27ae230812293bb10841eb49db90062df45a149b5810e42823cdc07d0f3526ce239871293372c7c27d8b06933332ec679499789e213bc62248c18c7a47f245ed3f705e922ae4558f6691670c84915488d82ba223408a88b2917722ec4cb88c1095222f24cbc4ab096e2dba45dc8bb16ce12c45b5495b881e45da4acc69327321a5213bc07f04ee47122ebc46f2452317425788e88bab175c2ea4805900a352c9254957a452310a4aac40120420fea4a9c4211bcd25261278592926b4e6c3158bf09253229c56f84b515b104260b8914716ca042401b80d50772128a416c65906da20b41dc45f9885617e2486c1a3272d23f600f937290c3037c43048fb8a1a4f7a469ce4f029e3c6a448c89111fa266c0878b02916b048c3e3811e824f00dc0128126915f18b4315813d021522ae98f8ef2912f2a5c4ac81151661223e02d85630f5121ce0e881cf200521861f1886090d710fc68a4861881202ea42fc76721dd215642a890d0222043c580485591f6223c08a88b4906f0ac41364285983e12d446b4281850a0a047ff461b8c46186c314862f1bfd20b62888d6e901f203c55c83191291203e191831512d11f2631b87c88b57190c2d5480d8c8a477a194c40f0651000e0ca8002900b104471146c389be1b0a401c40b1131200612f90f489fb457427e47ff81b64d723f8c2a326991f9e01f93808fcb11c496b47e18b72384a103c187040d1f3e32c89548f8f10fc9c447bb8b724cea3dcc2bd26311ed62dc88248f23109c7d9478b881e4a9a3c4c5b523911e1e32290dc8b0b161496c47818576480a1bbc36d06ee11aa3b9cc3b18a613cc623476f8d4210023acc0e717111d360738fe48e6f015c87c471383264dc2388c05506de0fc41ce4685833a1a14416470f823a046c34545d98a6e12a42ec46ff870612cc65b46fb89820dcc367469b8b7228aa29fc5370a7e1a6a167c64b059d1be62ee86ec8def04c435346e78f223dc2372c67514551b862dc82a306a6384a36bc24925b917662ec90d28da718fc92140b3834a02ca353c33105721a9a0f3c21b03cd1b0e26284668d5b13140a180f9020a42ca352c5bf14551a8e35083c28c2f04c42558f208bfb05a41ce45fb870646ec2ecd1910aa1076e0ed855b1705175e2eb8d070b9e34322ebc5c70b9234122eacd0b1a22171468745b18f1605022d5c53b0b9e15ca2c8c5c7230221722c7cdd90be916162c284b1096e30a22c2c8d90952236a2bed141250a30b22bbc4e508c909fe230827e8adf016474c425984b23b9c775456d8a8247ea295c0eb0391147615f83788a1f127c07c92cc8a0f28d427fc31514b1124e106813105a50b5617b82d485e31bdc17844798abe168216ac60906820b5223bc2d50d290dce21f8c0708ca01641ce803706e60dbc1b68499093e06bc89481412066009c43743ef85721f2a1dfc7c30e9e4a621d3c40b085d0e4e02583850dd202421bdc11315050dae256908686a707fc10185b924e90cee18a89ea866f3a0c4e3433597420c54573432b8d1e109c2f7430d8bfa1a0217ec48522410bee7f6939720b50bb62c0822285cf195c28782df8bc61a4216ac35f27321a4a166c41f02d90a7675a83e31d650a666ef8fb084ff01648cb839e84b3022c7738f7d04ae3e52127c379076d090e56b823f87062b6211eca03211e27f211cc9570472044408a88ae847323d40878afa844b039c0564219943e0ff210bc4131ad108563db840b1c39084e02b8053031d084607f919e841f0b3c3569298840f039c0f0c0510151077e21585f483bb1e6438f88610aa507561c1855083570e4c7f3416f8b7e09d20b6c36f143d05ae1a089d682d300dc012811e82bb0574088811312a505764cb810f15fd055e044841f1b0505260e180eb06bd04ce7d38f5502963aa208cccb509e63352063c1ab220d02de7e980b71e32054473340b7829e053472640b3a1721472038c6210c5e0bba037cfc11d8e052c7b9406d85460d7a035c5bd0acd01a636b811880cf139c455402b94a60c84551401d862e2af200cc5bf25e50056316861f05d90046206819d0e75003e1f8920a800b103406f83e309aa059437786eb046e1b0c1e5800701210006000801d01d63b4c13d8ed704ee3b4413e8ee504f2500476740018002369476d8edf081e10248c34001800a3b3c0008ed505b21ed2002c0011daa0d6471880051d9a073c00e80d90002003c00a86b122c60844163801104260064764806b1a62083c0c98eca8023001476681cf001e0054358916304223b54000801d01b238c402f806d0e760d640084015800a3b347188043001e007406c8076800b003c00e80c71c6200540158d6d00ce1ac40a48ed9000a1bfc90d913124de01a403f80811da2266476e40699c62007400c8ec91ada052476c8d7301b2017c8e28de300d23b8c8868edb10021eda002c00f003a0064718802b1ada019c358800500023b541ac8d731f7e0842002ce31000a1eda033c0011c620064764802b1daa0d64007801d01b2017c00a8d371a6a458c008873b00da064c10885d11d9607347688d91048e06041308680802301f40088ecb1fa20842015c00100560d6476a402b80563b4c007800100323b2400e8e3100e201ac033819b1dc635b403786b10d76458c37880b31db64b6c3dd8ee48167007400c8ec91ada066c77181931d96) (ReplayFast.packedGroup 6 0xe7453a92a09b4f202c62042df8cb2144416f4da59512063a4dfc9bf139d2e86273846708da110c2208a89174129de34a92350d2529d61a092f6940711ac9918b7293ff280c4fd8a07187e27fa539c31511811d26539889f14ea29dc3a48a4c937f07c44df4ba197420e723bcc77913c1368e5b89222929318ac31789489b3706fc61d4d95856a3646191895c979b04548eb42a7854e2f3217dc7cf05f52f365e68c3b2569362619189789b0b36141918d87864a28d26c2c8b312892a4607480ac902f205c54849b5902e26d2588c8171621360e40b90368e6f205c39b4959902e2562387c8170e1d11de40b847682af205c0ab4211902e0842345c8170d15271640b89c485f7205c17d4d31902e4c4a633c8171b0d319640b93a498c7205c97c4bcf902e2f3a630c81726f9315640b932e9893205c8794c41902e3fb261dc81720b530be40b9398860f205c1834c2b902e4bea602c8172619300640b92a497fb205c88f4731902e1cc25fdc81718092fd640b8d8497c7205c6c442a5902e0a925c7c817171d211640b8844918f205c4634bcd902e438a06bc81701ad00ee40b803a970f205c83c4b5d930e0c8c5744ad58f4a4a6208ac1150222229a373c4ef0dcd2a4e57189838646260a53dc38312f129c618a8ade92870b6c9a449098b7e42ea468c1ef13c1075630581d491830c8452c48718b7e1fe2428c32312c91f5625b8d9a8eff07bc70244dd814a2d340c783c109b90b5616a877d8bb20fba3bcc315139d1d4618a8a988bb30c5c18a8a3487df29641908ab285ab0fbc31982d50cea4f042ec86fd862a2b522ecc6750c664f042d6c96509b30c8c55943ef9b2e2e1416a83ef23460b545c283ef062a2b7418c8315062e0b5421c8a35128a16fc05281bd179a2b7a1f7cba3172e10e45598321064629644b285bf014a2f340de8b9886ab16fc052827285ab35e46cb881707de250c1aa92370c9e0e642ec85ad0ea2214416a85ad0ea2313429c864f13fe0e0c319867516a6166462584d9041a387c21a8797261e1bf481192990b5237fc800475187063694503875116b60bdc87e8341094a01b494781ed14f51d4621c84d90b32319a2eccc491736318c21c83c50ea213b43bc853b0bb21dfc87b8b568ef31664630475190e218246308b570bb314ec2ec43559b060d545c345d98572192c3a889f70f6249721aac3ef23aa16b46c88da506a916b65cb8da5173d0fbe6bc89430bb21de41f785a30bba1bb42d68c4d1856314495c8b530a720ae432086ff226a311c21b92bd187516b62ee85ad062e375c53845ad8b5a177437686571a622d6c32086ff18b24af46208dd7251e29ec0f68a068b5b31bc29c84390706217469887970c72196c30882b916b9136629b82b90c9644d21f7cc49185e319421c8c63078a0fbc63085dd10e21bb454984ed16ae13643be87d520f50fbe21c8c650a7618f42d685c30dda2a4c5ab83ef17c516b61e2877f0b5a13b43d886090ea20ae45ab47798bb236442ec894317f62fd4460887109da0c4c3bc8bfe91830e0c1898c0117fe2ff4460890911a2368c61fc3c5104d2fee5fd85d8952731948a684a918aa1e5461f45d992862e6c5c98b9717460e0c21c8b9f078a17645ce85dd10e22a4c276870321ce13622ecc3830bb22e5432c8d309287250c6bc4d71902e06e481b49439286369c66d89431ae236a46d28d951b4d30b69308c2c9b53250c9278da69ae3250c6b88da7973e2e6c5c98b971b4b0e0c1e287792502209a4a1cd791286365a698c3c5070634c24a1c94319b616744a18d71062a0e0c32b91d115c934c63bc8d31104d250e5cf8b9b172e2e8c1e283830872209c4a185c31525368e2e187949b3b00d49494d9ba3e24632549cb93152612a43ca8b949b2f2e4c6cac31515b129e618b8a789b07360c5c84d9186262fda6c1c31317e52fd61898bf497f70c4c5fd4d7997220c5456b4d73973635c618a8ae09adb045450e80009ad330dc95f8c6492af156431845d78bae255a6adc0d313c135660cf817d0381352e40b808327ae00ec83c8d47871615da511c35b144534f607c81429a774c5c0a1429d853a38ea3f5d2ad0fd534de1b183849a6b440c0ef8d3189da494a693c4ad272534567fe8ec3045240b2394c20d0e51344679b8e4b04523caa687c293235534360888f129a174a7c7a64d079cc2089c72f4d0582a2053c78b4cf384523e12667ce37171a053c12c4cbb88160ea265bc5bd145532d625686e682df02940b74c4381624aa2614d0511f512fbe23092f497db1944339453f89be14ca29ec53d0a7d2f961168e949743016492f4b7d972210ac5d04b7389ce11b24d5c345272d0bee17d8fed1691268e1f1875a933f268c4cf84fb13552dae2d4903a962302148a7499b960a266c588467d8cfa14ca3d6c5f301ca1eb257dc31514b910c620e932683532bec2184013a3ce004c0d44b6780f6020477b4b1f8be603949ea441988320eba580c5c719292bfe20483e3085a2bee667809295f301fc03d80811e012af61e28bee952341e4235472f86c61cba546c47508e64112397c065083246fa19ec195067a0c3c397915f02cd0dae31f836a8533377c14c8ef107ce3eda541c40f0be610ca157c0eb06b60aba529c1a50a6528a62618532943b42fc9e88566942b192470849fd87ee2e224f7c0530405)))) (q (q (ReplayFast.packedGroup 6 0x353a659c03720111bee32986fa976716549f2429181c60a424adc27d12b52d3606f8ef4800b065c0024b4986aa4b2c5a648c5918a12a45ca48c5918a12c45d949498c422522583d065208217cc83343a180b20e8257dc02721920b342514a41806e0ecc5204511969214446204a3995f628e418b8ab695f70c8457d426584ca34b24ebc1452696110c859494186b2275a499cd8712660c5c4a049f78646472a4bac4b309522c1a4a6c9f7129a25d24ccccb313312f065e584ef178130f62dc8c3d0fe12db60dc82fa95634e5c61d8b48952f18f45b64119823213c465e4a4b887236da479cab111e5236e46d8a4b06422a5a532c03714831114966468594ca2afc18b8a408837106c3424b6d8c7e19045b64dfba76e05526f8c315173937be61e826e9bd7442c0aa4de394ce290a6efc6811bb30bfc07b4d5b81ce09c21f4c3c507d12cfe2df8afc948f356c5234ac595560c5459f4a47948e0c5c5624db59e1e0d3a6d4c1230001369e3319288926f055449b44dd8cc6137255ec1131579299618a832114c9360e07c93f69af3111c65c4b1f871e2c7a521ca43062e2b02533c321062a299a62dcc5b193e12e447c4d5b86424d6a6aac0c905592c7e2a08397163d34e665c811e89fb13f40134cdb8362146a660c313157132e63308f04987b471c1384c2d872e2f3a5f0c5431155071e06580d5038d25fe191897e91e7243c25988f2974300e40128200939b10fc25149999332334a4dec9cd062a0c844de49cd939a0c5c4dc4b9b8c6e18c433c846689fb05cc27e4b1f8c6e2e1c63142e58c5e0b9425149ef84de27bc1384ad1827a047a53ad38708cd29c631d84f121a9241e5388cc10972241a538c4ad255d293630484270dd9291618a8be08bc7178c06b49f7863e0c8c56849c58f724c9219fc33f01ad2576602863091c311144e248c3985a3062435c09f07391d262158c208d9b137497245ad897e21aa26ec4dd0d9a0c642d684dd970a137437e874911a212e446184b91b5123465388b988e93181487d87d120fa23443a4833114e23eb466d47498c0a2e6c5cf85390c761d22468c8d11659236e18b8a4c91a32d5487d87d120fa2d4c71483170b86375c5264787856a2aca37ec1bd1709181609987dc8a9f1dcc27884fb1879137697291af0e1204cc5c284dd062a2bac573854f037a48e456f454f8662236a26ec77d0e1213740998b9b15662e942a784a50c0a2e8405282968a9f495c3ed87330fa21db45cb854f0c0b043446886048a9f32e45cc8dc3172a1e1c46144dda5ca04cc5c284dd0dfa0c545758ae715320cc42a788dba2d22b922a7c1bd203913763be813317362e4c5968ab3174a191c19182b524ae25943e987d1172e1dec21c86110586153c1c0838303ba2e4408684e909b922e63d3892c8f5b10f44fb47a78646273a3a2c3790f090b561908a4c82671d142ec81330e8a0b5433a869b0df91d266ad8ab28e8b16b409982d50cea1a6c1f746e7895a1b9a384ca990dab0c5459644d992ba0c8c54c413382660c6426c4693a6fe1a4a099c1330d9b1bf44b2468f8f2e1c2494e443b8342051a0e6c51101ad04ce33a8b8505aa139c2d381cd10e204cc84c880b07b306e40d98359252e035a14bc4e708ce110c6d2415383d607b457041338266169c33a8b8505aa139c0e686370c9e118434081b903660f640a993bd07fa47843388d8282a7474c96083fc826719d416a8b850b4e193c0e684e7148a1314260887107be18dc340835102ea112c0dc81b30e92054c21a862b088611543d38d3b254236941a083592266369c1fa8407117204cc3a286cd0d1e0a5c36a81ff08761eb473d8e9b1d423abc03e81930506256a36ac29711b61b5473d8ea11d5e01f40c98d388dab038c36a8f5b1e963d447a985f327b1236e53a8e6b1cda39947378e731cc60d9c58f474585aa2e142d381cd0cea139c43884c1098a06cc95081b90e8a369a45cc8e1114e236c45c88e52546227a402c4d5100929d66aa80e300ee1acc36e8fa3070a34dc1b28fb482a72e142d3864f05aa139c52287490ce2054c1a084768e930d6c4ac415385aa2e142d384e7039a19d431b868127060fe40c784c102a62f4c3278871040a06cc26286711b4a354c3a4863121c215ec700831713c1073616a85a70c9e139c5c286fb037a06cc0e6909906b24a820e6ca75170a169c32782d509ce073410381b3037219d431b868108c2115c9de8db51b0647846bc8241848237641f183e11e11376682983e71e1536d6103864f0cea0d641ae936f21d226d413685c094eb2e142d382d509ce0734103811d0cea18dc340914906b20d6c84c84570b820b5432786370cea37fc41f826c853b0a7471f83e107ce38f2120cf0d20b20f9482a41cd85aa2e142d384e714ea110c6d28ba108821314522864f0df619d431b868106a2112c0dc81b31b1e2a24950835906b631048f08dab02661d14366868f052e1704125826b04c6073421d82410f5b052c796822d1e9510ee7cd8f81045a399a0e6c29702ea092c04f826b04c600ec0e687ad087609067578e7b1d4e3a6c7508193048110ee07186d51ea63d1c7a58f5b0b5210ea3d6cfa51f363eac7c087ad1f2d1d163a291d29b57230c6d4c315114d1b56077804100ee052c36a4a75a7064d645d084c509ce193c37d86371b4a06cc327867500aa) (q (ReplayFast.packedGroup 6 0x18ac316861f0a8a150441287fd030a063452e810b05a21a4a538c6410cca1f4c15a8aaf070201ac29a854114e21f2a557c6410cca1f4c3b38aaf17a129c632086650fb21c346278439196229c463d4c4f99d6339c57a8ce297a33a346434aaf8c8219943e98767155e29c43818c4e94e3327c64d926114e12ef60138327224a03dc909925905192a9e18a8aa6955f33ac3818cb0954f2f443818bbc94bb16f42a28bcf013e2092259c8b312da2abc18a832114c629742598aa6955f28fc5234a61862a2982553c6411162332c33287d90fb61aa43998aa71dda298c555ca670cae34d2553c6410cca3bb43ec86a914c62a869238a7e947f05e43318dfb175228fc3dd8b84947f16544598a3f056a0c8418a8a6714c246e452e4a3f916627de19088b0939f198c6a748b395ae19044598179170a273c0de8ae70cce1f4c3a185bd1b0e3aba4e7c8b30c8225b45738d871a1e28d24b6cb85037a05e249dca37062e2ad2459c1790cc637ec440cb8517521eec3be401d803a28fa192d139155e19946ba924682f3258c4b6817917520c9449989cf0546165411086631d4d0c964b1896d02f20c8c2ca8ba90442198c45982a31d4e24b20bcc4d902f20c8c4b6897b02f21904191897d0d5622020bcc179128a0c9418c86631dde16f45184179927619044a2838115ae199c3e98ae50ef61d9c56e8439210205e4229493b92da2b6243ec87d06460c84381893a931f2a8c5558a9b154e2b944c78aa085a30c9c16849858eb2081c702496d8cc6258c6c2896d0fe24d5445c82a31d4d25b67548d911d52362432086670fa61d0c6c285bd1d5227dc4b68323130a10ac757c6631d5d3aa654c89f71172258c6c286630c82199c3e987431d522b5c2de866315ce361c757d1ab051609d4045926907d93aa63f882a326aa3a9e17f8e008f4f1e9c18a892a9b3706dc6cd49f78c6a36142de8d170b661894013806b22222e2405a86c904e9251e43d84b710fb27dc4a3487b90fa0c8c190887a90fb2274192887c8353037c0d44287850e41aa751c6610c62127c16d8026986b092466f48e791ce12dc61a4ea1815a4bfc6864c39987212dc4754e9f8b6a1692749d0051fc608a474f47fb81062f943fd4e898af23bca3fdcb8d0ff522f632d88bd238131861498fea906f021c04180c5106d2ee632d83450d252ec65c7909e967b032491349c79262283c04689c6966b1f5c74982271d451a3e347881a965742b45954b31842649324f4c1cd18c11e3e3c787c11a6909960298264919b16e446649e5966a2cbc7448bb11679278e4f18bb8931f14ec4c749e397762ef46658b308dff27944f486ff13c5267633a8dfe931f17141e2842b231526364ce898d087a263a665d19923ba4a6a56ac53922f62b525d8c3c51761267621c843713392dee27786d296df332c5b7864916f5332e325864d19951eb61e284ef0f5934365488602997f08340988d0c922732fc25889129d37108434842ef8cb60bbc9fb86949d33073499e488d888e2232108c03b042203e424e4e8d8e0631ea053d31d014d15ce29b85729d133ac459b4cf9a3e6173c8bd87e898df31bc61283c518a132ae737829d02960a62648c46119552c065808c9099cb109c28f4a7b84b2052c71b498192f629ec4c04cab824e342a506c4a5141a175a2a9cd230aa5329e655917d194d32be8c1849a995732c46558cae8233046467c4cdfa76a09ba39cc73919bd33365e291f919b6128a08cc11919ca13bc6664cf9823233e21bcc379093d090604480830482213a4bac97510113a0e98f83b91ccf399c24e468b8cba1a2c2c94e7fa1924b3401b923e9c1b383401b83da9cf711848684e73841a2222470cbc911c200ea737cf6927b63d7a38ac2490e2939b61da80d69cd7391c1138e489ccf03541ee4e63806e0e7a727c4650cfe159a639cfbd02963dba62ecc73184a10ac62e4e4ba42615c271fc8e711ae10ac46f4e1f80b60e72634cc691c3d38f675b8e4107ce3afa71dd017029e3e1a707d4190d8a036c7864be597ca383c746822b1fd52f968058be51fb9342e02c839e98bf3ff4826822d1d852dae5b5822b1a152dae7a1814b1f21094e7eb8efd04a63ffa4bacb6b045625d25b5d03116d640fa3b9c583049d16a67448e8f0b5239fa2a7c54f0ee6265c62f48239046206a718c041007e0002634d0ab18d1163e2e3858e9c5334cc6c091d298eb4d24890869498d331a463a4e23843606b270fd09318e10efe1df81de9c3b2f3c602886e902f3ebc9e3839109ca16ec5ec840500a6205c9d980a70196287c86c4e138f3244ac42e9263258938466a2868b18c538260998aea8523103414844c7898e405a702c5670c5611a2161c60b08a507560ea82c29c073ebc1c893b303f6205a640c087010609ca57bc5391af6320440d4af58a76173c94c48cd919a0a949d080d692eb3a9c75785a91d3522164ba8af5095a2bda441c33122d112a644184a9110937f62748dea9b6f244421588ee9b0f2c9c56f4d4f89c637aa493c11d02362f3a47cc323124d223687091b082bb22340ae88f88a2717140ef41cd8a2607325e6c115179a2512640c1e907022d2263fc6750d3523b64768c7f21be32025f0c54117c10b9631182e495070394541482d905a4b225b3c07d16cd117e0c4845f024534b633b8824841f192c1074cbd80be) (ReplayFast.packedGroup 6 0x1ac2de8595015e4514412805508b2337c137809905610b7e18a88c483ef161c1724043831a042c286851305be02bc331860b0cea1a6c56586750d362ea412582c70a9a087c26883031d564c0c7f8901700860924439903903ee1a7c2e84703827a0bc2305c0af14d916be06f8afe8a2706344e782de8a1b0b7c33181550b490c960288c3485d7311425888ea85bf02bc4b141098c56249c9c140af8216198c05784a505be19d408481bd1596214c91484e7141a301c08d844e8213042c16f8a4d0dda02bc25286630a1a042456582eb0bd2150428982a100d62e241924513949a1bb42f485410c1219d46d78d552266079c28b8b1f087e393a084c0af094a198c6c285950b6a1f844c281088a1b042c16f8675015e18d4331816b1b0a16f468b858485bf02bc252810b0cc60b7c3058155037a144c2de8eef15960e5c1c7850d0106096c61580350b5d144e05784a50c16198c0aa81bd021644cc98584e710a648a45068c07072e0e3c08d8c2b179e144a305c2df1b0a0a8433182a30b7a3bbc5c4810b0a1a02bc16f8d8505460a2c47392d5243230e22d9c43f071e32e4227c397071e387216fc0af094a0b7c17584e7089e16f413a81bd2452061c603444f89ce02bc252810b0cc606f44299229141a301c1cb838f0236387433b844e85d70b7c05784a51b0a16f44c2827485bf02bc33182eb05be16f413a826f0cc616cc3ac8eee8b672ea412442df815e198c16f82eb837a2b2a16fc947015f042c33180af05d60b7c33a83410cb616cc6fd8cb71b5e0d7423b45b3815e0b7c17586750c6a198c3be85bd05463bbc8a287a3104916be52e803b0a27079c2d2450d864a169216fc0af05d60b7c27386350efa16f434085b3004e0d5c07b42df8cc60bac0aa80af051614342de8eef070245140de882501160b7c3ee43eb932a2b9216fd0fb0fa61d0c3b382df1aee0faa286c66305d60554057828b148e29fc6bb84b393ee2b92175c0af02160bac2a08d85054201ac5c484b3064b16f4139854100d6197c31a88250b6605cc19281e2896736142de82eb0a8201ac05782a11712116413942eb815e198c6c282a30b4906b60d082ea815f042c05785410cbe12cc3be85bd04de09d40358dcf013e11641c78d57180a482c28680f7035914361ac8027196d12ce05785411b0a16f413a875900d511668a28248889f16cc58e41e78576079a1e4c8e1007618bc1d984a2815f0f2433180af1bf616921e4c10b0cc61df42de827507920fb63048a4d034a2e3a1e4c5a50b7a09d43dd8023262a02a20c2c43f180e29d40b48d38815f198c08480ae81c31f643548185148d02be05780e10216198c26885a50b6a2ea40aa82470c12087c0dc81a50ff631920fad2eb27ee0baa084c5a517521eea070c6630b4a198c05784d11752087c5f288b8815f198c0578d4f0b4902be3318e9f03ea159c2a2933903ea042c2b38545048e048c1e48021015e038430f88af228e143408443c983ea042c2b3862d0a8a0f241a0816b043e22f21e4c1230cc616942b385430a8a3a8402e880b007507d60c686631a9e16d48a29339100e43440fa9145048e03861a88663099a03820fac5b50216198c0b58155262a2e243f08663021605ac0aa838114fe43ec3e9876710fa24ca070cb8d11423d3472c8f331e92038411681f5062a0f22192c4590d0105e61a0865b08ed042e0bc866302160fb42de84e70c6a377a085c10b02f2198c4b6888107da0c94562844f131e0c544f28b3a889f19d42de86350cae2ecc8a292f7104a027c1cd4325821625b43318f5d021625b44408aa9158a19ac3ed8733064a0c545978529166d0c9654d832515450fb646d810b82161de21f5cae507d60c545d743eb8be20fb46368c5885bf316c5e883eb07da0b7c1e2915719b10b7e6368cfa830b061418a832114c6299c534851314b50616572801d1276144c521410b8c8205e4459810b12da061422785bd0b66199c3e8872505bd113e1908a630972227a0c2c96d02f2042c51f88b30c8219943e88725030a16f42d982df977a32da168c4e700d6249c8a841858c8219943ed87330fb21aa41908a471162298c665818515563bb20c2c6410cca1f643548aa11502220c52d410b916619040bc8635096616f42d9810b0cce1f443928bbd25c23232085c4b3147e22cc0c2806b0a82042c18a89e28217190433287d311660ad4259818500d614d43e585410c6a16f42d981790fa21c945de810b25c210e416882df190a332c64142df8c8219943ed87330a510b4666b8ccb19a906160858179096616f431a88b30b66190433287d10e4a2ef497087d30e8628fc0c2831505a22e9a0c2c179170a06141c0810b096616f478e86410cca1f4c3b390d30e06113c63e8c8510b219646658c8305be27a2227c3810c8219943e987670e0606140858179096616f431a88b30b661f443928bbd25c21f6c39987d90d52113c32b8d35188d113e51f818c830b042c0bc84b30b7a18d445985b30c8219943e88725177a4b8451f86650fa61d0c2de818518320b464618eae831b198c2d24185870219943e9912b0ece16f422787030c1606146428c891aee470c2d74185870219943e987670e061d0c2de8eaf243a311a085c179170a12cc2de8635116616cc32086650fa21c945de92e10fa61d9c51f82b514e242ec553838100d6))) (q (ReplayFast.packedGroup 6 0x4ca428ce331c72089c71a48458a8e166c0aa884510a20c5442242eb85d616b461c48458a8e166c0aa9076903f199c92b863d18d5202e67e8ac683f707ec0fc803a8f9703bc7e247c99c624aa2397d2e313a9041e31890ad020e34c22eecc27169e0cc45c84547a4ee1a5c2108bea88af37c457142cd81ce471a10dc07f05061cba100c065010210448e241e78c62156c87640a18d3e197c00e407180b60154412401d83ce16e403880a109ce18dc100866b0fa61e6400e8381151611aa00ec55710ba07a4572801d063607bc4fc420198fe16e42738637094a49945b98c070c4e0e04970890727161f2a0f3c0a10a9a07fc00e8a6c80e301c422d869f0a9a02845c2811b023a18dc16685df03cd01c6050869f09ce1534331820108ca189c038801d0d3607fa038c4e708ca110421f86270236047431b83031172086c61590af018a033443b813300e10806100854d01422e14166c01d1bae07fa100c6370d3e047408d84570142153433185df03ce0c0c2ee85df08ae080401985df108a019c2a383b317d60dfa100c4570482046c08e86370e1e301401d8c6304364ca498091d883cf00746dd81ff103a1fec370932901320cfa050c80b01422f4c2a6869f03ce1f241668019040205cc58e42cd8b6e17c42b4881f1aae160430180950bb603dc155807f05b201d41668d991b410b361e086b500ca0b3400786150942037c15c481fa19215342c992cf0bbe17fc50f88111742142437ac1ed137d079e01c821b03ce287c86485df0b2502862db84e70c6e1534313862f0142207c34f8b870436266494a86f4933316dc05084e7103e2e1c0f3c019226607fc0f347398e72266466344ad895a41d24fbc6a125920fea38bc4e10b6e1c5c301498f8c6a263a4faca5706422ab22bac5370ae927ce4c992bb1abd27a64158d4c93cb15fc6c049e3a5da359a4c9c40907c21dda20bc6d922a611ec20b89931f99273e6ce90ac938b1f34598473993321ce24c2d04d151a3e842388f9c8faf26143eb89c5044e2cd423a8e60938b3a1c23a8e5e8faf1f5c116822b1c290ffe0a883ff029e3c4a4c2c98508ea3dfc6798e64937b051493d8021006e22ca480cf491d3a052c7cc487f9ce621fa469c90111a605440a68e68932b008473142b181d60ac24c7c5bb2105261659a8fe892df32ac5a789fb12f230646108cbf183525b610681311e25195632a867283eb196c1a081f50c1122e631088b892bb404420b90188d1f2884513853b0d1d25462de882480bb01742b3494f86b624c2381c661180a1c0c01d43978b7a07ec1cb8eee928f16f42a281f90acd24ce3159167170d00b60b4802c9263356c6f7492789e243c487748cf8cc2233a470c65b0cea18d42ac88e085a30e44168468f942228b45078a190d1e289a489c4f311cf149468e90fe821330b4084405d80ba2f3a470c39708aa0e3c4ae489d92620c644f947699b3200641c083c10ed107b60f781ed1469224e28a8614835b06b445e48819102224c0f7889c85df00d415d82ee919f0af47814517949a145c30448bda5e248ea45cc62b0c5e2712459c84b073a11a2458cb8f04e122be61083831861227e6b18464912b078c66f488382b62e8a440c1f111291cf639e8d3690fb021c0418270869703542f74071869601c2439c4d1159637e23aac7552589216632c843f1d31214e0ab8e9a903b1fec39b480b8b6e436a3fdc03922dd1eb60f491a08e2f170c70946ff85fe01b234fc54d09b90c9619288248d1f13ec9ee45fd8706114a2e8cb751bc9144e00e89628973119c53a85fd08c9116601b8d788837452c51141e78a92079a1f6c4411a8d0dae864817285cb01446a542b98512106a11ac2a31879075617f8d70803b1a7c0ea8235003a293415c81b311990ae60ea8235003a293440581b3180100760ea82350cc600742dc82a310f23c74057834318c900761f6804303aa08d41728459003a0c8418a8a6314d24e441b5401d96362b9429c88db127600744de9089146228ec51e82b90f5911664058b6c86d70dac52f43ed837a08d20efcced19fe077c6474235846a1a7a1f5c81d225d08d66c281d50fc20fb445c8d850fe208d41f5845903de375c2e1868f12a1116642983eb808607546c282a3225e16e419d85c30bba2b9438b87d90cce473c92a433b9bae36120eac5130086075419d8a4513ea07bc18a83eb17b614e47bc84b9119d0cee0de887c83ab1a7c43e84590b720a8c0ea869b2636009c193907e83ab0cec43e8513037a495c3e987990c76075442c887283ab495c3e9863b03aa0c5437f917317750cee22c851310fa010c2e887fb0675174622c887d0a2606f43f882a30086198c479833b1aae174243ed12d0a2521ce18a86fe90b30c540f7881b175d07563cc81d490a7010c40ec315064625ba3fdc2a30fe21fec34d45138a262baa3fdcd571c960a323e5c913095a12e448245138a261a7e02193648a2711642898ae524ae1f642dc82a3239a1c5a305cac10632253a2e8c4d117c9144e0218ae08a1b491c572445994fe0b9422c89bd0642495c3e98799062a07bc40d8a6888b30b9451a89bd24ae1f4c3cc881d15c90b96021868483ab0e0c0ea40af85fe0d7a035c6630b45010e331810b015e010c305854100d6165441b82e522ce0e3c602865f0a820c0c07b8e23163d0b9602185410c16) (q (ReplayFast.packedGroup 6 0xfc02f807b08de08bc06c8483090a40447c381990026444c362814b24de380479c924b03b203f46989012845f10147488329202e0ebc80a80c9051e403c1178e3b02a22fa479c9011092a34f2117c4f5018a032c1d78bf5200e3a441178db8851f13d406280cb075e2fd48038e91091e0a3c6dc451b8812404a247c4f5018a032c1d78bf51d220ca480b9015019236f46df8e3b02a23ce469e80f9092e123c1b887370e8913d61d7901507be13d21e5cdbd1b7e1a02194c0e71dfa40541e59011075e032c06480c51d2214bc5fa853f0e8a0ca480785630266146a194c1e9018a032c5fa9007202a00fc1b1821b0d821b1c8de87410de2200c1058387065219242b98d231a49086e06280cb17ea086c8034745a00e3f5c2d789d31c4d14fe1ef83af01ce3bf480a84f587c6404c1f3934f201d11fe1ef83e3269e404a1fdc46f24950f2e1d780cb1b7a36fc24187731a650ebe80a80cb1b7a36fc80c83fb0a46405c05d9011075e27941de894921610ebe243847f0e8902ee06480cb20322e3c77e83cb202614fc05d428f8496095c1288fd71ffe016c83940bb8192032c5c78efd01d6401c11780c9019640545c78efd1d2200fc02f80eb200e103406c875b0d821b1c8de920f0de21f9c2d7842f0be20a3c05d84f510060ebc80785690ac616821e5d01501d6401c06480cb171e3bf4748840d06ce0f8c11789a30d821af48de8735249613bc1e5422f8496095c11743fba032039c77e80eb10520fec80948299d2200fc0759007202a103406c853f085a37cc3af8e0123da086e3ad824b04a2086a29fd01501960f7c1f3853e8f5f0f7c1f38953201d1e2e216877587be379a2d7ce911c024fc47eb453f9bce403a202c0e71df9100e0a88f3887f73a4401f9007202a10341f185af1be6092c128821b1c010f563509012872b0f7c1f183d520250e368378ffe85e704ec808429b9b720a1e713824b045f09447eb821b977e3ffa10bc4851f0d074e20580e3085a1d848de920f2811057e052882882b318d490640e58ce215f45f240b9a28a251a05ac16f22aa2042024cc0505e5003e33c85bd0172003c2b1825f0809003e05c8d5705a2447441086290c4a187431383df0b7a092c29f838d26c214242b88063001e09d4250817300924b3c6c685db0556065c143400f9aae15c4031808707be092c007809d04b6009c05a85db051a1024072822704f20564155893d118e174c30a8367042e065c3d741598b8617cc3c58603142e057c4f840b98c4a0e5416885bd017209cc69f83d1001e05ca05cc6790b7a158c202809d05a22b4c2de86790ac6100c12583fb0172056486491b507824d8404a828d0bb61ad48c785710556102c0e9842118ce01d41878195045d02e633c85630b7a0fec1e082d115a6170c30180b9053617349b08095051a01d42ed86b5231e0c3c0ca821a817319e42b185bd07f643241e082d115a60f7c2e1861d0c4a164c8da911d10424d8414685db0d6a15c405c89ac82b30564155421b8eea086a4d6c95b0bb525ee50f83fa92cf13a49dc8dfc85a30b442b18d9891ef166c0aa42d191ee13a405282d10b7a18d434086270c3a18943148d2d265614fc01a92f5031d23de0448018917f328c340480190022f9a161c5550e360b0a17acd191f5906be6ab861b149a1824124913305ea06bc0eb8b8f0fc1200618a8b248c8b19142e392108cfb22fc48d8919161e247229fc6350ace19dc31842e18932126c22383d283e740a4824822b1d7d045629984e323ca07cc28982cd022a0b8440080010a7e3d8c7b683e70cf914fe40085ff05c204548f2853309c607cc28982cd0cfe14fc98d8e6f183212dc46b48018a66138c29f81228cfb362456b42e1a3ca14cc27181f30a2614fc14841158a7e14cc271811509c6259c2718bcc83e714cc271853f03e608f611e8115928a045456c423d979a25ec08788d883e707cc47b91e50a7e14cc33f84e3047a2b5c191823d12f10a462b18398847b166c2ff839921da1fec0ff8931217e20044ee8e6e83e714cc27189d9047a07cc4d68323164107ce8f2853f13b208f46b485c303e62c645798c3f15c907ce8f2853f13b208f46b483990a66138c29f85f1024621547978f651ec23d8c72881ef03e60a4211ec53309c619e433e82e1047a241c8c9849b088e27841e9423d88de17fc33e85330cf20b842cc91e50a7e138c50381330b860d2c97f823d038243f411187d78fae2f9211ec23d13fd281e0d0814713c343f44b142e193ca24f46d88653006e111424e81a105c205024ecc59b11ef14cc2718b5c8f2713cc3c9880c9107008c9ba46cd80fe23da26bcb810d3e2de2188c11d170d0c2e01c830b043a19d41888db51e1e2d2c9608026862303dc312861d0cea0aac634859306ea009c1ac83488617283433a80370072220c3668599044215c44f0830b16ae27645ad8b5f16b2173c32182ab0bfe4acc124828d220e025411380d10622347c41184d716a50c2e01c82210ae2278433a8037140e31ac19880750492450c04a830b01a1281e4f08675041a281c50585cf0662382c9a3807493c32cb44f0820d1739220e33c859b18a237ac4c3888326c128363318dd893f746b457249f98c6a19d490649d58ce619442d049bf89ce1bea4ccc43f0982194c1d19265071e3a0c287490795b60c545ca48778b2e) (ReplayFast.packedGroup 6 0x36f402c828f050e021404380891f963ffc80987e31d2200fc06f8d6b175a1b0480d91bd0276492c808428f9d2200fc02c846f06de0db480990112756431a143c0590836012212bc46f19660db48098e1b202108be0448dbd1b7e126439b874507be4d3a0ecc36d043612241dd8147025f22e485840f5825e05d477e8e91007e401c0ec8fd71c0203d44e987b683b304bc026900f03b2404c1b7805b0ac607fc1ce913d1021076609781751dfa01348078e91007e401c06f83e3081235ac09086c10be217cc8de901b0ac604ec2d090110ad24b7a097c04d201e3a4477e812f0be207641178f8702963ce473d8c9107be158c3a2422f802636fc0d081c3045e3ce411e84bf0d5a051c6c785a70b4a00d40178b1e845f03e45f741d983b23a42097c04d201e3a4409781d9a02e38ec0a8938d1e7104be009804d201e3a446de8dbf025e380419a856319223ce40a58f870342070c2988f2503fd04be00983ad2032103474890071dfa00fc06f87b7125a1ae435d87190de210bc2198521011a07141a8829e8243037c9e68090809b3bf41f383811b7a0484026841b025d01360838e9100be0f9c06f807b1b7a36fc20d900d03b2092c5a186c723da1bc43bb842f0a4217c4158804d212206440d0917f1f0e38ec140814b04ba3ce422f8680809b092c5a186bd201a041c6de8dbf0366312411782810512097480d86811a5630bc21081811e724064809804d1f9508be80680df00f61cec0cc81951f0e44547e541d9820e0f9c06f8013045e05d415b86c70de20762117cdbd083640340838e9100be0f9c06f801303b21d7c3ae86f123da0adc11782ad020e037c03d8dbd1b7e095c80d82890e7606640ca8f8716ca3f2a12bcc2f061a14c408a422f9b7a106c8068e9100be01ec6df9091274606440d08d551f96444c71d817705123ce480d845f0619076621785f1055904be8068085010e02247e58fff07fa0c3c41d41219d223bf4803812f0e823a448038efd025e0f9c1c0812101120ff4427412f87ce1b04143875a8243401c748805f07ce012c1c0807b237a483c3f38e01045a076479c8057045e0484808812f206a12442448df6825f017c6de8dbf1f0e38ec097895b203624f44f28361088a121c1c3854d103904be0cd812f2032120c48341219e720d8c20583ab1a6e200c1c38649089611bc29b8121206a34840be8f870f4a3f2c0c9895b0ae508be79c805f006e03b407c80fb1f0e3f2c0c9895b203624f4808836308160eac40183870c9214f42a9857283b336f46df81510296405c7c381d92022086c2448d8f006e041485883ba83b30d8c401838708de15348768d8e82cf363c7c34107881e103480d8c2f203103661f38392817709247ff8281061e01f41d8830f00fa059c19e86eb0a01024e1248ffe802708bc06580c9171e03ac77e900705e6004c36080c901962e3c77e8e91007e405406c8b431346024c80787752025004e0ec8f390192032c5c78efd1d22004c80c822f237a483c3ff814b02a23e1c80b81031b1e086c23790110176492c08341d98192032c5c78efd1d2200fc0099019045e188c3179015018a36f46df80fd168e3f2c0cb828f04ae076439b8361040607f42a685630496403c1f38b430dd20e1a12bc0c901962e3c77e807b1d2200fc0759007202a004c80c840d01b238047eb87e71c1e095c359827d23da406c4d180930f5e404a147c0eb200e03240658b8f1dfa3a4480a805700b238047eb900f0fce095c4e98b428437040c2448d8e820f20a48094013802608bc3168623019236f46df8e91020e403c10d8d3b1f0e38ec0a5852f258e3ce210dc107201e03140658bf5200e03245c78efd1d22405423f87ff0d6647b41178db91c4e092c1474107818a032c5fa900701922e3c77e8e91045e188c317901501b236f46df83e7020e3f2c10d89c31b7205dc12582571e723f5c07e80570e6e08141b0854d1c41086e0838fcb0192032c5c78efd202a0f9c03d8e9100be03145fa9007002608bc31686231b7a36fc69d8f871c76064c4ad901b0672403413d821b05e7092c12b828f84a23f5c7ff81d9048d086e80a83e700f6017c4ad901b1b7e08bc31180c90c5a36f469d8f87007e2d34430901127f6404a083c0c901962e3c77e901507ce03145fa90071d22004c0838db9043614bc59e421b875e405a083c24b04a2041a009d01508de004c807821b1d224e9c35891530db2200c80884951f0e1014389900d1f964ea4194421b88de004c80790151d220a3c80888030e8e47b40228363042a032c06480c5171e2fd477e8e0107ce086a147c483092a38ea009d0150026103c20582f32035041e9168ffe802711bc11790150192004c80b8483090a40447c381071d2219ec85a828e820f08bc748814b1e7203f45f74013802608bc2528e91020e38ec0a882e308523ce2083c013020e3a42202c46f045e1c4c7bd8fca820f11bc11780cb01922e3c77e87ff0d621b640838f87051f1c4c6a98fca820f08bc1718103135d004e237822f0c5a188c3179015019603146de8dbf201a039c77e8bf51d22401c13d8013202e0a3c0ca81991f963e1c24a9011075e1ffc35891531976492c1b0901324b6041c1ef8744875f0544194cb471e710a3e748803f00f608bc06c86c51c0207646a64013a01a03140658bf5200e09ec0738efd1d22))))) (q (q (q (ReplayFast.packedGroup 6 0x135436d8d49079e092440440f59012239205ec04500b21ea41b6839b0b76021407d8bcf143a013602280590f520db41cd85bb1b7a36fc8454045800a237c026901101ea0db480a8e91008a405c05e8f87000a004c2919019084606941db846f02da3f2c38990b50d6e1ffc77e8187038503d67489015008a405c0269011017a3e1c2258005201e4e9c35886d9025203d4237817e825300149d386bb0de21adc36f84bb132611bc1ea40bd808a405c80a804d202242f480c8523028501360229017202a112c00280131b7a0e94094846f087e064407c81430a4640640d280bb0852125c7488efd0fe6070c05e803f009a05d4807825720260a1c1174191825211bc80a8f871d22001433d90b502ff1c4c5a38fca82db05f46894143800a237a094c04501ff405c058890681eb148c80c8423213902f6401804b07ce1cf2058c47108ea40646c18f86808b405402283df0161011680a8461201e112c00288df1d2201149d386b10d661b6436e8d37070a0e24808801706ca153480981330d424e7c475846f0912406427b81351f0d02c6230900f07ce081c77e4077800a145447f9018809b210c3ff4005800a4052024c4d109ce280a014c123023e03fc23240059d2200a40268005002601240e1853109c2405c0f08402809301340028dbf034606840948f87038a052c1af8b0d1e7100a602680492022102c00280130052148409481c100ee3a4405880f5002601340148129038201dc05880bd06a236fc6de800504961a043e68269200e380495885ae8253012480881a11f0e069480c847b009a3a4471d814b1e72048c25f890680ef00a4290804d009240442058005036e3a44071807701eb272411291e91e720f7c0108055029610b48078f870ec20d8c0a191bd08de0ea203bcdbf1b7a001474880e306a20124808840b00ca1f343408fd704c609a403b402980924044009804d038606847c381a5203211ec0cf8fcb00fa068c8068191217207142058065000a36f46df8e9101c6052c79c820713922c341ef890900da401c4ad827b203647142f691bd0051013602490110816019400280131b7a36fc0ba818702fe062c79c8fcb01e23a44071814b02a23e1c80b81a1009a072407a8093201e0d8c094901902da40340ca83a908de051c45c81ad08d6132a0cac07d0e8e46f48af917102ca406c26a8b8f0842404a0b6c18b034201043408b3302da11bc2458481042a380402985610f9a08120b6c14703ea153a094c48505fa07d428a40f5802606840e48197032a4064806848505fa0d0428a409386a23a440718dbd1b7e1a0402a80130f3a0fe47eb81e51a5e098c03bd0071c024d5c7ff404d800a061c79c8e9102a2405c071817f1f96062c0249011081601940098dbd1b7e14bc80c8681032e013480780550f3a0fe469780ab0b5e401c131920f04ee3ffa026c00502fe3f2c0c38f391d22054480b852f2032065c290814b1f0e0684020804901e201f4808804d00ee404c26a89f280ef36fc002818b1b7a1a0474880e3030e3ce40bf8fcb01e205d40249011081601941fa9117138a3ffc7008a1b08364032026c36301c6102c03b86c51be632f435d83e116ee1bc45c79013086610842e5901a809300146de8dbf1d2201240268f39040e27242df80930177014493340939c7646cc4e48051030e081c19983c2809b3a44024900f029605447c390170342122410d8d8f006e216c7e58dbd028e36fc45c86a110d20eec48390130846350c80c813309aa314c27989f2809300146de8dbf00923ce40a581511f0e405c0d081d8809338bc10340059b7a36fc026900f000a3e1c02480d51d2238ec0a58f3908c2024c1b68d0b216e0ee42a092ed17dd024e026900f000a3e1c024819f1f96069480c80d51dfa404423d809302da404a049c3e31009012600280491c763a42024c0f5000a3e1c0308efd01be004c6de8dbf1d22052c79c841b201a01240e0852b1ab205d40c4852f1f961a0480c80f301250126026900f000a3e1c748814b1e72118402c8049037a04a2024c0f5000a3e1c6de8013009a403c748814b1e72106c806819900c23bf406f8dbf038605d40be8d2b1f9603cc02490190127103450d8fff04ba44ca024c0df00f6004c88690110816286c7ff89b502ae406c8098289248235aa002c0f5009a403c77e80df002636f46df81a1009240d40a3814310b63ce416380351f9605dc002901100ca3a440a88907202e024c26684cf09be14bc80c819704a60ba405d900c84a74bac1ad818f0381024e0d08143006e00840a3866d117a1ee459985590d5a0e7a002c049206a3ce477e885b1f9605dc0d0814301da01348078b450d42406400290128093068402483dd1e72024c244901702a23a42049cefd034201241ee8f39008e2dc47e5817701ea0504017810708de037c80880650126386c809409383420f7479c8b711f9605dc0a080ed006a004c129900d1436024a129c1a1028200bc1ad8be3069a19644294087884208ea024cefd009a403c07a8087053e05d479c804708de037c03d8dbd1d22017c0a890170912120424290112032257470d901301120dbc158841b201a01240ce828100b61cec1298d64856319846de8dbf1bfd0a7e79c88cf058e068400981c106a20d6c80685b102e20aec7e581772642024a043c8cf08de03d4026900f1dfa) (q (ReplayFast.packedGroup 6 0x1ac435b91530dbe01a4023900f089a1f94094901080d31e0c8a9840d0a46404c002841d0842404480d8471083215ac2e48cbb097a172c333850306d21e6c8724047a02e40542918e91081a00140038f3900824aa435d86f10f15005e42192a8801300248038e9100d201ec02d80050ac61dac12582510719002607d824b1d2201a403d805b000e3ce403c80f11f9602140778f87001203b400b901501be011c0028013017a1ffc1ef83e3241e404c1b7830724b6075c80c8fff081a021c157901b201a0674366407b802e01ec07dce91000a1daa03dc24b00260ab403d40799d22405406f80071e72011c04580050f9201e43b54069a02a001480789c31d21005e80a80df000e3ce4023800501f6405c083900f089a0adc06c86c1002e01a2083c5f1202a001c79c8047020e404c1f184090241041e0838e91000e3ce40238005027202f2083c0fb0be240540038f39008e4044205812107be0f8c809934f202a404420590170be2001480c8523279e3a42080c40b07ce048207dd015000e3ce402380051d22270c80787ff017a1ac41ef83e320260044350901101f64d3c80c40fb800a105c7c38d8f020203ea048c0071e7200142378489275a3e1a03dce911fae00148038e01125d004623780071e720014008939f091240647c3819b03224d0a008d0151d22037c0038f39008e001495486b323da00447e5817701220f7c905401188de404406f8005000e3ce402392a908161ac48a983a9002e041c7c381a7090a4064240808900262dc4008842101ad0046808840b000a001c79c804701be4aa4358806500f6406c08b900d0512004208bc005000e3ce402380df25521aec378920f1b7a36fc20d8865200e15645418163026613dc4754107800a19ec85a80ff80263f3407ec157203103ee06f80071e723f2c0bb80f1008e0014748876b255201e63599137022d01ce80a807906da1a8480980b1076e108c80c8081242a406c20392c90ad23a4407180071e72010402f8521000a004c6de8dbf111e03f415c909b201a1d8490780731c0203fc07d8efc81ff06a412589e681fb01e4447901506da1a8480980b1242a406c96483b705ce004c6de8dbf0be217cc80380fb01fa0e640218597160103f627081370edd03ee1b680551aa2420c1cd40b187be0f8c1cd80551df900fe1b683b70846406406a92c91b7a36fc80b890708e600fc7c34079a01e148480a80051d220f54026d3a71816264a01fc5830af234ea003c045007e001c80780b11f0e03e480a804d01f63a4403c80fe81f716b481a40b1a02a3a4407e80fb1f9602c48088007201e00146de8dbf02da4e9c20786b120361b642c4846f0e2503f6003900f01fa00fc02280131b7a36fc0839019034a14b480a804d1d2201e40b68efd081e48240f0901b0f9a26d4945889f05c9041e5a38fcb01fa405c0228521000a11cc4d986e3216a1bcc35b84bb08963a4401f80050ffe03fe9eb8efc81634054003900f081605b47484007a02a001c808803f000a004c07f8761241e02c4809810702fe3bf2083c3f103c103fe003901101fe041c20580450a423a44071842d07be41c2083c03f024d02c607e9017237a02c492540ffa02203f4205803f008a1484009810706de0fb48098b891dfa037c1f1842d0ec203fc8de83fa820f041c07fd01101fa03fa083c45b0896404407e901708160114290800508de12ec3b8873f22a61d849259013105e107c92d8de907be3bf406f842c800f3a4480a80071dfa0e5403cc0050ffe1aec37886b323da036c0228521085a102480980890536041c8034007807e0014009920903c20fc41ef90152026102474880e3026a1d843af920f1a924de495480791fae001c569825f079a04ec4ba4135807e405400981e1008a14840718134832342d435b817f8ffe3a4207ec03f008a36f46df817f03220654807805908c20db49e887a920e203f427085bb0ede4eec2a08bc8832b40540bf8e9102da10342049019273e404a0c8c045002600fc0f084e1241205fc0c884bf08c21a8a0c8c03f024505fe0228e910a4200146df9011202a102c071816d201e11840bf83df03a610b42b48761241e1ffc9bc8efd1fae0fe427085630ff2168a0bfc16d201e038c01f80450a4200140098b8920e23bf41b787ff20261aec1f1936882db00fc0228521000a01349d38c0b0eed00fe01f81871df9050e9d38e90826b0f7c1f8851b085900fe748803f0286403c0ba8045000a05f40da81bd1f9604d47c39035202a0a3c05e83df07c60f6c809413581e6064c74880db00be01ec002901502da1b640b081350816102423783d5202105b674880050d621ffa0b0c193000a1b640b0873b0da2358419782c7068e40320a1c175000a3a444e19014817b1ffc06d89b6816311bc058404d80260f7c1f381e11df9011602280050026013480780bd1d2213242379015274e1ac48a986d9100640442448f870e263f2c0be90a8817b405c0228acb1b62405c022857c809b013402292f4809b0134808800501f203ec7c38fcb017a11bc38990b51d22001433d9014817b011407c8f87009a404405e84c9202d02f623a8906809b01640228dbd1b7e1ea41b6839b07be02f47e5804d27a200d407e80f91f0e050c2a08bc925da194464c84c682870db40028d0307760ee498f87bd202611bc20390190e26) (ReplayFast.packedGroup 6 0x10942e181bf01ee305404880ad2266038425f9179116a215403d8017138d03863478e01043e008c01a811f1b1e005c4748a7b14f900f60df81b7007a366c2f087fd10ea05ac0fa40db8b6a180c2da859501b619d431a80bf0d01036e2da8155262a0d2c0e0408d984a29f44c3808d186e16d406d8d6d15d1036e01080370d5e1e2205fc5310a5a045205ec6350ad9029e2db85630b2a4aac02980a6816347cc3f685aa812729544e589bb03e2277a02ac88100a902462db8401263a2552043c21306a5021627485bf02bd01f60df81b705ce035a03dc8551b5101e6088810f153901de6bd8ae480e70504081888c80d3083400240659e6a3d141148e5a80bf0a8c2dc8341149a182432d81a5035e22c202ac8a3115a07ac44d404d89c2138c289404781ca3802020ce751f8608ac7e3403f93f204ca00cd417057e4a4200bcf2d1e9608b472640138a221eca008c1bd1b09002631e80e10ccd001e18a8b3a800b006480c80110012403c7488017000a001c04890b50d6e01ea003c0110012403c0038f39000a405c606801280330044004900f002e001c79c80050906123480b84690027113446c4011a02a00448098009201e0d940038f391d22010400280e3274e01341f08e210d621acc290854d0e6a011c0998d5f132e4062004c017001211bc01f801706da002423783b7242a4b246de8dbf00f2004c10d812f0875004e00b842320323a4480a80e32036101c2b4805f0022404c04080051f0e066c00990070be609f415c8d29182e403434182c723f1004e00b842320323e1c0cd8e9101c6406c06a805f0022404c04080071e72001400986b1241e1b648b887cb201a0b1c6be40139d22038c0038f39000a48ca004c0071e723a4402f80170022404c0408005002604ec80d8415202a038c4838009221a122480c8f87012203bc0cd86db182235748b886cd23da09f48068fff200e0d6c154824b04b6268c77e40098012405400290170032406429188de8033405400c89070012005c1b680112026001c0028013034a123446b81c324ca02c200cc90700123a4480a80e30022404c00b813b203610540038f390082001400983df0032405c95486bb0de210b42919019034a108c5fd80f480333a4480a80e30022404c20a80071e72017c00b8081000a004c886848920323e1c04880ef033630446ae91710d9a09f48068fff200e0d6c39882a90032071a004c017027600440028dbd1b7e00249648073007e160c2bc84550c62241430d88088013019400880071e72370c02a8efd213e00242af817502ee26540b88fca80ab001c6e1806509c2005c6de8dbf00aa0fe43d487a31b7e30548f440659d2240540089013002e04ec80d8415000e3ce40208521000a01942f893ce80cb019400b813b2036001c483813b1b86376c3ca83b5111e0e6402185d480cb405400b813b20360db40089013000e0edc28c8dc31bb61e54058888f0732010c2ca8b011925005e03290110022404c0038f39000a4054748804101c6005a032c0650342004c03481c300ee01a42378065034236f46df81471172001c859901703423ce400280130382051c42d90fd1f96215425492d102b6231203bc06908de01940089013000a004c42d83ad1f96406426a88dc80d311bc03281a10022404c0038f39000a05d4748804100ee01e442d81471f9601a42979019202a065c26a80e319a101a60098069039101de80b846f00ca06840038dbd1b7e051c45c865524ca1612034c1f500ed01967c390110022404c0038f39000a3a44020806500d2492a032ce9100ca3e1c808846f08f611d480c90170a5e06940038f3900820044809901106ce1044002901501c64aa435886bb22a61cd4378935f079a10bc2e2927f203501967c38065202901a63a5926f216a1aec621934280cb0f7c008901300260f8c1f08efd201e01543ac81e50e9a05d40c58fcb00ca038c74840658326001c79c80ef2022004480980650db630448af820102ca135480c81a5171e109c80d827d0506401c12d8ffe80cb064c0038f3901de004480990110822019404080051f9a40640d28e9100824aa404981610d61011e36e83e1070e15340998514802340540238085000a00448078e91274e1aec37886b122a6483c071805f008e01a477e80130416021c7c38d8f10b606840108fcb00fa02f40cb80fc817b102c0448013238a035c210901b0d9a172c13e8fff074e401c1ef8d92810f011c03c80050022403c74893a70d621b6407f4079800e3ce407680ef02cd011e008900f000a011c3588142808f11bc008900f008e454c36c88032022120c048901880d301a404580071e72004c74880db001205dc7e58079083a2c4203cce9108de00448078047000e3ce400290110f921ac48a986d9113202fc4ae9343042d01a60038f3900f2011c42d8f87025a40640038f3901de00448078005202a01a4042c6a1202101a62058fcd08f61b8c93788988023011c0038f39000a01a477e80110d42404480a800901be05dc7e58e910f921ac442d8f87082e04b480c406980aa004c1f880a903ca0dbc6df839b196e1c42023c069008e4062034d27700d23bf41fa83f3079501ee9d39014808f40541e08e9101c6011a03ccfcb02ee0022034c0071e7205ec0044047a02e404c0038f391d22010402f8005202a148c20692a9279e))) (q (ReplayFast.packedGroup 6 0x60608290fd000e1fd4271867f093604640d9815586b206e455891830c0504661ae8006820b19fc06e8007127a0d7430140f9927a375a06ec65321fa18cc185851d14c9021e00390fd0c3a39fc996404b8ad243f402281050096481c08c85708097241c08281bd0b3615a402289bf1252021c025408f81f222ac9764087800e0d740c4817d030e021c5f2404b800e229c2b48907008a04142cd89bf037a24a42f2839902ea43f4319835d03662f9487681ff0282092c2dc93b902ce2dac73887a303023a5475b8e411cfa083402580dd0ba2023a082c569120e011487e81050b4206ec56f86750ad205644cc8929066a2c9c8148119841a2a62082cae5000e05542b485e7008a43f41ae81b3037a041408c41558ad217145914119a05e413c1158ec4820b2b7c29d88a70ad212d408c83d3020a0f749328ab7194e2c0c54e8331041d046656f84b50ad2179c0aa8ca7153a08347c9814f02310556329843f251904662b485e7194e2a741068e96808b43f411140078ef22fb487e8223008a001c87e8069153103f61988ab2816f43b46b34045832643f45f68199000d00f61dd80390441001e5f6819518ae43f46d8909917da02dc0aa8045000e31ac339861f0c422d64483803d06622e7201ed23d1a361fa4618871f0f5a393a003c155062a001c5f689ec800f05545f690fd000e06540aa80fd02aa04640f780b723421c84385881b17da42640ce819f095e248c0aa811903de02dc0ee87e923421c84385881b033e0654339923d101a0c9c0d181ff214a00f20d1c63300da425a0cfcbed1b6233220cecff121da02dc7ab8057008a19cc3108df6823306543398bed213236c46768cc31a0213cc08c90a520c10466661806599da12bc48b4045808a05545f68a66808b19cc30e8633033a0114032919707424f040914065832a02dc5f690991b62067a022d0fd17da088c0ca80b7213236c42b18a05008a145408c8064808b145408c8044833b2fb40ca80b70ce6187484c8db1033a068c60a419d833a2fb484c89d50b720a8c3d54045808a3fcc1148eac8347118c0cfc51502323d620cecbed032a1684339861d0d3642e20cac1bd02aa2fb44c1415597da2b8a05bcbed016e067457140b7816e0674339861d17da18cc11c81552782299a0aac0b7033a2fb40aa8c79022623ba0aac0b7033a2fb411c81bd033e36c40aa819511ea24844888db7094e41720cac11319522ed421584af20b905562cd857d0732238c0898ca5115e415a05bc19d0ce604343108bed1b6243f4932884b08d205542cd9359028a02dc4538323111105560ce8bed021a19cc31092650c1604343398621033a2fb484c86c31b6204644259265033e06540aa810f0632232a0aac9a9131626944d88889085610f40aa419f833a19cc086862117da36c4585819f192e499419189a0833f36c45f6819d1616044c481419d832a2fb487e8199844600141068778832f044c6d54195a1fa2a640c9d0fd0da903d687e8599054603d45f2419197c625620bfc5b90546456c10380f715f905ee31b846d08ce159454541779b5612c4483417189de269a0b6c5311829059e0b38e071d49059e6828b6a82c305941ff8161029a341a0a5cf9f02963a920b2cd111cd608b41158f288083010473c82271ced058e14c814f053905861ff8e0682bf0e942ba415b887e143a0abce8513d230320aac4af0f19051e40d8ae480530e4440b893500ae00a20a1c4e31449035e3e789ab01ad04ee14a85f8805300a4236413985ee03da09bc3310d11038e75f8fbb0296038a09ac21d221e4f82097c05902d2047c670855925d904b62718c14825325046ed41278c7e12b203ac10300e904860c9936c81c34f1c0704117952e2dba08ac65d0791044622283788203012c080410b86163282083c2f70d9d03c6078859b25cd03fe2b189fd0fc103f618a8b9881e3198c17f859501e2315c500820d16a903ee29d8dcc81eb431434e87f081e3088c00240ed8c6a3862024c049038903960f785571b960b12071cf550ce23db2070c4e51c05005e272801681b707bc3cc8d24817f171c3c940ad97e2010a053c4231add025684c8359229100c60fa82ef043d007e018801f278502463048962811b173c57a87ed233501fe2ca82c91752087a03dc1fb1b0901d616b814480c7010c42b40158b6a18d400a859b00c613843408fdf1bd6003c0534063970a018c298852d022a138c19d4063802a018c0de81bf238e374c5e384fc80c700542ca859b0b6a018c03a81f90492442c98a81551bdd01d62da86352176166c49b4063802a158c2ca85b50be2148460985ff26a209946e981732296446c2e685db00ea0254250857124ee0f9c35f83c700fe037c0318f76802f003c60a40158b36005c6cf80170c6a01ec20d80eb002a353c0e081a50d2e16d407b8681152a0134091885522ca31da03dc5ff002d005600a8559002e03ac15181bd0b6a18d407b8681131e2a5402689fd0119005600b835b0c6a16d415181bd01d616542b393510c4a187c2a185ff002a263c54a908d0d320f6c686810b0246215473791651929005e2da863501b601ec00b804d1ee901ee2da83590c0602fc6e98625004e159c90583f122da072a00bc5b5002e180a01ecbd51fe5005e2ca80170446282200bc0db0b2a00f42da80bf0bde109c8b681bd0a66) (q (ReplayFast.packedGroup 6 0x2e42b1805b03fe1b842d040c18082043402980c10ac61fec86540c1821a02e6606823c80f3229403c895f022624fa020c045021a194c00390fd0082030405c828b06ae03a4151825b019208e40ae888b26fe1a4c2e288911d26190c2fb87c30f7e1d3c83e929b1a120c1444b40c9a3c627f460640b98082043432990fd01b608f48f18c0d13fa03240a081030171036e06086530082011408690fd029e037411c88a7276208342b880e70f4a036c44385bd17c230542b383f70eb1039e329810d029e08e487e804501ba229c9d8864b041a194c02080450ae204340a782390182039c0a685a10b7a2f840cf8c14829b16e42cd819902be221a060c041008a043487e814d02aa22840a880c082ab3034742880682a347a401083d2829b04345488e850479010608c8041273a1f842d04041808a043402080dd10f5030606e92d2808343f402083d3006a091a020c0450ca643f40a6815500820f4c086865317ca02e44508e37062a054445340b9888e00dc01080b9181901065b88dab17ca05440208e37018221420aac62f02060afc0b092cc829b0434329814f11422e3412c814d25a5053e21f91051819023e87e8223011d03565178a3106622922047c9070ca6012c87e8633011e03540b184f9029e06840b381a7259a127c0818154834f111c0d1d0fd07a643f4329816309f218cc24d80e72119068687e865302c604640b2419f93fa159a0a7c00706ba053a0cec1ff054616820a7d0fd0ca6058c27c863302ca053c0b381998ca643f4319908d05c1059e2b08ce903fd05560f392cc829f058c0b284f90192053c0a084470206079a0a7c165000213e424f862f087e053c6d58167045639447298e5917d2395a0a7c56310cd03564838653009643f406a816902460ee498f843f1ccd035602589070ca6053c248815521fa035427c8633033200d401b810301f218c42d0855b12a1066687e83d281ab13e431981990282035428e83b8833313e43198035006e1abc08183b902ca18c4912859b0a95055687e8155000d0586988814082ab13e41ae81a107a6039c0b281c3004243b435780a909c230520a7c4f9120e012c0a78c0d011e001c87e863302aa0d641ae88d302ca059c1158e591c8a0b2c0b080e700a647a416687cd04d613848468929012a25fc72d41619a063954728800107ca0ff45a741558096023c87e88a7064621fa0a7c653000e43f4319851906da033c06a8423029e13e40aa8141093a10fc447835d02c90556223849d0206255c866414f91060164108408f920e194c025863302aa15c40b0836d029e023c9b3414f800e43f40a74161800e194c87e8163029f39247a18dab029e3c4c1ae83d302ca158c8664155920e194c02590fd02aa36ac0b0816382b6048a0b0c5710ca6001c87e86331e7639247a18f411e7a053c5f48f1300020d7417083d301ce0594846856121d905566818dab02aa0ee498f80d502c2048c1ee8d8a82c33cec7248f431e823cfc7a2814f0a463c4c4f98b7109aa3c9a0aac03702d239247a1814f07a63c4a05ccb9b0ab222ca043c1ef07060b1439087230e160b0a025c0870b32012c22b40878096001c48380b9010e0d64329816102aa29ca0b0c597137e001c87e863306b20d740d981bd021605841e983dd026e43b42bd8be502ca36ac6b9811302a207bc4618e8a82c33a2400390fd0fea0f640de81b30ca64a3400390fd0fea0f640de81b302c215fc6574161888a0584223800721fa0d643fa83d9037206cc1ae86530b2e26fc19a8163030236ac6b981ef043a443c011812511a617740c48a87033230cc9478c4c8333053c0a88f1083133a3c74585f31d010606736859282c711140b081bd21fa001c1ac810b06ba165c4df839926aa06043fc85c104c2098c5f281631b550606003835921fa1fd41ec8597137e06240c590fd088a05842cb83991b56234c65585dc82c7058c1428c1882c310c492d849a826f0f4c0818bc881bb05845f24087866a012c48390fd0b42266404380b9037a315c06e874911c630c408984b518d6249c62540dda1fa194c2d08999010e02e44718c310226308425a878f0ece36b462540878b42021c313815881732b8c19a85971ae602e406e81bd0b2e26fc1cc89291b0e08fc83240dd95ae02e60de8ae50b2e18cc05c89290bca4f047048255146902e6572853921fa165c1d183810aa21e5c83e8a991c122acc2e3813681570c545e1404b920e0374025856921fa194c2d08999017213fc0cc80870156465c28781b3263e0f7424e4087810e0562055c0070c6643f42b4865303024c3c2d0835d036606e46d5819d0282008435780ab02ca2f949b581511c6d06760c0865321fa18cc5f0849f093a18c415f931e8333012c06e80b909fe43f42b480070b422664313862b088e05640cc835d151206740cf8221218a008c8a29250833f36ac0b3829306690676329863313c604949458023048e333c6d54199888e43f40d98140817304642b485a10302305416890fd133202e40cac249031637120c0c627010d055687e86332782186473f8026820b1e3c089885e81bb241c06e810501f21df2082c1050ad2194c0aa849f0c4e4ee43be41558c66166c32990fd03660504223810321c2021c3184105820a06040aa82a30ef9055687e80070fea138c33f86530366050422381550931) (ReplayFast.packedGroup 6 0x1fd408581bf06ba3c942d0807d19ca164c9aa813480ab00f426f8a52807b06f4000846f21fa10ec11e90fd00021de4014803d0b2e36ac0918d7301ca2a6430b8ad8807b00a4000846f21fa015435083bd007a4b241dd80cb004a02a46d5812308de25ba02aca93000e048c014877921fa015411e835d059a02e202ac123005243f402a9145044236ac00380290ef20a440604055800e048c3bc90fd1b56024c00381230ef2000487e90c500aa25b41ae8b510956057a049c2230181015603c8239041a04c47c88f8d1f163ba45f48f8e8097229c0f7891d09f6242a020c8a703de19f2014d0fd000211bc01484e1087601042cb85bb023101060038055114e43f4000846f005210ec1ae877902aa0544319803f0a1223c454c813100823dfa01fc153146900a6000846f000e43f40ab912100aa229c56f84af02aa1de431985e500520d641ae88d3007e1fe457285bb03fe024c060814b26aa240402580b325d20354213841f049a2a1c2d440b38fea0f62025c0b304461604874403f8cfe13a40ad4029805213a427281228053000402a88a715be12bc01f804b0052048a01fc03f02aa07fc000846f21fa055c89081691106053201fc05515be000423790fd02ae448401f815500aa229c00090fd02de28c451786f7149105be0aa81ff0002015445384af02aa001c02a88a70ef243f41ae89c917ca4d54667415782aa000402a88a715be12bc0ab804b03fe05860008007114e2b7c257877908de0d7404a899b18bd055e000800700aa229c56f84af02aa1de487e815711061d4c1ae821d17c9055e000800700aa229c56f84af02aa1de423790fd02ae05841f6937b06ba42e404a83b70722266c4c281ff1d8608b47fe4157928605148a480350d5e266c10e8d1482ab0154000846f21fa05540ab84e909ca05bc21d8161824600044538adf095e11bc87e8095133631cc0b0416f82ae13a433c81550b7e0004237863302b5055e0008055114e055456f84af08de18cc48488711336145471541558b7e18cc27091951fb6055a02ac63300aa13840aa890910e2055e000846f000e14cc529851f06b2107c01341559b0a06f402a415189c2000423790fd03fe1abc2cb85bb028a04664fb898f01d3179428284750ba501560aa805502a203a43bc800108de15f40ab811902de08f4799416f83d622847a6822d1cb1058e0608daa82af001c1ae800108de07fc2cb90fd218a1abc0a281630ef105560a8815700aa03a400390fd02aa165c862835d02dd062693d80750c6105be000846f0afa1de487e843b02bd058e2be815e82ab03a40a8805502ae16fc0aa800108de001c33c86330cde273c101805321fa43b40a2857d0ef20d74138935502bd058623785151d86396473888ff026201e20afcdab047a2dac72c41578b7e055433c805502a203a4000846f0c66055c0adcb3d2119055e000846f000e43f40ab85970cde15f40ad82230ef20004237815d8a9e34520adc779000211bc00390fd18ea4524714822306ae1f5a0abc7790002001c87e815b2292474c1ab82ed02ae05920adc779000211bc87e815702b607bc39c857d1edd056e000846f1e6a3ccc47f84ab095e2ed20abc46f110e01e444581ef0c9a0ad429c881b06461e5c4c6861082ab01540a880e90ef2000423790fd0c6624244388515001e055427c850903de221a0aac46f21da0514081c6150bca11cc282405582a203a400384e902aa0154052835d1b4a43b40b740559b56001c3bc80e902aa43f4000815108de10ec081805503fe044c5da84af0bca3e0c903813106ba293c6308b6880ab07ac0f7837b00a9040e0ff846f020615f4799415181d2048c0a884e9000211bc3bc857d0bca21c40a7800282ab0004237857d009505460918d670d5e0b44876414f83d6141a0a6c779000211bc00390fd06ba42e410e83b70fad03a627290fd000211bc21d80e91b5604c4282887114e503a600090fd026e03a446d41379b5612bc5aa40658c9a0ad48d087210e3a1c2c3928611026e019440d8cf5095e247a09bc2b50c9a083450a853b05a604c448c410383de1a12001c00721fa05d43bc835906ba061c0be8ff517ca3fac77c8fc926aa000c7f040e98bca2cfa073c3231255037613587a2812707fc7908f330262024a025c5e502b100063bc804b000241da020c335052628d2000c0410002036e2cb8d728193220c08f92ed21920dac38a4001a1fa010432880c90b2e012c06d80dd01d208f402580410192037432881ef01b607743808233052643f42cb80e90246290472381ff21da47d472880e70b7e040c0d18e530002276c72b4103a1fa19442cb80db01ba03a409181ef03ba1c04119857f1cba17cc72b40e781b643f4328859701ba03a40918a4103de391c8fa80e71ca103a60f780e9021a056c3b181dd0afe1c04119828b031103a621f8a411d0a3034459838126b2016c2ab92cd1d161e842bf87071d1e17cc11940dd8b320cd206dc00b21fa001c32885970c6636ac06e80db087e3a14606815726b24b342c38579026e030206dc1ef21fa08f46ca80da81cb07bc073855701ca1e7c30782b50e36114c5a840e78646260206ec1ef14820434091815b087e0ed43c282b301b70b14390870b195a25c2064c04b101d03061ae80dc8173088c0b2408f86621ca2020c04b120e023c08680410182)))) (q (q (ReplayFast.packedGroup 6 0x6e497a885502ca1cba020c041007e018c2a38047007a012c02286750c6a156c97e807a80c7012c0228595008200fc2da865b0cea18d46e980550c06156c19584eb087e21944e64055807a1f3c32d81908097166c01e80d703720c0c01e81791709011e2a1837e808b00fc2cd804325c9010601e85950f9e0ee401c80250b6a20b42a1856703fa19d460a805f13560a9406b82491b8a02644b1403f807a035c01f809b013a361201fc67502b200f406b87cf01d600fc2b1939d1b0900fe2da865b0cea18d410c83fd1bc20df430d8270807b00f406285b50cea18d401f860913f2423201fc03d0cea05644b1403d807a166c43c8dc100c500f640a8db2805b0b140cb8a3880530b444b1400d8d3e23ca003c00d0ca200b42bd90fd000e0bb401f8599005200f42cb800307320004237857d0c6617940998dab066a35cc0c480e306b20d7446188d3160e0e0c2ee402d801a00a401e800108de000c2be85970ca218cc02081ff0bca00b41358265234a273c4f7402d9b56000423790fd001a165c02090ed028a00fc014803d00060e642be802d1ce238f472c813116c2044c54d404180061de401e800108de00342cb857d026614540ae403f807e000c006800108de00f42be85e50ca243f4319857b25da0494011821c807f001c001800d0b2e02dc000846f007a1de41ae8046801b000c01e80290ef2000400390fd001a19bc01f8041176a36ac6e387650e4a2d5462b864d056a124a020c00d066a010487e800700021de4014803d00060034337803f08de15f46d582b50c9a11bc0988045041a0b4c393872b268a1c3494d8c32808b1d246188fbb02264d2c7b64041a1fa001c0008029007a000c006866f032600fe237857d15be2b8c54c88a702620cd42378b2712263eec63a8aea805b1de4003835d16d500660f79334801b166c00180290732000423790fd08760004237803d000615f43bc90fd001a229c01690c521da06746b38b6b003239c2016c8a7000211bc01e80030afa1de487e80f5007e3e0c00cc13115310036000846f007a000c2be85e50be21de487e8633001a431487681ff0ff606746b380f903e636ac0af8b6b02ea03747208ebb02023ada006c00108de00f4001857d0ef243f407a846f0afa36ac6b981ed1f0604c416a4003807a1de4000846f000e43f400c802d008237d45b984350c4e0434025835903664a8428a8161001a011434d814f0006019409b4045801a012c2d0400d805200f42cc8041000211bc0038359003206cc950851516e643f43fa820702fa0d740258df50c4e28ac220802d07b617045b3824b04da4d54022800d1801012e00c804116e604746fa8627005a001c87e8597196e1fd462a82232266358a020c01921fa0004237843b0082165c2af92c901d228aa020d0fd008200a40544041800e00b400c90fd000211bc21d803d00521de402a85990b2e23f41ae83d90fae0db44318ce10182011471f8ffb1c7e012c0204055805a006487e800108de10ec3bc92c901d21f5c515860108f100b600c84e7005a01542b1846480ab00b400c86270ac228aa016c01909ce18cc0ff87fb1b7600b46fa8b730c4e0c449ca8a2b0f9a075c133802907b62be4125803d000211bc02a81330a2a01bc1db800d880e0032037c00d0b1a1024208906c80ab13b404a8045807a0004237854e801b00645b990fd000e0004237843b08961de40228055001a3b04815822b209500360ba80df16860d640be80d90d7a2dfc00683650e76411c13c902680ab3bfc721822b1e0d011675c90250456410a016c7fb0052387a00cc019005200b402d8563108d00b600c8055000211bc00390fd0c6619bc016855b008a4d2c95b810325d90116003866f005a166c000846f007a43f46d5859700aa11a493d90b9012a17b4634854f00dd00b687e800108de00a401e80191b5600b402a86330ec611b423489bd0cf218bc85c8095059a0f5c1278cab0a9e3c8c56b810f12f100666d580450032001c02a803d00521de4000846f21fa02cc23684690cfe18ac93d8567012603049aa80a706ba24c447c82251426043c03a8ffb1ff23ff477d8be91fed02ce4418169000211bc87e934b007a0532049c03d02c101d6237899f09e605c2022d0fd000e00a405c800108de0114049866f00e9011687e8029000e01141ab810b0c6605a42318e2d19c1024e3bc8163000d011601490fd012602cc02240a78b0e088a049c03d0ef2000487e846f087642e45c587d680eb49ec9a58075137a15645cd401980aa1de4000846f000e43f4319864f2292474c63a835705da1f5c33a80a70afe006202ac63300aa19fc33c800108de00f40ad4055800211bc003803d00aa189c28a8b3d01260d5c8748925182a04ca049c055088243f4049910f043a0354441846c8127015422084430c4e00a407292b7012611b460a89e881cb0004237886321fa44843eb877881ab000423790fd224200a43bc88630fae02e611180b38b2e02a6415821c812707fc95b817a80ab119c232800108de00f40148633214a145433a812e807b00f426f8533000e00f426f800108de43f44eb80290ef20d641ae810b0ff201542cb8d330446059c3eb4055807a137c87e8029000e0d6408587f906ba01540de800108de275c3bc863309721884315844110c6024c0ff87d7044616642e0409386b2) (q (ReplayFast.packedGroup 6 0x16c02b8fd5181a4e0c33f80490b4e0a8c12489ee8093129429a89771ef2253201dc43f0c6e008c0208661107e006a011c01b008200d4330843f0c4a19e4011803b00a201549ca846a8077006c21f8679008203dc01d939505b24e3c235403b803610fc33c8023006600d40208049006e00e431286750cee19842c98c0904922e0c1388dc308d61c443c8803a809310fc31286370096015450f8049097e3a8c07b40558c4a198407b805105b20b7457d40518b26177c2d3404b8cf21894330843f0b5a11ac232804901ee4e542c985df1fb1012633a86612652287c66d91790077012c4e640238cf210fc1d983b521924ca4011846b01ee1f7c27e4023887e006c33c8fd500820e7499490c9074a002c33a82c708de008c66d803b04fe122428286b509f203dc30a80ef01020b640cd841309fa15c40b9825f1f120a348c79200807710fc330849d027a0142011c43f0cee12fc47d8bb08037006c0208035087e008c33c846b261219dc01f82750e224d02011c041006a3af40118033087e18dc6a2801b008200d401d827304de00fc59f8049008f21ac9c1403f8546169a01dc023087e18dc3c0824880470104010c0350b45006e00d85b9008200d42d3401b8046015400d80470042016402e803310de01042a583b5087e18dc640803b0236198401f84e512f501760238033003621bc02a86370a921fbc4554059808e198400d843f0c6e1fbc24f40558066006c02386610c6e1fbc088401b808e00842d68041006a0b1c21f846f0cf214242e6850508ca013c030805500720d844128183104203446f280f30db6006c0e781d1018615c202ac43f00aa01648538027065605cc30185a680b303dc330843f094632748648027231205cc14640558a0a03dc33082c708de15a402a84a32192009c16c922f0ae205cc06881cf051a09e489f40558c4a198424190a7004e0b6486085928043320402080330cc210fc230849f12720db42768423263e0e7401086752652363466d81b11761008621f863710de38443878020808f320402080330cc210fc31b813d008e118402c805106e20e7401d81e306aa0112028c04b06de48fa01fc03f0649012e07b9129004d011e023811d006a012c028830305463bba028c0bb04e9012e09e8c81008200d4019843f0c6e03dc70885a2808f2b44011c023008d01262898976808f014441240418066010443780490b7a3204023813d0a8638743e38109027e15140258824808f00cc020886f17c2011c22e8c14808f00cc020886f009216f40238545006a0c0c3dd8eee809300cc020855b10dd011e019804110de150c2a2843f017a00d431b804709be139427380490e060e5c02a817f03890156019804110de151421f80bd0a8618dc33082f1027a011c26f84e500921c0c0fd844f09ce04fc2de805d0097025c0e140498b7a32042ae8240808f3054020c0f7006a01040238679001e00d4330843f07b60dd493b8bd9094616949388844808f189400780350cc210fc07b804101120f6c1ba927717d6303c25180cb08420b740c0404181ee009c1ac8302806b00cc21f8637098200d40208391071e011c31286cf0b2e482c0138ea305b61cb2023c0410b7a00d42608033087e21bc05e855d190216ca020c04123c6130421f8a75006a198402280470d9e01241c580a5247e2f5a024c66106e5011e02091e3006a130421f8a750066011400186610c6e0dc49dc936f106e30ac0f1835519c10116010811e808300d426080330cc210fc31b867f0cf21394273846310de0dc4020878100e222ca020c54b165600fe0118894806b1304019843f242e0e8c2bb8c0d0cfe19e4437888303b60c92019c03f057600cc022803509821f1c31691670b7201c402387b500ae01241518040808f014404b809f0092186c11a403f857600cc01f8045887e16fc05181ab00ae209201fc033057600d4260862d22ce169a01ac43f14ea19fc2738071181a1b2c1924033857a0aec019803b006a370c37e8168806b00d401f81c50b7a18a459f8045137e0c0a022c6cf006a00fc2dc80331bda16f421f8637008a011c2f5859d05760af401d83b303ee1a2a023c2bd057618b431486610d221a542f488650229011601f85bd0576186c01a80331bda06945c78bf5277d00fe01a86291456071201ac629167e0aec01a803f1456186c1018cde807f16e401a803e80830aec3148661087e18dc6ff89ee806b18b42de8033057a18a42278567167e32dc16682bb020e18dc8ad80eb0546423401a81150b4900ce31480cd006601042de8cb7212221f2020c033246221e401fc1070b4d00ce0198629167e370c2d684df182a338201ac13f05c60b5c0a4402f96ba23543ee402193d600fc22c8661006e00bc0108035042204f48b08423122a01140918041049243b435785650722253a022c447057a00dc3309329017a4dba020c03f027a19848b084590042245402090ed0b2e0c0a01fc13d006e008401780350cc200fc68593590ade45841088423008a19dc1b58a1f049227bc58e40458c6e04f4330916109ca061422382bd2161010622382bd119e03dc2c5403f8c6a008409e866113d645845f080c8807b010401f803d0b2a26ac3e786750ac6011460a88cd09d623842d94045807e00f402085630086035c2da86750c6a0154301859b0ab24bf4227807f14da) (ReplayFast.packedGroup 6 0x1d9c30782c108a22e4a012c00b003e00cc3e98767062a2314594880f086e47dc6d5400b804e361400f8315004e009400584e509be2e642ca8b7d0646203c693896a804b00cc3e9877b278e20f4424884110761fdc9c2831f09da13ec41a86091099002e2a080ad03f2009c0f4801f0cbe00cc3e9871f1266009433a8629001600cc18a81770fb21c140738231041200cc18a87d1064625a44b5812b12e5009e2738663004e150405681f9003e00cc3e9871f03d20c5441c8933004a07e449980f70ac6019c0de8302804b150431a865f163e009431840278066007c2a080ad0ac20c542ca87d120fa0c8401c8a5f14d229ac32286e514fd009631782b3102611aa00fc02915d62b942ca8ae7003e00cc3e8907d00ae487a00fc05b0052007c02c84df00c6305400b817715ca2bac26f9169064e06f4012802680c7004402ccadf00b22c9c45480330fb61ccc2928adf00522c1202cc541003e02b431a865f0efa0b44070800f25da4ada014c01f00661f6435480290dda1be42e18ae70bea016456f8b27002e01864fc8d8480b319d400f84df182a0042014c05b005219d42a0801f015a00cc3ec86a90cc60c7402c8adf00c601844b14063946e28cc09d89b880c307e49188b1f1266019a02cc31d0cea258c0968a34803f018400f8adf0cc6326401987db0e66016430484ed0a4d016602c8029805229b2030c01f15be198c64c80330fb61ccc582852680b31654573801f15be016432f806115de2bb455a83130da64f14564406195be221401987db0e661f643548d3480bb2b7c69a893a80b300cc00f888515be2bac02c805b8b2a2b9a02cc7db0e661f64354916b0a1a2bba00fc033003e2bac00a8ae70fa241f44838add0c8a2b9202bcacd234e13ec660401f9fbe005457380330fb21aa402b92790b8617dc14591c109da2b9433a87d30ef6010c02c8963003e01f202cc12d037a29bc8f78a4b21ad015e33a834112c604b453640338066015c00d877c80af19ac02b8da700b2142c33584a50286024202cd25700ae19ac02c84b7116d016692b8b0324ae300c02bc057261619aa02bd25702d630e4335404d81fa2baa022cb7d1731007600e80450a9a04cc026805715d62b9492b863b0fa601dc1c086f500b2144c050824280b344ac29c871716920a8c561404d803a0114026805900aa1534099881f0fa62bac56c8ae515c61f542e78ad70b6e384a02cc54d0266207c3e8907d0fa61e6402b8aeb15ca2b8c42e91f3070216b448384fb15b9015e00e805583de1de200ec54d0266015400e87d3103d0116022854d00d501160f4801d8cbe153409980550fa6495c335817718720bac00e8dc30f8e011202ac799028e206c8d64053964e2b9a010c18b01ee1e8c9dc802080a30e0c0f780870c1a183c2aa91910bf9012e02f86fe8093251c12440479bfe3674124403f844600161068671000900ee338800680730c84530403186820bdc0184037862a2e5a015c6570cb60d7c3fe864f005606dc153859f0056195c32d81bd0446193c01b88010072258418c8b40807301a444e4037805619d41af86570cb61ff40db82a70876088c327803902da00dc0bb8c28807303ac1564037837a05b460a84df1176048c03c8f56805700dc015835f09da1a5c07589248057193c01b802b066e195c32d864f044600140158037007200ec10689f48057195c32d8037007232d432b865b044600dc01c803b007e0014106802a807f196c32b8037007232d456f86570cb600dc01c8cb508f900ee3278657100200ec58b86e7162900ee32b864f10022a3c37392048073088c01c8a8506422c2a01cc0050072270419089d0807308345288321153d00de036864f0cae1692012c3db007200dc012844117f900d638d91ba806705dc3354023894a301c2eb40218c6e21ca009c2a30b723192000c01b087e139c01180010026370c9c1818f014a00d432e80210602368c98280f7094632dc1b680468043139c31b80330042008c2738013036600d432e818f014a10fc9c18dc30002000c00d804726b20ddc0a089cd2306375c2d34033800200ca01ac00100360bfc27386370042000407b869b0b39004e00980010d3600d42de85a6806b28ac009c0230006006c21f8013097e1184009861d006a33340138d991c1900d62e680d102ea0e94244848321921ad4282875702421bbc2ed82371abd004e30e8e7f004e2f141a491f9093a06f466d400189ce000c00d843f08de130432991e30002143c00983492192009a009c4e70025008e0be80228067006c17f402380362e1401184e723c6000c8db80ae8047139c8f1801b0c6e00fc17f802181ee385a009cb3f182a1bea001c01b0026130400182f8802700844c88013018a03340e14013803610fc32c8675170a2cfc0108637002616f417f8477133a253a009c0130cea2cfc01085130c6e196421f90ad0406004c33a8b85167e00842898659087e18dc0298fd50cfe267401f82708043006c0098675196e1372009c02118fe264432c801b087e004c1808ded004631747068c6f20b1008e2df80a51ba236641c58a1e8027006c32c80210c6e139c0768857037206cc00985e300e621640ea40218cea2cfc4c88659087e18dc4ce80210b7a04ca010c90d212224c200dc0410042006c0f48041006a00cc330843f0c6e008c43790ad0076))) (q (ReplayFast.packedGroup 6 0x5600184b2801f044c02840038cfe19dc000800f00060cd49dc85d88007003c33f8003026603b42ec4003801e003433f86770002000c6b98709182a165c53c800f0ef2023c00a4003801e00343a885f1001e005c2df8779062a2bac02686470b1e000c00840178bb2003e000800f066a16640008007001a003c19a87790cfe19dc9dc859b03fe19c411186011c01003e33f8677001e30541f740158cee19fc60a8a7e801f003c0998ba4801f2acc0078d730cee19fc60a88c0801f00345968779001e171c2df81ed10361e643e0926b14b1003e3bc87870002003c00a85390b8e001c413918b048613146c3401595ae0f1456e400f8c8e14e42e385f103de32b499a88230d0e1e5c191861109a625f48ab81bd188d00363bc877d0b7a35cc09980010cee19fc9dc85bf000627ec19a8001000e1294004831515d6004456f8591017e090c083890680130cd45598ba5008a0062001c001000e129426184c5120e27ec29c8003195a0c543cf8b93006a2e42001c001000e129456b85fb15b100060018001235d000e97280030d3e00cc3e987990a9a04cc7048c7100aa206a000c00900064b9434f80330fa61e644fd881b10ba013c1c0863b0fb21aa4895877d15ee2b5c12193330002003419a80670c4e1a6a004c00325ca27ec29c863b01a61de2001c9fb235e4b94007877d1ae60b445c2800900060cd43ee92570fb21aa49228013808a0c54008c05315bd003e37e91ae801b00cc3e9879910ba0e043e8907d0fb21aa4895844b0b5a241c007800d0669003e42e85c7248a19143aa400d803a36aa005d1ff2079002600686750012002c09691ae8017002c1ad800d001203b42de800f00860f4413a83f70091003e006800903f203b40ca800b001200340fc85bd0686092413890b9171d002e0058663015e004400482a1001e1a54006800b0b7a073404180890fea32042b183fd0481004653b800f801a002400186570319002e00680090006003c0058010801f0034004860909da01040074009801a018400440119772145a004c0111b0a003402180090cea370488486af00260d0430484ed018e003c2738a7704263872009c00d0086156c0068043002615843724013801a010c3578dc103d2002431a867500262db44e7801f1bb9004e985866b0fa61f643ed86a90e66004c02e8ae680271c7c01682b511b5003e9858e2511a100260088d850cb2003400480250cb6195c4fc88db1bc62c5c51c800f15ca24ec009831715722dec55d4013947a28ec1e28126801f00e418a82b5064210e478a8a688013195c6f1800d1b0a27e4004400d801e06cc00a869f0d0a005c00a869f001e006c0dc800d004649f4009869514ee13b44da80011c4a21b401389591021009e56f8cd31916243c6778abd1769004e00b801b004649f42e1800f002a00340dc869f0cc619d430986390cb2195c01393c10cca0d7c3e987d90fa21f6c3fa912b0d521db4399801303be00a46698c8b01f633ba011c00f002a005c00d800d03721a7c3318675019e008c00986130cb2195c33593c10fa61f443ed912b0eda1ccc0148cd319e2322c677881919d900a601484d71236337486f8cc4805314a44768b62804f19641ae802a8047488434a401b86b200546bf800f03720c9c011873118822e3c6e293af00363752011c00f002a005c00683591afe06e4193869f019e004c33587db0e66006c01380b5062a2b7c573852915e1006e0078015002e003433587db0e661f44392869f0cc619d427380010d4a006c2678297168e23446d58fcf0a4e2f0418a8309154a3724584400d82ee0004006401b801e005c00a869f0cc6022c0c3801b0fa619ac011800c80371d0c00d831517322f7c5e58bdd07d22eaa00dc01b15bd009e59c8abf17962edc46486410d55006e5898ae715ca0fa45784017837a003e007801580d6198c37c85a6801f1a7c1f54003802a16f431a88790546000c014859b11ee180c01e800f004e0cfc45f84eb0036005a013c5bd0546180c001859525fd005e2e1854f005d003e2de82a30c06003c6a0809d259e1f842b183fc801f16f431a800f0d0200a443c8017007a0a8c301800311ee166c00a833f01fe01b44a3823b214609145658026807b000c47b8015217100a62de82a30c06000c2ca834b0b360d3c37f4027824600a2001c8790cea16f4013800305f600f44b38056807b21e401382fb0006005431a9063054616f42758d41013a4562013c0470b7a19d4515859b16ba16f433a8047145616542cd804b064e009c08b81770cca1f4401e87250f4e260c8758d90808f016400a863520c613ac33a82a310f216f4301859b0bc2012c620868d008d016643c80270cea0a8c2de89670c06166c2f080af1882015e96e824922aa2ea201ec8790b2a009c331804b064e005408b88a90cd21f44392803d0fa61dec1a186350cea0a8c2de86030d1a30ec02b8017008f011c6a040578546198c02585bd0c06005401380f1008607e402b8ab3128a136c67b403d807a2ae44e882cf153d015e1a188790dae30ea013c05f004d00f60558b0a804f005401e80270a2e29b2014c15f0ef1009e1a281a5238100962da86e51b09007e88486af0891002e00f800b05be007c012802705a229ca013c01f00661f4c38f804303d2002c01382c5062a065c5c94027803e00cc3e983150016) (q (ReplayFast.packedGroup 5 0x4cc000800d062a46bc0078007094a2e7c3bc87690011003e006833500221df40028d730636003c00d400d801a166400040118efa449c00680051ae6000456380070b321294559833500220c644a2808515c9001600284570b2e0002008c3990021002e000800d01b646bc0008b85000e002c2608779002607bc2a68003002e00541858509021647d46cc81fe802f2e1499f8001170a001c009800b0982000c00ac7f909d200045c2877903de001c252831517262e5c9478b90801700045c280131b56001c0058003120e132400a8a2b0a9e224a00ac00b12961b54191813113121a9c4b240139b562e14000800700162bac56f8a990026130448386f7156500461218011159d004e000800b170a2b7c54c801315b22bac00384a5009a005456e82f504861da43be40159532002c026823d024645d47a7401380760002007c08517fd002e005800d800a115a005c877000100168d7800500161df4001800d170a0a8c0de802122b5003600082f7170900160058569000a1df40078001066a179c634877900260bdc006831b001600042b4877d001e00142f38c69066a004c17b800305564bbc5ff80150035004e000800305564bbc2d082d10026417a005c0050ad2005c2f38c690556000c000919d0002000c9778019002e0cd4007800b003628ac00e8c23183a307c56b8c190a7613c421c87eb21fd00760008007094a00142b48c69066a003c00e8c4d18b213c463688e6803b0cd429d801d188e0efc3bc401d8a76181c07d8adf176a1ec421c92ac80372ffc5fb8bf90c0e2fca005c00b001d00660028569002e31a419a800f000600045ad8015169e00649778b550c0e2d4a00cc8310215005e007800100322d4c00b84ed09e213ec5aa890709c628a200bc00100061df400c8b53001e005c2e7859b1ae614dc321883319f20f143649207169d006600780170b9e00042b4877d0ef2166c6b980030446083456a808d0ae202c41518bf725de13c45fc4017800215a43be87790b3635cc1118b5b189a08342b8869b186610e43bf8ae4802b0cd4007877d05a202146b9400f8fba00165c280010cea15a40018633000e1de4007812925c200c4111800509b1003e00780030dca46ba007c001026615a48d7800f19ee04cc4fc80010ef2001c6d580150002001c25281330b360cd43278a9916aa2d440828b4e802b15a401f400f8b36193c1a08692801b2b1c40587c480170cb4394877880072e140008007000600542de85bf15ca308c6b9877900161314619800f1b55002e00086770cfe00549dc83350b7a35cc00185bf001a1de457281ef1846001c62c842b0ce23fbc133910f0015) (ReplayFast.packedGroup 1 0x235e1bf40058001000604e45c24003800a000c51591ae800b234400380050c09001e6cb8011006e00443be80051ae6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41933 : (runProg 6 (evenMask 217) (s41933,get4 s41933 0) p41933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h68 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s41933 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4171 u84 84),Z7570,(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5131 u36 36) u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1974 u104 104),(R (R Z5596 u36 36) u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u116 Z2917 116),Z6576,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4739 u36 36) u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5267,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2219,(R Z5726 u109 109),Z2219,Z2219⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6795 u68 68),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4869 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5380 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2418,Z5856,Z2418,Z2418⟩,⟨Z3509,Z6976,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4996 u36 36) u100 100),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨(R u116 Z2646 116),Z6212,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3739,(R Z7205 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4295 u90 90),Z7604,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z5185 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),(R (R Z5658 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6664,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z291,(R Z4774 u76 76),Z291,Z291⟩,⟨Z1222,(R (R Z5319 u90 90) u109 109),Z1222,Z1222⟩,⟨Z2240,Z5772,Z2240,Z2240⟩,⟨Z3322,(R (R Z6829 u28 28) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z488 u76 76),(R Z4895 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5406 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,(R Z5988 u68 68),Z2454,Z2454⟩,⟨Z3568,Z7049,Z3568,Z3568⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5024,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1763,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1763,Z1763⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6284,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3783,Z7245,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4392 u93 93) u109 109),Z7708,(R u1 Z37 1)⟩,⟨Z1047,(R Z5202 u90 90),Z1047,Z1047⟩,⟨(R u121 Z2117 121),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z6727 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4811 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1294 30),(R (R Z5335 u90 90) u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2271,Z5801,Z2271,Z2271⟩,⟨Z3375,(R (R Z6875 u68 68) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4938 u90 90) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1586,(R Z5429 u93 93),Z1586,Z1586⟩,⟨(R u121 Z2535 121),Z6056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,(R Z7102 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5064 u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1871,(R Z5553 u93 93),Z1871,Z1871⟩,⟨(R Z2821 u117 117),Z6416,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3827,Z7291,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4620,(R Z7763 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R (R Z5227 u93 93) u109 109),Z1109,Z1109⟩,⟨Z2177,(R (R Z5693 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u121 Z3060 121),(R Z6751 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4843 u36 36) u76 76) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R (R (R Z5357 u36 36) u90 90) u100 100),Z1377,Z1377⟩,⟨(R u126 Z2388 126),(R (R Z5828 u109 109) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z6897,Z3428,Z3428⟩⟩,⟨⟨Z618,Z4964,Z618,Z618⟩,⟨Z1659,Z5454,Z1659,Z1659⟩,⟨(R u116 Z2599 116),(R Z6132 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3691,(R Z7147 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z5576 u93 93),Z1925,Z1925⟩,⟨Z2859,(R Z6496 u28 28),Z2859,Z2859⟩,⟨Z3868,Z7508,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4184 u84 84),Z7581,(R u1 Z9 1)⟩,⟨Z917,(R (R (R Z5136 u36 36) u84 84) u100 100),Z917,Z917⟩,⟨(R u7 Z1981 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6592,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5287 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2224,(R Z5731 u109 109),Z2224,Z2224⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6800 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4876 u76 76) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1453 30),(R Z5384 u90 90),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2427,Z5867,Z2427,Z2427⟩,⟨Z3517,(R Z6993 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z5001 u36 36) u100 100),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1738 u36 36),(R Z5512 u93 93),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2651,Z6232,Z2651,Z2651⟩,⟨Z3756,Z7218,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4316 u93 93),(R Z7623 u104 104),(R u65 Z25 65)⟩,⟨Z973,(R (R Z5189 u84 84) u117 117),Z973,Z973⟩,⟨(R Z2024 u104 104),(R (R Z5663 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2960 121),(R Z6688 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z295,(R (R Z4790 u76 76) u90 90),Z295,Z295⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5323 u90 90) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2245,Z5780,Z2245,Z2245⟩,⟨Z3335,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1554,(R Z5416 u90 90),Z1554,Z1554⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6004 u68 68),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3575,Z7082,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),Z5037,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u36 36),(R Z5535 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2735,Z6360,Z2735,Z2735⟩,⟨Z3789,(R Z7253 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4408 u93 93) u117 117),(R Z7723 u104 104),(R u1 Z41 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5207 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2131 u109 109),(R (R (R Z5681 u36 36) u100 100) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3032 57),(R Z6735 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4820 u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1352,(R Z5341 u90 90),Z1352,Z1352⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5807 u117 117),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3382,Z6884,Z3382,Z3382⟩⟩,⟨⟨Z545,(R Z4943 u90 90),Z545,Z545⟩,⟨(R (R Z1601 u87 87) u93 93),Z5436,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u121 Z2548 121),Z6072,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7114,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5072 u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1888,(R (R Z5559 u93 93) u109 109),Z1888,Z1888⟩,⟨Z2830,Z6436,Z2830,Z2830⟩,⟨Z3833,Z7316,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4646 u109 109),(R Z7818 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R Z5231 u93 93) u117 117),Z1118,Z1118⟩,⟨Z2186,(R (R Z5699 u36 36) u100 100),Z2186,Z2186⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6755 u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R (R (R Z5361 u36 36) u90 90) u100 100),Z1386,Z1386⟩,⟨(R u126 Z2394 126),(R (R Z5834 u109 109) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z6904,Z3445,Z3445⟩⟩,⟨⟨Z625,(R Z4970 u93 93),Z625,Z625⟩,⟨(R u1 Z1674 1),Z5470,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,(R Z6152 u104 104),Z2613,Z2613⟩,⟨Z3710,(R Z7158 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z864,(R (R Z5108 u84 84) u93 93),Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5580 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6516 u104 104),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z3882,Z7515,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4256 u90 90),(R Z7590 u28 28),(R u1 Z13 1)⟩,⟨Z938,(R Z5163 u84 84),Z938,Z938⟩,⟨(R u7 Z1990 7),(R Z5647 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6620,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z269,(R Z4750 u76 76),Z269,Z269⟩,⟨Z1193,Z5295,Z1193,Z1193⟩,⟨Z2230,(R Z5748 u117 117),Z2230,Z2230⟩,⟨(R Z3258 u128 128),(R (R Z6808 u28 28) u68 68),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z453,(R Z4884 u76 76),Z453,Z453⟩,⟨Z1464,(R (R Z5390 u90 90) u109 109),Z1464,Z1464⟩,⟨Z2444,Z5872,Z2444,Z2444⟩,⟨Z3525,Z7039,Z3525,Z3525⟩⟩,⟨⟨Z705,Z5015,Z705,Z705⟩,⟨Z1755,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1755,Z1755⟩,⟨Z2659,Z6252,Z2659,Z2659⟩,⟨Z3760,Z7223,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4360,(R Z7633 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5194 u90 90) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2054,(R (R Z5667 u36 36) u100 100),Z2054,Z2054⟩,⟨(R u121 Z2964 121),(R Z6713 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5327 u90 90) u93 93),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2252,Z5787,Z2252,Z2252⟩,⟨Z3351,(R Z6852 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4919 u84 84),Z503,Z503⟩,⟨Z1566,(R Z5421 u93 93),Z1566,Z1566⟩,⟨(R u80 Z2493 80),(R Z6020 u68 68),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3609,Z7088,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),Z5048,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R Z5541 u93 93),Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),Z6380,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3805,Z7266,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4484 u36 36) u100 100) u109 109),(R Z7737 u28 28),(R u65 Z66 65)⟩,⟨Z1079,Z5213,Z1079,Z1079⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5685 u36 36) u100 100) u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z6740 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4829 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R Z5346 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5815,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3388,Z6889,Z3388,Z3388⟩⟩,⟨⟨Z561,(R (R Z4948 u90 90) u117 117),Z561,Z561⟩,⟨Z1606,(R (R Z5444 u36 36) u100 100),Z1606,Z1606⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6092,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3661,(R Z7129 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5079 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R (R Z5563 u93 93) u109 109),Z1897,Z1897⟩,⟨Z2839,(R Z6456 u28 28),Z2839,Z2839⟩,⟨Z3858,Z7367,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z158,Z4704,Z7839,Z158⟩,⟨(R Z1126 u94 94),(R (R Z5248 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2194,(R (R (R Z5704 u36 36) u100 100) u117 117),Z2194,Z2194⟩,⟨(R u116 Z3117 116),(R Z6760 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4856 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z5367 u90 90),Z1391,Z1391⟩,⟨Z2404,Z5840,Z2404,Z2404⟩,⟨Z3488,Z6911,Z3488,Z3488⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4975 u93 93) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),Z5480,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z6180,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3725,Z7169,Z3725,Z3725⟩⟩,⟨⟨Z882,(R (R Z5112 u84 84) u93 93),Z882,Z882⟩,⟨Z1957,(R Z5585 u93 93),Z1957,Z1957⟩,⟨Z2878,(R Z6536 u28 28),Z2878,Z2878⟩,⟨(R Z3903 u84 84),(R Z7527 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4272 u90 90),(R Z7594 u28 28),(R u1 Z17 1)⟩,⟨Z943,(R (R Z5170 u84 84) u109 109),Z943,Z943⟩,⟨(R u7 Z1996 7),(R (R Z5653 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6644,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z287,(R (R (R Z4760 u76 76) u84 84) u109 109),Z287,Z287⟩,⟨Z1205,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1205,Z1205⟩,⟨Z2236,Z5759,Z2236,Z2236⟩,⟨Z3263,(R Z6818 u68 68),Z3263,Z3263⟩⟩,⟨⟨Z462,(R (R Z4890 u76 76) u117 117),Z462,Z462⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5395 u90 90) u109 109),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2450 u109 109),(R Z5968 u68 68),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3550,(R Z7043 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u100 100),(R (R (R Z5525 u36 36) u93 93) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2697 116),Z6268,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3776,Z7234,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4376 u36 36) u93 93) u100 100),(R Z7648 u28 28),(R u65 Z33 65)⟩,⟨Z1032,(R Z5198 u90 90),Z1032,Z1032⟩,⟨(R u57 Z2089 57),(R (R Z5671 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z6720 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4801 u36 36) u76 76) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R (R Z5331 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,(R Z5795 u109 109),Z2261,Z2261⟩,⟨Z3357,(R Z6860 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z518,Z4927,Z518,Z518⟩,⟨Z1577,(R Z5425 u93 93),Z1577,Z1577⟩,⟨(R u57 Z2512 57),Z6036,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R Z7097 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5057 u84 84) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1814 u100 100),(R Z5546 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2813 126),Z6404,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3823,Z7279,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4524 u109 109),(R (R Z7754 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z1103,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1103,Z1103⟩,⟨Z2167,(R (R (R Z5689 u36 36) u100 100) u117 117),Z2167,Z2167⟩,⟨(R u121 Z3056 121),(R Z6744 u68 68),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z334,(R (R (R Z4839 u36 36) u76 76) u100 100),Z334,Z334⟩,⟨Z1372,(R (R (R Z5353 u36 36) u90 90) u100 100),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5820 u109 109),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,Z6893,Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z4952 u93 93),Z606,Z606⟩,⟨(R u80 Z1638 80),(R (R Z5449 u36 36) u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2589 116),Z6116,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3671,(R Z7134 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5090 u36 36) u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5570 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2850,(R Z6476 u104 104),Z2850,Z2850⟩,⟨Z3862,Z7492,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4720 u117 117),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u7 Z1135 7),(R (R Z5253 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2206,Z5712,Z2206,Z2206⟩,⟨(R u126 Z3198 126),(R Z6768 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4865 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5376 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2412,Z5846,Z2412,Z2412⟩,⟨Z3501,Z6955,Z3501,Z3501⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4991 u36 36) u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1701 65),Z5496,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2642 116),(R Z6196 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3733,Z7185,Z3733,Z3733⟩⟩,⟨⟨Z897,(R (R Z5123 u84 84) u117 117),Z897,Z897⟩,⟨Z1969,(R (R Z5591 u36 36) u100 100),Z1969,Z1969⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6554 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4121 u84 84),Z7549,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4172 u84 84),Z7574,(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5132 u36 36) u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1975,Z5616,Z1975,Z1975⟩,⟨(R (R Z2928 u104 104) u128 128),Z6580,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4741 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5271,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,(R Z5727 u109 109),Z2220,Z2220⟩,⟨Z3211,(R (R Z6796 u28 28) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),(R Z4871 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5381 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2422,(R Z5863 u117 117),Z2422,Z2422⟩,⟨Z3510,Z6978,Z3510,Z3510⟩⟩,⟨⟨Z683,(R (R Z4997 u36 36) u100 100),Z683,Z683⟩,⟨Z1729,Z5507,Z1729,Z1729⟩,⟨(R u116 Z2647 116),(R Z6216 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3750,Z7211,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4296 u90 90),Z7606,(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5186 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,(R Z4778 u76 76),Z292,Z292⟩,⟨Z1223,(R Z5320 u90 90),Z1223,Z1223⟩,⟨Z2241,Z5773,Z2241,Z2241⟩,⟨Z3326,(R Z6832 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4897 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5409 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2459,(R (R Z5992 u28 28) u68 68),Z2459,Z2459⟩,⟨Z3569,Z7050,Z3569,Z3569⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5029 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1764 u100 100),(R (R (R Z5530 u36 36) u93 93) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6292,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3784,(R Z7249 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4402 u93 93),Z7709,(R u1 Z38 1)⟩,⟨Z1049,(R Z5203 u90 90),Z1049,Z1049⟩,⟨(R u121 Z2119 121),(R (R Z5678 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z6728 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1305 30),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2274,Z5802,Z2274,Z2274⟩,⟨Z3376,(R Z6878 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R Z541 u76 76),(R Z4939 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1589,(R Z5430 u93 93),Z1589,Z1589⟩,⟨(R u121 Z2541 121),Z6060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7103,Z3641,Z3641⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5065 u84 84) u109 109),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1876,(R Z5554 u93 93),Z1876,Z1876⟩,⟨Z2825,Z6424,Z2825,Z2825⟩,⟨Z3828,Z7307,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4630 u109 109),(R Z7765 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R Z5228 u93 93),Z1112,Z1112⟩,⟨Z2180,(R (R (R Z5694 u36 36) u100 100) u117 117),Z2180,Z2180⟩,⟨Z3071,(R Z6752 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4844 u36 36) u76 76) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R (R (R Z5358 u36 36) u90 90) u100 100),Z1379,Z1379⟩,⟨(R u126 Z2390 126),(R Z5829 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z6898,Z3430,Z3430⟩⟩,⟨⟨Z620,(R Z4966 u93 93),Z620,Z620⟩,⟨(R u1 Z1663 1),Z5458,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z6136,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3696,Z7148,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5104 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R (R Z5577 u93 93) u117 117),Z1928,Z1928⟩,⟨Z2868,Z6500,Z2868,Z2868⟩,⟨Z3875,Z7511,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4192 u90 90),Z7584,(R u1 Z10 1)⟩,⟨Z921,(R (R (R Z5137 u36 36) u84 84) u100 100),Z921,Z921⟩,⟨(R u7 Z1984 7),(R Z5631 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6600,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R (R Z4747 u76 76) u117 117),Z247,Z247⟩,⟨Z1182,(R (R Z5288 u109 109) u117 117),Z1182,Z1182⟩,⟨Z2225,Z5732,Z2225,Z2225⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6801 u68 68) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4877 u76 76) u109 109),Z436,Z436⟩,⟨(R u30 Z1455 30),(R Z5385 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2433,Z5868,Z2433,Z2433⟩,⟨Z3519,(R Z6995 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z693 80),Z5007,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1743,(R (R Z5513 u93 93) u109 109),Z1743,Z1743⟩,⟨Z2655,Z6240,Z2655,Z2655⟩,⟨Z3757,Z7219,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4319,(R Z7624 u104 104),(R u65 Z26 65)⟩,⟨Z976,(R Z5191 u84 84),Z976,Z976⟩,⟨Z2044,(R (R (R Z5664 u36 36) u100 100) u109 109),Z2044,Z2044⟩,⟨(R u121 Z2961 121),Z6692,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R (R Z4792 u76 76) u90 90),Z296,Z296⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5324 u90 90),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2246,Z5782,Z2246,Z2246⟩,⟨Z3337,(R (R Z6844 u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z493,(R (R Z4907 u84 84) u93 93),Z493,Z493⟩,⟨Z1557,(R Z5418 u93 93),Z1557,Z1557⟩,⟨Z2481,(R Z6008 u68 68),Z2481,Z2481⟩,⟨Z3577,Z7084,Z3577,Z3577⟩⟩,⟨⟨(R u71 Z746 71),Z5041,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u36 36),(R Z5536 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2738,(R Z6364 u28 28),Z2738,Z2738⟩,⟨Z3792,(R Z7256 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4418 u93 93),(R Z7724 u104 104),(R u1 Z42 1)⟩,⟨Z1076,(R Z5208 u93 93),Z1076,Z1076⟩,⟨Z2136,(R (R (R Z5682 u36 36) u100 100) u109 109),Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z6737 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4821 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5342 u90 90),Z1358,Z1358⟩,⟨(R Z2291 u76 76),Z5809,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3384,Z6885,Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4945 u90 90),Z548,Z548⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5439 u117 117),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R Z2556 u117 117),Z6076,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,(R Z7118 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5073 u84 84) u90 90),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1893,(R (R Z5560 u93 93) u109 109),Z1893,Z1893⟩,⟨Z2832,Z6440,Z2832,Z2832⟩,⟨Z3835,(R Z7322 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4648 u109 109),Z7820,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R Z5232 u93 93),Z1121,Z1121⟩,⟨Z2187,(R (R Z5701 u36 36) u100 100),Z2187,Z2187⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6756 u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4848 u36 36) u76 76) u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1388,(R (R (R Z5362 u36 36) u90 90) u100 100),Z1388,Z1388⟩,⟨(R Z2396 u109 109),(R Z5836 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3446,Z6905,Z3446,Z3446⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4971 u93 93) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1675 1),Z5471,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2630,Z6160,Z2630,Z2630⟩,⟨Z3713,Z7159,Z3713,Z3713⟩⟩,⟨⟨Z875,(R (R Z5109 u84 84) u93 93),Z875,Z875⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5581 u93 93) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2875 u87 87) u117 117),Z6520,(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,⟨Z3883,Z7518,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4260 u90 90) u93 93),(R Z7591 u28 28),(R u1 Z14 1)⟩,⟨Z940,(R (R Z5167 u84 84) u109 109),Z940,Z940⟩,⟨(R u7 Z1992 7),(R Z5648 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z6628,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z270,(R (R Z4751 u76 76) u84 84),Z270,Z270⟩,⟨Z1195,Z5296,Z1195,Z1195⟩,⟨Z2232,Z5750,Z2232,Z2232⟩,⟨(R Z3259 u128 128),(R Z6811 u68 68),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z456,(R (R Z4885 u76 76) u117 117),Z456,Z456⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5391 u90 90) u109 109),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2446,(R Z5956 u68 68),Z2446,Z2446⟩,⟨Z3545,Z7040,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),Z5016,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1756,Z1756⟩,⟨Z2665,(R Z6256 u28 28),Z2665,Z2665⟩,⟨Z3762,Z7226,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,Z7637,(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5195 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2055 u36 36),(R (R (R Z5668 u36 36) u100 100) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6717 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4796 u76 76) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),Z1235,Z1235⟩,⟨Z2254,(R Z5790 u109 109),Z2254,Z2254⟩,⟨Z3352,(R Z6857 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z514,(R Z4921 u90 90),Z514,Z514⟩,⟨Z1568,(R Z5422 u93 93),Z1568,Z1568⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6028 u68 68),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3610,Z7091,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z787 80),Z5050,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1805,(R Z5542 u93 93),Z1805,Z1805⟩,⟨(R Z2745 u61 61),(R Z6384 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3806,(R Z7267 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4488 u36 36) u100 100),(R Z7742 u28 28),(R u65 Z67 65)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5686 u36 36) u100 100) u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6741 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4834 u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R (R Z5348 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,(R Z5817 u109 109),Z2306,Z2306⟩,⟨Z3390,Z6890,Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4949 u90 90),Z599,Z599⟩,⟨(R u30 Z1608 30),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6100,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3663,(R Z7131 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5565 u93 93) u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2842,Z6460,Z2842,Z2842⟩,⟨Z3859,Z7394,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z162,Z4707,Z162,Z162⟩,⟨(R Z1127 u94 94),(R (R Z5249 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2196,(R (R Z5705 u36 36) u100 100),Z2196,Z2196⟩,⟨(R Z3120 u128 128),(R Z6763 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4862 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5371 u90 90),Z1392,Z1392⟩,⟨Z2407,Z5842,Z2407,Z2407⟩,⟨Z3489,(R Z6912 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4978 u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R Z5481 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z6184,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3727,Z7171,Z3727,Z3727⟩⟩,⟨⟨Z884,(R (R Z5113 u84 84) u93 93),Z884,Z884⟩,⟨Z1959,(R (R Z5587 u36 36) u100 100),Z1959,Z1959⟩,⟨Z2888,(R Z6544 u28 28),Z2888,Z2888⟩,⟨(R (R (R Z4004 u36 36) u76 76) u100 100),(R Z7528 u28 28),(R (R (R Z4004 u36 36) u76 76) u100 100),(R (R (R Z4004 u36 36) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4284 u90 90) u109 109),(R Z7596 u28 28),(R u1 Z18 1)⟩,⟨Z958,(R (R Z5171 u84 84) u109 109),Z958,Z958⟩,⟨(R u7 Z1997 7),(R (R Z5654 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6652,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z288,(R (R Z4762 u76 76) u84 84),Z288,Z288⟩,⟨Z1206,(R Z5316 u90 90),Z1206,Z1206⟩,⟨Z2237,(R Z5765 u109 109),Z2237,Z2237⟩,⟨Z3317,(R (R Z6819 u28 28) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z473,(R Z4891 u76 76),Z473,Z473⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5396 u90 90) u109 109),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2451 u109 109),(R Z5976 u68 68),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3551,Z7044,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z723 7),Z5020,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),(R (R (R Z5526 u36 36) u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2703 116),Z6272,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3778,(R Z7238 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4380 u93 93),(R Z7691 u28 28),(R u65 Z34 65)⟩,⟨Z1038,(R Z5199 u90 90),Z1038,Z1038⟩,⟨(R u57 Z2093 57),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3019 57),(R Z6723 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4803 u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u36 36),Z5796,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3359,(R Z6865 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z519,(R Z4929 u109 109),Z519,Z519⟩,⟨Z1578,(R Z5426 u93 93),Z1578,Z1578⟩,⟨(R u57 Z2518 57),Z6040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z7099,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z799 80),(R Z5058 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1815 u100 100),(R (R Z5547 u93 93) u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2815 126),Z6408,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3824,(R Z7283 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4603,(R Z7755 u28 28),(R u65 Z71 65)⟩,⟨Z1105,(R Z5224 u93 93),Z1105,Z1105⟩,⟨Z2171,(R (R Z5690 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u121 Z3057 121),(R Z6745 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4840 u36 36) u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R (R (R Z5354 u36 36) u90 90) u100 100),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5821 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,Z6894,Z3424,Z3424⟩⟩,⟨⟨Z609,Z4953,Z609,Z609⟩,⟨(R u80 Z1640 80),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2590 116),Z6120,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3672,(R Z7136 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),(R Z5091 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5571 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2851,Z6480,Z2851,Z2851⟩,⟨Z3863,Z7494,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z5714,Z2207,Z2207⟩,⟨(R u126 Z3204 126),(R (R Z6769 u28 28) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4866 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5377 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2413,(R Z5847 u117 117),Z2413,Z2413⟩,⟨Z3503,Z6956,Z3503,Z3503⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4992 u36 36) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1703 65),Z5501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2643 116),Z6200,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3735,Z7202,Z3735,Z3735⟩⟩,⟨⟨Z909,(R (R (R Z5127 u36 36) u84 84) u100 100),Z909,Z909⟩,⟨(R Z1971 u104 104),(R (R Z5592 u36 36) u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u116 Z2905 116),(R Z6560 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R Z4124 u84 84),(R Z7558 u104 104),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4176 u84 84) u117 117),Z7577,(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5133 u36 36) u84 84) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1976 u104 104),(R Z5621 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2939 57),(R Z6584 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4742 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5280,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,(R (R Z5728 u109 109) u117 117),Z2222,Z2222⟩,⟨Z3231,(R Z6797 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4872 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1449 30),(R (R Z5382 u90 90) u109 109),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2423,(R Z5864 u117 117),Z2423,Z2423⟩,⟨Z3512,Z6988,Z3512,Z3512⟩⟩,⟨⟨Z687,(R (R Z4999 u36 36) u100 100),Z687,Z687⟩,⟨(R Z1734 u36 36),(R (R (R Z5509 u36 36) u93 93) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2648 116),Z6220,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3752,Z7216,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4300 u90 90) u117 117),Z7609,(R u65 Z23 65)⟩,⟨(R Z969 u87 87),(R (R Z5187 u84 84) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),(R (R Z5661 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),(R Z6676 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z293,(R (R Z4784 u76 76) u90 90),Z293,Z293⟩,⟨Z1224,(R Z5321 u90 90),Z1224,Z1224⟩,⟨Z2242,Z5774,Z2242,Z2242⟩,⟨Z3328,(R Z6835 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4900 u76 76) u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5410 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5996 u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3572,Z7052,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5031 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1765,(R (R (R Z5531 u36 36) u93 93) u100 100),Z1765,Z1765⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6352,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3786,(R Z7251 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4403 u93 93),Z7715,(R u1 Z39 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5204 u90 90) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R (R Z5679 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z6731 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4816 u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5337 u90 90) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2280,Z5804,Z2280,Z2280⟩,⟨Z3378,(R Z6880 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4940 u36 36) u90 90) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1598,Z5432,Z1598,Z1598⟩,⟨(R u121 Z2542 121),(R Z6064 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z7104,Z3642,Z3642⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5066 u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1879,(R (R Z5555 u93 93) u117 117),Z1879,Z1879⟩,⟨Z2826,Z6428,Z2826,Z2826⟩,⟨Z3829,Z7308,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4636 u109 109) u117 117),(R Z7808 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z5229 u93 93),Z1114,Z1114⟩,⟨Z2183,(R (R Z5696 u36 36) u100 100),Z2183,Z2183⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6753 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4845 u36 36) u76 76) u100 100) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2391 126),(R Z5831 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z6900,Z3441,Z3441⟩⟩,⟨⟨Z621,(R (R (R Z4967 u36 36) u93 93) u100 100),Z621,Z621⟩,⟨(R u1 Z1666 1),Z5463,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z6144,Z2605,Z2605⟩,⟨Z3707,Z7149,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5105 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z5578 u93 93),Z1931,Z1931⟩,⟨(R Z2872 u117 117),Z6508,(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨Z3880,(R Z7512 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4200 u93 93),(R Z7588 u28 28),(R u1 Z11 1)⟩,⟨Z926,(R (R Z5140 u84 84) u109 109),Z926,Z926⟩,⟨(R u7 Z1986 7),(R Z5643 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6604,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R Z4748 u76 76),Z267,Z267⟩,⟨Z1183,(R Z5289 u109 109),Z1183,Z1183⟩,⟨Z2226,Z5736,Z2226,Z2226⟩,⟨Z3255,(R Z6802 u68 68),Z3255,Z3255⟩⟩,⟨⟨Z440,(R (R Z4882 u76 76) u109 109),Z440,Z440⟩,⟨Z1458,(R (R Z5386 u90 90) u117 117),Z1458,Z1458⟩,⟨Z2434,(R Z5869 u117 117),Z2434,Z2434⟩,⟨Z3522,(R (R Z6996 u28 28) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z696,Z5012,Z696,Z696⟩,⟨Z1744,(R Z5516 u93 93),Z1744,Z1744⟩,⟨Z2656,Z6244,Z2656,Z2656⟩,⟨Z3758,Z7220,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4352,Z7627,(R u65 Z27 65)⟩,⟨Z982,(R Z5192 u84 84),Z982,Z982⟩,⟨(R Z2052 u36 36),(R (R Z5665 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2962 121),Z6700,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,(R (R Z4793 u76 76) u90 90),Z297,Z297⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5325 u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2248,(R Z5783 u117 117),Z2248,Z2248⟩,⟨Z3339,(R (R Z6845 u28 28) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z499,(R (R (R Z4909 u36 36) u84 84) u100 100),Z499,Z499⟩,⟨Z1560,(R (R (R Z5419 u36 36) u93 93) u100 100),Z1560,Z1560⟩,⟨(R u80 Z2484 80),(R (R Z6012 u68 68) u104 104),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3579,(R Z7085 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z748 71),Z5045,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u36 36),(R Z5537 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6368,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,Z7261,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4420 u93 93),Z7727,(R u1 Z44 1)⟩,⟨Z1077,(R (R Z5210 u36 36) u100 100),Z1077,Z1077⟩,⟨Z2151,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z2151,Z2151⟩,⟨(R u57 Z3034 57),(R (R Z6738 u28 28) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,(R Z5343 u90 90),Z1359,Z1359⟩,⟨(R (R Z2292 u76 76) u100 100),Z5810,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3385,Z6887,Z3385,Z3385⟩⟩,⟨⟨Z550,(R Z4946 u90 90),Z550,Z550⟩,⟨(R Z1604 u87 87),Z5442,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2560,Z6080,Z2560,Z2560⟩,⟨Z3649,Z7124,Z3649,Z3649⟩⟩,⟨⟨Z811,(R (R (R Z5074 u84 84) u90 90) u93 93),Z811,Z811⟩,⟨Z1894,(R (R Z5561 u93 93) u109 109),Z1894,Z1894⟩,⟨Z2834,Z6448,Z2834,Z2834⟩,⟨Z3837,Z7325,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z153,Z4652,(R Z7824 u104 104),Z153⟩,⟨(R Z1123 u94 94),(R (R Z5235 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2188,(R (R (R Z5702 u36 36) u100 100) u117 117),Z2188,Z2188⟩,⟨(R u116 Z3105 116),(R Z6757 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z387,(R Z4853 u76 76),Z387,Z387⟩,⟨Z1389,(R Z5363 u90 90),Z1389,Z1389⟩,⟨Z2401,Z5838,Z2401,Z2401⟩,⟨Z3447,Z6906,Z3447,Z3447⟩⟩,⟨⟨(R Z647 u109 109),(R Z4972 u93 93),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1689 65),Z5476,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6168,Z2632,Z2632⟩,⟨Z3716,(R Z7163 u104 104),Z3716,Z3716⟩⟩,⟨⟨Z877,(R (R Z5110 u84 84) u93 93),Z877,Z877⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5582 u93 93) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2876 u87 87),Z6524,(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨Z3884,(R Z7522 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4264 u90 90),(R (R Z7592 u28 28) u104 104),(R u1 Z15 1)⟩,⟨Z941,(R (R (R Z5168 u84 84) u109 109) u117 117),Z941,Z941⟩,⟨(R u7 Z1993 7),(R Z5649 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z6632,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z271,(R (R (R Z4752 u76 76) u84 84) u90 90),Z271,Z271⟩,⟨Z1200,Z5311,Z1200,Z1200⟩,⟨Z2233,Z5752,Z2233,Z2233⟩,⟨(R Z3260 u128 128),(R Z6814 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z459,(R Z4888 u76 76),Z459,Z459⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5392 u90 90) u109 109),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2448 u109 109),(R Z5960 u68 68),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3546,Z7041,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),(R Z5017 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1757,Z1757⟩,⟨(R u116 Z2693 116),Z6260,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3763,Z7227,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4372 u93 93),(R Z7638 u104 104),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z5196 u36 36) u90 90) u100 100),Z1023,Z1023⟩,⟨Z2083,(R (R Z5669 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6718 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4797 u76 76) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),(R (R Z5329 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2255,(R Z5791 u109 109),Z2255,Z2255⟩,⟨Z3353,(R (R Z6858 u68 68) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z4923 u93 93),Z515,Z515⟩,⟨Z1569,(R (R Z5423 u93 93) u109 109),Z1569,Z1569⟩,⟨Z2507,Z6030,Z2507,Z2507⟩,⟨Z3611,Z7092,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z788 80),(R Z5053 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1808,(R Z5544 u93 93),Z1808,Z1808⟩,⟨(R u126 Z2809 126),Z6392,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3818,Z7272,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4500 u36 36) u100 100) u117 117),(R (R Z7743 u28 28) u104 104),(R u65 Z68 65)⟩,⟨(R u30 Z1087 30),Z5216,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2164,(R (R Z5687 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u121 Z3048 121),(R Z6742 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4837 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R Z5350 u90 90),Z1369,Z1369⟩,⟨Z2310,(R Z5818 u109 109),Z2310,Z2310⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z602,(R Z4950 u90 90),Z602,Z602⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5447 u36 36) u100 100),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6104,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,(R (R Z7132 u28 28) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5086 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u109 109),(R Z5567 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2848,Z6468,Z2848,Z2848⟩,⟨Z3860,Z7489,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4712 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1128 u94 94),(R (R (R Z5250 u36 36) u100 100) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2198,(R (R Z5706 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6765 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4863 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1393,(R Z5373 u90 90),Z1393,Z1393⟩,⟨Z2408,(R Z5843 u117 117),Z2408,Z2408⟩,⟨Z3498,Z6918,Z3498,Z3498⟩⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z5484 u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),Z6188,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3729,Z7175,Z3729,Z3729⟩⟩,⟨⟨Z885,(R (R Z5114 u84 84) u93 93),Z885,Z885⟩,⟨Z1960,(R (R Z5588 u36 36) u100 100),Z1960,Z1960⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6548 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4060 u90 90),Z7535,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4288 u90 90),Z7598,(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5183 u84 84) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2954 121),(R Z6656 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z289,(R (R Z4768 u76 76) u90 90),Z289,Z289⟩,⟨Z1207,(R Z5317 u90 90),Z1207,Z1207⟩,⟨Z2238,Z5768,Z2238,Z2238⟩,⟨Z3318,(R Z6825 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z484,(R Z4893 u76 76),Z484,Z484⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5401 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2452,(R Z5980 u68 68),Z2452,Z2452⟩,⟨Z3563,Z7045,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z725 7),(R Z5021 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6276 u104 104),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3780,Z7241,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R Z4388 u93 93),(R (R Z7692 u28 28) u104 104),Z35⟩,⟨Z1044,(R (R Z5200 u90 90) u109 109),Z1044,Z1044⟩,⟨(R u57 Z2095 57),(R (R Z5673 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6725 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4804 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R (R Z5333 u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2267 u36 36),Z5797,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3372,(R (R Z6869 u68 68) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z535,Z4931,Z535,Z535⟩,⟨Z1579,(R (R Z5427 u93 93) u117 117),Z1579,Z1579⟩,⟨(R u57 Z2521 57),Z6048,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3632,Z7100,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5059 u84 84) u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1816 u100 100),(R Z5548 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2816 126),(R Z6410 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3825,Z7287,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4608 u117 117),(R (R Z7759 u28 28) u104 104),(R Z87 u68 68)⟩,⟨Z1106,(R Z5225 u93 93),Z1106,Z1106⟩,⟨Z2173,(R (R Z5691 u36 36) u100 100),Z2173,Z2173⟩,⟨(R u121 Z3058 121),(R Z6747 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4841 u36 36) u76 76) u100 100) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R (R (R (R Z5355 u36 36) u90 90) u100 100) u109 109),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5825 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z6895,Z3425,Z3425⟩⟩,⟨⟨Z612,(R (R Z4954 u36 36) u100 100),Z612,Z612⟩,⟨(R u80 Z1649 80),(R (R Z5452 u36 36) u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2596,Z6124,Z2596,Z2596⟩,⟨Z3689,Z7141,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z849 65),(R Z5093 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5573 u93 93) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2856,Z6484,Z2856,Z2856⟩,⟨Z3864,Z7497,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4735 u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5256 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,(R Z5717 u109 109),Z2212,Z2212⟩,⟨(R u126 Z3205 126),(R Z6775 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4867 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5378 u90 90) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2415,(R Z5848 u117 117),Z2415,Z2415⟩,⟨Z3505,(R Z6961 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1704 65),Z5502,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2644 116),Z6204,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3737,Z7203,Z3737,Z3737⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5128 u36 36) u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1972 u104 104),(R (R Z5593 u36 36) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2908,(R Z6568 u28 28),Z2908,Z2908⟩,⟨(R (R Z4128 u84 84) u90 90),Z7561,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4180 u84 84),(R Z7578 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,(R Z5627 u109 109),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6588,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4745 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5284,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2223,(R Z5729 u109 109),Z2223,Z2223⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6799 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4875 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1450 30),(R Z5383 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2426,Z5866,Z2426,Z2426⟩,⟨Z3515,Z6989,Z3515,Z3515⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5000 u36 36) u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1735 u36 36),(R Z5511 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2649 116),Z6224,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3754,(R Z7217 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4304 u90 90),Z7620,(R u65 Z24 65)⟩,⟨Z971,(R (R Z5188 u84 84) u117 117),Z971,Z971⟩,⟨(R u71 Z2023 71),(R (R Z5662 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z6680 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z294,(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),Z294,Z294⟩,⟨Z1228,(R Z5322 u90 90),Z1228,Z1228⟩,⟨Z2243,(R Z5779 u117 117),Z2243,Z2243⟩,⟨Z3333,(R (R Z6842 u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),(R Z4904 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1553,(R (R Z5414 u90 90) u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6000 u68 68),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3574,Z7055,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z742 71),(R Z5035 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,(R Z5532 u93 93),Z1779,Z1779⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6356,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3787,(R (R Z7252 u28 28) u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4407 u93 93) u117 117),Z7720,(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5205 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),(R Z6734 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R (R (R Z5340 u36 36) u90 90) u100 100),Z1341,Z1341⟩,⟨(R Z2289 u100 100),Z5806,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3380,(R Z6882 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R Z544 u76 76),(R Z4942 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5435 u109 109),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2547 121),Z6068,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7108 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z808 80),(R Z5071 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1885,(R Z5558 u93 93),Z1885,Z1885⟩,⟨Z2827,(R Z6432 u104 104),Z2827,Z2827⟩,⟨Z3830,Z7309,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4640 u109 109),Z7814,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R Z5230 u93 93),Z1115,Z1115⟩,⟨Z2185,(R (R (R Z5698 u36 36) u100 100) u117 117),Z2185,Z2185⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6754 u28 28) u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4846 u36 36) u76 76) u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1384,(R (R (R Z5360 u36 36) u90 90) u100 100),Z1384,Z1384⟩,⟨(R u126 Z2393 126),(R (R Z5832 u109 109) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z6903,Z3443,Z3443⟩⟩,⟨⟨Z623,(R Z4969 u93 93),Z623,Z623⟩,⟨(R u1 Z1672 1),Z5464,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6148,Z2611,Z2611⟩,⟨Z3708,Z7155,Z3708,Z3708⟩⟩,⟨⟨Z859,(R (R (R Z5107 u84 84) u93 93) u109 109),Z859,Z859⟩,⟨Z1937,(R Z5579 u93 93),Z1937,Z1937⟩,⟨(R (R Z2873 u87 87) u117 117),Z6512,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨Z3881,Z7513,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4240 u117 117),(R Z7589 u28 28),(R u1 Z12 1)⟩,⟨Z935,(R Z5146 u84 84),Z935,Z935⟩,⟨(R u7 Z1987 7),Z5644,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z6612 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R Z4749 u76 76),Z268,Z268⟩,⟨Z1189,Z5293,Z1189,Z1189⟩,⟨Z2228,Z5738,Z2228,Z2228⟩,⟨Z3257,(R Z6805 u68 68),Z3257,Z3257⟩⟩,⟨⟨Z452,(R Z4883 u76 76),Z452,Z452⟩,⟨Z1461,(R Z5389 u90 90),Z1461,Z1461⟩,⟨Z2435,(R Z5871 u117 117),Z2435,Z2435⟩,⟨Z3524,(R Z6997 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z703 u94 94),(R Z5013 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R Z5520 u93 93),Z1746,Z1746⟩,⟨Z2658,Z6248,Z2658,Z2658⟩,⟨Z3759,(R Z7222 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4356 u117 117),Z7629,(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5193 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2053 u36 36),(R (R Z5666 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2963 121),Z6708,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,(R (R Z4794 u76 76) u90 90),Z298,Z298⟩,⟨(R Z1232 u87 87),(R Z5326 u90 90),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2249,(R Z5785 u117 117),Z2249,Z2249⟩,⟨Z3341,(R (R Z6847 u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z500,(R Z4915 u84 84),Z500,Z500⟩,⟨Z1564,(R Z5420 u93 93),Z1564,Z1564⟩,⟨(R u80 Z2487 80),(R Z6016 u68 68),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3608,Z7087,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z749 71),(R Z5047 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u36 36),(R (R Z5538 u93 93) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6376,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,Z7262,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4472 u36 36) u100 100),Z7729,(R u1 Z45 1)⟩,⟨(R u30 Z1078 30),Z5212,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5684 u36 36) u100 100) u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R Z6739 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4825 u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R (R Z5344 u90 90) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5813 u117 117),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3386,Z6888,Z3386,Z3386⟩⟩,⟨⟨Z555,(R Z4947 u90 90),Z555,Z555⟩,⟨(R (R Z1605 u87 87) u93 93),(R (R Z5443 u36 36) u100 100),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2570,(R Z6084 u104 104),Z2570,Z2570⟩,⟨Z3651,(R Z7128 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1895,Z1895⟩,⟨Z2836,Z6452,Z2836,Z2836⟩,⟨Z3854,(R Z7358 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z155,Z4700,(R Z7834 u104 104),Z155⟩,⟨(R Z1124 u94 94),Z5237,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2189,Z2189⟩,⟨(R u116 Z3106 116),(R Z6758 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4854 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z5364 u90 90),Z1390,Z1390⟩,⟨Z2402,(R Z5839 u117 117),Z2402,Z2402⟩,⟨Z3449,Z6909,Z3449,Z3449⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4973 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),Z5479,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,Z6172,Z2633,Z2633⟩,⟨Z3719,Z7167,Z3719,Z3719⟩⟩,⟨⟨Z879,(R (R (R Z5111 u84 84) u93 93) u117 117),Z879,Z879⟩,⟨Z1955,(R (R Z5583 u93 93) u117 117),Z1955,Z1955⟩,⟨(R (R Z2877 u87 87) u117 117),Z6532,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3885,(R (R Z7526 u28 28) u104 104),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4266 u36 36) u90 90) u100 100),(R Z7593 u28 28),(R u1 Z16 1)⟩,⟨Z942,(R (R Z5169 u84 84) u109 109),Z942,Z942⟩,⟨(R u7 Z1995 7),Z5651,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R Z6636 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z285,(R (R (R Z4754 u76 76) u84 84) u93 93),Z285,Z285⟩,⟨Z1203,(R (R Z5313 u90 90) u93 93),Z1203,Z1203⟩,⟨Z2234,Z5756,Z2234,Z2234⟩,⟨(R Z3261 u128 128),(R Z6817 u68 68),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z461,(R Z4889 u76 76),Z461,Z461⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2449 u109 109),(R Z5964 u68 68),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3547,Z7042,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),Z5018,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),Z1758,Z1758⟩,⟨(R u116 Z2694 116),Z6264,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3775,(R Z7228 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4374 u36 36) u93 93) u100 100),Z7639,(R u65 Z32 65)⟩,⟨Z1027,(R Z5197 u90 90),Z1027,Z1027⟩,⟨(R u57 Z2086 57),(R (R Z5670 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6719 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4798 u76 76) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),(R (R Z5330 u90 90) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R (R Z5792 u109 109) u117 117),Z2258,Z2258⟩,⟨Z3355,(R Z6859 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z517,Z4924,Z517,Z517⟩,⟨Z1574,(R Z5424 u93 93),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6032,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7096,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z794 80),Z5055,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1813 u100 100),(R Z5545 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2812 126),Z6400,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3821,(R Z7278 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4508 u36 36) u100 100),(R Z7744 u28 28),(R u65 Z69 65)⟩,⟨Z1088,Z5220,Z1088,Z1088⟩,⟨Z2166,(R (R Z5688 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u121 Z3055 121),(R (R Z6743 u68 68) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4838 u36 36) u76 76) u100 100),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1370,(R (R (R Z5352 u36 36) u90 90) u100 100),Z1370,Z1370⟩,⟨Z2313,(R (R Z5819 u109 109) u117 117),Z2313,Z2313⟩,⟨Z3415,Z6892,Z3415,Z3415⟩⟩,⟨⟨Z603,(R Z4951 u90 90),Z603,Z603⟩,⟨Z1637,(R (R Z5448 u36 36) u100 100),Z1637,Z1637⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6108,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3670,(R Z7133 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5088 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R (R Z5568 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2849,Z6472,Z2849,Z2849⟩,⟨Z3861,(R Z7491 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4716 u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1132 7),(R (R Z5251 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2200,(R (R Z5707 u36 36) u100 100),Z2200,Z2200⟩,⟨(R u126 Z3197 126),(R Z6766 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4864 u76 76) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1427,(R Z5375 u90 90),Z1427,Z1427⟩,⟨Z2411,Z5845,Z2411,Z2411⟩,⟨Z3500,Z6926,Z3500,Z3500⟩⟩,⟨⟨Z657,Z4989,Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5487 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2640 116),Z6192,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3732,Z7179,Z3732,Z3732⟩⟩,⟨⟨Z887,(R (R Z5119 u84 84) u109 109),Z887,Z887⟩,⟨Z1968,(R (R (R Z5590 u36 36) u100 100) u109 109),Z1968,Z1968⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6552 u28 28) u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4068 u93 93),Z7543,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4292 u90 90),Z7601,(R u65 Z20 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5184 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2018 71),(R (R Z5656 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6660,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z290,(R (R (R Z4772 u36 36) u76 76) u100 100),Z290,Z290⟩,⟨Z1208,(R Z5318 u90 90),Z1208,Z1208⟩,⟨Z2239,Z5771,Z2239,Z2239⟩,⟨Z3319,(R Z6828 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4894 u76 76) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5402 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2453 u109 109),(R Z5984 u68 68),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3564,Z7047,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5022,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6280,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3782,Z7244,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4390 u93 93) u109 109),(R Z7696 u28 28),(R u1 Z36 1)⟩,⟨Z1046,(R Z5201 u90 90),Z1046,Z1046⟩,⟨(R u121 Z2112 121),(R (R Z5674 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),(R (R Z6726 u68 68) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4807 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5334 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2269,(R Z5798 u117 117),Z2269,Z2269⟩,⟨Z3373,(R (R Z6874 u68 68) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z538,(R Z4937 u90 90),Z538,Z538⟩,⟨Z1585,(R Z5428 u93 93),Z1585,Z1585⟩,⟨(R u57 Z2522 57),Z6052,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3633,Z7101,Z3633,Z3633⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5061 u36 36) u84 84) u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1817,(R (R Z5551 u93 93) u109 109),Z1817,Z1817⟩,⟨(R u126 Z2818 126),(R Z6412 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3826,Z7289,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4619,(R (R Z7762 u28 28) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5226 u93 93),Z1108,Z1108⟩,⟨Z2175,(R (R Z5692 u36 36) u100 100),Z2175,Z2175⟩,⟨(R u121 Z3059 121),(R Z6750 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R (R (R Z5356 u36 36) u90 90) u100 100),Z1376,Z1376⟩,⟨(R u126 Z2386 126),(R Z5827 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,(R Z6896 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z615,Z4956,Z615,Z615⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5453 u36 36) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2598 116),Z6128,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3690,Z7146,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),(R Z5096 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z5574 u93 93),Z1924,Z1924⟩,⟨Z2857,Z6492,Z2857,Z2857⟩,⟨Z3866,Z7503,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4736 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5257 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,Z5719,Z2217,Z2217⟩,⟨(R u126 Z3207 126),(R Z6794 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4868 u76 76) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5379 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2417,Z5854,Z2417,Z2417⟩,⟨Z3506,Z6968,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4995 u36 36) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1706,(R Z5505 u117 117),Z1706,Z1706⟩,⟨(R u116 Z2645 116),Z6208,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3738,Z7204,Z3738,Z3738⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5130 u36 36) u84 84) u100 100) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1973 u104 104),(R (R (R Z5594 u36 36) u100 100) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u116 Z2911 116),Z6572,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z4131 u84 84),(R Z7568 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41933 ok41933)
