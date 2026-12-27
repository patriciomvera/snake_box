import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23514 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136347495497768) (lf 286725) (lf 286725)) (node (lf 11437512780695877238806) (lf 1116998268757737530) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 134701314785312) (lf 1843297) (lf 1843297)) (node (lf 3359091) (lf 8191246189211708604484) (lf 3359091) (lf 3359091))) (node (node (lf 112711552966797) (lf 7527136367765052981292) (lf 112711552966797) (lf 112711552966797)) (node (lf 15235342531) (lf 8855355995265201438784) (lf 15235342531) (lf 15235342531)) (node (lf 15906676941) (lf 828744803935240200) (lf 15906676941) (lf 15906676941)) (lf 9329000506)) (node (node (lf 119857170497674) (lf 105557948629044) (lf 119857170497674) (lf 119857170497674)) (node (lf 121509793849541) (lf 1026932873683042380) (lf 121509793849541) (lf 121509793849541)) (node (lf 25233924184) (lf 882782497342226444) (lf 25233924184) (lf 25233924184)) (lf 7084369465202851627036)) (node (node (lf 1324114369164140578) (lf 1080989262411497524) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 135804116066455) (lf 1103473177297993736) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 747687700647411744) (lf 3350935) (lf 3350935)) (lf 981870489130188828))) (node (node (node (lf 1597579) (lf 119853881704488) (lf 1597579) (lf 1597579)) (node (lf 136902151184567) (lf 112158642372666) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789603) (lf 1103489671851704356) (lf 15369789603) (lf 15369789603)) (lf 3383707)) (node (node (lf 1543675923) (lf 8265096202707324796972) (lf 1543675923) (lf 1543675923)) (node (lf 125908377182341) (lf 8855419045659984740416) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974509) (lf 6272631650169745866760) (lf 1974509) (lf 1974509)) (lf 1117010364392734806)) (node (node (lf 990878240020267148) (lf 123151745351732) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16107962512) (lf 1026937271729553492) (lf 16107962512) (lf 16107962512)) (node (lf 3162371) (lf 7969687075554907602964) (lf 3162371) (lf 3162371)) (lf 981870486714007580)) (node (node (lf 1342130966965354539) (lf 963870381587251254) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 66526426865737) (lf 1103463281961631756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391821) (lf 999907975236206624) (lf 3391821) (lf 3391821)) (lf 918828887084204072))) (node (node (node (lf 11074084997) (lf 864785690750517292) (lf 11074084997) (lf 11074084997)) (node (lf 434205) (lf 1080983764853276730) (lf 434205) (lf 434205)) (node (lf 15369543845) (lf 134703329247300) (lf 15369543845) (lf 15369543845)) (lf 126452897726504)) (node (node (lf 10537312389) (lf 1035922479409578028) (lf 10537312389) (lf 10537312389)) (node (lf 126457193447558) (lf 112158642372680) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023603) (lf 1071957875511640072) (lf 2023603) (lf 2023603)) (lf 85770363011100)) (node (node (lf 2617548835) (lf 112158642372660) (lf 2617548835) (lf 2617548835)) (node (lf 48933972369429) (lf 9150611998930776129622) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178765) (lf 7231817313704694988822) (lf 3178765) (lf 3178765)) (lf 8855301932278463594524)) (node (node (lf 129753983303820) (lf 1008906378532159542) (lf 129753983303820) (lf 129753983303820)) (node (lf 52232909840411) (lf 134702523645972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490139) (lf 7969876235535350530084) (lf 3490139) (lf 3490139)) (lf 123151745187880))) (node (node (node (lf 145140367032329) (lf 8412535047308448284716) (lf 145140367032329) (lf 145140367032329)) (node (lf 532513) (lf 8456585274) (lf 532513) (lf 532513)) (node (lf 16175128805) (lf 5460866824533992112136) (lf 16175128805) (lf 16175128805)) (lf 9329000500)) (node (node (lf 12416360585) (lf 1080963973643681844) (lf 12416360585) (lf 12416360585)) (node (lf 1486246157188956235) (lf 1117012562409111624) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8523800679) (lf 828743704692031500) (lf 8523800679) (lf 8523800679)) (lf 819740897712701468)) (node (node (lf 55528894308389) (lf 1117010363385823284) (lf 55528894308389) (lf 55528894308389)) (node (lf 1761367) (lf 1080987063388291168) (lf 1761367) (lf 1761367)) (node (lf 3195179) (lf 7305793441184017317910) (lf 3195179) (lf 3195179)) (lf 9150503880653881835548)) (node (node (lf 167133284139048) (lf 1008906380545622070) (lf 167133284139048) (lf 167133284139048)) (node (lf 15101304989) (lf 1103500666028621846) (lf 15101304989) (lf 15101304989)) (node (lf 3424615) (lf 891817192172601406) (lf 3424615) (lf 3424615)) (lf 131948912001064)))) (node (node (node (node (lf 1161964990027153412) (lf 1117004865827602472) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 101717107859607) (lf 117653516124218) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556769312) (lf 138001460477984) (lf 193520556769312) (lf 193520556769312)) (node (lf 3252619) (lf 8191264204709729747014) (lf 3252619) (lf 3252619))) (node (node (lf 7527046286980976582794) (lf 8412580083304722071596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 46734143692867) (lf 8265096213702441074752) (lf 46734143692867) (lf 46734143692867)) (node (lf 62129856929895) (lf 8191029983444245594120) (lf 62129856929895) (lf 62129856929895)) (lf 112159246352456)) (node (node (lf 2214830107) (lf 981890277923356724) (lf 2214830107) (lf 2214830107)) (node (lf 15906480325) (lf 8265105231896812109908) (lf 15906480325) (lf 15906480325)) (node (lf 1121531563521802424) (lf 828753600296828940) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7896026204447548293148)) (node (node (lf 1035923583015338118) (lf 1080990361923141684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076770979996205891734) (lf 138001058430984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227975) (lf 972867685371379744) (lf 3227975) (lf 3227975)) (lf 9150593952646429409308))) (node (node (node (lf 7158066364012550996100) (lf 1035951066443415592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228341803) (lf 1080980466318344250) (lf 4228341803) (lf 4228341803)) (node (lf 1876069) (lf 1103503965503078436) (lf 1876069) (lf 1876069)) (lf 3506559)) (node (node (lf 12013707411) (lf 8412679162496524402732) (lf 12013707411) (lf 12013707411)) (node (lf 1026937276495052932) (lf 8486511185782886891584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811091) (lf 7969732104954111623176) (lf 811091) (lf 811091)) (lf 1035953267681312868)) (node (node (lf 516129) (lf 131948912115764) (lf 516129) (lf 516129)) (node (lf 6107619411) (lf 1035944470984310868) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 891794094777696276) (lf 3260675) (lf 3260675)) (lf 85769020981276)) (node (node (lf 95669055742090) (lf 100062672142390) (lf 95669055742090) (lf 95669055742090)) (node (lf 123709622509781) (lf 134699569905676) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391829) (lf 7305658340891777351716) (lf 3391829) (lf 3391829)) (lf 1035922479140667432))) (node (node (node (lf 13221601413) (lf 963864884029063212) (lf 13221601413) (lf 13221601413)) (node (lf 69823350956091) (lf 1035951066443415610) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808365639) (lf 134705074077790) (lf 61029808365639) (lf 61029808365639)) (lf 94567328546860)) (node (node (lf 954848892909928580) (lf 1116987274044571692) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 40136939708425) (lf 116555346772040) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 7969876220142187741192) (lf 1859795) (lf 1859795)) (lf 7084324429206577840156)) (node (node (lf 11476967587) (lf 1026937269984591924) (lf 11476967587) (lf 11476967587)) (node (lf 12544182333624451366932) (lf 8412724223781565628506) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195157) (lf 6125057705276382412822) (lf 3195157) (lf 3195157)) (lf 954848888547246108)) (node (node (lf 12819226795) (lf 9150503894947532996662) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350171) (lf 1103500665894404116) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440993) (lf 882806693175001126) (lf 3440993) (lf 3440993)) (lf 136347495333928))) (node (node (node (lf 1400971) (lf 918828887084318764) (lf 1400971) (lf 1400971)) (node (lf 1581246) (lf 954868679756546112) (lf 1581246) (lf 1581246)) (node (lf 16108011748) (lf 7305541231908302716936) (lf 16108011748) (lf 16108011748)) (lf 9329164340)) (node (node (lf 101165137297544) (lf 4832313396) (lf 101165137297544) (lf 101165137297544)) (node (lf 112163810721930) (lf 123153758814280) (lf 112163810721930) (lf 112163810721930)) (node (lf 7986798647) (lf 7453151215494289850380) (lf 7986798647) (lf 7986798647)) (lf 918820090991247388)) (node (node (lf 125905692565637) (lf 1035947767908483124) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232641372183) (lf 125352782151780) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178801) (lf 8191246163922941165590) (lf 3178801) (lf 3178801)) (lf 8486457122796149047324)) (node (node (lf 3959873587) (lf 100064014712886) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 1103472078994309146) (lf 1826911) (lf 1826911)) (node (lf 3441003) (lf 1071964475802632260) (lf 3441003) (lf 3441003)) (lf 918839882200645672)))) (node (node (node (node (lf 1335429) (lf 1026937269984591912) (lf 1335429) (lf 1335429)) (node (lf 135802505322647) (lf 7114129466) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709958095064) (lf 138002265882656) (lf 123709958095064) (lf 123709958095064)) (lf 3449251)) (node (node (lf 1433745) (lf 9150449846254446313516) (lf 1433745) (lf 1433745)) (node (lf 55531042054213) (lf 9150539929242110165056) (lf 55531042054213) (lf 55531042054213)) (node (lf 1648379043718709350) (lf 747672307484590088) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 1026932874287022156)) (node (node (lf 2214830101) (lf 105560230330420) (lf 2214830101) (lf 2214830101)) (node (lf 8707854107422429315212) (lf 9150548947436481200212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 8191327223218675843084) (lf 2007277) (lf 2007277)) (lf 8486322014807327686684)) (node (node (lf 2751782949) (lf 136347495776308) (lf 2751782949) (lf 2751782949)) (node (lf 53332287348821) (lf 1103490769484300296) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408201) (lf 891806189405683744) (lf 3408201) (lf 3408201)) (lf 1080949679992946716))) (node (node (node (lf 4630585349) (lf 126450951569448) (lf 4630585349) (lf 4630585349)) (node (lf 532539) (lf 1008923970718318650) (lf 532539) (lf 532539)) (node (lf 1603336999258325028) (lf 1103489671985922086) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1008892087498440732)) (node (node (lf 14161207443) (lf 981879283881033772) (lf 14161207443) (lf 14161207443)) (node (lf 56630687899719) (lf 1026926276613275712) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023669) (lf 7453232278088559411208) (lf 2023669) (lf 2023669)) (lf 85765799608348)) (node (node (lf 778267) (lf 963882476215304244) (lf 778267) (lf 778267)) (node (lf 14295916691) (lf 1080980467258097748) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 7305658332095684329492) (lf 3514795) (lf 3514795)) (lf 864776895194464284)) (node (node (lf 3020251173) (lf 7896071254737473241142) (lf 3020251173) (lf 3020251173)) (node (lf 15101272279) (lf 1103490769752735756) (lf 15101272279) (lf 15101272279)) (node (lf 3539285) (lf 882806693040783396) (lf 3539285) (lf 3539285)) (lf 94566456066088))) (node (node (node (lf 1122439) (lf 1035922479140732972) (lf 1122439) (lf 1122439)) (node (lf 105565935550638) (lf 123153758814266) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400238163494748198) (lf 1103500669115629636) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9328721972)) (node (node (lf 118209782145171) (lf 918834384642424884) (lf 118209782145171) (lf 118209782145171)) (node (lf 1477220814650114056) (lf 981902372551442504) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2040053) (lf 8191327221019652587528) (lf 2040053) (lf 2040053)) (lf 8043555121041219354652)) (node (node (lf 12013854883) (lf 1117009263874179124) (lf 12013854883) (lf 12013854883)) (node (lf 121510599237829) (lf 119855224012890) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162407) (lf 828753600967917590) (lf 3162407) (lf 3162407)) (lf 85769021095964)) (node (node (lf 16040583343) (lf 954863183674900534) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956933029675162) (lf 1103472078725873686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375461) (lf 999900283486847014) (lf 3375461) (lf 3375461)) (lf 100064014286888))) (node (node (node (lf 1207006483456303108) (lf 1008900880973905964) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 5033730115) (lf 1080969471201968192) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 828743704423596040) (lf 61030076604459) (lf 61030076604459)) (lf 1116992772206690358)) (node (node (lf 118759605043336) (lf 119852807700532) (lf 118759605043336) (lf 118759605043336)) (node (lf 42336231399437) (lf 136347898544200) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 6051225687487578062860) (lf 16712130743) (lf 16712130743)) (lf 1008892084880834588)) (node (node (lf 125355399856260) (lf 119855223881780) (lf 125355399856260) (lf 125355399856260)) (node (lf 122610110881943) (lf 1130484879457419272) (lf 122610110881943) (lf 122610110881943)) (node (lf 3391797) (lf 891797393312579610) (lf 3391797) (lf 3391797)) (lf 8043744272225569259548)) (node (node (lf 12282388627) (lf 954868679756480570) (lf 12282388627) (lf 12282388627)) (node (lf 8523620447) (lf 138001058578458) (lf 8523620447) (lf 8523620447)) (node (lf 3285391) (lf 1071965575314260038) (lf 3285391) (lf 3285391)) (lf 1035933474257109032)))) (node (node (node (node (lf 1335431) (lf 116556688949288) (lf 1335431) (lf 1335431)) (node (lf 9076626847213796245654) (lf 954875276826345530) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806339) (lf 138004682096672) (lf 6778806339) (lf 6778806339)) (lf 3187075)) (node (node (lf 9731940489) (lf 1116987273641525292) (lf 9731940489) (lf 9731940489)) (node (lf 125908377182403) (lf 963875880487796800) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040902830) (lf 909801896485847048) (lf 16040902830) (lf 16040902830)) (lf 1117009264881107028)) (node (node (lf 121506572181645) (lf 112155286896692) (lf 121506572181645) (lf 121506572181645)) (node (lf 16175079569) (lf 1008922871877861460) (lf 16175079569) (lf 16175079569)) (node (lf 69826438225983) (lf 6125012668180596998164) (lf 69826438225983) (lf 69826438225983)) (lf 85766739279900)) (node (node (lf 1333088032240467976) (lf 136347898544180) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 66526963769431) (lf 1130522262853320712) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195211) (lf 891820483057057824) (lf 3195211) (lf 3195211)) (lf 94561490010152))) (node (node (node (lf 4630683653) (lf 136347495776296) (lf 4630683653) (lf 4630683653)) (node (lf 532533) (lf 1117010363385823290) (lf 532533) (lf 532533)) (node (lf 15369789605) (lf 1103500667370799146) (lf 15369789605) (lf 15369789605)) (lf 9328721960)) (node (node (lf 10182836931262867980292) (lf 9150593961442522431532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1468229559387750471) (lf 1116998268758081600) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 2007219) (lf 882806691161735176) (lf 2007219) (lf 2007219)) (lf 954848888546983964)) (node (node (lf 4362346525) (lf 1035940071326974004) (lf 4362346525) (lf 4362346525)) (node (lf 14698569923) (lf 981902373625217110) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529)) (lf 8265006121918684200988)) (node (node (lf 3020201997) (lf 864791191127326774) (lf 3020201997) (lf 3020201997)) (node (lf 16711885013) (lf 1130488178797658132) (lf 16711885013) (lf 16711885013)) (node (lf 3277145) (lf 1071957877390688292) (lf 3277145) (lf 3277145)) (lf 112155286732840))) (node (node (node (lf 1122313) (lf 94566456131628) (lf 1122313) (lf 1122313)) (node (lf 12819284142) (lf 125352782102586) (lf 12819284142) (lf 12819284142)) (node (lf 16040911015) (lf 1103503967784779846) (lf 16040911015) (lf 16040911015)) (lf 117657073008692)) (node (node (lf 14563860629) (lf 1008906378532012084) (lf 14563860629) (lf 14563860629)) (node (lf 1663051) (lf 1080981565829988424) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 666609712812425228) (lf 8523817079) (lf 8523817079)) (lf 774704904928591900)) (node (node (lf 8338730055520019054755) (lf 1026938369496236084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9003002018649834406036) (lf 1035951066711900256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326247) (lf 882806692101259286) (lf 3326247) (lf 3326247)) (lf 7896125283639350624284)) (node (node (lf 7583834153) (lf 963870384271835190) (lf 7583834153) (lf 7583834153)) (node (lf 14832853197) (lf 1130507970141470742) (lf 14832853197) (lf 14832853197)) (node (lf 3506533) (lf 8191246172719034187814) (lf 3506533) (lf 3506533)) (lf 119852807700520))) (node (node (node (lf 112711552868493) (lf 1080958476085575724) (lf 112711552868493) (lf 112711552868493)) (node (lf 14161584323) (lf 7896125303430559924288) (lf 14161584323) (lf 14161584323)) (node (lf 13355938164155175485482) (lf 5682272789415183171592) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 117657073008698)) (node (node (lf 120407060603027) (lf 7114014772) (lf 120407060603027) (lf 120407060603027)) (node (lf 13758980293) (lf 9150566957436944203852) (lf 13758980293) (lf 13758980293)) (node (lf 2039929) (lf 7969687071156861091852) (lf 2039929) (lf 2039929)) (lf 1080949679992504348)) (node (node (lf 30239321546787) (lf 1080987063388209204) (lf 30239321546787) (lf 30239321546787)) (node (lf 118211661586583) (lf 134699301470216) (lf 118211661586583) (lf 118211661586583)) (node (lf 3359031) (lf 882806692369694746) (lf 3359031) (lf 3359031)) (lf 963856090620674076)) (node (node (lf 1387137825643986964) (lf 1026926274868150330) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123160269373654) (lf 1130522264061280282) (lf 123160269373654) (lf 123160269373654)) (node (lf 3408241) (lf 7969876249829001691198) (lf 3408241) (lf 3408241)) (lf 116553870278696))))) (node (node (node (node (node (lf 548869) (lf 954875276826345512) (lf 548869) (lf 548869)) (node (lf 101717107957927) (lf 105561572507706) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690018337) (lf 137999849668640) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391859) (lf 7969903274725300846660) (lf 3391859) (lf 3391859))) (node (node (lf 6346382602072256233604) (lf 7896071249239915102252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15235375299) (lf 9150503900445091135552) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 7231799291609604079624) (lf 15906676909) (lf 15906676909)) (lf 136348770959418)) (node (node (lf 1286173) (lf 918839882200645684) (lf 1286173) (lf 1286173)) (node (lf 130305886871749) (lf 9150621000632472748108) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130777) (lf 891789696731185164) (lf 16712130777) (lf 16712130777)) (lf 819740898920677404)) (node (node (lf 127005338427555) (lf 1117018059967332404) (lf 127005338427555) (lf 127005338427555)) (node (lf 9076798002144061571270) (lf 1130494775062216712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 101166075904032) (lf 3547567) (lf 3547567)) (lf 8412724189696705167388))) (node (node (node (lf 1335443) (lf 1117012562409111592) (lf 1335443) (lf 1335443)) (node (lf 16711622839) (lf 963886874261880890) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 1103490771363348516) (lf 15504007363) (lf 15504007363)) (lf 3408255)) (node (node (lf 1812111379) (lf 8486457131592242069548) (lf 1812111379) (lf 1812111379)) (node (lf 1026937276964839618) (lf 9150566950839874437184) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 974947) (lf 828752500516749320) (lf 974947) (lf 974947)) (lf 1026943869403299936)) (node (node (lf 120956816359564) (lf 125351037042740) (lf 120956816359564) (lf 120956816359564)) (node (lf 1728595) (lf 1035944469642133588) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 738671705165398036) (lf 3187075) (lf 3187075)) (lf 1008892084880883740)) (node (node (lf 1342130966965346338) (lf 1008906378532044854) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 66526963769417) (lf 1130484879725854732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457357) (lf 999917870841004064) (lf 3457357) (lf 3457357)) (lf 954857684640038952))) (node (node (node (lf 13221568645) (lf 94562832252972) (lf 13221568645) (lf 13221568645)) (node (lf 368669) (lf 1117012562409111610) (lf 368669) (lf 368669)) (node (lf 130307497435301) (lf 134703463465030) (lf 130307497435301) (lf 130307497435301)) (lf 9329000488)) (node (node (lf 14295474325) (lf 8855473077860397006892) (lf 14295474325) (lf 14295474325)) (node (lf 126458200121478) (lf 963886874261880904) (lf 126458200121478) (lf 126458200121478)) (node (lf 2056419) (lf 7231979435594699227144) (lf 2056419) (lf 2056419)) (lf 774704901304713244)) (node (node (lf 2885984291) (lf 963886874261880884) (lf 2885984291) (lf 2885984291)) (node (lf 48933972254741) (lf 1026938371241181270) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 7305604289999667413014) (lf 3195149) (lf 3195149)) (lf 9150449837458353291292)) (node (node (lf 1062944631225090188) (lf 1116992771199664182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224275530) (lf 138001058529300) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 8191246171619522560036) (lf 3318163) (lf 3318163)) (lf 125351036878888))) (node (node (node (lf 79174032212100) (lf 819749698637578284) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953567416) (lf 1117024657037197370) (lf 12953567416) (lf 12953567416)) (node (lf 16711999717) (lf 5682227753418909384712) (lf 16711999717) (lf 16711999717)) (lf 131950724382772)) (node (node (lf 14563844233) (lf 1116992771199516724) (lf 14563844233) (lf 14563844233)) (node (lf 1486246157188948034) (lf 119855223881800) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 8523800663) (lf 7010429357724455305228) (lf 8523800663) (lf 8523800663)) (lf 85765799706652)) (node (node (lf 55528894341157) (lf 117656200593460) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232775721031) (lf 1117015860944126048) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244331) (lf 7969876227838769135638) (lf 3244331) (lf 3244331)) (lf 918820094346887196)) (node (node (lf 1466419) (lf 1026920777712959542) (lf 1466419) (lf 1466419)) (node (lf 14832804045) (lf 1103503964563554326) (lf 14832804045) (lf 14832804045)) (node (lf 3457383) (lf 1071961177267748926) (lf 3457383) (lf 3457383)) (lf 136347495383080)))) (node (node (node (node (lf 1106053) (lf 963886874261880872) (lf 1106053) (lf 1106053)) (node (lf 135802102669479) (lf 119852807815226) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321437) (lf 134703328296992) (lf 15101321437) (lf 15101321437)) (node (lf 3375481) (lf 8191327255104513048646) (lf 3375481) (lf 3375481))) (node (node (lf 7527046286980775231620) (lf 8486367059599694495788) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55531042021443) (lf 8412670166292385923136) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826572574827) (lf 693629111553441800) (lf 69826572574827) (lf 69826572574827)) (lf 125353386082376)) (node (node (lf 15944730714125) (lf 1008911876090232884) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931085) (lf 8412679184486756958292) (lf 13758931085) (lf 13758931085)) (node (lf 2056411) (lf 828755799320117260) (lf 2056411) (lf 2056411)) (lf 8043600157037493141532)) (node (node (lf 1035927981061849222) (lf 1117019159478976564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798002144061472918) (lf 1130507969201946632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260743) (lf 101166210138144) (lf 3260743) (lf 3260743)) (lf 1008892086894460956))) (node (node (node (lf 872488965) (lf 123152416636968) (lf 872488965) (lf 872488965)) (node (lf 4228341787) (lf 1117009263874179130) (lf 4228341787) (lf 4228341787)) (node (lf 55531981545509) (lf 1130496976098770982) (lf 55531981545509) (lf 55531981545509)) (lf 3539327)) (node (node (lf 14161191059) (lf 963864885371519020) (lf 14161191059) (lf 14161191059)) (node (lf 8412670172895966150788) (lf 8855446067257749012544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811059) (lf 8191093033839028895752) (lf 811059) (lf 811059)) (lf 1117019160485757030)) (node (node (lf 778273) (lf 136347495497780) (lf 778273) (lf 778273)) (node (lf 14430150867) (lf 1080980466318524500) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 972858889278324756) (lf 3318163) (lf 3318163)) (lf 1080949679992553500)) (node (node (lf 94569476931722) (lf 1116992771199549494) (lf 94569476931722) (lf 94569476931722)) (node (lf 136903762043093) (lf 137998104789004) (lf 136903762043093) (lf 136903762043093)) (node (lf 3424597) (lf 7969741127546529169444) (lf 3424597) (lf 3424597)) (lf 94565113888808))) (node (node (node (lf 11074183301) (lf 981879282806980652) (lf 11074183301) (lf 11074183301)) (node (lf 69823350956087) (lf 123152416636986) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 1103500668712976446) (lf 61029808136231) (lf 61029808136231)) (lf 94567328596012)) (node (node (lf 1237015) (lf 100059450884148) (lf 1237015) (lf 1237015)) (node (lf 48933166964745) (lf 1080980466318344264) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859763) (lf 8191237149027105013768) (lf 1859763) (lf 1859763)) (lf 774704902646890524)) (node (node (lf 12013838499) (lf 1035944469373550644) (lf 12013838499) (lf 12013838499)) (node (lf 1531270608053633044) (lf 1008926170412744794) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 828752501456273430) (lf 3227925) (lf 3227925)) (lf 981870486714122268)) (node (node (lf 16040452267) (lf 918834387998048310) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 1130488178931875862) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473761) (lf 891813892429758502) (lf 3473761) (lf 3473761)) (lf 8456142888))) (node (node (node (lf 1663115) (lf 954857684640153644) (lf 1663115) (lf 1663115)) (node (lf 1581240) (lf 963875879145504832) (lf 1581240) (lf 1581240)) (node (lf 16644882660) (lf 5534689829625983565832) (lf 16644882660) (lf 16644882660)) (lf 100064886734902)) (node (node (lf 118757323341960) (lf 112155286782004) (lf 118757323341960) (lf 118757323341960)) (node (lf 119860459298954) (lf 1117018059967332424) (lf 119860459298954) (lf 119860459298954)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575)) (lf 954848888547082268)) (node (node (lf 94569074278532) (lf 119853881704500) (lf 94569074278532) (lf 94569074278532)) (node (lf 103367511432038939215151174) (lf 136347898544234) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211569) (lf 738675003700281370) (lf 3211569) (lf 3211569)) (lf 8855392004271011168284)) (node (node (lf 3691405347) (lf 1116992771602710582) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034775) (lf 1130493676758532122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457387) (lf 909835988728627270) (lf 3457387) (lf 3457387)) (lf 954868679756480552)))) (node (node (node (node (lf 1597573) (lf 1035944469373550632) (lf 1597573) (lf 1597573)) (node (lf 7010591510958326464662) (lf 131948912115770) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 134704670638112) (lf 1859683) (lf 1859683)) (lf 3473785)) (node (node (lf 1433739) (lf 864785694911365164) (lf 1433739) (lf 1433739)) (node (lf 55531042086981) (lf 954868682575216704) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957436235950) (lf 101164196823048) (lf 131957436235950) (lf 131957436235950)) (lf 1008922873824018516)) (node (node (lf 2214830093) (lf 1080969471201902644) (lf 2214830093) (lf 2214830093)) (node (lf 16175079629) (lf 963886876946251860) (lf 16175079629) (lf 16175079629)) (node (lf 2007261) (lf 7231799298206673846292) (lf 2007261) (lf 2007261)) (lf 819740901202378780)) (node (node (lf 22542605918217) (lf 8456585268) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106603593) (lf 1130512367248523272) (lf 48934106603593) (lf 48934106603593)) (node (lf 3457353) (lf 104465953177632) (lf 3457353) (lf 3457353)) (lf 1116978477548781596))) (node (node (node (lf 1409392645) (lf 1080990361923141672) (lf 1409392645) (lf 1409392645)) (node (lf 483381) (lf 1035945568885194810) (lf 483381) (lf 483381)) (node (lf 1603336999258325028) (lf 1130514568285077542) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1116978478555529244)) (node (node (lf 14161240211) (lf 9150566939844758159404) (lf 14161240211) (lf 14161240211)) (node (lf 1468220762355195970) (lf 8855473088855513284672) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2056437) (lf 7969741112153366380552) (lf 2056437) (lf 2056437)) (lf 864776894657396764)) (node (node (lf 516119) (lf 981896874993221684) (lf 516119) (lf 516119)) (node (lf 14698602707) (lf 1117009264277127252) (lf 14698602707) (lf 14698602707)) (node (lf 3547567) (lf 882806691967041556) (lf 3547567) (lf 3547567)) (lf 7527136358968959959068)) (node (node (lf 368683) (lf 8265006136212335362102) (lf 368683) (lf 368683)) (node (lf 16711885015) (lf 1103492968776024076) (lf 16711885015) (lf 16711885015)) (node (lf 3359063) (lf 891813892295540772) (lf 3359063) (lf 3359063)) (lf 3892740136))) (node (node (node (lf 1237127) (lf 94565113954348) (lf 1237127) (lf 1237127)) (node (lf 12886466742) (lf 1035953265466703930) (lf 12886466742) (lf 12886466742)) (node (lf 15504007367) (lf 1103503967650562116) (lf 15504007367) (lf 15504007367)) (lf 112159514787892)) (node (node (lf 963870385950048390) (lf 954863182198259764) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12101460469257547055112) (lf 1008923970718318664) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007269) (lf 8781623031379431981064) (lf 2007269) (lf 2007269)) (lf 8264916049926136627228)) (node (node (lf 15235080355) (lf 116556688949300) (lf 15235080355) (lf 15235080355)) (node (lf 119311307415701) (lf 1117012562812010586) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559)) (lf 1116978477548503068)) (node (node (lf 4362444841) (lf 9150539923744552026166) (lf 4362444841) (lf 4362444841)) (node (lf 9224362949183415074970) (lf 1130494776001740822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391845) (lf 1071957877524906022) (lf 3391845) (lf 3391845)) (lf 105557411708968))) (node (node (node (lf 1207006484530044932) (lf 1026915279751823404) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 5033746499) (lf 1116998268757803072) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 7231790284410349322248) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060286522)) (node (node (lf 1269787) (lf 123151745237044) (lf 1269787) (lf 1269787)) (node (lf 182524098199620) (lf 8265096220299510841420) (lf 182524098199620) (lf 182524098199620)) (node (lf 16577781975) (lf 828747003226963980) (lf 16577781975) (lf 16577781975)) (lf 1026906483658752028)) (node (node (lf 1026915284114751620) (lf 1026943867054456884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311441649815) (lf 1103464381204840456) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473717) (lf 972862187813208090) (lf 3473717) (lf 3473717)) (lf 8265105201110486532124)) (node (node (lf 100067571941522) (lf 963875879145439290) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825364451415) (lf 1130507970409906202) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309935) (lf 999917876880851032) (lf 3309935) (lf 3309935)) (lf 105560230330408)))) (node (node (node (node (lf 1597575) (lf 1008923970718318632) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651826838) (lf 1008918473160097850) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 1103473179177041956) (lf 7181492323) (lf 7181492323)) (lf 3219847)) (node (node (lf 1187981) (lf 8265060173910305767468) (lf 1187981) (lf 1187981)) (node (lf 125908377247941) (lf 9150548936441364922432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974385) (lf 972852292208558088) (lf 1974385) (lf 1974385)) (lf 1008923973335646294)) (node (node (lf 86321998758028) (lf 116553870278708) (lf 86321998758028) (lf 86321998758028)) (node (lf 16107962572) (lf 9150593983432754987092) (lf 16107962572) (lf 16107962572)) (node (lf 1720444884563640414) (lf 828747003763834900) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 918820090991296540)) (node (node (lf 1400875) (lf 864791188308705334) (lf 1400875) (lf 1400875)) (node (lf 66526426882121) (lf 1103503963624030216) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244363) (lf 972885277557686304) (lf 3244363) (lf 3244363)) (lf 94561892663336))) (node (node (node (lf 4630814725) (lf 131949851967528) (lf 4630814725) (lf 4630814725)) (node (lf 532525) (lf 117656200593466) (lf 532525) (lf 532525)) (node (lf 125909316706469) (lf 1130525563669954602) (lf 125909316706469) (lf 125909316706469)) (lf 116557292929064)) (node (node (lf 10182981046450943836164) (lf 8486529189186280128556) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1468229559387742274) (lf 105561572851776) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2056439) (lf 891813890416492552) (lf 2056439) (lf 2056439)) (lf 981870486713860124)) (node (node (lf 6509830173) (lf 112157300195380) (lf 6509830173) (lf 6509830173)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 7969876226739257507860) (lf 3227913) (lf 3227913)) (lf 8412580074508629049372)) (node (node (lf 95119232770189) (lf 8855301946572114755638) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711950553) (lf 137998641659924) (lf 16711950553) (lf 16711950553)) (node (lf 3359067) (lf 7305766427282834440228) (lf 3359067) (lf 3359067)) (lf 116553870114856))) (node (node (node (lf 145138219294724) (lf 819749694074175532) (lf 145138219294724) (lf 145138219294724)) (node (lf 1581121) (lf 1117019159478976570) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1103500669518282826) (lf 16577781959) (lf 16577781959)) (lf 119856096297012)) (node (node (lf 12416376969) (lf 1026920777309929524) (lf 12416376969) (lf 12416376969)) (node (lf 58829979623499) (lf 1117010363385823304) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495)) (lf 8855211860285916020764)) (node (node (lf 1351717) (lf 1035945568885194804) (lf 1351717) (lf 1351717)) (node (lf 9002984002601856041108) (lf 8855473106447699329120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3457321) (lf 891813891356016662) (lf 3457321) (lf 3457321)) (lf 8043699236229295472668)) (node (node (lf 167130062749736) (lf 8412724203990356328502) (lf 167130062749736) (lf 167130062749736)) (node (lf 14832853149) (lf 1103489670912180246) (lf 14832853149) (lf 14832853149)) (node (lf 3539301) (lf 8191327237512327004198) (lf 3539301) (lf 3539301)) (lf 123151745237032))) (node (node (node (lf 95118293049477) (lf 1116987273641410604) (lf 95118293049477) (lf 95118293049477)) (node (lf 15235326147) (lf 8265060184905422045248) (lf 15235326147) (lf 15235326147)) (node (lf 16175177957) (lf 675614713043927048) (lf 16175177957) (lf 16175177957)) (lf 119856096297018)) (node (node (lf 85772310036618) (lf 131948912001076) (lf 85772310036618) (lf 85772310036618)) (node (lf 14832738507) (lf 8412724216084984234060) (lf 14832738507) (lf 14832738507)) (node (lf 206716307161176) (lf 738667307118886924) (lf 206716307161176) (lf 206716307161176)) (lf 1116978477548339228)) (node (node (lf 56628540153895) (lf 1117015860944044084) (lf 56628540153895) (lf 56628540153895)) (node (lf 135804653068487) (lf 137997836353544) (lf 135804653068487) (lf 135804653068487)) (node (lf 3424567) (lf 891813891624452122) (lf 3424567) (lf 3424567)) (lf 8265123215508996046876)) (node (node (lf 1499191) (lf 1035933474257109050) (lf 1499191) (lf 1499191)) (node (lf 15034212570) (lf 1130525562596212762) (lf 15034212570) (lf 15034212570)) (node (lf 3441009) (lf 7969885257028256448574) (lf 3441009) (lf 3441009)) (lf 125351037042728))))) (node (node (node (node (node (lf 286739) (lf 1026932871938015272) (lf 286739) (lf 286739)) (node (lf 105015777091751) (lf 112155286896698) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556818520) (lf 138000118136864) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424627) (lf 8191327254005001420868) (lf 3424627) (lf 3424627))) (node (node (lf 7526974222789667537028) (lf 8043645201829859950636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8338874188302428700867) (lf 918839885556187200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 7305586267904576503816) (lf 15906480301) (lf 15906480301)) (lf 9329164346)) (node (node (lf 18143888236565) (lf 954868679756480564) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713566560397) (lf 1117004865827848268) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130745) (lf 972854491231813644) (lf 16712130745) (lf 16712130745)) (lf 7527091322972686172188)) (node (node (lf 127005875298467) (lf 125352782102580) (lf 127005875298467) (lf 127005875298467)) (node (lf 8191327264458147414166) (lf 1130496974085505032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162439) (lf 882795691481792544) (lf 3162439) (lf 3162439)) (lf 8486511165991677591580))) (node (node (node (lf 1597587) (lf 119855223881768) (lf 1597587) (lf 1597587)) (node (lf 16711688377) (lf 1008922871206674490) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 1103492970386636836) (lf 15504007331) (lf 15504007331)) (lf 3441023)) (node (node (lf 10134659219) (lf 9150539918246993887276) (lf 10134659219) (lf 10134659219)) (node (lf 954875284410613892) (lf 981890280339488832) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974931) (lf 7231862342004387381256) (lf 974931) (lf 974931)) (lf 1035951068658057312)) (node (node (lf 270363) (lf 126450682888244) (lf 270363) (lf 270363)) (node (lf 5839167571) (lf 8855473099850629562452) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 101165002129428) (lf 3195139) (lf 3195139)) (lf 1026906483658801180)) (node (node (lf 96218878664867) (lf 1026920777309962294) (lf 96218878664867) (lf 96218878664867)) (node (lf 12691792317210438565960) (lf 1103464381473275916) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3490125) (lf 828753601907441700) (lf 3490125) (lf 3490125)) (lf 1008900880973791272))) (node (node (node (lf 10000375941) (lf 918828887084269612) (lf 10000375941) (lf 10000375941)) (node (lf 1564735) (lf 119855223881786) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 134704671424600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136348502523944)) (node (node (lf 14295408773) (lf 1035922480751755308) (lf 14295408773) (lf 14295408773)) (node (lf 1035945575395639430) (lf 1008922871206674504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056403) (lf 7305766411889671651336) (lf 2056403) (lf 2056403)) (lf 6715389547731715719196)) (node (node (lf 2886000675) (lf 981901273039798324) (lf 2886000675) (lf 2886000675)) (node (lf 1531272257522516036) (lf 1117010363385987158) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244301) (lf 882787994900365334) (lf 3244301) (lf 3244301)) (lf 864776898818342940)) (node (node (lf 129753983254668) (lf 100064014434358) (lf 129753983254668) (lf 129753983254668)) (node (lf 1558297154224275482) (lf 1103489670777962516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375457) (lf 828755801064947750) (lf 3375457) (lf 3375457)) (lf 7113965608))) (node (node (node (lf 1155211) (lf 864785690750566444) (lf 1155211) (lf 1155211)) (node (lf 12953567416) (lf 136347898544186) (lf 12953567416) (lf 12953567416)) (node (lf 16712081639) (lf 630578716770140168) (lf 16712081639) (lf 16712081639)) (lf 136348502523956)) (node (node (lf 14564139157) (lf 100064014286900) (lf 14564139157) (lf 14564139157)) (node (lf 120410282221763) (lf 123152416637000) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800631) (lf 7231790286609372577804) (lf 8523800631) (lf 8523800631)) (lf 864776894657495068)) (node (node (lf 88253503491431971867082756) (lf 1008926169741606964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 52232775720983) (lf 1080987064327864416) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309867) (lf 8191237156723686408214) (lf 3309867) (lf 3309867)) (lf 7896161312436369653788)) (node (node (lf 3691421747) (lf 1026920779055136822) (lf 3691421747) (lf 3691421747)) (node (lf 14832803997) (lf 1130534358420930582) (lf 14832803997) (lf 14832803997)) (node (lf 3539303) (lf 909834889216999492) (lf 3539303) (lf 3539303)) (lf 8456192040)))) (node (node (node (node (lf 1138821) (lf 981901273039798312) (lf 1138821) (lf 1138821)) (node (lf 105015642841239) (lf 123151745351738) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321433) (lf 134703462531104) (lf 15101321433) (lf 15101321433)) (lf 3408249)) (node (node (lf 1187979) (lf 864785693569187884) (lf 1187979) (lf 1187979)) (node (lf 46734412161093) (lf 954868681233039424) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574823) (lf 828747002958528520) (lf 69826572574823) (lf 69826572574823)) (lf 126452897726536)) (node (node (lf 1946378261) (lf 1026926274868150324) (lf 1946378261) (lf 1946378261)) (node (lf 14832738445) (lf 963886875604074580) (lf 14832738445) (lf 14832738445)) (node (lf 2056429) (lf 882806691430170636) (lf 2056429) (lf 2056429)) (lf 8264961085922410414108)) (node (node (lf 1035927981531652230) (lf 126452293746740) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9076798001593970114710) (lf 1103489669972656136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293511) (lf 882796790993436704) (lf 3293511) (lf 3293511)) (lf 1026906485403975708))) (node (node (node (lf 1409359877) (lf 1117018059967332392) (lf 1409359877) (lf 1409359877)) (node (lf 3959775259) (lf 116556688949306) (lf 3959775259) (lf 3959775259)) (node (lf 195719848542276) (lf 134702523793446) (lf 195719848542276) (lf 195719848542276)) (lf 85771235524636)) (node (node (lf 10403111059) (lf 8265123224305089069100) (lf 10403111059) (lf 10403111059)) (node (lf 1026937276964839556) (lf 9150593972437638709312) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987)) (lf 774704900767809564)) (node (node (lf 221207) (lf 8456306740) (lf 221207) (lf 221207)) (node (lf 14698586323) (lf 1117009263874359380) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 999880487445200916) (lf 3449251) (lf 3449251)) (lf 1116978477548388380)) (node (node (lf 95668988559498) (lf 864791188845625398) (lf 95668988559498) (lf 95668988559498)) (node (lf 14564384981) (lf 134702523580428) (lf 14564384981) (lf 14564384981)) (node (lf 3473749) (lf 828755800930730020) (lf 3473749) (lf 3473749)) (lf 1080958476085461032))) (node (node (node (lf 13221666949) (lf 1008900880973856812) (lf 13221666949) (lf 13221666949)) (node (lf 69823216705591) (lf 1080987063388209210) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219142) (lf 1130525565012131902) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9328607284)) (node (node (lf 14429642899) (lf 864791188308672564) (lf 14429642899) (lf 14429642899)) (node (lf 48933166948361) (lf 1117009263874179144) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 7969885227341442498568) (lf 1728691) (lf 1728691)) (lf 7527046286976412385308)) (node (node (lf 15235063971) (lf 116555346772020) (lf 15235063971) (lf 15235063971)) (node (lf 1531272257522401300) (lf 9150593986731289870426) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277077) (lf 7231862349700968775702) (lf 3277077) (lf 3277077)) (lf 1008892084880998428)) (node (node (lf 12819226791) (lf 8265096208204882935862) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 134700240994326) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490145) (lf 909828290939273254) (lf 3490145) (lf 3490145)) (lf 100059450884136))) (node (node (node (lf 1155085) (lf 963864884029112364) (lf 1155085) (lf 1155085)) (node (lf 1597507) (lf 1008911876090298432) (lf 1597507) (lf 1597507)) (node (lf 16644964582) (lf 5682263782215928414216) (lf 16644964582) (lf 16644964582)) (lf 100064618414134)) (node (node (lf 118759605059732) (lf 116553870164020) (lf 118759605059732) (lf 118759605059732)) (node (lf 119860392116362) (lf 136347495776328) (lf 119860392116362) (lf 119860392116362)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791)) (lf 963856087936040988)) (node (node (lf 125355869642914) (lf 1080983764853276724) (lf 125355869642914) (lf 125355869642914)) (node (lf 103367511432038939215151126) (lf 1130480481410842632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244337) (lf 101165404782618) (lf 3244337) (lf 3244337)) (lf 9150539909450900865052)) (node (node (lf 3691405331) (lf 105557948629050) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701915) (lf 1130494776270176282) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506539) (lf 972886383511928902) (lf 3506539) (lf 3506539)) (lf 963875879145439272)))) (node (node (node (node (lf 1138823) (lf 116555346772008) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651925158) (lf 136347495497786) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 134705073340448) (lf 6913040483) (lf 6913040483)) (lf 3506553)) (node (node (lf 1433735) (lf 954857684640268332) (lf 1433735) (lf 1433735)) (node (lf 117111747289283) (lf 8265105220901695832128) (lf 117111747289283) (lf 117111747289283)) (node (lf 16108085422) (lf 882780298318970888) (lf 16108085422) (lf 16108085422)) (lf 1026937272333533268)) (node (node (lf 1946329101) (lf 1116998268757737524) (lf 1946329101) (lf 1946329101)) (node (lf 15101173905) (lf 9150566961834990714964) (lf 15101173905) (lf 15101173905)) (node (lf 1941725) (lf 8191029990041315360788) (lf 1941725) (lf 1941725)) (lf 819740902544556060)) (node (node (lf 2751782921) (lf 1117024657037197364) (lf 2751782921) (lf 2751782921)) (node (lf 66526426882133) (lf 1130514566271811592) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490121) (lf 107764488110112) (lf 3490121) (lf 3490121)) (lf 85770363551772))) (node (node (node (lf 2483134469) (lf 126452293746728) (lf 2483134469) (lf 2483134469)) (node (lf 483373) (lf 117654858416186) (lf 483373) (lf 483373)) (node (lf 195719848296484) (lf 1103500667102363686) (lf 195719848296484) (lf 195719848296484)) (lf 94567060045864)) (node (node (lf 1220629) (lf 981879285223211052) (lf 1220629) (lf 1220629)) (node (lf 1468229558448218178) (lf 9150620994035402981440) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 2007267) (lf 828755799051681800) (lf 2007267) (lf 2007267)) (lf 85766739132444)) (node (node (lf 778263) (lf 1008918473160097844) (lf 778263) (lf 778263)) (node (lf 14430134467) (lf 8412697199984778100822) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 891813891221798932) (lf 3383707) (lf 3383707)) (lf 7822284264148849655836)) (node (node (lf 3020251149) (lf 8412580088802280210486) (lf 3020251149) (lf 3020251149)) (node (lf 136904298930389) (lf 1103500665357533196) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408215) (lf 972878685588357156) (lf 3408215) (lf 3408215)) (lf 105557411659816))) (node (node (node (lf 1368199) (lf 1080958476085526572) (lf 1368199) (lf 1368199)) (node (lf 12886466734) (lf 125351439925306) (lf 12886466734) (lf 12886466734)) (node (lf 15504007335) (lf 1103512763743715396) (lf 15504007335) (lf 15504007335)) (lf 116557561364532)) (node (node (lf 10134659209) (lf 963870381587218484) (lf 10134659209) (lf 10134659209)) (node (lf 1477229061188665352) (lf 1026938369496236104) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2007253) (lf 5534689831825006821388) (lf 2007253) (lf 2007253)) (lf 8412490002516081475612)) (node (node (lf 12013887651) (lf 981902372551442484) (lf 12013887651) (lf 12013887651)) (node (lf 121510330671253) (lf 9150612004428334268512) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227943) (lf 8191102048734865047574) (lf 3227943) (lf 3227943)) (lf 85770363273244)) (node (node (lf 7583670313) (lf 954863185017077814) (lf 7583670313) (lf 7583670313)) (node (lf 15101305051) (lf 1130496975025029142) (lf 15101305051) (lf 15101305051)) (node (lf 3424613) (lf 7969876236634862157862) (lf 3424613) (lf 3424613)) (lf 4832313384))) (node (node (node (lf 95118293082253) (lf 1035922479140782124) (lf 95118293082253) (lf 95118293082253)) (node (lf 13356277955) (lf 105561572573248) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098538) (lf 7305577260705321746440) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 112159514787898)) (node (node (lf 50031738724379) (lf 125351036928052) (lf 50031738724379) (lf 50031738724379)) (node (lf 1495237412451287052) (lf 9150539935839179931724) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781943) (lf 7231817308207136849932) (lf 16577781943) (lf 16577781943)) (lf 1035913683047710748)) (node (node (lf 125355869642884) (lf 1035951066443415604) (lf 125355869642884) (lf 125355869642884)) (node (lf 122609976631495) (lf 1130485978969063432) (lf 122609976631495) (lf 122609976631495)) (node (lf 3506485) (lf 828753601236353050) (lf 3506485) (lf 3506485)) (lf 8412679153700431380508)) (node (node (lf 3557187621) (lf 981890277923356730) (lf 3557187621) (lf 3557187621)) (node (lf 123710025195735) (lf 1130512368456482842) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342703) (lf 1071978769453793374) (lf 3342703) (lf 3342703)) (lf 105561572507688)))) (node (node (node (node (lf 1204363) (lf 1035945568885194792) (lf 1204363) (lf 1204363)) (node (lf 9076653868811560468630) (lf 112157300195386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 134702523777060) (lf 15504023779) (lf 15504023779)) (lf 3416479)) (node (node (lf 1187977) (lf 9150503889449974857772) (lf 1187977) (lf 1187977)) (node (lf 117111747289221) (lf 963875881829974080) (lf 117111747289221) (lf 117111747289221)) (node (lf 24696987758) (lf 999873890375434248) (lf 24696987758) (lf 24696987758)) (lf 1035945571099918422)) (node (node (lf 120956816408724) (lf 117653516124212) (lf 120956816408724) (lf 120956816408724)) (node (lf 15034056848) (lf 1008922873220038740) (lf 15034056848) (lf 15034056848)) (node (lf 1720444884563640382) (lf 7231817312605183361044) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 954848888547131420)) (node (node (lf 58827831877675) (lf 100060390441014) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287332425) (lf 1130525561388253192) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293515) (lf 999906875724562464) (lf 3293515) (lf 3293515)) (lf 864785690750451752))) (node (node (node (lf 9463472261) (lf 819749693805723692) (lf 9463472261) (lf 9463472261)) (node (lf 532509) (lf 1026940568519524410) (lf 532509) (lf 532509)) (node (lf 15906676933) (lf 134702926594110) (lf 15906676933) (lf 15906676933)) (lf 117656804573224)) (node (node (lf 14295408787) (lf 9150611975841031946284) (lf 14295408787) (lf 14295408787)) (node (lf 127008023044291) (lf 1080969472141819968) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023651) (lf 909828288926007304) (lf 2023651) (lf 2023651)) (lf 1008892084880736284)) (node (node (lf 53330676293661) (lf 1080976068271767604) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043744303020015894674) (lf 8412724221582542372950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 7969885233938512265236) (lf 3293449) (lf 3293449)) (lf 8486367050803601473564)) (node (node (lf 95119165653132) (lf 954863182198407222) (lf 95119165653132) (lf 95119165653132)) (node (lf 1117015867454570708) (lf 1103472078591655956) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391835) (lf 7969849213937586257956) (lf 3391835) (lf 3391835)) (lf 117653515960360))) (node (node (node (lf 145140366778372) (lf 7084369473998944649260) (lf 145140366778372) (lf 145140366778372)) (node (lf 4362592289) (lf 126452293746746) (lf 4362592289) (lf 4362592289)) (node (lf 15503777959) (lf 1103503968992739416) (lf 15503777959) (lf 15503777959)) (lf 123154362794036)) (node (node (lf 14563860617) (lf 1035927976698888244) (lf 14563860617) (lf 14563860617)) (node (lf 1486237360156401730) (lf 117656200593480) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479)) (lf 9150359765465805717532)) (node (node (lf 29140078370853) (lf 117654858416180) (lf 29140078370853) (lf 29140078370853)) (node (lf 9003002017000365523092) (lf 9150621011627589025888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522857) (lf 972878684648833046) (lf 3522857) (lf 3522857)) (lf 8486421093999130017820)) (node (node (lf 167133283975208) (lf 1008906379203444790) (lf 167133283975208) (lf 167133283975208)) (node (lf 15101305045) (lf 1103490770423824406) (lf 15101305045) (lf 15101305045)) (node (lf 3359079) (lf 7969903260431649685546) (lf 3359079) (lf 3359079)) (lf 126450682773544))) (node (node (node (lf 112710479093893) (lf 94566456180780) (lf 112710479093893) (lf 112710479093893)) (node (lf 13624729795) (lf 8412634137495366893632) (lf 13624729795) (lf 13624729795)) (node (lf 16175177933) (lf 6051207670890045292552) (lf 16175177933) (lf 16175177933)) (lf 123154631229498)) (node (node (lf 119857237680266) (lf 136347495383092) (lf 119857237680266) (lf 119857237680266)) (node (lf 15906480331) (lf 9150593979034708475980) (lf 15906480331) (lf 15906480331)) (node (lf 25233924214) (lf 747674506507845644) (lf 25233924214) (lf 25233924214)) (lf 85770363109404)) (node (node (lf 1324087979945549858) (lf 123153758814260) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 122609976533143) (lf 1103472077786349576) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522871) (lf 7969903251635556663322) (lf 3522871) (lf 3522871)) (lf 8486484144393913319452)) (node (node (lf 11437512784544503578662) (lf 105560230330426) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034212566) (lf 1130534358689366042) (lf 15034212566) (lf 15034212566)) (node (lf 3457393) (lf 8191246185913173721150) (lf 3457393) (lf 3457393)) (lf 126450682888232))))) (node (node (node (node (node (lf 548899) (lf 112157300195368) (lf 548899) (lf 548899)) (node (lf 105015777091735) (lf 116553870278714) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457315872) (lf 16443179040) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506547) (lf 8781623064364780814404) (lf 3506547) (lf 3506547))) (node (node (lf 7527046280383705464964) (lf 8265006130714777223212) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 1080994217999302828) (lf 7969669054559328321544) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 963875882433953856)) (node (node (lf 18143888236557) (lf 963875879145439284) (lf 18143888236557) (lf 18143888236557)) (node (lf 14832738501) (lf 1117004866230616140) (lf 14832738501) (lf 14832738501)) (node (lf 16711884985) (lf 828752500785184780) (lf 16711884985) (lf 16711884985)) (lf 7822239228152575868956)) (node (node (lf 819750800901554310) (lf 126450951569460) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9076798002144061571222) (lf 134702523547656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211591) (lf 891802890870751264) (lf 3211591) (lf 3211591)) (lf 1008892085552283676))) (node (node (node (lf 1597603) (lf 1026943867054456872) (lf 1597603) (lf 1597603)) (node (lf 136352328261814) (lf 116555346772026) (lf 136352328261814) (lf 136352328261814)) (node (lf 1035953273856082082) (lf 1103500666968145956) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473791)) (node (node (lf 10403094675) (lf 954857687458938924) (lf 10403094675) (lf 10403094675)) (node (lf 1026932878448541828) (lf 8412724209487914467392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974899) (lf 7305649318299359805448) (lf 974899) (lf 974899)) (lf 1117015861950873696)) (node (node (lf 270359) (lf 7114129460) (lf 270359) (lf 270359)) (node (lf 6107603027) (lf 9150621005030519259220) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 882786895388737556) (lf 3227907) (lf 3227907)) (lf 1035913683047759900)) (node (node (lf 783720904639398026) (lf 1035927976698921014) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12691900407449987498056) (lf 1130488178260787212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3375445) (lf 7231871364596804927524) (lf 3375445) (lf 3375445)) (lf 1026915279751708712))) (node (node (node (lf 11074117765) (lf 954857684640104492) (lf 11074117765) (lf 11074117765)) (node (lf 35738356244535) (lf 1026943867054456890) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 138003206307928) (lf 1892455) (lf 1892455)) (lf 9060728872)) (node (node (lf 117108525670533) (lf 94566456573996) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933166964805) (lf 1026937269984591944) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056371) (lf 7969849198544423469064) (lf 2056371) (lf 2056371)) (lf 774704901707366428)) (node (node (lf 11208532131) (lf 1008922871206674484) (lf 11208532131) (lf 11208532131)) (node (lf 1531272257522515988) (lf 1117010363788755030) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293453) (lf 891795194289324054) (lf 3293453) (lf 3293453)) (lf 918820090991411228)) (node (node (lf 11745452199) (lf 918834386655871030) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 1103490770289606676) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408225) (lf 855785095410728998) (lf 3408225) (lf 3408225)) (lf 131948911951912))) (node (node (node (lf 1269899) (lf 94562832302124) (lf 1269899) (lf 1269899)) (node (lf 12953567416) (lf 918839882200711232) (lf 12953567416) (lf 12953567416)) (node (lf 16712081637) (lf 828739306377019400) (lf 16712081637) (lf 16712081637)) (lf 136348770959412)) (node (node (lf 14564139145) (lf 105557411708980) (lf 14564139145) (lf 14564139145)) (node (lf 981896882577490058) (lf 1117015860944044104) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798679) (lf 7305577262904345001996) (lf 7986798679) (lf 7986798679)) (lf 85766739230748)) (node (node (lf 125905692565667) (lf 1026940568519524404) (lf 125905692565667) (lf 125905692565667)) (node (lf 48934106488855) (lf 1117015861346893920) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326251) (lf 7969885235038023893014) (lf 3326251) (lf 3326251)) (lf 8043735265026314502172)) (node (node (lf 3959857203) (lf 1035927978309894198) (lf 3959857203) (lf 3959857203)) (node (lf 14832738461) (lf 137999044313114) (lf 14832738461) (lf 14832738461)) (node (lf 3391851) (lf 999906881764573252) (lf 3391851) (lf 3391851)) (lf 105557948629032)))) (node (node (node (node (lf 1204357) (lf 1008922871206674472) (lf 1204357) (lf 1204357)) (node (lf 105015642742935) (lf 125351037042746) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305049) (lf 138001997414432) (lf 15101305049) (lf 15101305049)) (lf 3424633)) (node (node (lf 1187975) (lf 8855301941074556616748) (lf 1187975) (lf 1187975)) (node (lf 55530505183301) (lf 8855392024062220468288) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 738665108095631368) (lf 69826438324327) (lf 69826438324327)) (lf 954875280248963148)) (node (node (lf 18143888187405) (lf 1035933474257109044) (lf 18143888187405) (lf 18143888187405)) (node (lf 15906480269) (lf 8855401042256591503444) (lf 15906480269) (lf 15906480269)) (node (lf 2056413) (lf 1071957875780075532) (lf 2056413) (lf 2056413)) (lf 8412535038512355262492)) (node (node (lf 8486322024707295297670) (lf 131948912394292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1777753) (lf 1130511267736879112) (lf 1777753) (lf 1777753)) (node (lf 3342663) (lf 891803990382395424) (lf 3342663) (lf 3342663)) (lf 1035913684658733084))) (node (node (node (lf 2483101701) (lf 125352782102568) (lf 2483101701) (lf 2483101701)) (node (lf 11584834533905444192282) (lf 981902372551442490) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 195719848542244) (lf 138001058676774) (lf 195719848542244) (lf 195719848542244)) (lf 85771235573788)) (node (node (lf 12013723795) (lf 8486484153190006341676) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 1008911878103760960) (lf 1630279) (lf 1630279)) (node (lf 1666396739890462770) (lf 7305658325498614562824) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85765396955164)) (node (node (lf 516123) (lf 954875276826345524) (lf 516123) (lf 516123)) (node (lf 14295916739) (lf 116556689129556) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 828753600833699860) (lf 3482023) (lf 3482023)) (lf 85770363158556)) (node (node (lf 1417261) (lf 7822284278442500816950) (lf 1417261) (lf 1417261)) (node (lf 136904298930391) (lf 1103489670241091596) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490133) (lf 855785095276511268) (lf 3490133) (lf 3490133)) (lf 1116987273641295912))) (node (node (node (lf 13221798021) (lf 1026915279751774252) (lf 13221798021) (lf 13221798021)) (node (lf 106115691372719) (lf 1117015860944044090) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219110) (lf 1103490773510832196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9060286516)) (node (node (lf 14429905047) (lf 100060390408244) (lf 14429905047) (lf 14429905047)) (node (lf 1477229061188665412) (lf 116556688949320) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 9224480056518695862450) (lf 8191246156226359771144) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7822194192156302082076)) (node (node (lf 11476983971) (lf 1080980466318344244) (lf 11476983971) (lf 11476983971)) (node (lf 117112149942421) (lf 1026940570264436826) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195173) (lf 7305649325995941199894) (lf 3195173) (lf 3195173)) (lf 1035913683047874588)) (node (node (lf 16040452263) (lf 8412670160794827784246) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675210) (lf 137998775877654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795)) (lf 864791188308672552))) (node (node (node (lf 1206988891270258692) (lf 981879282807029804) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4765294659) (lf 1026926274868215872) (lf 4765294659) (lf 4765294659)) (node (lf 16644964580) (lf 666607513789169672) (lf 16644964580) (lf 16644964580)) (lf 963870384875814966)) (node (node (lf 118759605059720) (lf 117653516009524) (lf 118759605059720) (lf 118759605059720)) (node (lf 1679437) (lf 8456585288) (lf 1679437) (lf 1679437)) (node (lf 16712130775) (lf 8781316788803793485836) (lf 16712130775) (lf 16712130775)) (lf 981870486713958428)) (node (node (lf 1026915284114751620) (lf 1117012562409111604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 122610110881991) (lf 1103463281693196296) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309873) (lf 882790193923620890) (lf 3309873) (lf 3309873)) (lf 954848891365916700)) (node (node (lf 12282388643) (lf 918839882200645690) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701911) (lf 1130496975293464602) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244399) (lf 999907981276201030) (lf 3244399) (lf 3244399)) (lf 1026926274868150312)))) (node (node (node (node (lf 1204359) (lf 1117009263874179112) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925142) (lf 8456306746) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 138003608223776) (lf 7181475939) (lf 7181475939)) (lf 3539321)) (node (node (lf 95667176423558) (lf 1008900880974020652) (lf 95667176423558) (lf 95667176423558)) (node (lf 125907840311491) (lf 8412679173491640680512) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957436235950) (lf 891787497707929608) (lf 131957436235950) (lf 131957436235950)) (lf 1035944471588290644)) (node (node (lf 86322065875085) (lf 105561572507700) (lf 86322065875085) (lf 86322065875085)) (node (lf 16174915729) (lf 8412724220483030745172) (lf 16174915729) (lf 16174915729)) (node (lf 137455329968348) (lf 6051225691885624573972) (lf 137455329968348) (lf 137455329968348)) (lf 864776894657544220)) (node (node (lf 2751766537) (lf 131949851967540) (lf 2751766537) (lf 2751766537)) (node (lf 53332287348809) (lf 1103500665089097736) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162443) (lf 108863999754272) (lf 3162443) (lf 3162443)) (lf 1116978477951549468))) (node (node (node (lf 4630618117) (lf 131948912394280) (lf 4630618117) (lf 4630618117)) (node (lf 483357) (lf 1080981565829988410) (lf 483357) (lf 483357)) (node (lf 15369789637) (lf 134702523826218) (lf 15369789637) (lf 15369789637)) (lf 9060286504)) (node (node (lf 46732801187861) (lf 8412724198492798189612) (lf 46732801187861) (lf 46732801187861)) (node (lf 12027736550504451858498) (lf 1035933475868033088) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2007251) (lf 855785093397463048) (lf 2007251) (lf 2007251)) (lf 918820090991149084)) (node (node (lf 778303) (lf 1026932871938015284) (lf 778303) (lf 778303)) (node (lf 14430134419) (lf 8486484176279750525014) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 999900282278887444) (lf 3178761) (lf 3178761)) (lf 7896071240443822080028)) (node (node (lf 368677) (lf 8486367065097252634678) (lf 368677) (lf 368677)) (node (lf 15101272277) (lf 1103503963892465676) (lf 15101272277) (lf 15101272277)) (node (lf 3178841) (lf 999900283352629284) (lf 3178841) (lf 3178841)) (lf 4832264232))) (node (node (node (lf 1630343) (lf 1116987273641361452) (lf 1630343) (lf 1630343)) (node (lf 105565935550638) (lf 1117018059967332410) (lf 105565935550638) (lf 105565935550638)) (node (lf 16040911047) (lf 1103500669249847366) (lf 16040911047) (lf 16040911047)) (lf 117656804573236)) (node (node (lf 12416376981) (lf 981884780365135924) (lf 12416376981) (lf 12416376981)) (node (lf 1477229061188648968) (lf 117654858416200) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543)) (lf 8486276978811053899804)) (node (node (lf 15235113123) (lf 1008923970718318644) (lf 15235113123) (lf 15235113123)) (node (lf 9003002018649834406084) (lf 1026943868799320160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309863) (lf 855785094336987158) (lf 3309863) (lf 3309863)) (lf 7822338307344378200092)) (node (node (lf 7583834157) (lf 9150548930943806783542) (lf 7583834157) (lf 7583834157)) (node (lf 14832853205) (lf 134702523662358) (lf 14832853205) (lf 14832853205)) (node (lf 3457381) (lf 7969885243834116915238) (lf 3457381) (lf 3457381)) (lf 117653516009512))) (node (node (node (lf 112710479126669) (lf 94565114003500) (lf 112710479126669) (lf 112710479126669)) (node (lf 13624713411) (lf 7822338327135587500096) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 7969660047360073564168) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 116557561364538)) (node (node (lf 6107389979) (lf 126450682773556) (lf 6107389979) (lf 6107389979)) (node (lf 182524098150412) (lf 9150548943038434689100) (lf 182524098150412) (lf 182524098150412)) (node (lf 16577650871) (lf 7305604284502109274124) (lf 16577650871) (lf 16577650871)) (lf 85769020932124)) (node (node (lf 1368103) (lf 123152416636980) (lf 1368103) (lf 1368103)) (node (lf 122609976631447) (lf 1130488177992351752) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522869) (lf 855785094605422618) (lf 3522869) (lf 3522869)) (lf 9150548916650155622428)) (node (node (lf 3557072917) (lf 1008911876090232890) (lf 3557072917) (lf 3557072917)) (node (lf 123160269373654) (lf 1130514567479771162) (lf 123160269373654) (lf 123160269373654)) (node (lf 3375473) (lf 7305793463174249873470) (lf 3375473) (lf 3375473)) (lf 112155286896680)))) (node (node (node (node (lf 1335435) (lf 1035947767908483112) (lf 1335435) (lf 1335435)) (node (lf 12953526455) (lf 1117004865827602490) (lf 12953526455) (lf 12953526455)) (node (lf 15369789635) (lf 138001058660388) (lf 15369789635) (lf 15369789635)) (lf 3359103)) (node (node (lf 1204243) (lf 8043735273822407524396) (lf 1204243) (lf 1204243)) (node (lf 125907840311429) (lf 8412697187890150195264) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974511) (lf 1071931485487104008) (lf 1974511) (lf 1974511)) (lf 1080981567373705302)) (node (node (lf 120956816408716) (lf 119852807815220) (lf 120956816408716) (lf 120956816408716)) (node (lf 16107798672) (lf 9150611997831264501844) (lf 16107798672) (lf 16107798672)) (node (lf 1720444884563509310) (lf 7305604288900155785236) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 963856087936090140)) (node (node (lf 1342130966025822242) (lf 954863182198292534) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 66526963769429) (lf 1130534357481406472) (lf 66526963769429) (lf 66526963769429)) (node (lf 3342667) (lf 972886377069330464) (lf 3342667) (lf 3342667)) (lf 94562832187432))) (node (node (node (lf 10000343173) (lf 94561892728876) (lf 10000343173) (lf 10000343173)) (node (lf 434221) (lf 119853881704506) (lf 434221) (lf 434221)) (node (lf 15906676901) (lf 138001461477438) (lf 15906676901) (lf 15906676901)) (lf 123154362794024)) (node (node (lf 117108525670547) (lf 1026915281496997932) (lf 117108525670547) (lf 117108525670547)) (node (lf 117661100425350) (lf 1117004865827602504) (lf 117661100425350) (lf 117661100425350)) (node (lf 2023635) (lf 999900281473581064) (lf 2023635) (lf 2023635)) (lf 1026906483658653724)) (node (node (lf 1335331) (lf 1117004865827602484) (lf 1335331) (lf 1335331)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 8191246162823429537812) (lf 3326217) (lf 3326217)) (lf 864776897476165660)) (node (node (lf 129753983303844) (lf 981884780365283382) (lf 129753983303844) (lf 129753983303844)) (node (lf 1794139) (lf 1103473178103300116) (lf 1794139) (lf 1794139)) (node (lf 3473755) (lf 7305793448880598712356) (lf 3473755) (lf 3473755)) (lf 119852807651368))) (node (node (node (lf 1188989886728839172) (lf 819749695013699628) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 4362592289) (lf 136347495776314) (lf 4362592289) (lf 4362592289)) (node (lf 9076870067985174806694) (lf 1103512765085892696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 123154631229492)) (node (node (lf 14564139159) (lf 100062672109620) (lf 14564139159) (lf 14564139159)) (node (lf 1486246156249423938) (lf 1008926169741606984) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447)) (lf 774704906270769180)) (node (node (lf 55528357437477) (lf 1080981565829988404) (lf 55528357437477) (lf 55528357437477)) (node (lf 9003002018649834291348) (lf 1035951068054077536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162411) (lf 999900282413105174) (lf 3162411) (lf 3162411)) (lf 918820093004709916)) (node (node (lf 167133284139052) (lf 9150593966940080570422) (lf 167133284139052) (lf 167133284139052)) (node (lf 15101305037) (lf 1130514567211335702) (lf 15101305037) (lf 15101305037)) (node (lf 3408231) (lf 882809992917844030) (lf 3408231) (lf 3408231)) (lf 7114014760))) (node (node (node (lf 112711552835717) (lf 864785691287486508) (lf 112711552835717) (lf 112711552835717)) (node (lf 14161600707) (lf 8486421113790339317824) (lf 14161600707) (lf 14161600707)) (node (lf 16175177901) (lf 6124994647185017716744) (lf 16175177901) (lf 16175177901)) (lf 9060565050)) (node (node (lf 981870491076804746) (lf 8456192052) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13758980237) (lf 9150611993433217990732) (lf 13758980237) (lf 13758980237)) (node (lf 206716307161176) (lf 101164465258508) (lf 206716307161176) (lf 206716307161176)) (lf 819740897981153308)) (node (node (lf 1324114368224616482) (lf 125351439925300) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 135804653068439) (lf 1130493675550572552) (lf 135804653068439) (lf 135804653068439)) (node (lf 3391803) (lf 8191327230915257237530) (lf 3391803) (lf 3391803)) (lf 9150566931048665137180)) (node (node (lf 11437512784544503578646) (lf 1080969471201902650) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967062742) (lf 134701180551200) (lf 14967062742) (lf 14967062742)) (node (lf 3482023) (lf 7969885260326791331908) (lf 3482023) (lf 3482023)) (lf 7114129448))))))
set_option maxRecDepth 524288 in
private def p23514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeec1c582268c3f032c1c58c3e82df3a742bc88f904a626a4340867f02de187c60c838b8a1628fc53084c5044a0e2c52f461f8a1628fc530850f096613145dc811d0e5202dc5138359076e0eb455d8a4a82df143476c8bf10c3e2fac0ae819102de3adc5f6461f9db23a345f6819501c22dda1c5ce7b0c16188430f8e6b07d20fcc1f68a3507160ec452545798af208cc46f4579846216f42bc8e9d187d15e62bc89a904d23a3c5e9862b18322fec0ca8ec716f52fee5e98ec7032a049c5ba462b832a30145bb45bd846624422bec61d0b7915e61198ee11dc626442bc850b12d61394287857d0b0618ac28f83e907e60fb44ae8977075e10422bcc1e90af218842e8850b12d613944d4850d03fe07f4065817b130e118c4bf892717f63984311861d0afe16f41178235046e066c1e288530dee070c2548081085a0a3c49d4bfb8a1625ac25d84c517f515e6285896b09ca12ec26285790c3e07fc28f80cb17f70fa41f983ed12ba2fec4bb4ee389ca07a4286823309fa183430e857f045e08d40cd81bf10a53b86119899297f70ebc1c3460f8c22183a5eccbf318322f6255dc3f717f516a630e85a893531f7c11987c48abf096c55d89a914c1116e2af845b03b53b7e4fe8abb9dbe091c1268aba9dbf27a412489b89353092c4d44edd89c60fbc28f4bfb87da2fea76dc6210c3e39aa5ddcedb17752fde5f7847117ed3b6e758816f185e06440ca8c1f17123a2c7634ed9814e39fa5ddc79b04661e620b7c16f17a52eae11986c6974f2eac5dd8ba3020a2e9a5ddc10f020e2ee25d5cbbb17ce042c5d54ed7844a088c129416f82de3b460e88ecf893e1252608c259043e09520b7c16f180a39fc01280670a1630642b1817517ca2f5423882ed17bf30440938bde980b036c75c456390ee08cc429416f97ca142c60288b10f5621dc0ca8ed101ee2e145bb81451cfe067c011800f004a027c053856302de38d45b8860908822e542938b8f04e200e40044c0582ea05dc5f2850b098612ec5ea8471180a3ae473f8023001e05ac7688ed69d733b3c5e58125179d30160ba8be517aa11c40bb850b098612ec60c8eb90262049460b8b7b07fe0df40ca8c049d7305dc28584c309762ddc5fb81951c72301622f8eb897ab3014092812717de30645ea4ed79d721ec4223845f091638e42954ed58c32157a769c23310b106060a2844b0301155630485549da306440ca8b7e8a77182429d4e99832a3a625e9ceb117a630645f6812518052f4e7588bd3024e300a767c127025a2f9a74cc02d00b5150e30d85429877142c5f68bf7089638e45fa4c339c3217422c6c4af1d3217422b0cec9026230ea2abc5530aa3186c2b0452b986638dc766452383720772001c5510aae148c29585370b1a000c02f45898c121622766c14502fd3a5e032850b1d2d3b262858ec89d9707240d64ec986fa0ffa60cc06718313b1e0208e309d8b150c30d856a9d8701ac04b456f8a5615ba001c00305693b0624788509d7f2fbc0968bd49d7b073402a8205030d3aee0ce87e5091e1f7275cc7ab0f62123c3d44eb7839a06fc0a781ac9d6b058459e4eaf83f6096c7574eb3807a38aa758c1cd04b20954102826a9d5f076c2b4817c9d5b18642a84eab843e09aa754c50d1d4f07040e2806903923a8a752c1c51d4705240d645858c321612750c50b1d3f019c07e4e9d84d6094a74dc0231cfe04722a4c61b0a913a66310860097cb01a45f24e9785fe0baa748c6230bcf18742f34c198a163a425f2c1c9035105d65f28c1882db05b4008817497cb142c092812717fa2f9474ac0671d213a4e0a2817c9d2302b40804e8f81220962746c1cd028e061a2fec055039a051c0c4452f8a5e17f2745c0911d1309ac12a4e8789f614b6307852d0bf61272742c4d90a6a1472741c013004e05aa740c0431c55018e04c80629cff142c73ec0670201386e26c8e1a9cf7136427e449983a2126273cc3a31c8d14ce299857c9cef13541d5850882a705440a984ce80ef0f9c03b4e75868e39ce2d784ff0a6314c430a4e719cc214d629a861e9cdf033c10c4e6d89b613ea735c4d90a3d39a630685718c3a15c229ac5350c1613fa110c4f109a208842844e6790e608cc4274e6589b213fa731c14b00513986272851e9cbf18842bc4e5d880a16a430e85c69cb7030c08e4e5989aa0cac1d683e501860d6272bc239109d395619383469ca70f6428b46058c0a12ba2d5c6110b5516ee31085ba9ca316ec310860a9c9f14b42bd81fe9c9b0dac2d385b38c4216ca03bc077023d392e26184b51c49392628d849d0c3e18842fb4e4789f639162028e438c1e18442e44e4189ca092c0fe4e3f872638f619283449c77003c01282a49c7301ac13e82ec9c6f07742b4c55108b718642b4445388a6116c267414b8296053426742bf80ae0afa71ac06b05d938ce24285169c63014403142e780d60b9a1c5c4bb070e28d21c2c38b097e0e12717c40b0a2d38a603582771c5138b602b8275058138ae028809d00c538a617c82e69c4f121426284b71c4b0f9c28b4e2389fa10bc710c60d0ba718742e94e1f87be145a70ec2db078d386e27e851d0c163866310861e9c2f0e8c2804e158e8208dc4ff4e13865e0cc4014418f829e071c0c74e1186520f0a706c3971c19383e7078399073629b2707ca6b07462a52706c2b1059d) (q (ReplayFast.packedGroup 6 0x13fa768c0c706b93b3e210841f00513b2e06183589d7f039408e4ebb8292069a75cc60f0bd13ade18c80969d5f0c9c1e34ea58392096274ec00f02d501de1f38077012e019408f4e7787b20f4a71cc275057d2d465a8844e987701240424c2b809605c260bc2b50ac2017a607c4d302e130261f0812297ef00f40424bf3815a03ea5f7c48506212fb60218e3097cf0ccc1ea83f5079d2f7e13a837d057d2f662078516884f109c2674bd587c62f4e26a85168c430f9428b427f850209fc267461d80ba2fd4038461b814a034a2a5c54b0a89116e087803308b518661f1835888b706d422d46118056016a304c4a10a2d181e01382a68a9b134428b40098a9a0022302c3e30a2d180622082a884a3096c12845ff80de17ce2f985448beb026c18580868a8f09d4154445b80de151c0cf427b8362050c22d427984f609e426745f38a76016a2f8c5cd08091306193828d0689086e11980b88427084c260821a8bc3012c0b545d58c2218122e7c6110bc115ee308857a8b4318442ea45978c3a1682293c6090a4d152e304854a8a43186429045838c32165a2bbc5830aed15762c1855c8b9b173c2e645c18b9e17022d7c5cf0b5d16962e785a48b2b173c2ca45eb8bfe17aa2f1c5ff0bc5168e2ff85a28b2717fc2c945d78bfe175a294c6210a51177631085dc8b0316042fa45c38b8617ca2dcc5f10b71149630d85248a9f186c2a744af8c0e12ba294c601095d002629480088a4f149c00445258a4a0022290c52100112f3e0e481ac973f0f9472d4b9d89de39da5ccc09d0641022e032808a810f0194043418780aa061a174c06b05d1062e02a818a831301540c4418d80aa06320d6c0690359069e03481a6835701a40d5435989aa0d621e8c50b07a10f4e28583d2879f142c1e742c180ae0b02069c05301a50216032808481070194041408980ca0222222c4d308890d7e26a835e86b713541ad435789aa0d5a1aec4d506b91426268850881f7019c07d40ff80ce03fa161c05705852e5613e82be97270274763418f80aa063a5c7c063173d2e2e0318b9c9713018c5cc4b8580c62e525c1c06317252dfe0318b8e96f7018c5c24b7780c62e0a5bac06316fd2dc60318b7a96db018c5ba483b80c62dc2412c06316d920860318b76903f018c5c547dd83a2025a22dc45b033d1f6624085168b3f097c0ed42c580ae0b122b4c5810b3d14ae0dc803500dd05d60ba80f3104a1f740ba449580c62e22176c1611c4506a60a3817082eb04bc40f8bf2827f01a42868ea50351040637f824b0e2d018e0318eb11041018e285810100d60bb4080806b104214ac285806317de072475b40638a562fb40ca850b020238e416c882100c6130c25d813f02ea117c61d8ebb0f523a5c754413f892a2082080c8210a1604fc033810100463b2c09f8c190ad21f640ba454d8be215323ecc52b00c62f542388bde8ad33b44410413f904214ac5f681950ad201a45f281c9035a06bc12a8259027e3aba2b4c52b10421f645f7849583a2095412c825b03f612542b448218a562084412cbd9024e3022176c101004a0bb2410c7dd0a56207e0948be68fbb30640998129179d1f662958bf68ac3161429b452b8fba04bc41d81751d6215845e9850b098612ec3ec88251042123c0ce84710916207c2958e3908bd1586097883b1d6205d43ee80f30a16130c25d8c0f185606544128821091e207c22f85611d7d125624d84948c5701543154c0f83923a725e9c19517a52d4630185de96732d445a583ef1671300e2c385998c361662175c06b05d51f763ee8c1701e6300c7648eb898070494607412f825e300a3eec12f0fba3ac4601c12518111f7615784c3097620ec0ba845f024a03dc601844b032a1f7241dc12f024a3b3c0e88c08906f142c71a4833906620dc247883a82cb059411c81da982f04c40928c169d6f06b401382ec9d2700ac0394569832a07842b48e929d3b01a40d680190a1a01a474e4ea383622eea74ec1a9035a052404b809b03892ff6230817097ef018c5fb8bfc8c07187430184ae8f9b09243e64e8d8a7615b2626c0691d4530fe0a481c08b1f16042c74c0584661c625fdc047037605240b5455b80d2156a5fcc1471d792fd629d854497e324b41198a1697d72914119897097970fac5ab4bb9864e0d122dec5bd151b08e411888f88b7b16f44fe4a619cfe029c091457f84662982031c4b300c60164546857f043e2a6654c88f8974f08d447c4abb846621da54cc23112212a3603184b300b215fc10f867f846608e44fe457f98323b6407445658c3a15fa259c4b3177219fc2b28b768cff26a403184b317722a345f3819517e22fb410f80e501ae08145e58bf30cfe097c54c4a8d819e3ae22b2c0e117e1151e2b285c30a8d19fe02a8bf906c20d9c5fa862b88ba0b0a30fc45d1c5912ce28780b5023a12cc37b855f84661ca2259cbe70a1e02d40318bf1043e26a425984c5174e187c1ac855f04be2fcc102820717da03ac0c880991d8e2faa2afc55f1221187e5f880df1d7115e626c83ed1cf1157e05b8a8c8ab7053c0e381ac8a6317fc2ad406380c6157c76f838b848a09a20b7c22504cd03f629885ae80c715e40b78bd917e6142c34080cb1db2040400780fd0cfe143c1c5812300c603aa1c5c50b187e032c51f8a610716292c1f68c4d07ee0ecc30f82268717) (ReplayFast.packedGroup 6 0x3e1602a8051195a065c6d24f8382f61a327c0c05700a2065465d4f7f801600640b84f659eca3b8a7a6c08f1e99181623e86049efb12147294f7b89ee09fa001c00302fd3de61ed81229eef09bc16382b29eeb0f2c73e45c382a6061a2cec2df0922170c2ce4f73847223ea7b8c11f1812029c73e45bf8bd616fa7b7c0550312007c04b4f6d865613dc2674f6b895607e27b4c2911ecf105c2164e69851e10b2253c4a70bae10bc25184ab09fa39a40fc44a78ae6184c0fc84a709f917061f685c1095212942398e910a3517061f685c11eb93d961ce8f6385223be27b0c5a50bb13d7e27b83829ebb0fb41e14f5b8912106c2394f59890a02040e04f57876e3bf27aaccad1b920b246e54f539b8a37342388dd28bf716842fd464d816a07e2325c3b90a111926324864d0c9519ee32f867a9ea306e46854f4f82be10d27a6c49f06413d2e0f984ce9e930ebc79f4649846a19227a3ce190a3912be2578f458b5e0d12692c47b0a2d346e6928d1b020e33827a1c1911a2d192611986489e83019479ec00d00d2007c0b881c29ceb019403481c1037a120c32d4e4f8a2a0702326c23f0c99377626f84fc9afb0f741d48ee89023348c0838cda8d07057c33ec417085d19de049825902e9199e24181708cc30b6c1e1465f80d6019c1eb832d07a5196e006801f02e1185e30b84fc8c5b137c316462f9c9e1892316c1ff09fe185e2998616802b00543178237046618b2329c3ed078908b6035806700ef0ccc1e940158cce007479e80d31cb218bc049801500ca019c03b8677023e0f6c11986550ca6197c32d839f0cc201ac034806705b637741168d7c8cef019403383e1023d19ae06b811a8ccf18bc00e8f3d01a60194033811b01ae3cfc11986668c5f007406988110c5e3cf47a080d70cd63cfc341466b902218bc00e8f41016a034c72c86770cd6019403384df023e0f6c1f0867b0cfa0c9c1cf8e749e832044317806500ce046a79fc4ef0a113cf6032806701b2046a682c4ef07661422408c2410c99200e0858d048ff3071c0a7818882af2044401828f0ff105560aa8157099d300e0a3818885c709cc15d8c0305c514860a085209e7709cc22582ba9e73138428e4edb9db6182a79ac4350d23388427e468b80a63cd2344c68b0d120a44348468b85260a343454eb99d7211d279bc52f0c2516ae2d585e89e6b015c1c24f3388e20b7a797c0690392025a793c04f088205c2791c04f00513c862118f1f89ea133a78ac48500f20702045c4450902120c0454f0f828606c40cf4f0d815a034a2e4c5c9080917062e086290b7e17ac24584730946146a738c24d1ce1135e1f38081024511262248f0d046208cc7878f151e1608cc11b823109e213bc27684d7097e243c48386e5119a242c1f0824d03d20eec208835907d2241473083251222188c20d86029e2b13c47868231046e08cc11a8f0f09de13b426b84b109763c2c48789070dca233442083ef049a3b7431485cd1e2a145c23f8f209e2b0f9478a89049e1f3c2c48b4f0d9e1613b478684f109de135c25884bb1e5e3c3c11d823d047220fc37188ef1196092c78f88f307de3b7431485cd1e4e145c1f28f1511d93c7e7878239047a1b8c11d883f1e5e13b478684d7096212ec1f08f130a2e0fa47934f0f9e5e239c78f8f0f13ed3c7e11f886504821c5c27789f309da3c3426b84b109760fbc799851b0c521734791851708fe3c7c4ff4f33891e27f2791c3e513e23c561c884049e1f239c11f886504821c5c79784ed1e1a12c425d83e10a2e11fc799444989de135c05a8f0f1e463c2c79784491e2a090411c871713e627fc061848d13e23cdc79a89f69e6f3c6c1f785a71c32146a79acf0f1e463c2c79784491e2a08e4799c9ff091a090438b84d71e263cc61f48e489e2b11247918f0b1e5e3c3c05a84f109de135c25884bb11de232c47d88e70496123411d823d0a3a20fc3718623018616a44768f1b064a23cc1a583e10a2e121424188eb052623d2224cf231e163cbc05a84f109de12c425d844911de232c473824b047608f441f86e308fe030c28b88ed07c23c5447944499e463c2c7978f0f016a13c427784d7096212ec120823f04721c5c432899b13e6030c23f81e513e2145c19283db07c227d44fb83eb1e360e442d38e190b6614a428d844906d53cbe501823911fd3cb647f823f10f93cae4798f29847e21c2793c47f1e3e23ea792c46706353c8e7878f0b046a08cc11b8231016a13c427784d7096212ec42088cd0dca245c483824d0186241478a890b07760f8428b841108fe0fa4790c9131e3f12347244f1d882a10ba78dc32507220d1a78ac3251e293c5e2e9842e9e1f13b478b8f0e9e3317343144f17846608c4785890e9e2b0e4476e83470b561892789c3bb1e230f842084f0f89da3c3647b823913f63c2e112826a9e130f741ab43d186660f42783c0a701f53c16245851c9e070cb41ab4f01844a1422156c27d05810a8e151801305593bfe04d80869dfb0f5c19683589df718347324ef98b52174c21684a906893bde19285a906893bd626985169de70cb41ae4ef18b2e171a1c6c0cf09ee0e32777c4f7042d3bb6195835a9dd70fa428d4ee986560d62773c29b08893b962d483ef1dc7171c2024ee189ee033c1d683869dbf183427f4ed989a61f622e4c5c70b9216a43078347094a))) (q (ReplayFast.packedGroup 6 0x1aac028805700a60b1c6428127192d1a9e047831f0d4a102c0288b970c111a8e0058eff0c6b11fc28b41a78b9219c4300868f0d4e069c02b8051172e2e441638b8c834f014c02881a7190e049c64d41a78d521a945c58e2f00a2015c6538055195e025400c8485061e069c63486a3032218d25c5c05300a20b1c355cc83024e3252354c6a5001600647c68c0f1c5d1a9e2e486710c021a3c35283090d2a38ba352c05700a6131425d850b07120ffa351c1b50372328234ac01b0016135426982a88d1f015c0288cd1199e0b1c665868f0d27006c005830706aa0a92347c05100ae333c66882c719962e2c5cd808f0d13182428b8309063d18062e4867100a2180420680e5197d19767518b7a8c7f1a24347828f0d2918062e486710c7e180217ec08f09420bf418f463f8592015c206863e8c031724338840d0c0118fe0728dee8c03103c1db860101ca379a318c31f090211ba300c0630036002c1548ed9054917262e486410d4e1aac300838f0c621a9415884db0d3613ec30685a90cba0b241c783ad0c7d1976300867101ca172431886a50d5601540288cad08963d34660463f869a1a4a318c5c90ce21aac3008631011e0154028865d195a0c84230863f03223dfc651465d8ce203943004631811e006c005863106a60aa423083208c630b2402a863f01ca3e0a300c6310b921904353808f00aa014434983a10c0232cc3548cc90522197435146a98b921904353869307420a1c35485008cbb0c847a6846119121a92300c5c90c821a9c34983a10d56333430080550cb93336164805518de3752355c5c90c821a9c338805700aa0144318869307421aac6668c6f1bad1aae0728dda8cbb3e5431f46318b9219c4061863104821972354cf8b0c1919c602880570ce234fc02986990b9219c4028805718ea01546378d308ce319c416486ab1b52014441d86a898df065431f46ab8d56014c68a81271a5931ae1db82a48d5701440298699881a03aa338c0510c6718cc637466d89f618ee294860a8b93014c02884010c761724635812718dd18ce0298051024e31aa2e4c633080218ec02b80510b9232ec0728ccc8c671004320863b00ae01540298051071e0e8c1ce83971f3e1a6435086ab070a19b41fd84f71dfa19c42e48caf02f619122e4c6410c66190431d85c9011e01540288f89195a328c1908f4d1982112c7cc84611efd3e2607285c90c760144654808f064201546598641001600647a68171191211847cc45c98c7619042e4863300a2324c0728c9a9c0f005c00583e307ce0322636c4c9097a0e222e4c63b0b9203940298051024e32022e4c63b0c8231b42e483a3073a1a622e4c05500a232cc0c885c898db023c18e83e318da1a5c5e9466588de11b420e84448c7718ec7cb80e50cca0b2c7c9808f0642199416582c91f2e190402a80191f461aac7c48e071f4211046154e079e9a381a7d1c055003211846158fa18c8a3e560cb81951b553e2616582c918da023c02a844b186a3e246ea46659f2e19047ca863387460e7434c80c30cca09043194f958c82015c02a8f951bad3e7e1d1839d072e1a8434c84f30cd93e7634b85169f130c7434b8f889f333e4c3554f978c82023c7cb831d1f320e3c1d1839d072e1a643508f9b87c63ba27ccc05500ae34c47cac1951f293e5e63682c91b521aa27cac6451f2739142804da98036002c26a84d305522f12354c08f063a0c846d480531a26023c18e8697002e145c354812d07ce03fc68e42fb85f618227c2ccd91be7049c66a463b98da023c02b863b1a6a2f04190831d059234cc6d4c3070c1118ee029805101de18ec32083bd06a636a41fe8de69b53015c02982c91b5118ee1c783ad1bb60b2402a863b1be618047c1c1951b91180600d800b0c0137ce0ca8f848c7719042e4c6450b9218ea6edc05700a636a66ad81271b2d357e2208f7e8a97043c2a54cf799ee35c40858d0299ef043c0828cf69aab0f642d34d4989b2146a2ddc27305b9169e00b8e2501fd0f1619383450b4e16ec09283c499a70f5c28b4c6d80a2142c1fd8b8a98c7318c6378c61020e31b2631cc6318ca042c6454c63821e0414631469f8036002c23e843d054d152e038854b017500060038001182d1a7620a842c8ce708cc339466f8d3e1194337468783ca1a1a346c3671a91195e0cb8da88c831a3432086570d39322602b805119a6112c666469d80ae014c1fe8f9307f50876122821c8d0f105478e84e90b1919b602b805306560e2232bc4ef07f91906346866d00aa376c32b8687032a1a3402b866d1c16195c6af84650c6e0ac4320466d8d1a195c343869d00ae01540298c891aaa35a416582231abe18dc33684651f05322632b83670d1a1a1c644863f072e18da644c05500ae06546ec468780ae014c0288cd119120d9c66746578d3a0894029868d00ae0e1434382390cad1a763468e530d39357e04783208d3b014c02b838500aa37cc6f78d5f1ba20d9c28484ed09e219be34e866f02f618f27c9c3330711394e79f83fc8d53142c047831d1ca61a5e047832108fa0c72346c3b30a0e01541fe8dd10d1a0ff428380571e9a37bc2258df48d1b141c1dc83b307fa023c00d800b06421194233868d0d2e1aa415482911bcd3e4628f8f8f8be218a27c6c00b0032120424281729f1716a41a64f89860e145a7c3c3db0a2d) (q (ReplayFast.packedGroup 6 0x23a2350c3e11ee11a6e2728e7080a301940284073806a01ca2e0c48b0b8118f626a8f6c82a3054431e4699844a192a34bc24b1cc11a561128d048d27106c23b468b88960002337c32d0caf030c1ae46478bd2183c27e4645828e061a2d0c5a1085d1906011800f02e118f6101818a8c77051c0c54631899a08622cfc61b01e1022604d8088800706c42cf40018002000a300c04b019117fe120824310ad17ce35288031ae5169e1ee83588b0f0a4c14887f68a9700ac2ff40b381663dd2028c05101321f7229ac09917ed103e2128028878b260c1198a56802f136400b430188ae0b0217dc1950cad069e0d382fb0d86058436a42fb82ba057c37941a78d5a1afc0b186ae81770f8431a408f891a1474312857b0b9e07f4255844e806718ec27e400b8c02014c028800b0176069c0198c7b011e0c74164840f00a60c1c6a24033834e002c05d803305920bec18083c505f6014c0288b6d0a2a0f642d38307024a3502207c2c905f60f16029805116da3e72180c08f063900ce0d3808f063a002c029805116e6069c5b6869700660f642d3812518f100ce028805316e600ca17ec3e70245069e00580bb034e0b2417d840f081a014c0288b6d0a2e1a4c6a2812b1ac90bee029869517b5069e005866f0d4100ce5b6851680370f8c1ae40178a6a146a005c601034e1a8405d85f305f60bf400b801b00160aa41db83ad00a2049c09a83fd1939005e18082870c8e0bbc14d8033071e028402a8051002e32441e28cb0802f00cc0288127193204d40968c9d1916103432083bd06c2005c2c38f3b1e9a327a00bc0170a860c0e038810301f50c0632280510a96049c63242fd80360ba417d801b106e0c04181863d05f717cc3008631024e01445bc82fd003620dc0478bd9063a0bec190463f82d61112318c6a10c8a18042f9808f0d1618c418e86970622144c1ec85a7024e01440968c8a8c63191420783b7077618c4028851109a62e34188863e8d171a64028840d0d1604d45cd4699811e014418e8697061a145c347c12716f1191604a8c1102e917ce30080bb0592049c2f980630a96302c04781351b3a103418e869f064117ce09380bb0592069c016860100aa19146c68cfd1abe191c6c082ef032e17ca323c08f0036002c34c46458c021a8428381950c8a04d409986a70c8d152e34a868e878b1a6c2a582730a82160c09a83c505b918060d380b50c011a96087810519f11a3e349808f06160c7434785168d3331ac18e45c9892a2f62290c291072637fa144c51707c20c7205dc1a700ae1a642e480170176040c14480fb19ed0a260d385c90d32015c05d810300aa363c74c853d0ade0654047800b010606bc11e81da8177015c0298d47014201546c78e990a6e14e42a48543005a02ec19f86a51b320a3414480710a4a340c6c88bfb0a42361a352c0570036002c15282ef061601c468146a384921a9a350c1a7016a014c02880e88d33049c0298057025635a40928d43034e014405a869900a6015c5ee80511706023c18e869706423554304469f861a1822345c40f0d151a6e08780708a4b0514292468f8036002c1ee868e8b93014402b85c9192d18ce019854a8b93014402b8053024e32121b2c4c906b9069e1b285c9034e01440728632834f069c2e4805119251a2e28b808f061e1a8c18f466f80a601445b68b73081e141c318c6310a2d17262e48365034e19bc02b80e51a5119be2e480571b2d069e09581a68c63023c250863080e706e403945c98592069c2e48365026a014c6ac80e51a2517261b2800b00361724153843d00a20a941a9883b06a218f22e4c5c906ca0394028883b0cdd05f60a0817c81fb03f4280466f860e19ba2e4c5c900a21254337c6930c7b1a5428b45c986ca006c0058351060e0a921b2c3650036005c00585c907be0f841ee82a50cde032431e468989ba13fa337c0170016032402b80510cde31d41668d388cdf0b2c1638c728b93014c02885c901d518f602b805118ee34f41648d3a8b930d940478e0706390d962e481a70c7a1a2403183e90d16023c02b832106ca19bc62b86088cdf0fa43458365011e0c8403182c90d5218221b2c2cb0cde0b2c02b805500a60d941cb8c6f1aa519be02b80550d3619bc2018d8e8c7b172402b81a707d21a2c02a80530d3e37b46ae8dcf06d2065431e469f80ae069c1f4868b00aa014c1658d5b1b963e041b2863c8b93014c02880ef034e0fa4345805500a21a7c35085c906c61a6c33784031921172602b805300a21722350c051172e2e247ce469f834e1a261f484108ce33cdc73d466f811e0c8434d849b07461a84111866e8c03014c02880ea8b93321464b836508061a6a0d3c6710b9218040d3868905920b2c34f86a50816381234fc1a70d12180416482cb0d3e1aa634a8c508d3f0b2c164806300a6145c3498d63024e366a344c6010d12014c02b8d67024e367a349c08f06121a7c18f4689834e0b342e486710c021a24205869300c6015c3548c4f0c111aa603186950c111a4e0d382cd00ae1a4c6cc805700a6049c6b04693811e0c7c2e486710c02069c344840b00c61a5418485168be706e42f98e928d13018c04780571c1631641668e010d261a22353cedb1cf51a9600d800b06aa1a3e1ef82a4834f172433886010d1e069c35386a90d4a1a54047831f0d3e38ba354c05300a2) (ReplayFast.packedGroup 6 0x8fc481503b84fe0b1281cc293177240de6b38434a06b0fec1c3503385b23d6a323c4db0c8e3d6a818c2870cc940be19a84ce9dcb0e747728e3e9dc70e74771502d851a0e74815ce5d177140a61f78c8483db122c6c841eb89122d7a05cc28d1c7d00260f681eb001202e2812c1e503fd3b8e193828d204a2ee416d85a920323b8a813c32705b60e74812c28d20470d1417985a30b5940861938e1c9f93004401382a49e3f134c20e8f1e8ca70c9c329488587da221275cceb909f922464488fc8963b2c741d18ace811f1394047434993be0e744e140fd81fa0d2280fc1e509be07f2573cae715112cfe26d898c96132d341938b1a8fef1fdc495897b073a25423fbcb090fee0e8c48d4b0992420e844a34ae7874629a256dc9cd07422702562c08d06412b0e5628adb1586407a562cac5167e2b9a562cb0916360e6c5624b3f872a0e845694ae795ce0e4c59f501f96220e5c566501d89b2137c26d89e68c7f009c009841f0c7d406e16d8fc6a033264c1f6896aa02f0e6448e5015909208ec4835013a02625c41f58962a0270fbc1f68954a023215411d8912a01f048c04c80eaa01b10840ac500b9c6a0c42804c09b064134962698d24a00f09dc1745005891635222e0c2db0b813fd61f28ff4a00714b47325001891612727ffc0c302453ff619583ab06ad3fee246849c8a370fcc28d4ff9829605aa7fbc23f0472221a1e3c0f3078d3fd61dc8ff49ae70cac6b949e989b2137c4f44f8d84723e327fac0c306bd3fce23e854c966b0fb459a4ff184963b727f7c16302c21e926b9c3ab1ae53f267e48914884b13d421284ce9fdb058c0b087ae9fd70fcc1f68b3e8caf0f9432b4185899212fc0c24fe982c21ea20c2c18508bd2cf61f98b3c9fcf057c3e54fe59c4213ea7f1c04d054d3f8627984ce904f057441345e98bd2173c2274fdf87ae0cb4027804b06b90a0e23d82829d23123c7ce8e911e713f7626c86471f393f6e7228e649fb31a447b34fa79f3a3a447e74f8b9f4e214a7a2c2911ed21b967a285d88d931b24372479d82c605843ce46e59f161b92364c23904821b227cbc2411f2d3f5e12086d69fab090436c4fd3921e08ec4284891847222427e8c04f05513f3e24784e10a3519b60f2866c9f9b0a4c77c4fcb82be388a7d1cfa30b5a0d12448c23f11213f2611d88569f8f242411d884a9f8b3f1411c823f11253f1642c823b122d3f0e18982ea9f8313bc2674fbf908e090c3754f6d9eda17627dec1610f613eee12186e09f730fbc28d4fb784861bca7dac5dd0c153ece20a84db1c453ec60f284e90a513ebe1cf8974999b106c2478ccc9f5b17347d5c3ef08093ea611f88889f4f08ec4884fa589ee033c1c34f819f02245a760cec110b11b2611f86c88dcb1b0c11d86e49f47175c7b34fa189b613f27cfc6cf0dd50a0e013801305053e7620d848f08e53e6612188449f1708f47c546cf847e1b3a7cbc23f0da93e3611f888c9f17090c42042f58b4a0bd2141c28304ee18fa7c4c2a508893e0e02380849f03123c4874f7f84721bc27bac24112153dc604d80849edb16bc1a64efb9df23bea7aec6e9047a240a7a6c1610d653cee1498e3c9e6f09f41744033864e00ca76dc3e305f20d5c197832d1c693b66279845e9da31a941208c049d3308dc3734b3587de2cd2354ce990d513a8e1f1829d1da13a6611c823313d939ce1198a109ce308cc4ff4e51846223da703c8f30462242a6ffc233145537b611c823313ed28061198a009bb708cc5014dd78472375611989f49b5323c411889089b3b07940fc4d9b84722a2a6c8c4e5049614726b1c38f1ac5363611b86ee9b0f13cc1c140338836136c0194d7389de0e0a23cc41b09c211e26b3c5af0bb1183e30786249acb0ec41c14d63819e0e12572c39f07422b926b0c28708891dae120876a9abf183427e4d558c1a140264fcd55193d35762f38d5b8bf212726acc50719253216270848d0a352cae120878c96472c8c5954b8b97163212591c48d1645355612082390e892d6e245848f16b52c96245848f1649354e120876e9a8b122c247898895870e641d18ac29a872424482890b122a245c696c3271eba13646964c8399060e4c4ab4d41866e133a69fc2911df2183269ec2410e7534ee1f686a69a73089c0744d31802605c2696ce5109f93456739834c812b08cc52f4019803202540d64d1380960712681cd03046608e44f84d0391da08c44824cfd8812390c28045d5846223fa23cc5d508f133e62448b2889ff3b6c27f4ccd8562113223cc41b091e11e2665c2911c7d304660886be999302540144cb189163a12650c6f9047a244a64fc6fd047a245a64ec29f193305a4222460f8c1e39ea2eac5d50bd1193e005864e8b4316842f44c95873a0e7c5754a5797ee295a645c2370dc93226486823d0de5321e643824104721cd2643c6eb047a2412642c6f7047a2442641c39d0722247263dc8fb046e1be256dc39d073e0e4456d4c799492123c5284c7798ea0904119872298eb23cc639c2370de131be6348c6b8466090438e4c698dd608dc4764c659312123c4cb4c118482157a5fbc239048208cc38b4b8b8472090439f4b7991ea08dc3794a5790061aaa41bc39f07222582401c23d04621b8a3fbc39d073e24aa35fc8f9046e1bda355c6e5046e239a354c901046223a2352c6e7046e)))) (q (q (ReplayFast.packedGroup 6 0x25bc1198a428aaf2e24459447996d62bc4583902716a5027e16d847880330064759847b09a6027c1f285170aae05d45ba83e50cba2fec56d8e5a8aaf134c23d809f07ca145c72d84c507ca045c220835c835722641f6823520f9027e04f81ab07c2155a5fdc1bf179e09a2525c21f04b122ce70d86a7113a29144b4489d949608cc11a884c8067407427d860d0b52149411a80329133227445988a51f0222625c4ca4516ee093411a883c96ef23b447888e91dc623aa522c233047e26f6846886f07da183a41dc23f111906ae23d8eb309a6145c2618b75088a2dc40d5883a8cbb2f9432e456b9c5a0e220d5c1751cfe2b6c71d80810356197204fc0191d6611ec269856b07c241842208b71013e045c41dc1251041067e238819e8ad71104759847b09a615ac08c81170a2e125428584bb098a03947578b89206a2b0a2b5c0191d66027c1f38ec9137914965168a45142e130451041df9a5a25ea04fcbfb008e096c23d849b09a6145c2858b7f092a2dec41d80391d3605ac0d7808105d605d45c28bf904e22ddc08e8e7f03be027c292856a95b7008c73f49bd808e3bfa0c0cddb0472175200cc18107ca00644de8adb022e0d74198c3311cf92b6e5cf8180937b0f9433748b195b60e8c4de4899a05a2262142c28d05ed0606142847b09a600640c08d43008e11142619060915f22c424788ae93e30f844f890609a870c4c77f4b8f819e2a447778ab5839a0622501c50b1a490a16142847b0c7f134c74b4285956a18fc142818108c211ec2698b8e837706ec5018d42971f0f9c1608b8f04a60fec7588d6315853ac6023816b00463acc28b89f1892a27c45c44b8f82ea182255ac63f008e060477f4885910a221a31fc47b003211142ab84c31de9155e1f3849981360c72142c181003211ec31f41bba0f62ae47d38ab4830300642308eb308f6134c0d78081050a42241f090610986142c22282e7037612645c2817516f62e3c1298eb1058211c40fd8b77170605140c08557033d3b2603a831c93eb0f6c4fa4e978a163e1a4fac33b01f20ba41e9428580323acc23d84d3083e42248308495098a0f840128eb316e227c42088e97050a3b240938b6c93e339fc75f4969a0320fb424789689217242c11989f113da27dc4fa89fd204e27ba4dec9bd13820e7c4e1508f89ea2cec26747d3849226723e8ca4f07de28e23e7c7d10fca091c3fa47cd8fa61f343e75081a102328c0ca8da498f30cb483848c9920a08cc4f848c78746281a462c9470466289212ac09104a922d612e8c78914f13dc6a0403390fa232446388a7116a231443181e90065225644b839f11291a8e3518016967707bc59d4019803217d602485f4911b226445c839d11491a8e44686a3211b21d42478876a09b08cc438488da09a223224cc4990a2d422e19990709f0322e41f688b28033110400c4b3b83e200a23e9c24b049a1f4a31bc00b0c6d126624c817485130fbc59d401988f606fc00c80750092019414483e501863e041ac83b7211301d4040831c84bb39ec00b86a70c2a09242e68a4b04ba101a7c0ce13034a025a144c049010201d423d84d3054a009c0d681c902ea0a224dcc9b9091e26da63cc01718f208cc4fe848f13f531e67c08910949731e4525425d84ba1a9a843ca5f091e296a842ca51046625f2840c197032232b283fc3e51c2600a405f8358a0d341a411882390f6541a683487b492572854119892a963b420483f8b1ca10729cc737c2390fed2ab66ff8950952313dc7374215899a08521c6c38d07792686124824b13410d261a489d294e72b9c5398a91073a2ab2573cae707420e7c536508195e22ccc1ce8b66a0ff0e841cf8ae894030e845044915922a08e411888fc922b280448a49af93e209344d7507d9456290c50f8a4f205a285283dcaa307da2ab2517c325145d376e6ed8916a0f315ec3125077815202ac26749d789b2275a83ac3e502452fbe1f38beea0e739f408d507187b60f3a696c233149d242e48589011212240c48283ed2059280e11989f713ea27c46968a02a0df025c03a86a0967f13f473d8b3ea0db08cc531506b84661f8a834c2330fa5419e466824d11cd183e3078d48a0cb08e4543506384963a12830c3e10a2d417e03a81c0961b257c1cd892895af2c341d0839515ad2c36564839b16194176534839b150d416e4809059882e39a223bc19b05b211da82bc09104ad415620b8472843b138c10e504589be3f62808d01120893fde1498ff6884702d42114d5b8ba6356a4ebc4e309ca275a829c3bb1e013fde1488abe9e9f0a3c7a74fe7862a025a2d9c3e506b1108e0368122881f13cc267836d8846103a10ec5b31c320ca41f9836d0a3e032c10e41b3891606ca7e5c4171f9513fe26c84fe8f631f2c11f87b09e8f160c2a0466d89be19b2710c4fb1c4219f22fbcf470bed2d967fb890a96b701f417e41eb96b607ac5b24fbd9e9e1f127b2c39d1ec916861d58ee8836f06dc11f8fe6836f3ef442c41b3882e06cc0db85a12095404611c9010a08b4114489505184722612827c0c307720d62826c48f1115412e20b8474a09312244c65047873a0a445dc5045847e223a821c41b09d21224820c17b089d3abe06b811c8b7f3abc2df8472a07f009c19e4fa985b60bca72bce571f5224327c6c29112313e2e7c68f8a9caf08ec72b503d9102) (q (ReplayFast.packedGroup 6 0x15845b5458d8b1a10b203cc07903893bde1858c3a9ddf10547d84c9584722a525aac4d109aa1fdc269888d02c62c7c64a8b549dcf010c2a34ee389a613542a34ee189aa2a1c48380b70e6d3b4e27490409d73106c2448eb89d97122424e462189aa1882764c36f17293ac677c8ede8c0f00443034e9d8906071274dc3e305360d5a04cc099005139861468efa8c9f05ec3274e5b8a1a06fc32e4ddb805e065c6ed4e4d865613dc067838899a713542858cd29a930fb46a44e4589ba0fac7234d6f876e0d7a043c03d010d35b6439883f02c21e6a6aec0d71dd134ae1958ee099e73da41d08fe4956f35f41ee83a90cc301341ab456d9c7a0c947264555865219822a7cab71aba33ca0b2c5530aaa153c2b681649a530f941ae4d27891a13847244d018a26047255bc10f19e5085625f8214936f2adc4fd824d136d072e0e581ac99eb33d408581051a0133d667a810f1add33fe67f8ce69a430df40698025057d347e6758d21020e34aa68ecd1d020e349a67fcd29020e347a679ccff020a33ca6aec10b1ad91ebe41687c902c61eba4c1c15d02be260a430cd5d11b605744304d5d82c2057c41e402f805e3572720c021054d3836015806e980b30143734c2b829630aa5e9c3dd17a5378e1df80fe9bb73a340ed4d6389f211ba6aec19700b5350e75088209a8300ac02e4d2d9afa0f741db80f101d60d6410f8cc98162034a3c2c00f0f093276119887884f7336c13d8cde8f0b009415341878e1a1af40bd8784829f053c0e3818698f311fc0df4173809e05ca5f7c50b07b615322fdc28f093a17ec21646278bc6189a5ddc33707112c6673d86130a5e3fea2f5c4170bae17ac58c842e8aaf122c2ab826888e735742394b09872a2c225bdc5d30b5210d40fb834a8c5f13943178e6096ef01a40e3809696d709cc1594b638b521642344c68907de39125aecde308963782339c3e51d95193e0f481fc8017193c0058672969b364483c8e40966732b42258cba9633412c0ad819b037d2c267328ef70c192bc6241836508892b960408bee95930f948274a61890a3272525c4811dcd200e11c88028cdf0f543374a4587ae3c0a4dec4f1044626f2510c5d3086927c61f08c10937b0eec28445a7876e169a485c3b70821231e5728ac907462c6245ac3ed1cc122c603a81c480d701940358310914f0344443c2c1071111e6068821881332cec45340878132021a1a4cb4715e20e4c599409381263322198c32706950676458834880330cb419840178032005c1f3847b0339005e269847b0032005c45a8479038a07040a48886916b006423d8017038a07040a483e1110d0a267f58289169922be119891e913b10844de48918462092c4654887838222160d581ac813f027c3fb487f89ee40ba04fc2331075005e00b809f003211ec2698478904b08c441f46a3a0ba0e541d08a6a8cdf0fd41e845e18f6e0e8c3e040339c6203aa00bc033002e027c00c8fff2105079e0f38824802f134c23d8017006641842f08175116627c412a8ec68bc311ec2699061098611144859060802f005c4634283846628820ddc299065e0d7200bc461002e027c00c847b03760a6c18882830cde402a0ddc0331122027c2f08017006619bc0dd823b1f1608fc7e98a451fb906ee0dd88850d4517860198891002e0a1c01985e110fe31e41f488b490ff21fc11d81bb8d4606ec1248e85115e0fb444e487f9cca184c2c9860d10fe221c522cf8b207a08fc80d45e18066399414382d90bc2221c3064a438a3236ba443c597110e165c11982f31205221e17989ee90ff21fc44588871c1a39644414a0389e635024dec47b148525a67a88dac92173a0432e4017802e231e0198fc490e3092c124885a837726f443840178bc2027c00c8033002e280c230847b09a606ec16c831108823a04304865d82ea19745ba401789a600cc04f80170a16182245cc23313e5178611c8231047620fa1c6c24711c909761c68f5e813f0f941f0809f0066420a04fc3e100660f9c1f283db002f11847e2890b013e224412e8519002d155e1228e1a8067006423d84d3006614961f0847991364182019c019006611ec1f2819c83cf2f945dd81b516f5067626988ac8067006423d84d3033a00cc28b81e704cf3aa413441e7823e048c56d85e0802f005c2924033803200cc23d81c103bf09a40e48a4b04d500ce0198b1d07b61fdc23081e68357024418e403387ce0f6c230803304ce09140d5403387ce0f6c10f81df006611e20efc3e707b6155c0ef48b380463a720cec01908f6134c0ce88ad8a2e226e530811e83bf077c292c5251e55005e00b83ed148a2ddc11a884a907720ec50683a1144920ee1cf88c68a4b399430685a9046a228444d8897098222b20cec3e707b611ec00c81c508c20674133824503562c743fb81e79712291441d41ab8a4a027e0d581e716c6293c45c809f12f5079e44e8e84835706ac7328e850c16386473583ed12d208fc457419d803222cc58e87f708f607141ed83e708c22dac5c4409f96122bf45ae8b4d033a079c04f4b89847e41325b5c7f7148a06aa459c019116611ec0e283db07ce149623c85010c1a16a42928b07846a3b4a23ccb3308f22d9a459c21f1165290e00880271f11155e1ed83e70aad22ce23d8019038a0f6c1f384610aae077c1c588b28aaf155c0d5c1ab1133) (ReplayFast.packedGroup 6 0x6220eec1b103b9094667f8e30831f04ac66c40038122300c66d853d0ade0944671818f19aa0824001418f84a2163a001c18f19be000c66c42518122300c66d8205031e094466f430188b20274630849f19c2124c66e81950c6e111c22b8ce7060233ac283846f00020b24672844119b605040bf8ead0a6e00ba180c45719ce111c22c809d18c2127c2498cdd032a0c04000463788b20274630849f19c2124c66e819519b218dc236822504c21f9a31bc30108da141c67544938122124a22cccd9093e11646758321081a04ac676445988b237cc6308cd9060218e431b809703a234860948ce288b311646908cdc88b3073c22c8f6e86030b341658ce519ce09d41804f2b863e0f7c1904cd79cfa335a2c7c13319c514fe7c280ad19ae049466c418583de0614212405f832a017a15ac26f058e111c15a858f0a7e00c402e4f239a3633a26f9ccd919c2036c6f94ee186fa3e1276cc1550359124e22c84929d6f06f40d881970f3d376e093812919aa083c6714251836209446ed4eb588ba0b02757c0df19c139de13f82be9bff09e47914d6b8c8a336a6afc12b024e33b466a8d23881a0dc41fe4d218322065466d8b9318c1346e17c900695630f3473e4a5d99c2279e06d80df18c20b2c67549e5802638aa4dbc075024526d61ac86731e0d08ee68082350476239a2a7c54f1a35269e4db8a5d048e279a449c9e51562091c52c487190e226d412689f890e3092c12489a490cb26dc1258249134d2176438885d10ca0934449487190e2218c123887c936726cc12689f69a3f08cc4344d1789ee0e1a680c239047e08cc4324cff80260b0267dc04d019133de0248ee287930f2474f4c998492092c4d14c95849a3e423e9c24b0fa531564ea8a2d048e2a4a54eca3b13b2091c54e47ef8f6a1e743f74bf58446084a0b9c2a9004e05ca5f4c0111abd2ebe23f8f409753019403481c086d70fbc1b54347864a0e541a34ba589022e922f9c5f31a3d2e961f1829b00d52dae73a816a9683121471248119022345a58dccfb1ad6042c6914a9b99ee33fa51fc353055107ce013802503e50d961f1829b06ca292a4efc025067203ec73b49db9fca3d9a133c081090a099c71249cd8186135a45bc50b147d209e2418ef49017120c1508c988f1310840b38a4a8d170a4c7b3461797ea3a4a0cec4d309a211ba029c7c112e6057c426401580a6067405a838f174a03ac00a84d1019e25841a0c3a1123900561c780b5174a03ac0788513002a0d042088d211d6d0d06268805309aa1fda029c19d06860e3c05a8ba501d603c428984d309a213544e68227002a0d040918d011e1a185c3c4880b09ae01d403d805306fa1a2c13a82aa8d17314c0958c0a80a7014c269882718422e34627817104d2051c16587dd18621a2c62a482789a61354151480b89a605b42fa8c208f130e3c07584d101e2089c134815b00a61e24269862f073e2d523c4c51111623cbc0df462f9fde209c45b46179e1a02b4289841107ea39f21a0c9cd06822e940ce84d1016e185c1cf82330e59185e05b838f016a03ac078861703ca134406585130f12104440583e90c5e1e5a30bc38f016a03ac0f280f10196137c30b81ff048a202a4e6c0b5071e2e9407880eb019e087c4e682391dc1273605a838f174a03c410f80eb019e067426889cd073e08e454d49cd816a0e3c5d280f1043e03ac067819d068607dc4e6481b9d6a206a4e6c513024601b426984d1192a2734189846e939b134c26889cd16820e8456a49cd935608e453c49ab85ee3d8421a4341833a02dc1c780b5174a03ac078851306823c347578708901713445d7434189a20d041cf823313550d0605a838f01e203ac00a8513068210441be8eb68d170654345434186820d0c26984d113b6277c5b589e0833b0e3c05a8ba501d603c40ce880b139a1354119899e939b13540678ed8901713544a180cf11a506761c7819d0962134426a84b71016250c4a8838309be0fa427e860b1c32254c735824d11d9202e40584d109aa37fa405c1e5071e02d45d280eb0196137c27e860b1cbe07fc12284d101e207ec5d7419d97520e3c05a8ba501d6032c07884d109aa202c5f480cf044e067458d8947139a137c0f28617071607fa0cec4d109aa067460a83f11639067626884d5080606743fb81e504d22c74317c2450c5d2fa626884d51585202e1c780b5174a03ac078851309a613541be880b1e563c340698eaf0c821d945ff810517d13cae26a89431db3087c8324ba9975213544a1823314453ade02984d3096a12c4268846f08d63adc24f845f041207345d7c269044d2ea61c780b5174a03ac289841100a603c426984b509a2033c1be8227002a11bc235849f04d23b640e68eb6974b2e941a18ba9068602d428984d30a223acc7a881231d0230847af8bae9803043c0d34ba99d02302a5d2c38f09a612c426884b71e56202c5d28c0701b60e24759846b08ba30045d4815b09aa14440e281b903221e8a405c4d309aa202c585816112852e96795815b016a144c26985111d66048c5d280db1ebe2eb25d2c0b50a263acc09184d302b614440938ba51ebf043c0e281a69ea3134c0208171029205b42888eb3038116de2c285b69e573cac5c98bfe9e5702747638c1d01b6049c5e84f0382be211a77dc04f02e2357e01382a896d713645bd8d5e8ac3))) (q (q (ReplayFast.packedGroup 6 0xb544bb85010bd318542e685c5880a04ac204410d84d23044086895d05aa25dc2e2896b0bd20fbc4c945e985aa297423f8bef132214fc4a6810d12ba237c4bb45c5821a25743e282d512ee0fac202810d12ba0b544bb82450b8a386476e8992821b249c0868c02896711fc133c5e90389043648889f1021a25fc7b18d54821b27c4086860d1cda11844c3410d89f227c4133810d1275099e2d48597051a0bdc1a68115002e1bda086c57d0b5227c4133894d1ec625fc4c984d305aa25dc00b86f709660f644b58653021a3952133ca5d09aa0f8c13384b293e30b544bb83a312231a544c848f98206304246fc4dd073e391a3e2c2d512ee0e5c493462d88fa334a2f8c2d512ee17c43149029130e214c23183b912fe3d944a645f185aa25dc1cb85f085ab1f14316899105aa261c27689f1131e0764829891085ab27c44c782d507d2349c4c9461b87ba0ed44de8cc90c360d6235fc3b70ce518b64c982d507d21a9c12288f9049209a4488451f883a292a16ac6bf05aa25741d8841085ab27c44c782d517f2244216acc3311be264c35f8411071e0eec49389910f8a09a427184fb0c16397c70c86130b26091428f88f903d218b40fe8369032a0b52619cc331d562442619c9f10f8a07644c746bf87c21afa5c5c3a10981214e2768f00896712cc37b82430a2e12144294a87882a3b4a4f8ca8713e22642543cf0b150e3c4c5c54ba187620e124f8c9f11822264c5438411071e39943098593174213e4493801712fe0c4c49d828f1cc20b5c4a68c1780c62f4a5d0c927150e145423d847d08fe25fc49d8853051e2e8430685d31f792fe60ec87c49743264c26c84fb071e1042485c3dd121512ce37b850b1d4212cc47c80f512d52a1e189893b150e2534493828d174226445fc896b07ea264c584895c97f30c4c49d8927150e25341468bf9174226445dc85af0c2a39944c94bf997f2249a601c94d1cb230425fccba113220e844a68a87950e0f7426a8ba11322264c73d899107d2182c70c8e6b048a2e8e0ba851697432e847a484ef075e11945d1894d07ba0cac7fe8e2d174f35741c44ba387d22e84277899308ca261c233897f082a26f482988df12221a5c31185d3056a2e8a5d0c9271742119c4bf4ba192ba2e845d1c31312752e862328987056210542738e690ba2177422887c502f626f446f4b7787423982543c47f14bb2e9c4294173809e05ca0b2c3d909020b9414b8310806b06440a081b9006a059251fc4f30711113e20d848f089d13fe095812909fd279e54980b70e8926c62458d5b1ecd17de2fb849c90f70f8c1ab4805809a28fa3ffc41d1fc11fee0f9827e8433085c10c81cd08ad1f861958ee906ae0134153827501ae0e223d5c23310f519162bb81f88c8708cc4354639855e0e2231bc2231a0917a60b6817108fe30fa2e1c2330fc116de83689948b03284c119892882af16040ab88048b3301b40da89688b1f24642c3c2931235055e0ab8581051a1fea2c0c58702ad15666198f66874b100c1b182b30b6e0e922a9c247049a29d22a8c11f008a047229fc47f19a5124e0228f70885f01140424379934226c2180c28916cd0b86170819703223242170cc8f032a360215cc5d30ae23dac21742b787c63fca15ac293085909ee14e801a84df12140e241cf897e133410b41c79f3a106c2f441a388fe121418f418f86563a6a0c1c3ad1dd10516241844481ef0a1c16c8ae481070e5479d407d846a23ca030c09b0105017e1f2807d053a0c4202bc2711e65001e7bc8e7c8007089c28380ea80033e1402b800119ce0df40c74001800233746f98c61032a015c1b080030a6e16147568a5d030605fc00382b6800737cc630800119ba065452e80608003015c000809117462e84067800319ce0de41c085c28007015c0678001012237cc63080030a6e00bc6b5400380ae033c1b08001012237cc630858519c2279c3228cdb032e00bc00184470571015e757853f01a637cc66c80f1040e348202ac399073e2a1a000c3010002339c02a844705863b840c7405580be33a4677800119ce015c0e38f2f19be11c402a8cdd028a37cc63081950a7e3b342a985590aa216642c081a30922126c18f82ef05c20efc07b8cd6838f338c0948cd880bf017c671800119ce2e540998cd506fa04dc676405f8002339c13e80571be6318402a8cdd032a3cbc66f82bf055a111c68d8ecd19ca3ab4018853700be0b3467583731d92335409a8cec831f063c676400180aa33740c18df318c2065400082cb19d6357c66c418388960c04677405580aa071c66f81cf19de2e8c5d0818319ce117431582c1055a0a04674847104de18ec43f815119c109be66f8df318c2336c0de81970925060e0c18f2300aa071c66f81cf19de11c40c181cd19c60ad4137827b04be336215acdf318c2065c66d826f828e3c9a0c1cdf318c23394164818300aa071c66f826f0c763adc66d426f9bb633620c1c055039e071c0e68ce31be6318422381830b1e33a468d8ce5006209bc16482b5182d163e6778cdf1be6318423882b50ffe0b246728f2719b606f4249c1b10f550ad66f98c61032e336c6708f2719ca0ad467580df0b1d015602a8df318c23b0c6748493032e336c6708bf90c8a0824671858f82663352249c05516ee025c66f830119de11c43214459863e3cac719445782a6) (ReplayFast.packedGroup 6 0xf440798235046608bc421819b08fe3d6482f831c90ff376c4f8887e8fa71aa42118a0f140e28341348ea5085a28147ac8d5a8847398c35481211d5e2fc4211824d12461f4c1c786a68fa7137c1898d0704661a1c48c4423941e0e2c50387d307c2399430685970b520c4c502829305ee108c1a64719924e0fb41f98ad2894f02041f3811e82430484495442b876e2712090ced11d5e04846ae842b046624b449484a7071e030c41d44a7849a1c62215cd5d1d5e048450788e9142e10ac1c784a7107739ac0409074885739ec30a85cd09be10ac50584a7065a34a41438d6b1e69129e05a8d6b094d10ae4d68e631419048649581211aae08cc4968929119e0934215871999620432215c38f0d4e1fda090cd5d141e281c509899d11d2285c272824103ca39ec38c860d0c160484505842b071e0e5441d8a0907ea3c42215c5e70d0e3be4502828715ca0b64508848b20a904862be83270a522dec215828705260ae40908a048bd7122c2f54121816a04824d6c3ed08091f4e1c7883b142e1a9e67786a682430f9c09045538fa6154c4d649c587c2302408e8eb31d2a03aa2a9c7d30aa627b23e9cc8f048e1f4c4e24cf199e223a2757c8cf04662672750c3291ddd3a6628a81c49cd70f941ac835f065e0a9c02481228dcb08cc3724d5fa02e24823eacd5f0fa9398e1f286bf01860edc20880b30239398612087028e9b09043a6481190220904121884290231b9c11f86ca8017002c408473580161cd219dc00b06750ce600583388133002c04c435b80160d6a648c00b192118c600586309327002c4c9436d80160db2207c00b081d37fe0058dfe9c9f002c8474e4d80163b3a722c00b20fd39060058fe69677002c59d4e33801641ba709c00b1e5d1f7600587dc812f002c04b4029801600a2701c00b1c25240616d8e028e63383439882411201383611c823d0dcd37ce49282410e9d020e533808314d5376e11989209b03066c7ac4d6b82c21f5237bc4a905691b9611f8866885b0a4c37b84a3094a1b9421646879f9a3b7a1e3c1610d0d04860408ae502420b641e34d5d9aba356a6afc2330f6d357611a82331085356e433823f11d1355e1198e989aab1c6412088e89a4f121404081c29a4308cc0864d1b804640fa683c2331235248e119892295d72b347fb8aea99ff0b641794cfd852629a2678c2ed0fa90a5614a887a99df0fa47884ced873239125c0c1911701023e0bd808e99d70f5c7794ce9810209ba225cdb31b4a112c6dc4cb3832e32ca673cf971f6e213a36dc6db04822152672c28f1355338e1f2835e9637178c769481189aa41dc1a786308f1705ec80f477b85b63f72317c39f108d014e3178052820b041440847738ef61dcc1f9878a820b2c6c087810519e12d5e8098b5712c927660d88d069127364c0938d5690ff08cc48e473b8f2e1dfc1f987768e6f13744ec47359c260d72314c24d13fd026643f809886b7264c1ad433b8a16133c19cc33b067200a2055c0ab0c0110c6232889285a713c411182d3071e1422169c6370e6e192c39a83250e620b4c39e843108c61cec7d1873e88630a4467242d389e2088c31b87370c961cd4284873109ce0ac4314874108ce1acc39d8ce30522064e20a85ad0bae164c2f1843105a6064c2284629937a1ce431b87370c961cd43988745132218a4814464b844613c43254ce588c61cea671c73507661cc4665873699c3136c75c47339eba08e43994b61846e08cc37d470183d62d82128ceb508ba009c12880910311040608087010e5d337e20a816108612d5e4be83f312ad2cf659e8b5699bb0fb41f58adc912f0e841cf88969757090411f8baa8dbb057c0b088588bff17fc39682350db9336e08d8f791d290f260598f0707920d6266cc081090a402a5b1c3931c7e2d8c1674cd7882a39a2449c46709de0cac1d58ffd11262e743f082950581335619583ad06ae38b44c3452380e63b142914c918656060c1d68987132609d41ab4c8f8fa6285a63dc00d1c8131b60ca815698c31dbc1d0875498671fe40de4c03804a004c0644bfb858231b25fcc1cf039a12fa5f7c8ff0e5e02dc5164b53809e11042a3410182021c065a98745049a1c025d3c32b1e110e361c688fe96a70924123871495c7386479c4adf89960862399c2410e6504f64b986f3027a2432449c4ef174e2e72438c87111252b4663d8ab7846609043954a99815e034a52ec0fb07a527c61268edc91df27c447782370dd927c612082330e3d276626f84d913b1181626a860493d728e4119896089d7275c27589ea93bf0a245a94993817a0314014444f89c2113a4c8c3931f59263e2718fb885cb0b944ef423b835e08ea0f3cea903cd261e1d68e4c92ff0d8c7bb497788fe07124b5c32b156d257604d8ef6929b11fc5fd493b818641d2212c1ef0849249e5688ae307de2b7a0a4c16d02e2052472746318096398a0dac1b51c190c160248277060a0a9a25fc4bf0c6124460e6818c8f8b09d415346f785260e7c758426184c233f2086c10d15311a261d587e1173917c61f78f908af711fc31041fd8af607f216ac4eb056210540bd8450821b0b544bb86f712ba17c41cc810d132117c64c9810d13220b544bb86f70d122572086c6f712ba264c16a897707de04344c785f1124d1bde60186f705aa25dc1cf89108c9f13a432746f79222)) (q (ReplayFast.packedGroup 6 0x11dc80a46b392860e6c48d46a396be250c1cc89468d0f2d2443f428b8c060154145866d1912137c20b89db1c4200ec004c4df09fa18342d4860b047a321c00486ec85171a1c4df4009864a0a2c1a380090a511a1e30184df00aa13f430682391c42056c4ed82870bce105c118882508ee1a1a336c23900a9180e41280550c06200c1c784df09fa182c70c80c31cc6338c1438fd90cd9180e02a86031cc6200a301c0551006137c27e860b1c32180c336c23910822562301c0c309be13f430685e70ba6349c4ed8287047233ac3f68b571c8d113e5d28789115e3a6a142c6b3089e1cf20fbc287082503ce14d8cea80ab0154355408383ee19f202ac05509be13f43068083006603cc351866d0509104e2408664850b0f8408e812300661a8c4128f0d00da165c26f84f90906135c4db8603082629ac1428a78882716a41928e3d08263582301cec71a71104e2098d7f0c0519b626f84fd0c1a16a42b880b5068e34545358907051a08fc6ce8a791106056c67440f3919200ce1f080c3076e04746718f0d0542403c019408389be13f4306857d0ba60154079866d0d7e020c26b882481071a8c2d4808314d11afe26f84fd0c1a179c2d485d3016a356c1a384171ece19f41498a7919c23ae2336c05509be13f430685d30afa03cc54584df09fa18342e9867d0b521fac48240f387c21afc06183b71eae0c8c091811d19c603cc1438f67153e38741858a7c80ab19b402a84df09f618342d48a9715122a5453680b914f60d1c05a84d716c92a5e33680551d8529a65458a9714de02e453e40838b52174c5348e45010529a653b905914d119b670784df09f23b0c336801715563a1c2458aae8cdb29b43368aa69d87137c2f484fa99b304ac202466d89be13ec30685d307ca030c20b8fd920b20a1c32b8ceb06460cbc412866d19b2240a75cc907047e220a75bc121050e3d9c7354eb5847a3dfa39ccf750e7135fe0f28d7e9d6308fc0864bf7881204ac723444f82f6113c3a246ab97ee1aaa05fc0c7017e3932757c1ab031939c615e846a9cd708e46444841930a3fc44b9468791da1a1c47547ed9242416449a47e984823d323f3c4df082e1f9c176905b12051f9e3f490590fcd1e763ce87ef02be21023f5c16103ee1fac1a387ec9ca329543438a1c98cb31946c889969b03269c4874d7f83d2239a69ecd3d12192b966bf823915ca246a693ce21082e276c670c15b050e11da4facd8119c1270620e89c0885b0e7c21644eb89ba13aa4dac02513e9226e287889a841b083454c468989de1a220e3c48f038d225600c89b4911b22544464ae5882e3d9c33e905919e60a1c0ad8477125d027e27c809e88ef349c23b8ae4912f24f448188d11aae250244ac895112e0e8c4504e4599e612947a24ddb802601fc026900a814f0ba40534b139cf617ac3094a1985220a3c50c4add82b63882567cb1315ba0e545674b1387360e845894da3929e08cc5144d9b846a08fc47d46438c86211c11a88ec8c8708fc3214d7f9b3625226b5cd6b1ce2244a6b5c2311ee526fe4df89f9046624326adca97068e2a2a6abc48b20c52636086890f03da2632683c0c31d0234b2337c0f90cdd3196632810c8dc7341c37186c299df1f041cf87ba8dc708d437146cf84821b3a5afc39f072a255a59ac24119de1b12077cb3501dd27ee728890e934f08cc11c89fa90cb21944d348f5847e08d447a4b2996520e7c5af46ad848208fc3564d559f5e252a688cd110d5a08fc3574d118482090c3cc43d186660f441e78bf31e6e0e12583cb071e59216e42d8235046620f242dc85b047e232a439c873109f23d411a884e9a03024412c8268904b340411d88251081341e1218cf1846e20fa1b5c32506d533be11f8fba93e327c40df4c8f814e3bf2602c48517a92fee50b8ba790aa08d447d4ba181362574042835d01ca21ea563cbb912d91b6e36d8ac704861be25a4c39b07422c2a59eca8b074229ba439c233047e21ca3d3c7a7047e1f0a59bc2991c892c26023804b02452b560678ba0914f0cdc4534a138532284a569c23f1fad2b1e11f86da94b3214411a88f6944b08fc1198874942f08fc64e45c38b861f1a509c41d054222d2508ce650c1a16a45848bb9166d169e70189930b4d282e6888d7f020e368a502ca230732289245cc8b9120d015602a8a95072a2a22453c4f7114d27c67c181c092d713dc195896a938b0fac5af481d9dca20720c7c3ad031d270620f8bfa937f08c411c88f4935b0f5428b41cf839e115a077cb3d169103b607680ef133b00fc71540a7865a0f5c52e80a707a51e6e4ce8233047e1e6a4cec7b3046a1e624b5c4d5099e143c1ac48df8cc200a245ac4d51c06393a3fac7cb04721fd2457c3e3065e380c4c9829d06bd21fe56a8395158d1f4e4b587d28cc319841ac422f89b208ba42fc96b07521f4e1538ba68d370fbc46f456584662962207c335081d108e1498fd882430ea45d3409f813e301411b8d55013f0484211809f0aca0e3c06186731cd61314302456597e239943058e190aca1a6c1268ddb116a22bc29f8d5c8d372fc45078a11082e13646784565933a159429f823510bd15964e084d9137e08be1f68e46813f108c04f812108463abc5f88e650c1638643e9824d1bb622d445783db1cca182c70c824d1bb622d4457869b07d207a4306856510fe) (ReplayFast.packedGroup 6 0x2ee2034c06900ca06f2480c3ad1dd923b617d8191195d23265418ab905b62a8a213c14b084d0e465278a2b072228e2457c9e313a2277421689c6912f394451348839bba3ed482141bb864e28ba079c0f3037521fe5888b2705622b3241cc80f15d520d667a8d1d000103f607e839507422b62414ca05072a0e7c5184247848e32644d9482395da2afc16d8ae0900720a44118802905337dc66182cb1bf1208e16682c71989208619a8fc09027421c532451d90262c94591424794a22abc12389e086f30de454e41fd89ca14740fe862486f30de412689a113e5204e5988cf9165d203e4078813163d207662a89af0492092c4cf4813851a0a4457f480f851e0a4457a480d8a1626b2401ccc7059237ea180cbcb169d0a26144830113be0fac5a347eda03a13f23f4ced903791f9e13f8388838f13940bd81c68fa72c5c1468afa8ecb0a3c1488af287530ea409082750fa51ce640783ed10191cd60928127104230645b6473389d205ec39946038c0620e2399c2db038d1cc65e78e5a8e33009415446f787c60c42373c6e70322065465446e7996636aa359c04d055107864148813103a20d202dc19503c23a3402d46ab95ae2d14596839315d919be38c892719ba2ba2301c80905b6208a279c291206e332a254cf6d0d39108e1468b6287a3356464d43659c9a2cec31e40c78542031c67541bb86ca2e9414d83e3090206ec80580470e6a1e24030436d85ca2cea142cf2104c30db4727423d874610247218e16806700cc5784009801208f44668233133508f611c822d8462232a0f6c3bd1b9d063e254834a801300242de41658dee2dea019c1690e69002641280090c06137c1e884fd0c163864142400987a200cc11c808107ce002411e818f09a6121430181ed0a160ccc116816504c219bc26b87ed09e618c40e24261847208c4476826111e507b626f84fd0c1a08e43058e190b52135c05a842312a607b44a744238d5607b4496842312e11aae4b68423125109861cf82608c070f4430184f9002e200a34bc06900ca070a301c825047b00cc1e8823d10050f461e884df0c0613f2336c50b104d18fe1d6832b10f5180e6b5852d03010fd620b8fd919c219f21e8c82507a213e400b86aa87a300cc18983d1006608f426f87390c7e34f4643839f1c421fa447343d1801200cc11e83ad06560f8c1ab82870626137c39c8d3d0e620e8c4ed423d99d2056c26f84fd0c1a174c33e89be806708f401984df1f8a1b9c8084033847a1b24019823d00120ec426f83e108220fa41e884fd0c16386434b8fc487a313e400b8e5909be40f43b28e568517106c2478ed2850b08e465081ed193d08f6142823d09be13f43058e19030207b46b5423d87ea120c26f828509fa18342be800900660ec427c801707a219b4643823d04721ccc14586ee88470e8472a43f5801200cc14284df09fa183435983f50c0608e426f84fd0c163864211894103da24f2211c4df09fa182c70c860d0ba61a2c21181ed13011ace2e98e591d6d0fd6142803300120fd43598c870e66137c27e860d0ba61a2c73546b389be13f43058e190c1a179c2e983b107c210441f4869715ca108c5808f691581108e26f84fd0c1a174c345905087eb11fc336803287a30f541fa83d085d73e8420d848f1636184a142c2eb0d66002401983b109be321c39984231a7a1cc41d0828d09f6183430985a90a5e2ee41428e152002327a142c4df09f6184c2f184f9044e311c2308d25050a0f5412089088847321c26f842285d700cc359800909be13e4175801709fa0ec430685a90bce1f9c43f852d150a2a4c5528b8b14e921fe5478a7115022e2c55048418a5e40023f3cbe707ea0ccc3f38f371b0d1f9e5f38d6b20663602175c6b309be0bac53e8a7719e6299a175c03307c21acc00483b109be0a8c3b28a8b167a29bc146841107ea0bac4808a9e8ecb3f641478cfc8dcf13f4296c48b0a591ace019800902420a1c72c90451a7a120c336cbd30787094c0ba4033878600cc3368eb507463832336c3c300661ce41d187308c7f08cc64543c38066002472c83c309f239ba301c231047223b21e1c03300123964573428b864e408416d8131078500ce0198239051500ce41284df09f618542e680330b8a1ce202ac48319a500ce26f84fb0c1a16a4019800900aa03b42e48bb90d520a34481823313dd17266ea890881db120c31f40559cb22322019c9bf09be13ec30685d30fcd002633680ed001201541cd803306831acc1ca83408737357c1d1839b12ad0ad6503839b144503f6587839b159503b602a88030012015427c801701da40446ab8fc481db01540048603056a1b9c33684f9002e1d9424083df09a6020426b811f016a3c341138841064a03f4143841301da2e4c2e4484192be355c4b147ed89be13f43058e1918ca27d44c64765929e355c4a946e78c06137c02a84fd0c1a16a43b2866d0fda1ccc11e86ed01721b9a3f6c23d0dd51d9602a80090c0619b401d84df09fa18342d488970eca355c4b1892d0172254a3b2c95f129e02e449447498eca1da415887488fd702e448f46bf9d660712301c05500120ad4019c03310050ad63368055051708c413088f2807713e400b400980aa180c1458239001225641ca89488013137c27e860d0bce174c20b8fd91c460a1c01d815b0d660e5415a89310012))))) (q (q (q (ReplayFast.packedGroup 6 0x41641f683ef05e60b8c167470382c221522c3c15f0b0d1bfe73d860d0ba61e9c0b2823f0f761ee4345810c82cb174c3d087990f460a4c0b245878ba608fc2c384348de3051449245878b0e3e3449745879e9e161a377c29316ee10d40b088428dc70e8c20246db9d0203841af4145818609ac0a28d2c8c5f1b6c029862f073e33bc11f87a28db710d478e8d55165239ec306823f05720d0c451462f80a6057c0b0862e8da713e4371455b986a0644613442b8eca1f4a121c18d039a09920a2c08701c2302201dc03b0db6090c20e814508c2156c405829909a61bb4369831b018610aa2adc6db083a090c0a2848300760714024855b037d0ad611982b5072a2802376c50b0cbe0cb472746e38fee08fc446421981a20862121c24310491b6e36984f9002e11b21adc32b075a0d6a369c24314ad1b364f389168d8f0bec4768ca6817f132405f8d2886cb13242618ade84ef0a8414c8364814f323c77e8a4504ee029a2bfc57f02190ec61d8810c8ab713d47e482a504ea072e2ad81cb08bd1b1666a83d70d811b0e1db890b191e0ffa360c32b075a13dc06790348d6b184c29786718d822fea121ceab0075042633890008077042401d86b50486216a360c6c1046608fc5128ecb10ed1b060868ecb14b11aee4058b36848700ec08482430d6b120c458831e8d27155c5834647846620a2217c23310dd090e121823f048610bc0048233160e155c43b442f8076327412143b1847e2aea121c4df021a00ec27e86130a5e090c49e90011281090e26f803b0d26090a1c5cac7129d090e01d84df021a13f43098bfb10822c1a0a7c84b046a23c201dc03b021104fe0868b3f0c262c1c52c85e3051501f603e884c821304fc084814f113a295c4a686ce829f042409f889d14ae25340a782431669053e121813f0212227452b894d029d090e52b8109027e2274121894d0dc50bae4ae897684870424121813f14ae0bac44e894d047e090436186d285d70e841cf874c848704fc230810914ae090c1c58a57021204fc26f84fb0c1a09043058e5f0b52118444e818b08f6134c406864712ee3acc21786e707620bac3ae874f051a2842217c6b70d6a0a342174647847e1b2c35d828d0d990e2e26f84fb0482182c72f86c10f1e0bae0bd838b203d090e23083a104821d3c35a875105d6318209fcad1021204fc12185e10d8e0904468810d04821b6c2698483101a235c19382db0d8a191c46e46c5883a051436288ce8d8f1c4c3708705166a134c241880d0e160c9c16d86c70c8e1c42363c41d028a1c0c362c2870742408a121c13f0212090c2f0c6ed11a5090e362813f048223642f088d1073e090c28046c5827e13e4382870d073e14042f0860d0906165c3c5413f827e090408486c709be1b12363c13f09be13f430682410636184c2f185a909a61b1c35b875f047e410c366875d0906107440681450e8e1d6c14389048d8f04fc26f8233047e090434986c68d8b1d5c3498f9e8d87066c408469389fa090e30685970d8904fe26f84fd0c2614bc08686ff021a137c27e86ef0d2604fc44184fd0212090c27c87f70de210743618287028a210c1468f988d8718542e6860d0b52165c1a68111022a0bdc2048934827f18542e686af027e0e7c3614693821a137c27e86130a5e1a4c37f8243046e13e43328483107d1a4e377810d09be13f4309852f0d261bfe80086fc8d270a1c27e8109048618342d484d30dfe211448c84830742203434946ff89fa090c30682370b2e1b1441f46f189fa18342cb89390d8a2142377c10909be13f43068597125e1b1436746ed84821c1a36dc24310791aee3678241047e203435d46d1848208cc37f46bd8d5e08dc3d946bb97721b42349c92f177224ca2f0cb35029f3eec41e413f8d7a1f02084ca57027e178408486db08c2053c13482450dda137c27e860b1cbe407c0bd82411be60e8c0c3414f94ae1aec36d8c79029e25dc75985e10a7e042409f86e7075a09a4377869304821c24676870a8ddf14043058e5f048a407c0bd84610dde066c6f946ef8482061a376c69307463982349c2410e19066e28086150b9a336411e41098bc21aec09f810911a223644678e17074618342cb86c512ee31e429f8eb3029e235c3738ced075a2352084c13f0d76137c27e860d0b2e179c08486f10dda118463c853f1212066c483810d05b61a4a376c6f10d8b120c27c878a8213178435d86c50db625dc63c853f1d66053c3739081075a03941708e9f02121bbc67686ec821304240888f431a311e2e0e2806d20620bda362c13f18e917862f086c50daf08cc35846c58482178235ec2410d79178609f85e10f821abc28086150b9a1b0e09d84088d7704fc35d86c28d731ae436646c38db6249c52b8d110d8614043058e5f08c2090413486c50dae09143c546c399e21b0a493c23f0dc51b6e18d813f87ba1b6c2418827098605140ba81bf1d1e072461d813e8db70f7436d83b70632249c5f68e31018a0d7a493c6db07ba197469246db8db6126c18f809b1d3a24965d586e2923f13e423646cf8d9e3efa378c9350746246235dc81107461aec369823f0de11aee12186ba921324941d18974920f25941d1891e8d77090442646b984860904422461797721e02308c6170c21154e1bc855305622192217c6bb17721ae20d6c1bf085e02440d649058742) (q (ReplayFast.packedGroup 6 0xd60a08035032205fa0e8c1d10fde24340ae8888830b0e241c2833307f5017e07c84f500bd01ae02780490389017e02f80c3030a10a441d838f0a0218342e9832f050e01aa197c3e506ba006600c811c830b10a40b68145104901ae21a8f6702b604340a2823902c21fca02fc62d00be10a4035847d0c4101ae75183171c6205d40f3808102da197202fc32f06561334262847d07ca135473b8e3500be0614701806b069e135c324418589aa03e424f8184860332f465f83c1191903be18080ef16851b2e14989b08d23134c34846ad818635ba1bdc37b06ea052a1a4cacf06911a361be8f0c860303bc18042fb85f61a340c888ed06ce31fa346cca706ce31f217dc2fb032e065434646a78f9a1f3a349c00f0e311a462408e1e8067191c1f280c3006517ce41a85f3058e2a6a345c3ed0ee1086627b8b3b043200a2323c4830842059c222462f8992202c701460587da397472a445f8296117a23cc4f708f1169e1f78604876f0f741db85a71c060a641ab462787ba3242302c4e31f9e189c66645ef865a142c26a8fdf1ff117ae1f78437880a3c6464240bf886e02fa2c9c3e7090222b22bfc78d0afe261214fc297053e2cea2bfc0b71641156e0b08f0281ef26c407b847289e7058427945599fd221420c9c2b10326332a293c5270e061eb2293c15f02c61f1a292c7391031073e27884d1039e084a23cc1f108f10db61b6833a89ff0a4449744fb8ab23c12273cb6111fa090439644af895e215c11a88fc895f08fc3d544a3864a139c2574311972a38e4188449192f620dc4a8445f82aa06fa07ac0f51429018603086f684b32bdc1588b0283ff3d9c08641d188521e720e6cd45021905662518f1681f300e4004409f934e27ea01cc5eb0072027c4e680f8827f0c24185852481f303e404f8e590bd503e62f5803907ce027c061811d0e6e006444a835d071e0a1c4ed83b0814305e4318409f8bd600e404f82691d4a3d6204fc5eb0072027c050847d1c95027e04f80a187621a4c5fd409f8bd600e41f381ff08fa04fc216842902da1924680826917ca096413581d1039a38c4369809f01f20564258845f055e1e6c24880a10dba137c2bf8ede8923136473d860d0c26174c2c982cf05221ee43568fcb0219056672d851681f305b427c8e97097212c40ac845f01f2156c60984ff0f6103e675f83bd01f20af4014413f83fe124480e84fb0c1a174c293813f0f35149e33e810d047e1d7a09fc42910c2058409f449188524074348862e885b03045ad44198c8e1a8a141c79f18ad07fe3dd8313007105e60138d30807310a46b185eb085200e4375878b1cc60c72050c60511c900e624d814504d2056c122842d050610a426c8e7b1c36183430585d30ae2397c33e86cb021a22bc0f2901f1b3a3ecc711843503fe05e401c80a10832124429385ee885b1f4c2f58269048a05140ad842907c22c24259806d013e10b42bf860d1bba33944e5457f8ba619f42bf442d89b239ec353860d071e174c37c8233021a1a2c679892e85070a0c21647d388521baa37cc4d90852225c50c8fd88dd705b40a245eb8bd6295a370c7510dd117ae37085eb0ea11b862f586e88c0b08fc43145eb9822249473d86130dc212142f58ad10dd639ec30685d3182219f40ad89250dc210a44bb807f061a027c7b486f90c0a13145d0826a8df3090463446eb89b230447ec8287124a39ec30986e1090a17ac37587d30df208cc39547d387c61814262801b06ae038c07284948dd739ec608860d0ba610a404f8f6918d61baa3ddc4291ac51ee627c889f1142223411746e188521b823b8c3ef0ee11ede14889048043009401047259e3a2b8c2e846e18f6e1b8439247b78d061b8637082410dc208dc3d3815b0f6e388c20b810c8f6f137c46546e18f4e056c37086d109be1eda370c6e109be1e9c0ad87b789fa18342e98435051e027a0d6c1ad03890d2e149834a8f4f051452b47a5888e11aa3d1c783048225ca216c97d12a610b44a0407d971201f23d0c4d1104113ae01288a6881f0d842754295865e0a52010c021081d17c627185f08f3f0b24628478b80ea24ea378c6f116f11d9636b86bc8d5f08dc35746d784821b5a3afcfb311810a0e141823314a210b4516475184821d36119872e8d5b08cc0b0867d144d0516356814503be31e2392c2330e37090438d470d84661c9237fc16114411bc611982410e491bbe26f89d48dd31bf411b88fe8d9720ac403842d10291a2e82c868b12351ae647b82370de91ab601d8d628d071ba411b88ea8b0f400408642e38aae04320a2c145160d059611f823310f9051638681650b0e08fc68f8145047e39ec30a85cd0c26164c30685970ba61a0c3d282e30f3d1a0e11f8e7b0c1a174c1198161086a0a3c4334145828a08fc35c86ad047e39ec30685d302c210d4120828f0d95161e0b28e7b0c1a174c38685870dde1bc434187b88de339ec30a85cd0c26164c30685970ba61bc43e082e30f6d1bc673d860d0ba61a0e341810c8ddf1bc40b245879cf618542e686130b2618342cb85d3108a1bc4426884305c7335c17141659cf61834386803b0b0e08fc0b2823f1cf618342e9823302c210d4435829310d1161e3778e7b0c1a161c37f46ef9cf618342e98845108e1bbc3cc470d8076399c01d88f48e1708fc383c23511fd0b8e1d18405051e) (ReplayFast.packedGroup 6 0x67e14084448323107c222415f948636da0a6cdb9032e3302037c76d0eee1d8403784228287065465b413983c21ff2096c4d30ffd047e0db882f117e05744c24117852a237a07bc48b01ed043e03689aa8183047c2a8800b8136002a054c8e102f61f1a052cba7132e39ec30685a9018202a44a7802112520e841c5828d127a164c56840218182134c01089791b3620342418854804302a44a7839f0182029401d840117f6140430685e70cc6059c0b48339021a142c26984f915a226d40c889970d36257c08783e921160b6479b8f9d1312008412e81f2821f02a44a7839f1f2503c61ec84810a163bd2060c9811ad602b6755803881532b444cb8e7b0c2a173405680a912f20e647d540ad9cb2257a054c0a9161a396456840a9814a265c26c80a9130235ac0a28add021902a656880a50076198c5d383dd1612059c1db40a595a202944cb40619c6a0182052ce7b0c1a179c2e984d9021a02944c0867d07ea149a052c59317f5028e2459002810f05ec002406f8eee0ac43a94067816e1e0a016c02d106501765998cc080af0ddc66440518f7a057c424403789b61ad427e402d891a122c4184005800a362a005c30f03463bfa002c12b000a04a46e3400580de00dc07880371a5e01bc6e780051b920d0c0528dcd001600b46e980510fba342403382f10c66028c6ba402d800a002c70980a51b9a37142388dc9006e34bc0058c2d185e2e4c6d281431e1e116c2b38d090ad2015c177831d010e0c7a002c0a91ba201bc6e7800505961e2c6e54005806e34bc016800b1c26371402e85390a860014684810f0369001629c85490a6e3b5401b8d2f005a002c7098dc5014a373403285f512ba1f740d781031ba63d4c0cf81a1000a086a043c5350176021a052cd8b025637440528d7502721dc2046c3bf1c5100de01b8d8b024a023201bc0371a12362c08b814c81533a0465640379b1602b465680371b9201340548c2d185e03046e7835317b20c2421e82a28183040c00580c1025a372c1658d410a72150c0948dc71c2606d46e2412d9c723d243e28017063d03066168c2f061238bc39c40ad806e07b46e44037856602b401b8d75014b04946c5403784f2354405281031b1603046e582c7006e0bc46e6812b1562374201bc0370c3a0e92060cd8b00ce09e46a880a5185a30bc09581291ba2371c1be868d041a0844060903b04fe02cc13040bd8d461242056c0d91b9d02a61818dcf015a02a43fb823904d629ca054ce531ba23cfc27c8dcf015237246c58403017a0e9c23282c31b9502f60548dc90016100c1d38dcb172a37341388b99195a00c4166805d0cde14dc1df858305ba0bbc18e40a9801601340548dcb017a076c6e7837f1ba20d8c096437f817a0ff20edc37f06120c1c0ed437f815a02f41de82a59e4a0a8a05ec30306c202a46e58dcf03da32b41bf830b05f2342405e8dcc83db01340058e30825b0cbc165812c815301340568c2d185e151c1528cfb015238b420e8a0320ee13b456181ec854b02b4026854704ea0a942408c2d185e38921d2c0d5195902b6056837f80160c72096ce31195902b66178303015a372c1e5812c84db06e4308412d852a21ec19582be815b0c0c14a8dcf015a372443d8a45065609b2056cd8b0606373c19f830b05f234246e68273015a035465682cb017a0e941b083fd1ba102f6165837e815b354405e80c3025a02b21e5c30917a90dfe2b08d4086070364159cd5104f3049c6c5426d857e372c163832f06c60fe46e840a18cb602820edcc2d185e145a056c0fb1ae902367838d7480df049c6e88d231aa1002e04e8cad01363424015800b00de3d5402e808d1ba2362c056814d824a35d2037c06f1b9e02346e88107881a0dbc1fe408d8256362a037cd8b0e72027404d8d091b16002c6e48cad00560b3402e808d0a72150c04880ad1aea041c0da806f1b8a06bc75d40ad8a72150c0058dc9013a32b404d8d090056362c0938d51015a0c0c1788dcd02730f3474a408d8a7a15bc29c85430119002e04e8cad013634240158d8b185a30bc3af8dcb0f1a373c165805d0a6e14e429e85850252150c2b78dc7025604940938dd11aea3544005808d9b4a14ac0dc81392102076a005c09d01e202b4046800b06c20dfc1bb82b304da18c2005c0ad013a02342cf820d042237fc13c814d0296002c1e58d1a8f1b362c04d8125024e35d46a880d919b62fca3afcd8b0ebe1e2e5ef8771824e35423afcd8b0e7304ac6e840f7882e03da132cea704c91cde7e486468e6b022c348412f83ce05d2045c59301161cd40b38bcf172604bc6a14735898e130c25d84c509061c0c18581c48117130c530859309061cd40e1830b01151cd62c98b931a8604945b8459389a602042c9472d87ba35ba38cc71914b5063e21985af031d1c961f08977161212ca38cc2331315146e271848b0a351c0e26984450a1a133a37ccb1515f20a3457045b985f61b9a1d3c363074d162e1f78f8f131d0e9e163897f0b1616e41d346f79e8e01c2375cc81041e32b21fbc3bf07ed1b766dc81b91a1d1b4e36987ae82d72c240b546d38da6260c7f688568da720b44c188bc8cbb004c715864f8e6a2dc2324ce73021918862478724870b056c0a2434f849a193a197c91d046628220c8c16902ce00a20bfd06b0f9105f623d8b931d0211120a0c19102f9))) (q (ReplayFast.packedGroup 6 0x1b02035c32b07c6121408b8ba51e79013626a84c706a200341d583530246013428b81ef0ccd01360e28485043100360f7807f009a013c024806b001a14541d58123043101fe195848500fe344c13d400d8026003419586610a2a01ac1ad429581fa295a130c275130d08663d384e681a338dc0a04099801e008c5fe401d804a0074011899301a238ec349809904320cdc0f88023183e0a5204cc00f003a008c04c808b11650346011801d004a264c0ad80d104330384072833703e2008c34984eb04c23c7a068c21901a10a560968b8e81a3034423c84f70c3e2eea10cc1f1004600740128337001e201407184d3092a04b410c409989a60a7c21d80988517378412f8d9684ff164c52b427997822f0c28b426f93ae103c5a3422986c21dcc1f78228844b024419040fd844a03f2130c73102e9097615182a9009209ba054c0a913110806126808e83f30cac2b58eec831f058414981f90ae615d42eb818e82bb08cc519405182ba01444ac415d82c20572065c1e509d2397c2ee8fb10402114419180cb0c710966184831a84130e5c2f8410b85d2297207ec4490a11031646d80b70e1d029e1c78019018a03f40ed890b07fe082476d80a681fb00640628e6314ad031606280fd072a340a07ec0c504860d02062c0c504d6087c07c8686818b031447780c5072a31ba062c019071e01bc27c86ab069203f426c848b0215006600c841880c30a54079829b09020314522806082bb05744544019871e097412c83e5003219ca12ec0c304b331dc1cc88ee848708cc11c89f284530fac3c042218cfa04320f5c1eb16b1086e1bc8803065d084626f902483cf12f40f3420b814a2652104c1db0d85080e19a87e683db039c36d41e7896a0d920f0c4d50dd9076e1f08d070d59071e4918a0e832703d4119808681eb03d44bd81931c0e00e44b98c7701ea071c00b897883273aac70340f59c0e071c4bc87c112fa24840ed897509c21a544ab846712e6064c07a8699126a12ec15b41db838e11944bc41c7821a25f424581c712e6105c0f081db1269078603e897d038e07844b941c78936071c03e41db8bf624820c9c8c50522255c641819281eb105473485d10bba03d416a88c50c9623620e3c08718e6164c18d416f8a02357469f8642810f071c0438a4d11e60904391807d0b2605ba043c087038e23cc12080170e45071e52388f303b6021c5278c77038e02d426b8f28838f294473d860d038e0ae20f0c0f718ed076e0ed8087149d076e5238a0d14360a3c4798a511cf618342e981c7086905be24d831a810f021c0b741c782c21f6a0d1c3e3034505be479823913ed021e3ed82250d2a071c0b78a310772283446288f303b6292475589a31222021a0edc46309e6291a0e3c2250fb6088442989a3149205ec1218004833f292c01d410b9e623c4207acccb1ace335a055c3dd0d11021638686f280df134c23d880d011230440448313010a0784230806f046e090405588f70c1a3e8200fc01f001a2daa055c59718de1a9434188f1051a3ea2044c467002d01be04281e108c2119c189801700de1d5c3b487670ef61dba037c467002e0c4c042806f03c2118404480ab0b5e185473d878f18c239b2055c0ab01ea0a343aa874b0ef61d3a07ac2af0ec61d1c35b875d07420ac473687590c26178c1458ad50e0902ae07a810b01561d6c48287468217318430b40f58e9e24143be40ab8836123c055874b074239b4742860d0bce11d4114872081570b6c07a408583c2118423383130e32021400b80ab0f261d843a9876d0efe05f414680f59f3a17b42d28fa88157119c042831308c2078438c80ab01ea23e40858b15102e1ccc4e9410b82161be414682db1002071c4e1410b83b6123c20d82db1f3a16fc0cf85ed02160bd207ac46708c201bc15781e1011203d456a887e81eb119c2308719010a0c4c04a848f0836079c570882301ea16fa0f3c46708c201bc38c8089055e0ac456a89ea833f0b6c19885ab1f39025604a810c81570784189846715ea2be419384610e320214582848f08362024270893f015627240bd81e516a102ae233831300de118455f8259055e022456a408588ce005c3cb8241133101be055846103c2119c0378089062611ec26983190586067c1608439004e00940098335002e02140978bd91f4a180407583811e9502ae04480ab03ce3682055c1ed1f8602ac230846701120c4c0f38e090c06065c0ca8dc31bb237bc2fe863b043e37f412f88c881570c4c01d84610112080c0558da11bb217f40948dfc84070c4c01d81ed0112110410880310936079c6d08129024e016c6f78dfd1ad2096c103800883cf04ac09881351ae23a546a340ab8626022401d843900de2e0c0f0846108ce11ec269821b0c76005c0f382090406082c26780ab17b203aa10dc12b1b1d0846700812b1b3107b60378c97011204ac66741e79b2e04ac6f741e18112242a0edc24112dd05f63c9877f05b61d82037cb9308ce127c044817d097a005c23d8461033e13246b28e811c5600fc396800f062600ec38c8eb303b6039c07f892b0be601ba0edc31300761c6404480ff03c2153c39d8df481130c4c20583191a4a11ec23384d3098605d400b817d03ce076c04441e1902608cc086848f1331076e5d181b59c2627c20d1c08b104d067e1608e2d033d068665a81971b59) (q (ReplayFast.packedGroup 6 0x7c480085810cae13142bd425d838e24ac324841709b20bb43ea41c78c9224ac6ae81c70d5202242c0810917e108d60b087d481d70e8411a40cf819e03aa114c9690b32276210ec641028908667e8825c83830c4c3d341bb80721bc20d9c03910e5042e1eb832d0215069619684d31d2e110c32b41a395a61bd20b5c2290ee61a2c3bc415d81120132098c2050fd9022e6f680f4811304c4044848309a6022c34f821f04c904c60378483063a09a404d8ea6811309a409881c9189a0224323813100de120c2698977088a130c34f88848113022422082ea8263120c63c81c1011204c46808f828263120c0e084d301161a7a05cc15d12b500ce0988033056a04c41198131034602e42308033040a18342d4861507ce164c24084d309f208fc372864310da0d1c71e8b07016a0a1c4c8841302d6021a05cc131046602e411c8eab13dd02e609882050c1a08cc0d18033083a13d42d48239017211840d240b9840a18342d4823309a618542e681b3098e02e43218a2309064184043840507de28b205cc23f09a6086405c81bb1ab90866269886d0377120c2e29061010d06ce11f823303660814306803b046616a40dd8eab13d906ee26980b9051a19e443683450432059c19d81ba83670814309852f145a400451341a5945228dc05c8580834700cc09882050c1a16a40d282330e3631bc768828d034506960198131040a18342d48615046624940458c6f1da223bc3488347010e26445f741a398de3b4471f88ee806700cc4928131046600cc0d281a307ba0f5c043824111de33b439041a5840a18342be8ba50cf21a0433d86750aaa0fcc34241a3883a067c0b3803302b604c427a82050c1a15c431781a3098e142c03182050466029c3098531034a06640bb82050466182c120871f0e42087439741a584821ac2019c1a5083a067c00fc01f088200ca0d1c41d09a613d450981a3099d06960988461040a10740cf823309ea182c70c85ef047e06cc436887710f2146c58341a3899a078c326835c8263118405281310346245c0ec87ca8347043423080a50a5a0812098c293034a134c102860d0afa09fc130848303460434406855712c62fac4a0832905b638742be81311c21098605382610146043213fc49b06360e6c07a841d034a081430a85cd174a0a7c40587890b26022c45a82e504fd0a7e0d2839b01ea10740cf84f5040a18542e685ef04ff404c202423b84fe20920d2c1a5047609aa14ec40901e908ee10f81a5853a134c11d8023004e0a7c21281a506790a7e04588248477081430a823b01ea0a7c32c86550cd22644328429f853a08ec27c8ac3083a13d441280f509a6081430a85cd0432164c14f836d20250a7e20280f4853b081430685a9053a09dc149c461014909de309852f0b0d08ee102860d0b5201bc11d8245068209dc052810d19620a7213bc23b0682091426983df0902145c03780a501160434658826084770a4c583823b052600ec13b84d3087e203213bc06f014a08143058e1905520a7c13b42a980de02941718fc6852708ec03780a5040a182c70c860d0b520a4c14e82a912620a7c49942a9840a18342d4823b05260a7403780a50c163864154894312aa0d04260832e85530a7c3f58944853f146c086429d92c6254c4a080b912590a4e1ea866c850b04348008180847708ec13dc50b0d2108ee03780a504761cd4130827b07e6212c0ea87be84f701bc05282778f7a075442442618e0e216211dc06f014a134c11d87cb03aa05d442c831508b108ee03780a5040a182c70c9005021908d61d188c4843305a4530803a840b3aac73d818082d7418408e8adb02d506b60d68c448127024c0c4418f852605840c784ab095a10cc6b3834a840718a455e41f18b1e0a3c27f414f8366053a0f7c96d046629020e1cdd71b5106ce11f842e835b00545e041a587b21f62085ce831166042a0b7c41b091211ca09dc0811811048609d83f1080d045e17f849881d7240c11888ea819f08cc11c89ee80431c2c11d8021028a06bc214816c804308fc0d7807d004208d447883ed09b239e44744021847e033c316802103660432067c1af00fa190c1cf816e812f093c04b40a184ea3f8a03fc53f1cf901ae60288270d11010e18281c2803b30fc0e2400d803a0194006832b130e0eb46958043057a01ac285850f02ea0fec1ab8ea90616217a035c987057a13dc19584d50296196c3208dff06b5010e4c384d519aa0b042878f7a803b00741d680cf001a13dc19584d51dda0d5c28a850f0d2e06fc10181551325007600e8987075a033c03286070f0a31ec13a89930052010c075401d875a033c19584850c7e186414e869700ca003427b832b06a60e2468b827505820a9c00e850b02ea06fc0e48e4107f5007619584d5003a0a12032c00d00ca18f406783ad138101961d6850f0986202c045850b09060034195896b06ae05d40328207040a345c1fd8ba91d52124c71986bb034a059c8064065892a3a2c718400d8c6e0032026c08914ad0036265800d009a120c4058121130e019423086c480cb11b415e8ba91675013672c800d03e207bc26384f7065613541d6863f12020d5c0508515035900360f881ef001a0134032806a809b07bc0268e750c4d013600681ef03e20134035c2610051013603f81ef03e201340358c7a80ff07c426382770cbe) (ReplayFast.packedGroup 6 0x6fc04c8e7e80b706ec0228e7b0c1a15c40278035007208cc4d283851b39013e00083e1090a04ec5a08081094e20346ed8adb02e20712022c0350072159201ac0010072071c6b180350376043442780bb0e4a142c32e8eb3010200541738b8505b624da01ac001130a03d41d180350de6011423f822f002a142c29f851712920f640898936808b339c01ac0f5074626144278031800211fc1178e97002b070c7858031002a1722018c231047223c200ac899015a005200cc4d909fa182c30a85cd1cbe184c29783a3093a39e42048519024e084200ac031029e00d400c82330029006644c8beb04ee39ea00ac89917d600d42418015003200048308557116d006644c8beb1cf6184c2978035003240045a5401991322fac73d86130a5e00d48008045167200647ed4045806a22645f58e7b0c2614bc80086150b9a005472c88c70b8900d604481ee806328f4119896680570a440e3402582d2059c2418bd30cee0eda00ac0150466363200ac721048223c2000c19d002a000401580db004a2f440938bfe804b005400080e10a223acc28981230056071401284d309a21b4c0e0825c802b071c0128001002a310c1638e8118810056000809d038e00546208b930062279415f4031983a000412884d30972134426a8511152203545eb813304d630f470981bf186e00240d888bd05222292012c00117260274000851309a614447598e31038a00fc01a80e7004a309c5da8031182500d628881c50a26134c60e8279175a301c018c1231801009600080e7004900ae7a88000804b03845e440158002134c26a8ee6800300c40ce849b09a613440e3802b00b60b34000801506fa2f7c15f862b004e00940098c31181e029c069819518421f2441681fb02c60342000c0010056071c02d82cd033a0c4c0384015800200ac0e3805b059a067426984d506260a8c02740018056135426881c700b6005426987f7059a067400082a3063a2f1404d823f111a00d402240018056071c02d84b1071e13542688ac3096e00c416580ef071200541668107178a0c2c7168b530c3e111c00082aa820f00ac0e3805b00620b2c07782cd09620e3c26a84d1158612dc1c487f7047e223401a8ee3009d03be00a84d509a22b0c1be8bc701ae310a02dc02b033a1a3c5b9805b062600541308b6e80b71a3c5b9802b038e00c426984d109aa0a8c5c682c7101e2e441be80a6808b134c2888266806b14440228d12805700ac5cb803109aa134420683bd06e21a3c5b9402b89a61354015803500b631441518cf704ea38b41778bb51fa209941368c2680b7041c0184035805600c40ce84d300b60bbc18980ef026a0ab417f844708ba2ed461a8195006a309c0b681af0c2104d6018802b033a016c18980ef026a0df45f0849f18be0c5c17784d309a2316c138846b033a126c223859d08e204cc61c8e13189504d60ce803106260ff2077c4d109aa0dbc1de405b806200ac083805b18260df40938be08057071c01883e909a6134426a802b0546081c038880f081a3e4c2154071838e134c26a82a300e2081a015c1c70062134426a802b040e03bc164840d077a0dc45ee8127181903be0e3820709aa01c601884d1081a0ef41b8804f97b6049c605402b85de134c26a802b06162ec40278611035e06e40b98c22809f065c0278c228057067418984d509a61a4c077803107f60c2c17c84d109aa0ef41b084d30d26144c17784b7077e29740818135176600ac03885450a7600bc0278c24826b134c26882730b760a4c2cd40ef85de00c40ce8513096e0c4c17c830b18b62ed401583fb077e29742dd81030ded00c60ce851309a612c426884d5096e09fc0e382a9026a00c41c18207050e0a8c17c830b05de0c4c1e78ac318ae316c5da8273035a03bc1448021040a3a4c30685410ba6160c7b382de840f0a0c16682cb189d00c609a8513082200c202dc4d309aa0a8c628862b18da30d2018c1350552071c14f827f033a144c26984d5096e0864018827d079e016c62882070c5603bc61a8291032a1492103c19d04fe04d410c829f055200c426984d11ce1016e0e384b109a2135425b82cd1586005402d83868063071c24d84b1096e0afc160838708ba00c4166801500b7035c5e2403189a2314461a8031026e312c103822704b6016a10cc1350552134c26a82750d663f4410c82ab04ba04ac60942ab984e00545de426588ba099209ac29f0552037c095813517990aa614f82a917c60aac06f8c5c8557071c13f84d309aa0b341658c5318b20a8c1858b530c3e0bbc5db8c2904ca09b2154c12718290a7e603812b1891005626884d5002909fe13f8b9b026a2dca149c5890f4a0aea13fcb870a26134426a80df01ae2e5c2088b6f002b00541b08ac2818b03144e7426584ca2df40ca8c1a84cb065c5c0426181ae2e1a000cbbf006a000212ec1c709aa03ac5aa404f809e134c26a851102da05e460782ab0616007211aca6514c6122c52f41ad89a6134414480f901dd03561b080d506e606b208ac519023d044e1468115069a16b42d485a30b8e0bdc0898408822b044408a84091de20bda0f8c0e31d66153a0e3c6a91e16071a0afc15f1b71071e0e381f11da1071e49581c701f2081430685d3125a2bbc11a867c83e309740e3892b01f2081430685d30c923d9c14384d90c2614bc2f38d5d07ea)))) (q (q (ReplayFast.packedGroup 6 0x3fc00d87df082e017c0b080f9004200343eb832300be03e4102860b09ba043e0fa852881df008407c82050c1a017c07f810f0ba603ba087c3e30102048c0408485016a0ae40ad81c4820b0a1c7b387de81ff03e4102860d0b52071c00a87b700be179c2e98021144e28b426c83f518d503be33e8c1081330a1c5104097857208cc03cc1610fbd01a632d806880bf03e4102860d0ba60084242822102b6017c07780ff12ee01e41868099012e05d207fc0f9021a008424280a51626081408680210c1a174c7b382870442056c2f3841708ee1ba2077c0f9040a18342e9822102b6179c0868021082e3d9c143847714ad017e73a802180423ac42b18021904a00e4102860d0ba610a433e811f104a00e4102860d0ba619f40ad87bb028a017c189802080bf03bc00a88250072081430685d30cfa1eec3058e190afa10a46b68237034e03fc0c982331a9234ec3cc8ec10456017c329855a81ff1eec4128039040a18342e9867d02b60c4c0a240ef8f76209401c82050c1a174c33e815b028a11f4077892481db0f3c00a40df851a071a06dc50d01b6077c0df40db8c9e143c5848e2a809f3c2c0ed80df009e036c41c8eab0015036e06f81db009e0a8c78580db08dd037e044859301da1a8403a831e81b702ec3928eb316fd02ae1c981c6814301fc0b8406388fa016a024c47f01dd00660e38161051e10d403185d90b2a0b5c16882ef00321694214804908de12840508e810546334c055836307fe32aa055c0151f52029c5a240a19b6203fc6524049838e058414784350bb2165403182d7071e0b4400c80fd009236c465280db1a9a0d9c1214049838e058414784350bb2165403182d7071e03f42ed855d033205dc1778019009210a474087850486328c17d822301a5018e0508161038e0a3c03180df1b61018e050805905de10a4151860700c611ac28383b502ba4202031c42905de0a8c050806308ca0ed418d4063814210a417782a306a2018c04c846e8143071c05082cb00b20584177828f086a17642ca8019009210a409f86e71b6a181c75e8dbd02523622050c1c700b20584177828f086a17642ca8019009210a46df8db30c0e1b1c050846b0446062a050c607054636cc02c86c71d7a36ec050846f094204dc6e18c1707f9028615184650636186c0998d4e8093071c15782c31c72054c168401982c2071c14784350bb216942ca842900320abc024806305a100660b081c7051e10d42ec859505de10a405080ab0032055465282d719460a8c1c7846b0a0a39643f0895d1d3102ae74080ff1b6102860b081c7051e02846d880ab01ff036c0b140ab838e058414782ef08520064055846f0942043c0e240a182c2071c14782ef08523a041518019015639644ae897708dd012617781c7055e054416882cf071e054c15187850f8a028419583a900923bf42d9831b01fe1e9c179810508ca05f20a9c45d02a500660b081c7051e10a40b680191b6204fc06fc0df02c736140938d4c803310a40b0816d038e0bbc147816301560a8c214816d130e396400c85fe815702ac0b3c465063502ae0e380ab075e0a8c09f416382c2071c14784350bb21654177842902da2dd40a88155194a0a8c2358d730d1202ac1eb83fa82ab11ac0e381550596058c5ce82a31b61058e0e385071f2a04fc1518607015605760d5818882ab13bc5ba8dbf05460cac05586c7035604720a8c1c7055e0b0471682d1050236c423587a102a2054e0ca8da6827f04fc652414f9bce37941e08d7882972b24364413f9b7e0b2c6e040018002117a09dc0010ff504d6000837a823b000422b4113800218d2088c001084d041e00087e881e7000422940ef80023a5a05dc0010175039e000863081cb000473b40e1800230aa06ac0011681034600090768187000483040bf80021092056c00102a5028e000815481330004304407f8002052a03dc001099d01863978fcf0e4d0096000850b1ef9007e012801f001601ec227806080fb4024188407b8016009400f80f301ca09ac004405b8002145a012c01f00b6002c03d8025124901ee018831a803f002c02d801f07ca016c00580c3023a22cc0d28e7c80e302d46ce405b801600ec00c805b033e2e9405f405b801600ec00c8593006213e40e3805b03ee03ac280860d0c8616a41a284a5160e01f41f88e7880b7000401d848120c2131425d84c3098e04fc38140459cf61bbc27e4019801600ec00c851f00890066005803b038e016c1d0803109f2120433282870032140430685a91772005430a85cd00e20d34568807b0482044414e407b8a02184c297849d09161d4437e407184f600ea02dc1c7001600ec02d80eb0e6a1b3a02dc03109f2016c3b5820a80b7002c0e380310032028c6a989528033043401d82410f221c4c3ca823f1faa1cd400c8786808b00c448f403587b20052018c00b006213e400b892480630574005c0f9137e06cc01a8039038e002c018804507461e8a022c039165600e41208e650c2a17343c183f10dc500c601a80390aca071c0058045043a13e402d80eb0061016e5cf807f08dd00c600081c70016399430685a9008a00e46b1847f00623a5c57d88c517160052022c4f9010210b4259846e801700040dd8045009e0f8401a803900b602d460489b7023a01ec13482451d4a386c1198a55091e002c18f8a5320c2) (q (ReplayFast.packedGroup 6 0xee169803a80ef0264098406f87fa01dc1fd40338a2a0302012c0250132082a012c045004a005407f8109009e00ca01bc49d1c9205642fc403381ee03d2012c033004a0292019c03302a2022c0e34033806e011404a80c3013203fc084820b009e03d4037810f09c2123406380bd024e0e3c79883331f4a01e41008032824f013c07a80c7017a10dc1f4908b05b205bc01840bd81ea033c05e85ea818f12342708e59019e0fbc724406f809e03d404a841d02a601bc1968e59018e033c32b8127053209340f0807882a70294027833f02a6165c2d481c70fee0a3417b834d00da02d47bc41538b8e0cfc07a87f70b89049e10481c68187026400a8483008a082c07b80f501fe042406d80c281ef00c42e080a501ee00de2c98153006d03de0a885c1014a025411b80f7006d022e022828f136200c201fc1c706f2154c40e852110e100f62508e2b007a2e4c35f403d807a119c0b684f108ca26f411186370a1203740aa8127023e00fc10982630ff207441148d6d0492224a01fc11f01ba2fe41fe81c7007e00f4007816d048a0724127822902b641cc838808b05b2057410488aa82bb047c0ae88bb0b4e22a20aec1b71d221562093cd4b024e360a0adc0fb03e21b7c0d181a70db2188436a4155844613c428480dd002206247448bf481e3365c2838d9e814f0e2409d82c081330424044c0490209020e04184650209020e04184650091020e23281088093012418982690092013c23f83190369012607f80db01aa020c04480f1009200540e3815100623d9c2ec85a50b5e3ea405390470131054e11b80948107020c07f4039846600e2004c0091559054600483c4828b002411a413f80121f42099c00904dd04c600485b6824300240bf410f80121c62085c0090da504260048914820b002425740ff8012139a07cc009072103c6004883881df00247f540eb801228e2067c00912c1029e0048af4814b002449f409980122bf204ac00911f901e600488e280df00244a8406580122992030c009168d017e0048b6680ab002450f404d801228aa022c009133100ee0048742807300243f1403780121bea019c0090f9100c600480948043120414b8190803f0cb400a401b8eea02dc5854017802e230c0ec888a802f074c0ea8ab28017074c4dd4009804200c40058009083a067c00f803300ca13d42f78193002a2c1c2bc81c6801300c4005800900aa00c4004801b160d0026005800909f2005c00a801f001600c4010819319da01bc119823f0072019401b8874807302e451b8b1914750026004803100160154004800b007203c401d40398062002c078810a80131b84004801f040a18542e680310042002c4928065014e04840c94009924a007c102860b1c3200c4004802100160224032816b0c1e073411980610e51007e00f8031804200c41198087004200e40e38e7b0c2a173411e812b0dc500e627c81c7163a066a018c00b004200240268031007213e4044820b01ea01141cf85010c26185429785cd2002239426f8bf6808b0084005803109f20024044820b009a00e44a9852d008900e646389e909fa18542e6810d04661714043403187622c1c084800b006211845fd4031809a008401881310c2614bc02f8233010e00e41cf85e90261017e27c81310c2614bc02f404d8012087c026406f840a184c29784f900bf082c086849d20024122026c26b001100e66d1851d09390026004804d001500266b58009040a184c297828500120814309852f0302400433f4021807200843708021009e060201ccb070043002c010806f00be00e4608405f956e029201cc55714ae0086005806f0042013c6b5804f021216f2010c0391cf6184c297802103aa40042b14039801601bc50b80a48037006c078800a80370f5c285800b104e002c01d8e7b0c2614bc27c801b002e17bc00f84f50ce1006e005810b0075002e0058eab003626fa010c05f004210040e380eb004200e428086150b9a08cc3f283f10809017e01081c7003e0e8c2f48204807300e427c86bd002e170c3e58e7b0c2614bc80089a88073006c3e14021a0d2008407a879b0f66013c3574021a0d208cc3cd86d7009e021a00dc02102b6017c2de80f9040a18342e9801b20b2071a010c0f9040a18342e9801b086a0a3c0e3401b80f200e4102860d0ba6006c0a2815b0cfa008204bcceb0029020e06d857a80f3006c067405f80360512010cd211439006e0e3805f01f20814306801b0042020c1198a351cb201e451382911441020e07780210abe017a010c05f048203e4102860d0bce105c01085d30cfa056c7b3828708ee071c7b4801b01061c74006871e810708cc02f401b80be03e4102860d0bce174c01080ef0106006c20b8f670cfa0a1c0ad84770e99006e02f80f9040a183404b80f9040a18342d481c71996006c02f80b50131020e07c82050c1a16a40e38ccb0036017c2e980ff016a020c04cc233144e01e404c8cea81ff03bc07c82050c1a16a40e38ccb09ba006c02f86130a5e179c2e98021057208cc03c83f520021cac29f8c6a81df090402f401b80be08cc02f80f9040a183400d80b50572058401080ff001a1f5c077801b016a03e402f82050c1a105c15c80150c161374194810e81df017c07c82050c1a006c05a80790571006e07c82050c1a017c2e980ef02c2041402f80ef02c2) (ReplayFast.packedGroup 6 0xc16080010322067c5f483190136061433580768007007400184850371000e024802700220a9c0c5801d02161454041831b082201fc05980330202008c00880570006025c064407f8092009c00882a7020e026c0ae8039003a14340c580bf015a028c03f81cf037a0b840ac825f0365041e00e85150a1a0124041818b0122009c15f809b063610441ba8135020e121a0aec18b0216037c7474101831603de06f810a803b026c00e81b881e3070c080818101ee03c45058153038d056636386e702ba056465240d783a200e42dc81ce80ef3a3c0c280390136040406b807681e30fac1f9908481df11f42408468810f08cc078400b810e002a01ec08701dd002601e800880fb01f4004408b8116002201fc087007d005e043801683c3021c11d41df88ce00220edc0870405027e043809e83a3021c10d4003810e000a0e7c0870d4d073604383c28397073c00441c9810e1b320e3c087048d070e043837883831e8400441bf810e26fa0ddc0871ad506e604388248077021c01d413d810e04f2080c087020106de0438864836b021c42e41b3810e07420d8c087103906b60438254834f021c4dc41a59fea00220d1c4490011067e79f8008833b3b5c004419b877600220ccc5030011064e2788008832313bc004418b89da00220c1c087155105fe043873c82fb021c4f74173810e1d120b7c087117105ae0438a7e82d3021c5404167810e1d020adc08704a505460438256829f021c487414b810e244a0a3c0870f690516043890c827f021c48b413b810e27f2099c0870fe504c6043873e825b021c4664121810e1fc2087c5070011042e28480088213021c4444105810e222a07fc087111d03f6043888081f3021c38b40f1810e266a076c08711cd03ae04389f881c3021c4ff40938012051c025863b012613c406840df8446002206dc08720d1033e1dc8008819b021c4489066801b008400f800d00c1030e682800881730ecc00440a580120e3c28380f107a2058c6ca4099810e1fd204bc009077200840008f090302007a046c08714ad022668180879e16002203cc2c300dd019e03388c48027003c00980fb058201de41a8a9b02c6318a037cdb31b62058c651406b805612a2032c4e109c602e202fc4e307de064202ac03500c5013e01581691df21642012c025029d013625082588093118c00440458316008c069404382f601aa005c1d5001500e601c8043198a056c6fd404382b2058c66340399bf2330c0ae8df6806f32dc0cb8dae80630a9400440258602058c046402187ca0a54004c109020a05f4004800100620294018804500620024000802500be0084099823301ea01e40a98c94806300240008089010e03ac032814502d500960828009003e000401280ff0466195c01b808701d6019402a813f050e054c20285c70062165c67f403180020ff40184037801202546024021804200dc2418104806f0224090810b026200e40a88009000208cc032813f028a00da010c08900420c6a01cc0250209008601c84f50112002400083e3158a010c20e851f00de2e4c010878903963c541904021843e1254004829b0072147c27a8001032600841fe804900be37bc6f38163197d012600f80e7012d010e044846e80730414024846c8063007c0b74009820a009407f8233020a04240278009016a013426b805500ca021c09380df02fe02f4091806d05ee168c2e585c4801300e40848105009e08cc004808700ca00c407c813f01d6397478d4031820a01dc24d823300ca0024061846f0212013c04380db00ee164c02a8043021e12342708e49093a0fa41f685f9017a02642f380ed05b23d6c0184043824e037c302834d008616c40f1864481870414084804f0466021c004810b0b26015409380df069a029e2d485c70b8901161198044814b08cc067408d9bde35ec1e08dea80fb0a8c4de830704b22e6411184950a9901be03e831a80d702e41f989c480d305cc699401585d20052021c099025900a66ef81631bc100367f183568003396407f80010b42029419583ab0b6600a47cd8eed0f0a00346f18d7d1c5a02340378d72801b0eac0008f9b1afa059a000c3ab01fa0034053800107ba0f0c0354001814e0cac01484ef07560034021847f08622e745d7850f06aa000406b835b02760e22021c32b0756052c02180cd147d010e1d5832b159213bc0c1838707920cac27783ab03060e1c07e8029014e052c03482bd13260034129817501c2028c061806f014a3cdc7fe8485008501be06180a500dd060e1d580cc829711a4014c463065613bc1d580291ffa060c14c8887019b035c79f40a7875603f4195814a80530cac56484ef075603f428a850f014e0a8414c844106aa07e406686c90d2e000401440a7875613bc5ce850f0656003448080d7014d064e459851e801b192c0068104832305542b6418181ee1042010ce83004105fe1f680df205505f602780fe82e731c40b18d3482df0294076410b82a20584012810a82d7054c2c540efa0ae0c82030c01f014a0d6202fc0ef00be0fac030416985ae071a0b1c2c9038d057616581c682b70b340e34159858e071a0aac2b1038d054e1cb81c6824f0e740e340f7877e0ffa063c3bf0679030e1df83fa81830efc73e401587a6005205ec3db002902961eb801481330ccc00a40958a160052045c4670c0d))) (q (q (ReplayFast.packedGroup 6 0x340f481fc803b076400e401f932e076409f401d828e053c0ec808f025900163e181d90289000600380cf00020014200804d0042073402d400183460084002840102b600041ab835f098a133400f899d07ee00740e1815307d63344702816301ca382a00ec0e5007100160028023038d00160ad80010012068c010800506ae0d7c26284cd01ca0072002c023009a0024010815b000a207c02d40239cc6023200ec99d0071006e041800d013d004e116812c801f08e4043400d891e00340038447151a069a006c00d091e0432006c239001a003c1e380da801f00240068429091a0c8c0098089000200840b7835706520a1c04a869d001e06ec08981b280270034247832502de068c00484150036032c2e8801319be04ca00dc17b0265004e000802b0111004601584150156128a007c5d10bb63a842bb807100c100362468239037e077c11980e0800b07b4002400b833a0012004c10f0009001e06f80058066066c0058765001200cc0068049019e001c649800508ba029477d81971b05001e019800d0172001c1fe812b197d001e00480070066003402480cf001612540c9800508aa11740078c03100a00fc025819700dd003e0068005001e03a2002c1950009003e00480070066003422e820f0092033c041807d025200a2005c00b0011003600480830066003c00480490de2017c02c8033071e013c6374009806602e40068009058600440ef831b044a125c009801d1be23304177801b02c60c2c6f4401d83be00b404c401b9a1e1b74308401383be00cc1128497000e0c6c0778495019e064c1c79081029a062408e84210646010428e8445050e029c1a24011801200cc00680cf08d2127c008803117d20c2c1fe80132102053455a8c33006e006c0cb81371b6d006e6518115197d004e019800908d2033c008803107fa0c2c1778be9050e127c24d82c3001a026409c801b0026148c633401b88962ad40af4013800e07ec01785370a7214f475685430ade050403981dd000a1fe4685401181b600240068079032e00441fe8cbe80230034004800708d2127c03c814d002242043fc82c3032e0684009831d003a32ec0bb8519003600a407a881b06d21baa00ec033019e047c0de8117011232f4015847116d1006e03c8469092a0fb41f7803502260142009c09b07fa06f465f811f00a60fbc0284011832e32e2004c007006603740c98011042e131c0e580090449004600880331d66038c17e808c802306b418e400d8022007401981791726033c77d82c5001a036403480a50036011c01180130109006e019800703262e4c24a816d019e0e3c05081a9042a09140d6831d1c4e04f42bf80670be2006a00ec033019e001c21481790c822e4c24a8469003a031c01281a9042a06b402a831c804b00cc214800d01b2008c046401d800e10a40bc803303262e4c24a80cf1df60b140508047001a03640118013007600741068110803b0a2c00e802b0e91008e0238cda801b05e432d8b93092a1904074800703ce064c0738093097d001e0118083000e00cc05c804501ba073406c819b019e077c002803d004a009c00680bd022605b48404027832a31c2012c03d0046020c0038033017201140028f0d01b203740cd80cf004e077c1fb80250236003469b804300b900f6003803301723c340ad81cf1aee04946c94025822e00941858030804f0dcc1614023806602e40198023007a11a40cc8007039a009c66480d3015e01ec21c90810b860264032802d039e17da01ec00701a6008c24a803d0066033c0138049000e02bc05886930c8203cc84081cf005100f6019819b0079009e0118007004e062c22a849519922a6403d4027808a001a011c00701ba00ca00bc0bd0225003e007831a800f001c04680570017020c019831b0016003e75980e305f9002e24a80d50371001e003808d00ae002c18d800f0f36077c24a8103035e15ec08982a302ae32e407481190a963432007c057000e002c18d81df1d5e003c0bc805703560b0424f8151004d003e02b800700163abc840400b801602341f380070045002e02b808d000e1254005803d001e08940c68497000a03540e78b5d002d003e16082c3050207cc0e0400b811a015c003800b044a0632005c49501aa00140ad8143036e06d40bd800a800f00cc04680e3013a38c40078eb3000e046a02fc0cf00650106020908480bb00cc1c785e10da2237403588da801b00140618033071e00342f080c50056017403180f511aa017c4724063805602dc37f81870e121c542da815509c60daa02ec8dd016e1c42006c17b0d7208e40064057833600ca014c029196d005e00b87a90242075c2e1404183d612343804027800a050c01381b6807f034406440338346042a001cec70082000c0b84027800a065402e4023892a018a00ecddf04be365200ac0cd071a04fa001c09d0005003604480b702fd000e001819301ed000e00680030023077c0f0831a8007009c00180010042060418a801f112a0052001c1df01220544013800305820c5439b8fc90072073c0da81d3001607540ed400d804e000c1608469063202440c6815102ea008c00680fb018202f4089816d112a2fa401c81cf038e06c409386e6801b000c2348023003a034c0018091031a054401382c100220c5c04d808b0072035c01f8149001a0694078401d804e) (ReplayFast.packedGroup 4 0x5ca005c001037e0224002800d001605a406d8241031e059c05a83e1047e048c18f807501fd002e00380050106002c00780bb047e0412007c007000a09040bf400d8636001c0068083030500360008089024e00040df8089000e0014041812102d6058400c8241207205b400a817e800f0034003800f000a08cc0754007800e0044413800b801605d2008c007011a164c0ef83e10635003611c8004800f2c1c3cd800d000e216a006c005047e0014007800d03f606d2006c00d03ca05ec5a6808f047e04240ef80fe801f000404480050022001c0074011800a00440158447085211a400b8013001a13a40f284150bbe188c2268d91055e05bc2c681a300120c8c7758382802f02641e3832702ca00543a84011800a07940084005800a036a009c5d30d3900160028013037d001600285d5000e077c002801703b2238200bc1df0376001412580490039004e00981bb03b20012009c0130baa0012009c0070002006c00280830026364431186250ba6173c543894b005607fa00ac095002d001609f8015003e053c0038083000a052a00fc145028e0034003812d150e1794299834f01d900560ef814b0092053c24d8447000e0082002c00101b6007c0ec812d09ca022402480050056005427d810c8043036c00f8015003a262447080a911f6)) (q (ReplayFast.packedGroup 2 0x14120823301f100060df80050016036c000816d03aa006407e400180020014119817c800300040df800b011200ac00280db02c226ac036818f016a09040018515024604c436581c8800700040df800b011200ac00280db02c210d42ec85a5135601b4120823300120714001812f00b604ec3658fa9017a) (ReplayFast.packedGroup 0 0x10092001c04f4001800a08e400081b900060354040889a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23514 : (runProg 6 (evenMask 217) (s23514,get4 s23514 0) p23514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h15 h24 h28 h30 h64 h76 h80 h84 h88 h90 h93 h100 h103 h104 h116 h117 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s23514 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5136 u84 84) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1365 u28 28),(R Z5519 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,(R Z6298 u80 80),Z2454,Z2454⟩,⟨Z3833,Z7800,Z3833,Z3833⟩⟩,⟨⟨Z293,Z5236,Z293,Z293⟩,⟨(R u65 Z1701 65),Z5605,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2815 126),(R Z6754 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5340 u90 90) u100 100),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1955,(R Z5742 u127 127),Z1955,Z1955⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6938 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4953⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5405 u90 90),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨Z3613,(R Z7398 u80 80),Z3613,Z3613⟩,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5168 u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1427,(R (R Z5541 u93 93) u127 127),Z1427,Z1427⟩,⟨(R u121 Z2542 121),Z6370,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3881⟩,⟨⟨(R u1 Z389 1),Z5270,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1758,Z5629,Z1758,Z1758⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6794,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,Z4614⟩,⟨⟨(R Z703 u94 94),(R (R Z5356 u90 90) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5778 u127 127),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3317,Z7064,Z3317,Z3317⟩,(R Z4971 u93 93)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5422 u93 93),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2256,Z6030,Z2256,Z2256⟩,⟨Z3672,(R Z7471 u80 80),Z3672,Z3672⟩,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5195 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5563 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 Z2602 116),(R Z6538 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u76 Z477 76),(R Z5303 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5662 u100 100) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2957 121),(R Z6847 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5372 u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2140,Z5805,Z2140,Z2140⟩,⟨Z3372,Z7180,Z3372,Z3372⟩,Z4988⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z5447 u100 100),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2310,(R Z6130 u28 28),Z2310,Z2310⟩,⟨Z3739,Z7542,Z3739,Z3739⟩,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),Z5216,(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R u30 (R u24 Z1620 24) 30),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u30 (R u24 Z1620 24) 30),(R u30 (R u24 Z1620 24) 30)⟩,⟨(R u116 Z2693 116),Z6713,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u76 Z586 76),(R Z5324 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z5685 u100 100),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u57 Z3029 57),(R Z6891 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4937 u90 90)⟩,⟨⟨Z879,(R Z5388 u90 90),Z879,Z879⟩,⟨Z2189,(R Z5847 u117 117),Z2189,Z2189⟩,⟨Z3519,Z7265,Z3519,Z3519⟩,Z5010⟩,⟨⟨(R u24 (R (R Z1207 u8 8) u23 23) 24),(R Z5493 u127 127),(R u24 (R (R Z1207 u8 8) u23 23) 24),(R u24 (R (R Z1207 u8 8) u23 23) 24)⟩,⟨(R u126 Z2390 126),Z6218,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3787,(R Z7734 u28 28),Z3787,Z3787⟩,(R (R Z5112 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5146 u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1375,(R (R Z5523 u93 93) u100 100),Z1375,Z1375⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6316 u80 80),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3854,Z7820,Z3854,Z3854⟩⟩,⟨⟨Z297,Z5241,Z297,Z297⟩,⟨Z1714,Z5610,Z1714,Z1714⟩,⟨Z2826,Z6761,Z2826,Z2826⟩,(R Z4470 u100 100)⟩,⟨⟨(R u30 Z655 30),(R Z5344 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u104 Z1962 104),Z5754,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3120 u128 128),(R Z6961 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4957⟩,⟨⟨(R Z966 u84 84),(R Z5409 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2239,(R Z5992 u28 28),Z2239,Z2239⟩,⟨Z3645,(R Z7407 u80 80),Z3645,Z3645⟩,Z5040⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5173 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1449 30),(R Z5548 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2560,Z6390,Z2560,Z2560⟩,Z3885⟩,⟨⟨(R u65 Z421 65),Z5279,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1762 u100 100),Z5633,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2945 57),Z6802,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4674⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R Z5360 u90 90) u100 100),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u57 Z2095 57),(R Z5782 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R Z7075 u80 80),Z3323,Z3323⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5427 u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2269,(R Z6042 u80 80),Z2269,Z2269⟩,⟨Z3708,Z7494,Z3708,Z3708⟩,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5199 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1557,(R Z5567 u93 93),Z1557,Z1557⟩,⟨Z2625,(R Z6558 u28 28),Z2625,Z2625⟩,(R Z4192 u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z5312 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1822,(R (R Z5668 u100 100) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2961 121),Z6859,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4924⟩,⟨⟨(R u65 Z843 65),(R Z5376 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2160 u58 58),Z5817,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3413,Z7202,Z3413,Z3413⟩,(R Z4992 u100 100)⟩,⟨⟨(R u71 Z1169 71),Z5462,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2325,Z6154,Z2325,Z2325⟩,⟨Z3760,(R Z7589 u28 28),Z3760,Z3760⟩,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5224 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R Z5588 u100 100),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6724,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R (R Z4312 u90 90) u127 127)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5692 u100 100) u127 127),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u57 Z3033 57),Z6895,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4941 u90 90)⟩,⟨⟨Z909,(R Z5392 u90 90),Z909,Z909⟩,⟨Z2207,(R (R Z5859 u117 117) u127 127),Z2207,Z2207⟩,⟨Z3545,Z7275,Z3545,Z3545⟩,Z5016⟩,⟨⟨(R u57 Z1248 57),(R (R Z5505 u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,Z6238,Z2401,Z2401⟩,⟨Z3805,(R Z7747 u28 28),Z3805,Z3805⟩,(R Z5116 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5151 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1386,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1386,Z1386⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6328 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3861⟩,⟨⟨(R u71 Z321 71),Z5245,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1726,Z5615,Z1726,Z1726⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z6780 u80 80),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,Z4530⟩,⟨⟨(R u30 Z664 30),(R (R Z5348 u90 90) u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1975,Z5759,Z1975,Z1975⟩,⟨(R u126 Z3204 126),Z7031,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4961⟩,⟨⟨(R u24 Z971 24),(R (R Z5413 u90 90) u117 117),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2243,Z6002,Z2243,Z2243⟩,⟨Z3653,(R Z7427 u80 80),Z3653,Z3653⟩,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5183 u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5552 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6418,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4094⟩,⟨⟨(R u65 Z428 65),(R Z5288 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1773,(R Z5642 u127 127),Z1773,Z1773⟩,⟨(R u121 Z2949 121),Z6812,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5364 u90 90),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u121 Z2119 121),(R Z5787 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z7100,Z3337,Z3337⟩,(R Z4979 u100 100)⟩,⟨⟨(R u24 Z1077 24),Z5434,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u76 Z2275 76),Z6074,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3715,(R Z7523 u28 28),Z3715,Z3715⟩,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5203 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5571 u93 93) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2637 u52 52),Z6614,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨Z535,(R Z5316 u90 90),Z535,Z535⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5672 u100 100),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6878,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4929⟩,⟨⟨(R u65 Z851 65),(R Z5380 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2173,(R (R Z5834 u117 117) u127 127),Z2173,Z2173⟩,⟨Z3498,(R Z7217 u28 28),Z3498,Z3498⟩,(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u71 Z1175 71),(R Z5469 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2344,Z6178,Z2344,Z2344⟩,⟨Z3775,(R Z7594 u28 28),Z3775,Z3775⟩,(R (R Z5101 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5228 u93 93),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u1 Z1666 1),(R Z5595 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z6738 u28 28),Z2735,Z2735⟩,Z4362⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5332 u90 90) u93 93),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1931,(R (R Z5707 u100 100) u127 127),Z1931,Z1931⟩,⟨(R u121 Z3048 121),Z6918,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4945 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5396 u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2222,Z5960,Z2222,Z2222⟩,⟨Z3564,(R Z7300 u80 80),Z3564,Z3564⟩,Z5021⟩,⟨⟨(R u121 Z1277 121),(R Z5511 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u15 Z2411 15),(R Z6256 u28 28),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3823,(R Z7753 u28 28),Z3823,Z3823⟩,(R Z5122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5156 u84 84) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1391,(R Z5532 u93 93),Z1391,Z1391⟩,⟨(R u57 Z2515 57),(R Z6348 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3866⟩,⟨⟨(R u71 Z361 71),(R Z5256 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1746,(R Z5621 u117 117),Z1746,Z1746⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6787 u80 80),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4582⟩,⟨⟨Z696,(R (R Z5352 u90 90) u100 100),Z696,Z696⟩,⟨(R u104 Z2076 104),(R Z5770 u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3231,Z7055,Z3231,Z3231⟩,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5417 u90 90) u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2248,Z6016,Z2248,Z2248⟩,⟨Z3663,(R Z7461 u80 80),Z3663,Z3663⟩,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5188 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5557 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 Z2590 116),Z6478,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R Z461 u12 12),Z5296,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5648 u117 117),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u121 Z2953 121),(R Z6840 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4911 u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z5368 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u121 Z2126 121),(R Z5792 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,Z7145,Z3352,Z3352⟩,Z4984⟩,⟨⟨(R u24 Z1088 24),(R Z5439 u117 117),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u76 Z2284 76),Z6108,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3729,(R Z7530 u28 28),Z3729,Z3729⟩,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5207 u90 90) u127 127),Z141,Z141⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5576 u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2646 116),Z6642,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4280 u90 90)⟩,⟨⟨(R u76 Z576 76),(R Z5320 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1871,(R Z5677 u100 100),Z1871,Z1871⟩,⟨(R u57 Z3019 57),(R Z6886 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4933 u117 117)⟩,⟨⟨Z859,(R Z5384 u90 90),Z859,Z859⟩,⟨Z2185,(R Z5843 u117 117),Z2185,Z2185⟩,⟨Z3506,(R Z7249 u28 28),Z3506,Z3506⟩,Z5003⟩,⟨⟨(R u24 Z1200 24),(R Z5480 u127 127),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u126 Z2382 126),Z6200,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3782,Z7615,Z3782,Z3782⟩,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨Z289,(R Z5232 u93 93),Z289,Z289⟩,⟨(R u65 Z1694 65),Z5599,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2745 u61 61),Z6748,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4388 u93 93)⟩,⟨⟨Z632,(R (R (R Z5336 u90 90) u93 93) u117 117),Z632,Z632⟩,⟨(R u104 Z1951 104),Z5730,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3071,Z6928,Z3071,Z3071⟩,(R Z4949 u90 90)⟩,⟨⟨Z919,(R Z5400 u90 90),Z919,Z919⟩,⟨Z2230,(R Z5970 u80 80),Z2230,Z2230⟩,⟨Z3572,(R Z7354 u28 28),Z3572,Z3572⟩,(R Z5028 u127 127)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5515 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6280,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3827,Z7772,Z3827,Z3827⟩,(R (R Z5128 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5138 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1369,(R (R Z5520 u93 93) u127 127),Z1369,Z1369⟩,⟨Z2461,(R Z6300 u80 80),Z2461,Z2461⟩,⟨Z3835,Z7804,Z3835,Z3835⟩⟩,⟨⟨Z294,Z5238,Z294,Z294⟩,⟨(R u65 Z1704 65),Z5606,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z6756,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4416 u93 93)⟩,⟨⟨Z652,(R Z5341 u90 90),Z652,Z652⟩,⟨Z1956,Z5745,Z1956,Z1956⟩,⟨(R u116 Z3105 116),(R Z6939 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4954 u100 100)⟩,⟨⟨Z956,(R Z5406 u90 90),Z956,Z956⟩,⟨Z2236,Z5980,Z2236,Z2236⟩,⟨Z3620,(R (R Z7401 u28 28) u80 80),Z3620,Z3620⟩,Z5036⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5170 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z1430 76),(R Z5542 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2547 121),Z6374,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3882⟩,⟨⟨(R u1 Z392 1),Z5272,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1759 u100 100),Z5630,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2939 57),(R Z6796 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4650⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5357 u90 90) u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z2083,(R Z5779 u117 117),Z2083,Z2083⟩,⟨Z3318,(R Z7068 u80 80),Z3318,Z3318⟩,(R Z4972 u93 93)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5424 u93 93),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2259,Z6032,Z2259,Z2259⟩,⟨Z3675,(R Z7483 u80 80),Z3675,Z3675⟩,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5196 u90 90) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5564 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2605,(R Z6542 u28 28),Z2605,Z2605⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u76 Z479 76),Z5304,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5663 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u121 Z2958 121),Z6848,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4921 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5373 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2151,(R Z5806 u127 127),Z2151,Z2151⟩,⟨Z3373,Z7181,Z3373,Z3373⟩,Z4989⟩,⟨⟨(R Z1127 u94 94),(R Z5452 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6132 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3756,Z7549,Z3756,Z3756⟩,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5221 u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z5584 u93 93),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u116 Z2694 116),Z6715,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4304 u90 90)⟩,⟨⟨(R u76 Z587 76),(R Z5325 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5686 u100 100) u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u57 Z3030 57),Z6892,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z882,(R (R Z5389 u90 90) u127 127),Z882,Z882⟩,⟨Z2194,(R Z5848 u117 117),Z2194,Z2194⟩,⟨Z3521,Z7268,Z3521,Z3521⟩,(R Z5011 u127 127)⟩,⟨⟨Z1235,(R Z5495 u117 117),Z1235,Z1235⟩,⟨(R u126 Z2391 126),Z6222,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3789,(R Z7740 u28 28),Z3789,Z3789⟩,(R (R Z5113 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5148 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1376,(R (R Z5524 u93 93) u100 100),Z1376,Z1376⟩,⟨(R u104 Z2482 104),(R Z6318 u80 80),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3858,Z7827,Z3858,Z3858⟩⟩,⟨⟨Z298,Z5242,Z298,Z298⟩,⟨Z1720,Z5611,Z1720,Z1720⟩,⟨Z2827,(R Z6764 u80 80),Z2827,Z2827⟩,(R Z4490 u100 100)⟩,⟨⟨Z657,(R Z5345 u90 90),Z657,Z657⟩,⟨(R u104 Z1963 104),Z5755,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4958⟩,⟨⟨(R Z967 u84 84),(R Z5410 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2240,Z5996,Z2240,Z2240⟩,⟨Z3647,(R (R Z7413 u28 28) u80 80),Z3647,Z3647⟩,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5174 u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1450 30),(R Z5549 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2570,Z6404,Z2570,Z2570⟩,Z3886⟩,⟨⟨(R u65 Z422 65),(R Z5281 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1763,Z5635,Z1763,Z1763⟩,⟨(R u57 Z2946 57),Z6803,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4702⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R Z5361 u90 90) u100 100),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u121 Z2112 121),(R Z5783 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,(R Z7078 u80 80),Z3326,Z3326⟩,(R Z4976 u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5429 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2271,(R Z6044 u80 80),Z2271,Z2271⟩,⟨Z3710,Z7497,Z3710,Z3710⟩,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5200 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1560,(R (R Z5568 u93 93) u117 117),Z1560,Z1560⟩,⟨Z2632,Z6586,Z2632,Z2632⟩,(R Z4200 u93 93)⟩,⟨⟨Z493,(R (R Z5313 u90 90) u93 93),Z493,Z493⟩,⟨Z1827,(R Z5669 u100 100),Z1827,Z1827⟩,⟨(R u121 Z2962 121),Z6860,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4925 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z5377 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5819 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3415,(R Z7205 u28 28),Z3415,Z3415⟩,(R Z4994 u100 100)⟩,⟨⟨(R u71 Z1171 71),(R Z5463 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,Z6172,Z2334,Z2334⟩,⟨Z3761,(R Z7590 u28 28),Z3761,Z3761⟩,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5225 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R Z5589 u100 100),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6731,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5329 u90 90) u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5696 u100 100),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u57 Z3034 57),Z6897,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4942 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5393 u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2210,(R (R Z5871 u117 117) u127 127),Z2210,Z2210⟩,⟨Z3546,(R Z7293 u80 80),Z3546,Z3546⟩,Z5018⟩,⟨⟨(R u57 Z1250 57),(R Z5508 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2402,Z6240,Z2402,Z2402⟩,⟨Z3806,(R Z7748 u28 28),Z3806,Z3806⟩,(R Z5117 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5152 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1388,(R (R Z5529 u93 93) u100 100),Z1388,Z1388⟩,⟨Z2507,(R Z6334 u80 80),Z2507,Z2507⟩,Z3862⟩,⟨⟨(R u71 Z325 71),(R Z5246 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1729,(R Z5616 u127 127),Z1729,Z1729⟩,⟨(R (R Z2874 u103 103) u117 117),(R (R Z6783 u28 28) u80 80),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,Z4562⟩,⟨⟨(R u30 Z666 30),(R Z5349 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u104 Z2070 104),(R Z5760 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3205 126),Z7045,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4962 u117 117)⟩,⟨⟨Z973,(R (R (R Z5414 u90 90) u117 117) u127 127),Z973,Z973⟩,⟨Z2244,Z6004,Z2244,Z2244⟩,⟨Z3656,(R (R Z7444 u28 28) u80 80),Z3656,Z3656⟩,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5184 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5554 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6428,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4114⟩,⟨⟨(R u65 Z431 65),Z5290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5644,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u121 Z2950 121),Z6814,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4908 u84 84)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5365 u90 90),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u121 Z2121 121),(R Z5788 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3339,(R Z7129 u28 28),Z3339,Z3339⟩,Z4980⟩,⟨⟨(R u30 (R u24 Z1078 24) 30),Z5436,(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,⟨(R u76 Z2278 76),Z6078,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3716,(R Z7524 u28 28),Z3716,Z3716⟩,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5204 u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5572 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2642 116),Z6618,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4272 u90 90)⟩,⟨⟨(R Z545 u79 79),(R Z5317 u90 90),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1842 u52 52),(R Z5673 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6880,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4930⟩,⟨⟨(R u65 Z853 65),(R (R Z5381 u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2177,(R Z5837 u127 127),Z2177,Z2177⟩,⟨Z3500,Z7220,Z3500,Z3500⟩,(R Z5000 u100 100)⟩,⟨⟨(R u24 Z1193 24),Z5471,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2346,Z6184,Z2346,Z2346⟩,⟨Z3776,(R Z7596 u28 28),Z3776,Z3776⟩,(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5229 u93 93),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u1 Z1672 1),(R Z5596 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6740,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z599,(R (R Z5333 u90 90) u93 93),Z599,Z599⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5710,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3058 121),(R Z6922 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4946 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5397 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2224,Z5962,Z2224,Z2224⟩,⟨Z3568,(R Z7303 u80 80),Z3568,Z3568⟩,Z5022⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5512 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2413,Z6260,Z2413,Z2413⟩,⟨Z3824,(R Z7763 u28 28),Z3824,Z3824⟩,(R (R Z5123 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5158 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1392,(R Z5535 u93 93),Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z6350,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5261,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1755,Z5623,Z1755,Z1755⟩,⟨Z2878,(R Z6789 u80 80),Z2878,Z2878⟩,Z4594⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5353 u90 90) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5772,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7058 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4968 u93 93)⟩,⟨⟨Z1023,(R Z5418 u93 93),Z1023,Z1023⟩,⟨Z2250,Z6018,Z2250,Z2250⟩,⟨Z3665,(R Z7464 u80 80),Z3665,Z3665⟩,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5191 u84 84) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5558 u93 93) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2596,Z6484,Z2596,Z2596⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z462 u12 12),Z5298,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5649 u117 117) u127 127),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u121 Z2954 121),(R Z6841 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4913 u84 84)⟩,⟨⟨(R u15 Z762 15),(R (R Z5369 u90 90) u117 117),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u121 Z2128 121),Z5794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,Z7148,Z3353,Z3353⟩,Z4985⟩,⟨⟨Z1108,Z5440,Z1108,Z1108⟩,⟨(R u76 Z2287 76),(R Z6112 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3733,Z7532,Z3733,Z3733⟩,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5208 u93 93),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1606,(R Z5579 u93 93),Z1606,Z1606⟩,⟨(R u116 Z2647 116),Z6658,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4284 u90 90)⟩,⟨⟨(R u76 Z580 76),(R Z5321 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1879,(R Z5678 u100 100),Z1879,Z1879⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4934⟩,⟨⟨Z864,(R Z5385 u90 90),Z864,Z864⟩,⟨Z2186,Z5844,Z2186,Z2186⟩,⟨Z3512,(R Z7250 u28 28),Z3512,Z3512⟩,Z5004⟩,⟨⟨(R u24 (R (R Z1203 u8 8) u23 23) 24),Z5488,(R u24 (R (R Z1203 u8 8) u23 23) 24),(R u24 (R (R Z1203 u8 8) u23 23) 24)⟩,⟨(R u126 Z2384 126),Z6202,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3783,Z7627,Z3783,Z3783⟩,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨Z290,(R Z5233 u93 93),Z290,Z290⟩,⟨(R u65 Z1695 65),Z5601,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2809 126),(R Z6749 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4392 u93 93)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5337 u90 90) u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u104 Z1952 104),Z5732,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6932 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4950 u90 90)⟩,⟨⟨Z926,(R Z5401 u90 90),Z926,Z926⟩,⟨Z2232,(R Z5972 u80 80),Z2232,Z2232⟩,⟨Z3575,(R Z7355 u28 28),Z3575,Z3575⟩,Z5029⟩,⟨⟨Z1341,(R Z5516 u93 93),Z1341,Z1341⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6284,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3828,Z7778,Z3828,Z3828⟩,(R (R Z5132 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5142 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1372,(R (R Z5521 u93 93) u100 100),Z1372,Z1372⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6304 u80 80),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3837,Z7812,Z3837,Z3837⟩⟩,⟨⟨Z295,Z5239,Z295,Z295⟩,⟨Z1706,(R Z5607 u127 127),Z1706,Z1706⟩,⟨(R u126 Z2818 126),Z6757,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z653,(R Z5342 u90 90),Z653,Z653⟩,⟨Z1957,(R Z5748 u117 117),Z1957,Z1957⟩,⟨(R u116 Z3106 116),(R Z6942 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4955⟩,⟨⟨Z958,(R (R Z5407 u90 90) u127 127),Z958,Z958⟩,⟨Z2237,Z5984,Z2237,Z2237⟩,⟨Z3642,(R Z7403 u80 80),Z3642,Z3642⟩,Z5037⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5171 u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z1439 76),(R Z5544 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2548 121),Z6378,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3883⟩,⟨⟨(R u65 Z415 65),Z5275,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1760 u100 100),(R Z5631 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2940 57),Z6798,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4654⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5358 u90 90) u100 100),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u57 Z2086 57),Z5780,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R (R Z7072 u28 28) u80 80),Z3319,Z3319⟩,(R Z4973 u93 93)⟩,⟨⟨Z1050,(R Z5425 u93 93),Z1050,Z1050⟩,⟨(R Z2264 u12 12),Z6034,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3677,(R Z7491 u28 28),Z3677,Z3677⟩,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5197 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1553,(R (R Z5565 u93 93) u127 127),Z1553,Z1553⟩,⟨Z2611,(R Z6554 u28 28),Z2611,Z2611⟩,(R Z4182 u84 84)⟩,⟨⟨(R u76 Z481 76),(R Z5306 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1817 u103 103),(R Z5665 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2959 121),Z6849,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4922⟩,⟨⟨(R u1 Z823 1),(R Z5374 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5812 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3375,(R Z7194 u80 80),Z3375,Z3375⟩,(R Z4990 u127 127)⟩,⟨⟨(R (R Z1128 u88 88) u94 94),(R (R Z5453 u100 100) u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6138,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3758,(R Z7568 u28 28),Z3758,Z3758⟩,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5222 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z5586 u93 93) u127 127),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2697 116),(R Z6716 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u76 Z588 76),(R (R Z5326 u90 90) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1902,(R (R Z5689 u100 100) u117 117),Z1902,Z1902⟩,⟨(R u57 Z3031 57),Z6893,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4939 u90 90)⟩,⟨⟨Z885,(R Z5390 u90 90),Z885,Z885⟩,⟨Z2196,(R Z5851 u127 127),Z2196,Z2196⟩,⟨Z3524,Z7269,Z3524,Z3524⟩,Z5012⟩,⟨⟨(R u57 Z1239 57),(R Z5498 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2393 126),Z6232,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3792,(R Z7742 u28 28),Z3792,Z3792⟩,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5149 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1379,(R (R Z5525 u93 93) u100 100),Z1379,Z1379⟩,⟨(R u104 Z2485 104),(R Z6322 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3859⟩,⟨⟨(R u71 Z318 71),(R Z5243 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1723,(R Z5613 u117 117),Z1723,Z1723⟩,⟨Z2830,(R Z6769 u28 28),Z2830,Z2830⟩,(R Z4494 u100 100)⟩,⟨⟨(R u30 Z658 30),(R Z5346 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u104 Z1965 104),(R Z5757 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3197 126),(R Z6993 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4959⟩,⟨⟨(R Z968 u84 84),(R (R Z5411 u90 90) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨Z3649,(R Z7415 u80 80),Z3649,Z3649⟩,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5181 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1455 30),(R (R Z5550 u93 93) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6410 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u65 Z424 65),Z5285,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1764 u100 100),Z5636,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4904 u84 84)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u121 Z2115 121),(R Z5784 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,(R Z7079 u80 80),Z3333,Z3333⟩,(R Z4977 u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5431 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u76 Z2272 76),(R Z6062 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3712,(R Z7502 u28 28),Z3712,Z3712⟩,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5201 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1566,(R Z5569 u93 93),Z1566,Z1566⟩,⟨(R Z2634 u52 52),Z6592,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u76 Z523 76),(R Z5314 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1833,(R Z5670 u100 100),Z1833,Z1833⟩,⟨(R u121 Z2963 121),Z6865,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4926⟩,⟨⟨(R u65 Z847 65),(R (R Z5378 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5821,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3417,Z7207,Z3417,Z3417⟩,(R Z4995 u100 100)⟩,⟨⟨(R u71 Z1172 71),Z5466,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R Z6174 u80 80),Z2336,Z2336⟩,⟨Z3762,(R Z7591 u28 28),Z3762,Z3762⟩,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5226 u93 93),Z247,Z247⟩,⟨Z1659,(R Z5591 u100 100),Z1659,Z1659⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6732,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4322 u100 100)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5330 u90 90) u93 93),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5703 u100 100) u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z3046 121),Z6898,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4943 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5394 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2212,Z5956,Z2212,Z2212⟩,⟨Z3547,(R (R Z7297 u28 28) u80 80),Z3547,Z3547⟩,Z5019⟩,⟨⟨(R u57 Z1251 57),(R (R Z5509 u93 93) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2404,Z6244,Z2404,Z2404⟩,⟨Z3808,(R Z7750 u28 28),Z3808,Z3808⟩,(R Z5118 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5153 u84 84) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1389,(R (R Z5530 u93 93) u100 100),Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R Z6338 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3863⟩,⟨⟨(R u71 Z328 71),(R Z5248 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1743,Z5618,Z1743,Z1743⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6785 u80 80),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4566⟩,⟨⟨(R u30 Z669 30),(R Z5350 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u104 Z2071 104),Z5766,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3207 126),Z7050,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4965 u127 127)⟩,⟨⟨(R u24 Z976 24),(R Z5415 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2245,Z6008,Z2245,Z2245⟩,⟨Z3658,(R (R Z7445 u28 28) u80 80),Z3658,Z3658⟩,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5186 u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5555 u93 93) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6434,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4122 u84 84)⟩,⟨⟨Z440,(R Z5291 u127 127),Z440,Z440⟩,⟨(R (R Z1788 u3 3) u39 39),Z5645,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2951 121),(R Z6819 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5366 u90 90),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u121 Z2123 121),Z5790,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,(R Z7130 u28 28),Z3341,Z3341⟩,Z4981⟩,⟨⟨(R u24 Z1079 24),Z5437,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2280,Z6086,Z2280,Z2280⟩,⟨Z3718,(R Z7527 u28 28),Z3718,Z3718⟩,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5205 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5573 u93 93) u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2643 116),Z6626,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4276 u90 90)⟩,⟨⟨(R u76 Z574 76),(R Z5318 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5674 u100 100),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6884,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4931⟩,⟨⟨(R u65 Z854 65),(R Z5382 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2180,Z5841,Z2180,Z2180⟩,⟨Z3501,Z7224,Z3501,Z3501⟩,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u24 Z1195 24),(R Z5472 u127 127),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u126 Z2377 126),Z6188,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3778,Z7608,Z3778,Z3778⟩,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩⟩,⟨⟨⟨Z287,(R Z5230 u93 93),Z287,Z287⟩,⟨(R u65 Z1689 65),(R (R Z5597 u100 100) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6741,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4380 u93 93)⟩,⟨⟨Z609,(R (R Z5334 u90 90) u93 93),Z609,Z609⟩,⟨(R (R Z1949 u46 46) u54 54),Z5715,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),Z6924,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4947 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5398 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2226,Z5964,Z2226,Z2226⟩,⟨Z3569,(R Z7322 u28 28),Z3569,Z3569⟩,Z5023⟩,⟨⟨(R u30 Z1293 30),(R Z5513 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2428,Z6268,Z2428,Z2428⟩,⟨Z3825,(R Z7767 u28 28),Z3825,Z3825⟩,(R (R Z5126 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5160 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1393,(R (R Z5538 u93 93) u117 117),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z6362 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3875⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5266,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1756,(R Z5624 u127 127),Z1756,Z1756⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6790 u80 80),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,Z4602⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5354 u90 90) u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5773 u127 127),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7060,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4969 u93 93)⟩,⟨⟨Z1032,(R (R Z5419 u93 93) u100 100),Z1032,Z1032⟩,⟨Z2253,Z6020,Z2253,Z2253⟩,⟨Z3668,(R Z7465 u80 80),Z3668,Z3668⟩,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5193 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5560 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u116 Z2598 116),(R Z6534 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u76 Z470 76),Z5301,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1805,(R Z5651 u127 127),Z1805,Z1805⟩,⟨(R u121 Z2955 121),(R Z6842 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4914 u84 84)⟩,⟨⟨Z774,(R Z5370 u90 90),Z774,Z774⟩,⟨Z2131,Z5796,Z2131,Z2131⟩,⟨Z3357,Z7154,Z3357,Z3357⟩,Z4986⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R Z5444 u100 100),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2289 u100 100),Z6114,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3735,Z7535,Z3735,Z3735⟩,(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z5209,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u30 Z1609 30),(R (R Z5580 u93 93) u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 Z2649 116),Z6690,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4286 u90 90)⟩,⟨⟨(R u76 Z581 76),(R Z5322 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5679 u100 100) u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4935⟩,⟨⟨Z875,(R (R Z5386 u90 90) u117 117),Z875,Z875⟩,⟨Z2187,Z5845,Z2187,Z2187⟩,⟨Z3515,(R Z7253 u28 28),Z3515,Z3515⟩,Z5007⟩,⟨⟨(R u24 (R (R Z1205 u8 8) u23 23) 24),(R Z5490 u117 117),(R u24 (R (R Z1205 u8 8) u23 23) 24),(R u24 (R (R Z1205 u8 8) u23 23) 24)⟩,⟨(R u126 Z2386 126),Z6206,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3784,Z7674,Z3784,Z3784⟩,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨Z291,(R (R Z5234 u93 93) u127 127),Z291,Z291⟩,⟨(R u65 Z1698 65),Z5602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2812 126),Z6750,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4396 u93 93)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5338 u90 90) u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u104 Z1953 104),Z5736,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6933 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5402 u90 90) u127 127),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z2233,Z5974,Z2233,Z2233⟩,⟨Z3579,Z7384,Z3579,Z3579⟩,Z5031⟩,⟨⟨(R Z1363 u28 28),(R (R Z5517 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6292,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3829,Z7779,Z3829,Z3829⟩,(R (R Z5133 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5144 u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1373,(R (R Z5522 u93 93) u100 100),Z1373,Z1373⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6310 u28 28) u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3840,Z7814,Z3840,Z3840⟩⟩,⟨⟨Z296,Z5240,Z296,Z296⟩,⟨Z1712,Z5608,Z1712,Z1712⟩,⟨(R Z2821 u117 117),Z6760,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4434⟩,⟨⟨Z654,(R Z5343 u90 90),Z654,Z654⟩,⟨(R u104 Z1961 104),(R Z5752 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u116 Z3117 116),(R Z6949 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4956⟩,⟨⟨(R Z964 u84 84),(R (R Z5408 u90 90) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2238,(R Z5990 u28 28),Z2238,Z2238⟩,⟨Z3644,(R Z7404 u80 80),Z3644,Z3644⟩,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5172 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5547 u93 93) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2556 u117 117),Z6386,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3884⟩,⟨⟨(R u65 Z418 65),(R Z5276 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1761 u100 100),Z5632,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2941 57),Z6799,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4666⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u57 Z2089 57),Z5781,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R Z7074 u80 80),Z3321,Z3321⟩,(R Z4974 u93 93)⟩,⟨⟨(R Z1072 u117 117),(R Z5426 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2267 u12 12),Z6040,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3707,Z7493,Z3707,Z3707⟩,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5198 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1554,(R Z5566 u93 93),Z1554,Z1554⟩,⟨Z2613,(R Z6556 u28 28),Z2613,Z2613⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z484,(R (R Z5309 u117 117) u127 127),Z484,Z484⟩,⟨Z1820,(R Z5666 u100 100),Z1820,Z1820⟩,⟨(R u121 Z2960 121),Z6852,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4923 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5375 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5816 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3378,(R Z7195 u80 80),Z3378,Z3378⟩,(R Z4991 u100 100)⟩,⟨⟨(R u71 Z1167 71),(R Z5460 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6142,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3759,(R Z7588 u28 28),Z3759,Z3759⟩,(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5223 u93 93) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5587 u100 100),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2703 116),(R Z6721 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u76 Z592 76),(R (R Z5327 u90 90) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1919 u103 103),(R Z5691 u100 100),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z3032 57),Z6894,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨Z897,(R Z5391 u90 90),Z897,Z897⟩,⟨Z2198,(R Z5852 u127 127),Z2198,Z2198⟩,⟨Z3525,Z7274,Z3525,Z3525⟩,Z5013⟩,⟨⟨(R u57 Z1242 57),(R Z5502 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2394 126),(R Z6236 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3803,(R Z7745 u28 28),Z3803,Z3803⟩,(R (R Z5115 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5150 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1384,(R (R Z5526 u93 93) u100 100),Z1384,Z1384⟩,⟨(R u104 Z2491 104),(R Z6324 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3860⟩,⟨⟨(R u71 Z319 71),Z5244,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1724,Z5614,Z1724,Z1724⟩,⟨Z2836,(R Z6779 u80 80),Z2836,Z2836⟩,Z4514⟩,⟨⟨Z663,(R Z5347 u90 90),Z663,Z663⟩,⟨(R u104 Z1966 104),Z5758,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3198 126),(R Z7000 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4960⟩,⟨⟨Z969,(R (R Z5412 u90 90) u117 117),Z969,Z969⟩,⟨Z2242,Z6000,Z2242,Z2242⟩,⟨Z3651,(R Z7416 u80 80),Z3651,Z3651⟩,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5182 u84 84) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1473 u61 61),(R Z5551 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6412 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u65 Z427 65),Z5287,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1765,(R Z5637 u127 127),Z1765,Z1765⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6811,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z5363 u90 90),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u121 Z2117 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,(R Z7097 u28 28),Z3335,Z3335⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z1076,Z5433,Z1076,Z1076⟩,⟨Z2274,Z6070,Z2274,Z2274⟩,⟨Z3713,(R Z7522 u28 28),Z3713,Z3713⟩,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5202 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1584,(R Z5570 u93 93),Z1584,Z1584⟩,⟨(R Z2635 u52 52),Z6602,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u76 Z529 76),(R (R Z5315 u90 90) u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5671 u100 100) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2964 121),Z6866,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4927⟩,⟨⟨(R u65 Z849 65),(R Z5379 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2171,(R Z5827 u127 127),Z2171,Z2171⟩,⟨Z3489,Z7208,Z3489,Z3489⟩,(R Z4997 u100 100)⟩,⟨⟨(R u71 Z1174 71),Z5467,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2342,(R Z6176 u80 80),Z2342,Z2342⟩,⟨Z3763,(R Z7593 u28 28),Z3763,Z3763⟩,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5227 u93 93),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u1 Z1663 1),(R Z5592 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z6733 u80 80),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z4334⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5331 u90 90) u93 93),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1924,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1924,Z1924⟩,⟨(R u121 Z3047 121),Z6900,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4944 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5395 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2220,Z5958,Z2220,Z2220⟩,⟨Z3550,(R Z7299 u80 80),Z3550,Z3550⟩,(R Z5020 u127 127)⟩,⟨⟨(R u121 Z1276 121),(R Z5510 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2407,Z6248,Z2407,Z2407⟩,⟨Z3821,(R Z7751 u28 28),Z3821,Z3821⟩,(R Z5121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5155 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1390,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1390,Z1390⟩,⟨(R u57 Z2512 57),(R Z6340 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3864⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z5251 u100 100),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1744,Z5619,Z1744,Z1744⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6786 u80 80),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,Z4570⟩,⟨⟨Z683,(R (R Z5351 u90 90) u127 127),Z683,Z683⟩,⟨(R u104 Z2072 104),Z5768,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7054,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4966 u93 93)⟩,⟨⟨(R u24 Z982 24),(R (R Z5416 u90 90) u127 127),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2247,Z6014,Z2247,Z2247⟩,⟨Z3661,(R (R Z7446 u28 28) u80 80),Z3661,Z3661⟩,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5187 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5556 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u116 Z2589 116),(R Z6454 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z459,Z5292,Z459,Z459⟩,⟨(R Z1789 u3 3),(R Z5646 u127 127),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u121 Z2952 121),(R Z6839 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4910 u84 84)⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5367 u90 90),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u121 Z2125 121),Z5791,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,(R Z7134 u28 28),Z3351,Z3351⟩,Z4982⟩,⟨⟨(R u30 (R u24 Z1087 24) 30),Z5438,(R u30 (R u24 Z1087 24) 30),(R u30 (R u24 Z1087 24) 30)⟩,⟨(R u76 Z2281 76),Z6090,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3725,(R Z7528 u28 28),Z3725,Z3725⟩,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5206 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5575 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2645 116),Z6638,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4278 u90 90)⟩,⟨⟨(R u76 Z575 76),(R Z5319 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5676 u100 100) u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩,Z4932⟩,⟨⟨(R u65 Z856 65),(R Z5383 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2183,(R Z5842 u127 127),Z2183,Z2183⟩,⟨Z3505,(R Z7248 u28 28),Z3505,Z3505⟩,Z5002⟩,⟨⟨(R u24 Z1197 24),Z5479,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u126 Z2380 126),(R Z6194 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3780,Z7614,Z3780,Z3780⟩,(R (R Z5106 u84 84) u93 93)⟩⟩,⟨⟨⟨Z288,(R (R Z5231 u93 93) u117 117),Z288,Z288⟩,⟨(R u65 Z1692 65),Z5598,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6744,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4384 u93 93)⟩,⟨⟨(R u15 Z615 15),(R (R Z5335 u90 90) u93 93),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5723,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3060 121),Z6925,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z917,(R (R Z5399 u90 90) u117 117),Z917,Z917⟩,⟨Z2228,Z5968,Z2228,Z2228⟩,⟨Z3570,(R Z7353 u28 28),Z3570,Z3570⟩,Z5027⟩,⟨⟨(R u30 Z1305 30),(R Z5514 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6272,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3826,Z7769,Z3826,Z3826⟩,(R (R Z5127 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5167 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z1426 76),(R Z5540 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2541 121),(R Z6364 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3880⟩,⟨⟨Z387,Z5269,Z387,Z387⟩,⟨Z1757,Z5626,Z1757,Z1757⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z6792 u80 80),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,Z4610⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5355 u90 90) u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5777,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7061,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4970 u93 93)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5421 u93 93),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2254,Z6028,Z2254,Z2254⟩,⟨Z3670,(R Z7470 u80 80),Z3670,Z3670⟩,(R (R Z5061 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5194 u90 90) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5562 u93 93) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 Z2599 116),(R Z6536 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4162 u84 84)⟩,⟨⟨Z473,(R Z5302 u127 127),Z473,Z473⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5661 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z2956 121),(R Z6845 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4915 u84 84)⟩,⟨⟨Z811,(R Z5371 u90 90),Z811,Z811⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨Z3359,Z7155,Z3359,Z3359⟩,(R Z4987 u117 117)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z5446 u100 100),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨Z3738,Z7539,Z3738,Z3738⟩,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z5210 u100 100),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u24 Z1614 24),(R (R Z5582 u93 93) u117 117),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2665,Z6698,Z2665,Z2665⟩,(R Z4288 u90 90)⟩,⟨⟨(R u76 Z582 76),(R (R Z5323 u90 90) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5680 u100 100),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4936 u127 127)⟩,⟨⟨Z877,(R Z5387 u90 90),Z877,Z877⟩,⟨Z2188,(R Z5846 u127 127),Z2188,Z2188⟩,⟨Z3517,(R Z7254 u28 28),Z3517,Z3517⟩,(R Z5008 u117 117)⟩,⟨⟨(R u24 (R (R Z1206 u8 8) u23 23) 24),Z5492,(R u24 (R (R Z1206 u8 8) u23 23) 24),(R u24 (R (R Z1206 u8 8) u23 23) 24)⟩,⟨(R u126 Z2388 126),Z6212,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3786,(R Z7733 u28 28),Z3786,Z3786⟩,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5235 u100 100),Z292,Z292⟩,⟨(R u65 Z1700 65),Z5603,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2813 126),Z6751,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u104 Z1954 104),Z5741,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6936 u28 28) u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4952 u93 93)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5404 u90 90) u117 117),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2234,Z5976,Z2234,Z2234⟩,⟨Z3591,Z7392,Z3591,Z3591⟩,Z5034⟩,⟨⟨(R Z1364 u28 28),(R Z5518 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z6294 u80 80),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3830,Z7799,Z3830,Z3830⟩,(R (R (R Z5134 u84 84) u100 100) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23514 ok23514)
