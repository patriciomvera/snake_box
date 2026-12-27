import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s27955 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412580083304722071596) (lf 155653) (lf 155653)) (node (lf 1466419) (lf 1130522267282505802) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 7969849220534656024624) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105595)) (node (node (lf 1187981) (lf 8486529204579442917448) (lf 1187981) (lf 1187981)) (node (lf 106115288670369) (lf 118759604551688) (lf 106115288670369) (lf 106115288670369)) (lf 2105561) (lf 3359035)) (node (node (lf 14966841503) (lf 138004279394312) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575462789314) (lf 7969885229540465754124) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 66527500738633) (lf 3375485)) (node (node (lf 11678351531) (lf 1130525562998865952) (lf 11678351531) (lf 11678351531)) (node (lf 7449731143) (lf 8560081971703559094304) (lf 7449731143) (lf 7449731143)) (lf 132507192107185) (lf 119861129461846))) (node (node (node (lf 2483101701) (lf 117659287601196) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578662) (lf 972854491231649800) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117012018962530504) (lf 1044953873154637912) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3227907)) (node (node (lf 1252030385236402194) (lf 8855419052257054507084) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 13624729795) (lf 1044946171204288520) (lf 13624729795) (lf 13624729795)) (lf 107598678076773038304280612) (lf 3227975)) (node (node (lf 2886000675) (lf 1130534357749841932) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 909811792090447892) (lf 119310502125765) (lf 119310502125765)) (lf 1117020816129425608) (lf 125354795368476)) (node (node (lf 130304007577741) (lf 1130507971215212582) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174915785) (lf 8560054952304818077732) (lf 16174915785) (lf 16174915785)) (lf 811091) (lf 1966192))) (node (node (node (lf 9887797121270329483268) (lf 117659958689846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 136352328261814) (lf 127550328324104) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 8560199085085080240196) (lf 6241869853) (lf 6241869853)) (lf 3244301)) (node (node (lf 119857237680274) (lf 119861129461846) (lf 119857237680274) (lf 119857237680274)) (node (lf 125908377182403) (lf 909804095509004300) (lf 125908377182403) (lf 125908377182403)) (lf 1892455) (lf 3277151)) (node (node (lf 15369347237) (lf 138000118136854) (lf 15369347237) (lf 15369347237)) (node (lf 12175256455500821782594) (lf 1044931877552914452) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 7584194637) (lf 112162400469046)) (node (node (lf 7449468967) (lf 1130531061228175402) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 7010555472807673069606) (lf 14430134467) (lf 14430134467)) (lf 2023543) (lf 8412580074508629049372))) (node (node (node (lf 1302673) (lf 125357211287616) (lf 1302673) (lf 1302673)) (node (lf 11732417495893667069982) (lf 792724797103849480) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312102422429726) (lf 8560289160376162697290) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3162395)) (node (node (lf 1302559) (lf 7851900936) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 7969714092754625363980) (lf 1630279) (lf 1630279)) (lf 9076870068535266394278) (lf 3375473)) (node (node (lf 3288653861) (lf 1130507970409906202) (lf 3288653861) (lf 3288653861)) (node (lf 13758980237) (lf 1071953475719790614) (lf 13758980237) (lf 13758980237)) (lf 13503521126143398363182) (lf 126457259802696)) (node (node (lf 7583703085) (lf 138004682702958) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 7969885243834116915238) (lf 1761367) (lf 1761367)) (lf 1693419988264583256) (lf 112160655638556)))) (node (node (node (node (lf 548883) (lf 105564659515436) (lf 548883) (lf 548883)) (node (lf 1466515) (lf 1130534362850115672) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 7969876242132420296752) (lf 66526426882121) (lf 66526426882121)) (lf 2105565)) (node (node (lf 1204243) (lf 8855473093253559795784) (lf 1204243) (lf 1204243)) (node (lf 1153027620231119024) (lf 972881979022753800) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1859683) (lf 3309887)) (node (node (lf 1297054836638056464) (lf 1130488178260787212) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 48933166964805) (lf 108856348950548) (lf 48933166964805) (lf 48933166964805)) (lf 7584161865) (lf 3473789)) (node (node (lf 26941055131685) (lf 1130496975964553252) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 7453376406470775062560) (lf 1827023) (lf 1827023)) (lf 17248952559) (lf 136353804124246))) (node (node (node (lf 4630618117) (lf 8855473077860397006892) (lf 4630618117) (lf 4630618117)) (node (lf 135802505339063) (lf 87963077869576) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 8560172060188781084734) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 10256777044239291965458) (lf 8855473095452583051340) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 15235375299) (lf 1071984262045827080) (lf 15235375299) (lf 15235375299)) (lf 128108474425509) (lf 3195211)) (node (node (lf 15235063971) (lf 137999849668628) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 738678302235164692) (lf 128107668906183) (lf 128107668906183)) (lf 7449894987) (lf 1277980)) (node (node (lf 1062946280693907596) (lf 1130522264866586662) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1974473) (lf 8560081973902582349860) (lf 1974473) (lf 1974473)) (lf 2023635) (lf 7527046286976412385308))) (node (node (node (lf 112710479093893) (lf 126456051843126) (lf 112710479093893) (lf 112710479093893)) (node (lf 1414164371881738266) (lf 882793492458504200) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 1810651) (lf 8781695121958818873412) (lf 1810651) (lf 1810651)) (lf 3244303)) (node (node (lf 18143888236557) (lf 126458467762266) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 1071933684510261260) (lf 117111478853765) (lf 117111478853765)) (lf 108203214782563847118798886) (lf 3391845)) (node (node (lf 3691307043) (lf 138001863180310) (lf 3691307043) (lf 3691307043)) (node (lf 113263389532354) (lf 909835981346619412) (lf 113263389532354) (lf 113263389532354)) (lf 7315497005) (lf 1490998)) (node (node (lf 12819243183) (lf 1130511270421233712) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 855785095410728998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798647) (lf 7822320292945868685340))) (node (node (node (lf 1695903) (lf 136352327729216) (lf 1695903) (lf 1695903)) (node (lf 105565935550622) (lf 1044926379994693640) (lf 105565935550622) (lf 105565935550622)) (lf 14967070927) (lf 3211553)) (node (node (lf 6375612447) (lf 137999446966280) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347394) (lf 828753600296828940) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 9076870067985174806694) (lf 3391859)) (node (node (lf 7046832167) (lf 1130522264061280282) (lf 7046832167) (lf 7046832167)) (node (lf 15906480325) (lf 7010483408616565243930) (lf 15906480325) (lf 15906480325)) (lf 131957436235950) (lf 116561923440716)) (node (node (lf 91882494649641645491191824) (lf 1130522266477199422) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 7969786166841337839658) (lf 52232641372183) (lf 52232641372183)) (lf 141303956185273) (lf 9150539909450900865052)))) (node (node (node (node (lf 1597573) (lf 8043699245025388494892) (lf 1597573) (lf 1597573)) (node (lf 12349489316) (lf 76967156219912) (lf 12349489316) (lf 12349489316)) (node (lf 14564384981) (lf 8560181059691454447664) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 3422740499) (lf 131954818023496) (lf 3422740499) (lf 3422740499)) (node (lf 1597507) (lf 909834881834975240) (lf 1597507) (lf 1597507)) (lf 15504023779) (lf 3440961)) (node (node (lf 10805829789) (lf 1130496974353940492) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964745) (lf 127550328324116) (lf 48933166964745) (lf 48933166964745)) (lf 128108608659657) (lf 94568469331996)) (node (node (lf 90673421238059478307602444) (lf 1130512369127571492) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714443) (lf 8560262115688654241824) (lf 16040714443) (lf 16040714443)) (lf 132507057856689) (lf 1785946))) (node (node (node (lf 13221798021) (lf 136350985551916) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974287311026) (lf 104457765552136) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245001371) (lf 7969903271426765963326) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 6107144219) (lf 117661971955796) (lf 6107144219) (lf 6107144219)) (node (lf 55530505183301) (lf 738667307118788620) (lf 55530505183301) (lf 55530505183301)) (lf 130307766132901) (lf 3490133)) (node (node (lf 12013887651) (lf 138001997414420) (lf 12013887651) (lf 12013887651)) (node (lf 15638143177) (lf 891800691847462932) (lf 15638143177) (lf 15638143177)) (lf 1630363545496207402) (lf 116559775957036)) (node (node (lf 3288719403) (lf 1130500274902138922) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 8560145024297365651492) (lf 1728595) (lf 1728595)) (lf 2056371) (lf 8486276978811053899804))) (node (node (node (lf 918828891648401540) (lf 109964048269376) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 499741) (lf 747687700647411720) (lf 499741) (lf 499741)) (node (lf 1810645) (lf 8781560015069509140550) (lf 1810645) (lf 1810645)) (lf 3178773)) (node (node (lf 51129505521677) (lf 131956697071716) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840311429) (lf 7231817308207136849932) (lf 125907840311429) (lf 125907840311429)) (lf 135805324288199) (lf 3539301)) (node (node (lf 127005338427555) (lf 138004279394326) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 972888576092618772) (lf 1679437) (lf 1679437)) (lf 15906676941) (lf 125357211287616)) (node (node (lf 16040452267) (lf 1130531061630828592) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 972878685722574886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743) (lf 9150485866255372320796))) (node (node (node (lf 1140957193) (lf 9150503904843137646664) (lf 1140957193) (lf 1140957193)) (node (lf 1581121) (lf 972870983906312200) (lf 1581121) (lf 1581121)) (lf 1827037) (lf 3260711)) (node (node (lf 4228112407) (lf 138000520839176) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 8560054939110678544396) (lf 127007083520195) (lf 127007083520195)) (lf 7047274597) (lf 3408249)) (node (node (lf 7046733833) (lf 1130493677161185312) (lf 7046733833) (lf 7046733833)) (node (lf 121509793800333) (lf 8560009910810986151962) (lf 121509793800333) (lf 121509793800333)) (lf 131407076245678) (lf 136353133035596)) (node (node (lf 132504104607917) (lf 1130512371275055172) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415303) (lf 8560172049193664806954) (lf 135804250415303) (lf 135804250415303)) (lf 1153058410315186360) (lf 9150566931048665137180)))) (node (node (node (node (lf 106663500726404) (lf 112161729380396) (lf 106663500726404) (lf 106663500726404)) (node (lf 1499191) (lf 747674506507681800) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 8781695110963702595632) (lf 14564368585) (lf 14564368585)) (lf 2105537)) (node (node (lf 115460667555987) (lf 8486457149184428113996) (lf 115460667555987) (lf 115460667555987)) (node (lf 13356277955) (lf 909835981346619400) (lf 13356277955) (lf 13356277955)) (lf 15504007331) (lf 3178821)) (node (node (lf 12953329821) (lf 1130511268005314572) (lf 12953329821) (lf 12953329821)) (node (lf 57729259970569) (lf 792718200033984532) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803301) (lf 112160655638556)) (node (node (lf 95119232770189) (lf 1130534359360454692) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695949) (lf 7969741127546529169444) (lf 1695949) (lf 1695949)) (lf 16175145137) (lf 1867876))) (node (node (node (lf 1155085) (lf 112162400469046) (lf 1155085) (lf 1155085)) (node (lf 12953526455) (lf 122052099080200) (lf 12953526455) (lf 12953526455)) (node (lf 9224362949183415074970) (lf 8781695118660283990078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260681)) (node (node (lf 120407060603027) (lf 126458065109076) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 101164465160204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1062977070778040484) (lf 3391835)) (node (node (lf 11611185315) (lf 137999044263958) (lf 11611185315) (lf 11611185315)) (node (lf 50032947060803) (lf 101166210138132) (lf 50032947060803) (lf 50032947060803)) (lf 893029) (lf 131952938975276)) (node (node (lf 3154468903) (lf 1130512369530224682) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 8781695104366632828964) (lf 14698586323) (lf 14698586323)) (lf 1126035161941164210) (lf 7527091322972686172188))) (node (node (node (lf 385041) (lf 8855392024062220468288) (lf 385041) (lf 385041)) (node (lf 1564735) (lf 855774093314916360) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 8781695123058330501190) (lf 14832803997) (lf 14832803997)) (lf 3227927)) (node (node (lf 120957017759898) (lf 136355548954736) (lf 120957017759898) (lf 120957017759898)) (node (lf 8412634141899923931268) (lf 6125039685380314759180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 127008828350631) (lf 3391851)) (node (node (lf 126455515504802) (lf 1130494776270176282) (lf 126455515504802) (lf 126455515504802)) (node (lf 12249124504285601103884) (lf 1044957166320730132) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1957999) (lf 116561655005256)) (node (node (lf 8781505959783715651750) (lf 138002266783818) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120960776315090) (lf 7231979452087373643814) (lf 120960776315090) (lf 120960776315090)) (lf 1117028512710705334) (lf 8043699236229295472668))) (node (node (node (lf 3288473609) (lf 116561655005256) (lf 3288473609) (lf 3288473609)) (node (lf 1441187619047702560) (lf 891809487940616200) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1826977) (lf 3309873)) (node (node (lf 12819112095) (lf 138001997414408) (lf 12819112095) (lf 12819112095)) (node (lf 127008023044291) (lf 8781505939988143390732) (lf 127008023044291) (lf 127008023044291)) (lf 7047274569) (lf 3506553)) (node (node (lf 25841543503907) (lf 138001058627616) (lf 25841543503907) (lf 25841543503907)) (node (lf 5302214727) (lf 6494001599448057430048) (lf 5302214727) (lf 5302214727)) (lf 13577312605488510992432) (lf 125358553464916)) (node (node (lf 1080969475564880044) (lf 1130514570432561222) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999917878962176198) (lf 855785096081817648) (lf 999917878962176198) (lf 999917878962176198)) (lf 893021) (lf 136349911810076))))) (node (node (node (node (node (lf 286725) (lf 8486367059599694495788) (lf 286725) (lf 286725)) (node (lf 450611) (lf 1130525565817438282) (lf 450611) (lf 450611)) (node (lf 1777753) (lf 8560145030894435418160) (lf 1777753) (lf 1777753)) (lf 2056429)) (node (node (lf 11879587985) (lf 8855464086054305038408) (lf 11879587985) (lf 11879587985)) (node (lf 141300197695665) (lf 127555697704968) (lf 141300197695665) (lf 141300197695665)) (lf 1777825) (lf 3391803)) (node (node (lf 999903581619609754) (lf 138004682096648) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1035945575865450695) (lf 8560262104693537964044) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 8121032805) (lf 3391869)) (node (node (lf 11544125602) (lf 1130531060557086752) (lf 11544125602) (lf 11544125602)) (node (lf 7449862223) (lf 7305793446681575456800) (lf 7449862223) (lf 7449862223)) (lf 141303419363561) (lf 125358687682646))) (node (node (node (lf 4630585349) (lf 9150566939844758159404) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091763) (lf 1044912086343319560) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 1071975470918910040) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 1252047977422446610) (lf 9150566957436944203852) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 14161600707) (lf 999917870841004040) (lf 14161600707) (lf 14161600707)) (lf 107598678058756990325784612) (lf 3260743)) (node (node (lf 11208532131) (lf 16844505108) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 972862187813158932) (lf 128106595147973) (lf 128106595147973)) (lf 1117024664621465800) (lf 126454307012636)) (node (node (lf 130303739076749) (lf 1130511269750145062) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974477) (lf 828759099465662500) (lf 1974477) (lf 1974477)) (lf 13651122103079349665842) (lf 2031736))) (node (node (node (lf 9887797121271134814221) (lf 8855419040162426601526) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 4228358171) (lf 720660604922314760) (lf 4228358171) (lf 4228358171)) (node (lf 6241820749) (lf 8191327254005001420868) (lf 6241820749) (lf 6241820749)) (lf 3260685)) (node (node (lf 119857371898002) (lf 126458199326806) (lf 119857371898002) (lf 119857371898002)) (node (lf 117111747322053) (lf 972854491231715340) (lf 117111747322053) (lf 117111747322053)) (lf 61029942616103) (lf 3318163)) (node (node (lf 125905692565637) (lf 138000520839190) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 972881979022753812) (lf 113813212455107) (lf 113813212455107)) (lf 7584194605) (lf 116560447045686)) (node (node (lf 7449600047) (lf 1130534359763107882) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 7305703377987562766374) (lf 14430134419) (lf 14430134419)) (lf 8121147495) (lf 9150449837458353291292))) (node (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (node (lf 106115691372719) (lf 101166210138120) (lf 106115691372719) (lf 106115691372719)) (node (lf 1576312102153994270) (lf 8560289168072744091736) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3195163)) (node (node (lf 2214846491) (lf 16844488712) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 7969732107153134878732) (lf 47834058006599) (lf 47834058006599)) (lf 8781695141208057757862) (lf 3457393)) (node (node (lf 2617548809) (lf 1130511268944838682) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871749) (lf 1044953867785797654) (lf 130305886871749) (lf 130305886871749)) (lf 132507192058063) (lf 131954818023496)) (node (node (lf 62126769446957) (lf 1130511271360757822) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 8560181054193896308774) (lf 52232775721031) (lf 52232775721031)) (lf 1693419988130267224) (lf 8043735265026314502172)))) (node (node (node (node (lf 1161964990027153412) (lf 7527172396562072010796) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12282388643) (lf 1130531064717836382) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 8560172052492199690288) (lf 66526426865737) (lf 66526426865737)) (lf 1941725)) (node (node (lf 1543675923) (lf 9150620998433449492552) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620231119008) (lf 1044939574134423560) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 6913040483) (lf 3350935)) (node (node (lf 10625612834976808796176) (lf 1130491476795719692) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259987013) (lf 111055640641556) (lf 57729259987013) (lf 57729259987013)) (lf 8121032777) (lf 3506557)) (node (node (lf 26941055131661) (lf 1130500274499485732) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 7969885240535582031904) (lf 1958095) (lf 1958095)) (lf 141303419363505) (lf 1753174))) (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669479) (lf 91262015406088) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 8781532989073698357310) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3449251)) (node (node (lf 1269787) (lf 126457528238156) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 76967290503180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130307497681061) (lf 3457357)) (node (node (lf 11476983971) (lf 138000118136852) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 747685501624123412) (lf 14564270277) (lf 14564270277)) (lf 7449698347) (lf 100067101294636)) (node (node (lf 1062944631225090188) (lf 1130525563401519142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1646737) (lf 855785095276511268) (lf 1646737) (lf 1646737)) (lf 2023603) (lf 7822194192156302082076))) (node (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414163271698956314) (lf 891800691847462920) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 14832853205) (lf 7969903275824812474438) (lf 14832853205) (lf 14832853205)) (lf 3260687)) (node (node (lf 15944730714125) (lf 8855473108646722584676) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 6051225687487578062860) (lf 125907571875973) (lf 125907571875973)) (lf 128108608643271) (lf 3424613)) (node (node (lf 3691372583) (lf 138001997414422) (lf 3691372583) (lf 3691372583)) (node (lf 119860593524939) (lf 972886377069330452) (lf 119860593524939) (lf 119860593524939)) (lf 16175177957) (lf 109964048269376)) (node (node (lf 16040468655) (lf 1130512369932877872) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 882806693175001126) (lf 1744981) (lf 1744981)) (lf 7986667575) (lf 7896107269240841109532))) (node (node (node (lf 1695919) (lf 7822338331533634011208) (lf 1695919) (lf 1695919)) (node (lf 105565935485086) (lf 1071947978161569800) (lf 105565935485086) (lf 105565935485086)) (lf 14967038159) (lf 3244321)) (node (node (lf 2080595991) (lf 137999715434504) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854519879) (lf 8560036924712169029644) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1908841) (lf 3473779)) (node (node (lf 7046750217) (lf 1130525562596212762) (lf 7046750217) (lf 7046750217)) (node (lf 13758931085) (lf 7231844337501482516506) (lf 13758931085) (lf 13758931085)) (lf 1080995317645164718) (lf 117661435084876)) (node (node (lf 106114751783085) (lf 1130525565012131902) (lf 106114751783085) (lf 106114751783085)) (node (lf 65427317907479) (lf 8560081977201117233194) (lf 65427317907479) (lf 65427317907479)) (lf 141303956054201) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 8412634126500250615852) (lf 1335443) (lf 1335443)) (node (lf 1507506) (lf 693631310173929480) (lf 1507506) (lf 1507506)) (node (lf 119311441764553) (lf 8781541988576371720240) (lf 119311441764553) (lf 119311441764553)) (lf 17249018049)) (node (node (lf 3422773267) (lf 136352864600136) (lf 3422773267) (lf 3422773267)) (node (lf 4765294659) (lf 972885277557686280) (lf 4765294659) (lf 4765294659)) (lf 15369789635) (lf 3473729)) (node (node (lf 12953329823) (lf 1130500272888872972) (lf 12953329823) (lf 12953329823)) (node (lf 57729259986953) (lf 738675003700232212) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803303) (lf 100066027552796)) (node (node (lf 97318390292645) (lf 1130514568150859812) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 8560289137286418513952) (lf 14966972615) (lf 14966972615)) (lf 16175177905) (lf 126459138850916))) (node (node (node (lf 107763146522757) (lf 7379562420672666271798) (lf 107763146522757) (lf 107763146522757)) (node (lf 1107986675685277862) (lf 108856348934152) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 120410684874907) (lf 8781560010671462629438) (lf 120410684874907) (lf 120410684874907)) (lf 3178761)) (node (node (lf 6107160603) (lf 8412697198885266473044) (lf 6107160603) (lf 6107160603)) (node (lf 55531042054213) (lf 747674506507747340) (lf 55531042054213) (lf 55531042054213)) (lf 128108474179749) (lf 3178841)) (node (node (lf 15235113123) (lf 138002265882644) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 972865486348091412) (lf 1663051) (lf 1663051)) (lf 1630362445313294378) (lf 117659287601196)) (node (node (lf 3288719399) (lf 138001058709546) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8781505953182282924068) (lf 5839167571) (lf 5839167571)) (lf 1859795) (lf 8855211860285916020764))) (node (node (node (lf 918828892453732493) (lf 112163071557696) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4362575917) (lf 765702099425329160) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 8191327255104513048646) (lf 1810637) (lf 1810637)) (lf 3195157)) (node (node (lf 33537050976269) (lf 9150666050922397696102) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377182341) (lf 7305604284502109274124) (lf 125908377182341) (lf 125908377182341)) (lf 135805324288167) (lf 3359079)) (node (node (lf 127005875298467) (lf 138004682096662) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 999910174259494932) (lf 42336231399437) (lf 42336231399437)) (lf 15906676909) (lf 126456722931776)) (node (node (lf 12819226791) (lf 1130534360165761072) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 999900283486847014) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975) (lf 109961632350236))) (node (node (node (lf 2214731789) (lf 112163608428616) (lf 2214731789) (lf 2214731789)) (node (lf 35738356260897) (lf 1044928579017981960) (lf 35738356260897) (lf 35738356260897)) (lf 1827033) (lf 3309863)) (node (node (lf 6375596055) (lf 16845832200) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 7969786150348663422988) (lf 127007486189767) (lf 127007486189767)) (lf 66528037642343) (lf 3424633)) (node (node (lf 7046832137) (lf 1130494776672829472) (lf 7046832137) (lf 7046832137)) (node (lf 130305886822541) (lf 828753601236353050) (lf 130305886822541) (lf 130305886822541)) (lf 1974385) (lf 1671244)) (node (node (lf 132503030833297) (lf 1130514570298343492) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 8560181056392919564330) (lf 122609976631495) (lf 122609976631495)) (lf 1153058410315055288) (lf 119857237147676)))) (node (node (node (node (lf 1089541) (lf 8412670155297269645356) (lf 1089541) (lf 1089541)) (node (lf 34638307680279) (lf 765688905285599240) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885013) (lf 882809992917844030) (lf 16711885013) (lf 16711885013)) (lf 3187075)) (node (node (lf 1243008891726479364) (lf 116561923440716) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 13624713411) (lf 972886377069330440) (lf 13624713411) (lf 13624713411)) (lf 1035953273856082082) (lf 3195205)) (node (node (lf 12953329809) (lf 1130512367516958732) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745161) (lf 855768595756695572) (lf 57730333745161) (lf 57730333745161)) (lf 132506789388489) (lf 116558702215196)) (node (node (lf 130303739125925) (lf 1130496976098770982) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695945) (lf 8560036937906308562980) (lf 1695945) (lf 1695945)) (lf 17248952497) (lf 131956831289446))) (node (node (node (lf 42334217805837) (lf 8412670160794827784246) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 127550328307720) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 7453376426261984362564) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 86871888846994) (lf 131955623329876) (lf 86871888846994) (lf 86871888846994)) (node (lf 125907571876035) (lf 855760899175251980) (lf 125907571876035) (lf 125907571876035)) (lf 1044961022799544484) (lf 3162463)) (node (node (lf 125905692565667) (lf 137999446966294) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996995) (lf 1044926379994693652) (lf 5167996995) (lf 5167996995)) (lf 893005) (lf 136350985551916)) (node (node (lf 4228243499) (lf 1130514568553513002) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 828755801064947750) (lf 14295916739) (lf 14295916739)) (lf 991349) (lf 8043600157037493141532))) (node (node (node (lf 647185) (lf 116561118134336) (lf 647185) (lf 647185)) (node (lf 4362592311) (lf 972867685371379720) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 8191327257303536304202) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 990879889489084556) (lf 137999850315814) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670170696942895236) (lf 7010483400919983849484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407143297191) (lf 3457387)) (node (node (lf 126456052375714) (lf 1130496975293464602) (lf 126456052375714) (lf 126456052375714)) (node (lf 13758980293) (lf 1044923081459761174) (lf 13758980293) (lf 13758980293)) (lf 7584211047) (lf 117661166649416)) (node (node (lf 1450033) (lf 138003206307928) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 8560145025396877279270) (lf 118761551708356) (lf 118761551708356)) (lf 2039929) (lf 8412634117704157593628))) (node (node (node (lf 3288604689) (lf 117661166649416) (lf 3288604689) (lf 3288604689)) (node (lf 106115691389105) (lf 972874282441244680) (lf 106115691389105) (lf 106115691389105)) (lf 1810649) (lf 3359031)) (node (node (lf 14966595743) (lf 138002265882632) (lf 14966595743) (lf 14966595743)) (node (lf 127008023109831) (lf 7453367388276404027404) (lf 127008023109831) (lf 127008023109831)) (lf 66528037642341) (lf 3539321)) (node (node (lf 368683) (lf 1130507970812559392) (lf 368683) (lf 368683)) (node (lf 6375989323) (lf 828753601639006240) (lf 6375989323) (lf 6375989323)) (lf 1657386792527921200) (lf 131955623329876)) (node (node (lf 1080961229026328720) (lf 1130525565549002822) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108007568621101266) (lf 972878686393663536) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 892989) (lf 100067101294636))))) (node (node (node (node (node (lf 548869) (lf 8855301941074556616748) (lf 548869) (lf 548869)) (node (lf 1499315) (lf 1130531063375659082) (lf 1499315) (lf 1499315)) (node (lf 48934106603593) (lf 8781505959779352690736) (lf 48934106603593) (lf 48934106603593)) (lf 2056413)) (node (node (lf 1319057) (lf 9150611991234194735176) (lf 1319057) (lf 1319057)) (node (lf 141300197695649) (lf 882809985133166600) (lf 141300197695649) (lf 141300197695649)) (lf 2105505) (lf 3244351)) (node (node (lf 1318945) (lf 137998104690700) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442498) (lf 84664140349460) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7047258185) (lf 3416479)) (node (node (lf 11678343330) (lf 1130534359092019232) (lf 11678343330) (lf 11678343330)) (node (lf 1695947) (lf 7969876233336327274528) (lf 1695947) (lf 1695947)) (lf 16175194345) (lf 126458199326806))) (node (node (node (lf 1409392645) (lf 8855464070661142249516) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957927) (lf 1476558856) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 7305793463174249873470) (lf 51133398212635) (lf 51133398212635)) (lf 3260675)) (node (node (lf 1252047979033059346) (lf 119860458373196) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 15235342531) (lf 1044953867785797640) (lf 15235342531) (lf 15235342531)) (lf 107598678076771388835266596) (lf 3342663)) (node (node (lf 11476967587) (lf 137999044263956) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 999883785980035092) (lf 14564270279) (lf 14564270279)) (lf 1117024664621449416) (lf 131951865233436)) (node (node (lf 792728653582860428) (lf 1130512369261789222) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679505) (lf 7010555471708161441828) (lf 1679505) (lf 1679505)) (lf 2056439) (lf 6715389547731715719196))) (node (node (node (lf 95118293082253) (lf 119858981978166) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228210715) (lf 747685501624123400) (lf 4228210715) (lf 4228210715)) (node (lf 6241820701) (lf 8560262135479863541828) (lf 6241820701) (lf 6241820701)) (lf 3162383)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 999876089398591500) (lf 125907840344261) (lf 125907840344261)) (lf 61029808136231) (lf 3514795)) (node (node (lf 15369281669) (lf 16845832214) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 972885277557686292) (lf 120410282221763) (lf 120410282221763)) (lf 7315693645) (lf 125356540198966)) (node (node (lf 11879702699) (lf 138001058758704) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 7969786164642314584102) (lf 14698569923) (lf 14698569923)) (lf 8121147479) (lf 105563585773596))) (node (node (node (lf 1695889) (lf 9150666030031676768320) (lf 1695889) (lf 1695889)) (node (lf 106115691372703) (lf 891803990382395400) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913148743045081579550) (lf 8781695132953935151192) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244315)) (node (node (lf 2214846487) (lf 16844505096) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 8560027917512914272268) (lf 56630687899719) (lf 56630687899719)) (lf 9076843046387410583718) (lf 3482023)) (node (node (lf 7046750245) (lf 1130512368456482842) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 6051252716781923729434) (lf 112713566560397) (lf 112713566560397)) (lf 132507192058031) (lf 136352864600136)) (node (node (lf 4362477585) (lf 1130512370872401982) (lf 4362477585) (lf 4362477585)) (node (lf 52232775720983) (lf 8560262118987189125158) (lf 52232775720983) (lf 52232775720983)) (lf 141303956299961) (lf 8412670146501176623132)))) (node (node (node (node (lf 1204357) (lf 8412616112101741101100) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 1130534363252768862) (lf 12282388627) (lf 12282388627)) (node (lf 1549287205854937160) (lf 7453376415266868084784) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 140754267504860)) (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (node (lf 1153027620231053472) (lf 1071961172301299720) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 827491) (lf 3375425)) (node (node (lf 1297071879269629968) (lf 1130493675819008012) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 40136939708425) (lf 118753161560084) (lf 40136939708425) (lf 40136939708425)) (lf 132506789404901) (lf 3539325)) (node (node (lf 24741897609229) (lf 138001058660388) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 8560181050895361425440) (lf 13893198023) (lf 13893198023)) (lf 16175194289) (lf 131956025983066))) (node (node (node (lf 11074117765) (lf 9150666019036560490540) (lf 11074117765) (lf 11074117765)) (node (lf 105015642841255) (lf 93461307097096) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765561280206010400794) (lf 7969885257028256448574) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3482023)) (node (node (lf 1946378259) (lf 131955086458956) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 693631310173995020) (lf 1613893) (lf 1613893)) (lf 125909316706469) (lf 3490125)) (node (node (lf 12013854883) (lf 138000520839188) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 855771894291628052) (lf 15638012101) (lf 15638012101)) (lf 6644391979) (lf 105564659515436)) (node (node (lf 1062946280693858444) (lf 1130531060959739942) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1974417) (lf 1044936279626416164) (lf 1974417) (lf 1974417)) (lf 2056419) (lf 8043555121041219354652))) (node (node (node (lf 774704907479523460) (lf 136351656640566) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 532541) (lf 972865486348091400) (lf 532541) (lf 532541)) (node (lf 14832853197) (lf 8191264204709729747014) (lf 14832853197) (lf 14832853197)) (lf 3293455)) (node (node (lf 18143888187405) (lf 9150621013826612281444) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 6125012663782550487052) (lf 125908377247941) (lf 125908377247941)) (lf 131407277777095) (lf 3457381)) (node (node (lf 6912663591) (lf 138002265882646) (lf 6912663591) (lf 6912663591)) (node (lf 119860459299010) (lf 999907975236206612) (lf 119860459299010) (lf 119860459299010)) (lf 16175177933) (lf 116561118134336)) (node (node (lf 11745452199) (lf 1130514568956166192) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 891813892429758502) (lf 48933972369477) (lf 48933972369477)) (lf 16712130791) (lf 8043681221830785957916))) (node (node (node (lf 113261375897744) (lf 8043699260418551283784) (lf 113261375897744) (lf 113261375897744)) (node (lf 864796144030826654) (lf 792726996127137800) (lf 864796144030826654) (lf 864796144030826654)) (lf 14967038111) (lf 3277089)) (node (node (lf 4228112411) (lf 137999849668616) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504854511682) (lf 7231889365801174908940) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 66527500755045) (lf 3252619)) (node (node (lf 3288637449) (lf 1130531060154433562) (lf 3288637449) (lf 3288637449)) (node (lf 14832738445) (lf 7305631313796454940698) (lf 14832738445) (lf 14832738445)) (lf 131957436039342) (lf 125358016593996)) (node (node (lf 132503030849709) (lf 1130531062570352702) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748167) (lf 7453340383171314171946) (lf 119311441748167) (lf 119311441748167)) (lf 136904835801273) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 8855355984270085161004) (lf 1597587) (lf 1597587)) (node (lf 1458340) (lf 720652908340805640) (lf 1458340) (lf 1458340)) (node (lf 14564384969) (lf 8560262124484747264048) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 12013756563) (lf 8043735291414593568844) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 1044942872669356040) (lf 5033730115) (lf 5033730115)) (lf 15369789603) (lf 3522881)) (node (node (lf 106113677893777) (lf 138001058463756) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745221) (lf 747682203089190932) (lf 57730333745221) (lf 57730333745221)) (lf 132506789404873) (lf 105563585773596)) (node (node (lf 97318390292621) (lf 1130525563267301412) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 6494001601647080685604) (lf 16040714439) (lf 16040714439)) (lf 17248952553) (lf 131956697071716))) (node (node (node (lf 4899086345) (lf 105565330604086) (lf 4899086345) (lf 4899086345)) (node (lf 1107989974287311014) (lf 111055640625160) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956933029675210) (lf 8560262132181328658494) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529)) (node (node (lf 6107127827) (lf 119860995244116) (lf 6107127827) (lf 6107127827)) (node (lf 55531042086981) (lf 765688905285664780) (lf 55531042086981) (lf 55531042086981)) (lf 130307497435301) (lf 3227993)) (node (node (lf 1351717) (lf 138003608223764) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1044923081459761172) (lf 50033081294923) (lf 50033081294923)) (lf 1941613) (lf 119858310889516)) (node (node (lf 4228259887) (lf 1130507971483648042) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 7453376408669798318116) (lf 6107603027) (lf 6107603027)) (lf 1859763) (lf 9150359765465805717532))) (node (node (node (lf 918828892453707908) (lf 8412670166292385923136) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362575901) (lf 792723697592205320) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 8560262136579375169606) (lf 1810589) (lf 1810589)) (lf 3227925)) (node (node (lf 88521223397517) (lf 131956831289446) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167502018) (lf 7969687071156861091852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108608413863) (lf 3408231)) (node (node (lf 127005875364007) (lf 1130491477735243802) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 1044946171204288532) (lf 51132458688525) (lf 51132458688525)) (lf 15906480301) (lf 1572928)) (node (node (lf 16040452263) (lf 138001461477438) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 1044936279760633894) (lf 121510599237829) (lf 121510599237829)) (lf 16577781943) (lf 7822338307344378200092))) (node (node (node (lf 3288473613) (lf 8043735289215570313288) (lf 3288473613) (lf 3288473613)) (node (lf 35738356162593) (lf 101166881308680) (lf 35738356162593) (lf 35738356162593)) (lf 14967054497) (lf 3522857)) (node (node (lf 6375858207) (lf 138001460477960) (lf 6375858207) (lf 6375858207)) (node (lf 127008023060679) (lf 8560081960708442816524) (lf 127008023060679) (lf 127008023060679)) (lf 7584161895) (lf 3449251)) (node (node (lf 1333122667527847972) (lf 1130496975696117792) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8707854107422429315212) (lf 8560172040397571784730) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856913457) (lf 117661971955796)) (node (node (lf 132504104607889) (lf 1130525565414785092) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653068487) (lf 8560262121186212380714) (lf 135804653068487) (lf 135804653068487)) (lf 1153058409375531192) (lf 126454307012636)))) (node (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (node (lf 34638307581975) (lf 792710503452475400) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 891817192172601406) (lf 136903762026697) (lf 136903762026697)) (lf 3195139)) (node (node (lf 10182981046450943836164) (lf 9150548943038434689100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14161584323) (lf 1044943972181000200) (lf 14161584323) (lf 14161584323)) (lf 1876069) (lf 3162439)) (node (node (lf 864779649745649808) (lf 1130514566540247052) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12101532535098123534404) (lf 882790193923571732) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1117024664621465828) (lf 117658213859356)) (node (node (lf 97318390243469) (lf 1130500274633703462) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974479) (lf 8781397866791225835556) (lf 1974479) (lf 1974479)) (lf 9445818464107210014896) (lf 1884262))) (node (node (node (lf 9887652997286160605188) (lf 116560447045686) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 136902151184567) (lf 130849265844232) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 7969885260326791331908) (lf 6241869909) (lf 6241869909)) (lf 3178765)) (node (node (lf 981871590655615122) (lf 8855419057754612645974) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 117111747289283) (lf 882782497342128140) (lf 117111747289283) (lf 117111747289283)) (lf 1062975421309026468) (lf 3211615)) (node (node (lf 15369281699) (lf 137999715434518) (lf 15369281699) (lf 15369281699)) (node (lf 6107537483) (lf 891806189405683732) (lf 6107537483) (lf 6107537483)) (lf 892973) (lf 1409068)) (node (node (lf 7449468971) (lf 1130522265135022122) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 7453250308979743342630) (lf 14295916691) (lf 14295916691)) (lf 958565) (lf 100066027552796))) (node (node (node (lf 647199) (lf 117660629778496) (lf 647199) (lf 647199)) (node (lf 35738356211759) (lf 1044925280483049480) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 8560262138778398425162) (lf 1826911) (lf 1826911)) (lf 3293463)) (node (node (lf 120956816408716) (lf 138000521404464) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670172895966150788) (lf 7231844329804901122060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805189808295) (lf 3285391)) (node (node (lf 126456052433063) (lf 1130500273828397082) (lf 126456052433063) (lf 126456052433063)) (node (lf 14832738507) (lf 101166210138134) (lf 14832738507) (lf 14832738507)) (lf 7584211023) (lf 119860189937736)) (node (node (lf 4362477615) (lf 138003608961118) (lf 4362477615) (lf 4362477615)) (node (lf 120960574963908) (lf 7969876236634862157862) (lf 120960574963908) (lf 120960574963908)) (lf 13872496543863466164312) (lf 8486421093999130017820))) (node (node (node (lf 10805715085) (lf 9150566955237920948296) (lf 10805715085) (lf 10805715085)) (node (lf 106115691389089) (lf 1044931877552914440) (lf 106115691389089) (lf 106115691389089)) (lf 14832836769) (lf 3408183)) (node (node (lf 12819095707) (lf 138003205521416) (lf 12819095707) (lf 12819095707)) (node (lf 963883583378350274) (lf 7969876222341210996748) (lf 963883583378350274) (lf 963883583378350274)) (lf 62129454227529) (lf 3187075)) (node (node (lf 385067) (lf 1130512368859136032) (lf 385067) (lf 385067)) (node (lf 7449731147) (lf 8560036935707285307424) (lf 7449731147) (lf 7449731147)) (lf 132507192107241) (lf 136353669906516)) (node (node (lf 1080969475564880016) (lf 1130531063107223622) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1108004270019068102) (lf 1044936280431722544) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 761917) (lf 7379562415175108132908))))) (node (node (node (node (node (lf 286739) (lf 9150449846254446313516) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 1130534361910591562) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 7305793455477668479024) (lf 66526426882133) (lf 66526426882133)) (lf 2105581)) (node (node (lf 1450129) (lf 125357748158536) (lf 1450129) (lf 1450129)) (node (lf 869299194036617376) (lf 891817184522125320) (lf 869299194036617376) (lf 869299194036617376)) (lf 1153043565163249824) (lf 3277119)) (node (node (lf 10625612834976808796176) (lf 137998104707084) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646665) (lf 87963077885972) (lf 1646665) (lf 1646665)) (lf 8121098345) (lf 3441021)) (node (node (lf 1417261) (lf 1130494776941264932) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 8560172043696106668064) (lf 1695943) (lf 1695943)) (lf 132507192074417) (lf 131955757547606))) (node (node (node (lf 2483134469) (lf 9150611975841031946284) (lf 2483134469) (lf 2483134469)) (node (lf 105015777091751) (lf 84664140333064) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 7969876249829001691198) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 1252047979033116695) (lf 8855464088253328293964) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 14161633475) (lf 1071975465952673800) (lf 14161633475) (lf 14161633475)) (lf 107598678076773038304034852) (lf 3490121)) (node (node (lf 12013838499) (lf 137999446966292) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 1044919782924828692) (lf 15638012103) (lf 15638012103)) (lf 7449976907) (lf 136349911810076)) (node (node (lf 1062946280693907620) (lf 1130514568285077542) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174915729) (lf 7969786163542802956324) (lf 16174915729) (lf 16174915729)) (lf 2023651) (lf 7084324429206577840156))) (node (node (node (lf 95118293049477) (lf 125356540198966) (lf 95118293049477) (lf 95118293049477)) (node (lf 1414164371881738282) (lf 792721498568917000) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6241755165) (lf 8781623064364780814404) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 18143888236565) (lf 136353804124246) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 1044912086343385100) (lf 125908377215173) (lf 125908377215173)) (lf 108203214782563847118798918) (lf 3375461)) (node (node (lf 1026915284114751620) (lf 138001460477974) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300482) (lf 1044942872669356052) (lf 981897982156300482) (lf 981897982156300482)) (lf 7315693613) (lf 136351656640566)) (node (node (lf 11879702695) (lf 1130507971886301232) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8560081975002093977638) (lf 14698569875) (lf 14698569875)) (lf 8121147447) (lf 7527172387765978988572))) (node (node (node (lf 1433759) (lf 131954281152576) (lf 1433759) (lf 1433759)) (node (lf 105565935550638) (lf 972868784883023880) (lf 105565935550638) (lf 105565935550638)) (node (lf 14967070935) (lf 8781695136252470034526) (lf 14967070935) (lf 14967070935)) (lf 3178785)) (node (node (lf 4228128799) (lf 137999044263944) (lf 4228128799) (lf 4228128799)) (node (lf 12027664488512367419458) (lf 6494001588452941152268) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 9076870068535266164902) (lf 3359091)) (node (node (lf 3288653833) (lf 1130514567479771162) (lf 3288653833) (lf 3288653833)) (node (lf 14832738501) (lf 6125039693076896153626) (lf 14832738501) (lf 14832738501)) (lf 131957436235982) (lf 1638472)) (node (node (lf 7583834161) (lf 1130514569895690302) (lf 7583834161) (lf 7583834161)) (node (lf 48934106488855) (lf 8781695105466144456742) (lf 48934106488855) (lf 48934106488855)) (lf 136905775325369) (lf 8486457122796149047324)))) (node (node (node (node (lf 1335429) (lf 7896125292435443646508) (lf 1335429) (lf 1335429)) (node (lf 12416606373) (lf 1130534363923857512) (lf 12416606373) (lf 12416606373)) (node (lf 12691900403601495457864) (lf 7969885249331675054128) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 17249018097)) (node (node (lf 1812127763) (lf 9150666034429723279432) (lf 1812127763) (lf 1812127763)) (node (lf 1153027619828400288) (lf 891820483057057800) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 843875) (lf 3408193)) (node (node (lf 1297071879269613584) (lf 1130494775330652172) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 57730333745223) (lf 122052099096596) (lf 57730333745223) (lf 57730333745223)) (lf 136904835916005) (lf 3383707)) (node (node (lf 26941055082509) (lf 1130507971080994852) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 8560199065293870940192) (lf 14966972619) (lf 14966972619)) (lf 16175177961) (lf 136354072559706))) (node (node (node (lf 13221601413) (lf 131952938975276) (lf 13221601413) (lf 13221601413)) (node (lf 855785096552530086) (lf 96760244633608) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066907) (lf 8560181067388035842110) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 50029725442067) (lf 136353133035596) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734412161093) (lf 720652908340871180) (lf 46734412161093) (lf 46734412161093)) (lf 130307766132933) (lf 3391829)) (node (node (lf 15235080355) (lf 138001460477972) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 882793492458504212) (lf 128107668906181) (lf 128107668906181)) (lf 1630363545496207434) (lf 109962706092076)) (node (node (lf 1433647) (lf 1130534359494672422) (lf 1433647) (lf 1433647)) (node (lf 1080977173958426768) (lf 7969849213937586257956) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 2056403) (lf 8412490002516081475612))) (node (node (node (lf 918820095555379332) (lf 7527172407557188288576) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 499757) (lf 1044923081459761160) (lf 499757) (lf 499757)) (node (lf 14832853149) (lf 8560199086184591867974) (lf 14832853149) (lf 14832853149)) (lf 3326223)) (node (node (lf 33537319477261) (lf 9150666049822886068324) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111747289221) (lf 7010456379322219577356) (lf 117111747289221) (lf 117111747289221)) (lf 131407277777063) (lf 3506533)) (node (node (lf 10847144912193109418018) (lf 138003608223766) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119860593516738) (lf 1044943972181000212) (lf 119860593516738) (lf 119860593516738)) (lf 16175177901) (lf 117660629778496)) (node (node (lf 12819226795) (lf 1130525564072607792) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 909828290939273254) (lf 48933972254741) (lf 48933972254741)) (lf 16712130775) (lf 8855337961075482624028))) (node (node (node (lf 1187857) (lf 8855355999663247949896) (lf 1187857) (lf 1187857)) (node (lf 105015575691422) (lf 882798990016725000) (lf 105015575691422) (lf 105015575691422)) (lf 1004422578034032798) (lf 3227943)) (node (node (lf 6375596059) (lf 138000118136840) (lf 6375596059) (lf 6375596059)) (node (lf 118210990497987) (lf 7969759128750899150860) (lf 118210990497987) (lf 118210990497987)) (lf 57731273498697) (lf 3375481)) (node (node (lf 7046832165) (lf 1130534358689366042) (lf 7046832165) (lf 7046832165)) (node (lf 15906480269) (lf 7969714100451206758426) (lf 15906480269) (lf 15906480269)) (lf 1080995317645164718) (lf 131955086458956)) (node (node (lf 132504104607919) (lf 1130534361105285182) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881991) (lf 7969849217236121141290) (lf 122610110881991) (lf 122610110881991)) (lf 1153058410315186392) (lf 8412697168098940895260)))) (node (node (node (node (lf 1597603) (lf 9150503889449974857772) (lf 1597603) (lf 1597603)) (node (lf 1507492) (lf 738667307118723080) (lf 1507492) (lf 1507492)) (node (lf 16711885015) (lf 8781623053369664536624) (lf 16711885015) (lf 16711885015)) (lf 17248952513)) (node (node (lf 14161240211) (lf 8412670172889455689804) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 1071964470836232200) (lf 5033746499) (lf 5033746499)) (lf 15504007363) (lf 3547567)) (node (node (lf 10805813393) (lf 1130507969470382092) (lf 10805813393) (lf 10805813393)) (node (lf 48933166948361) (lf 765696601867108372) (lf 48933166948361) (lf 48933166948361)) (lf 136904835915977) (lf 109961632350236)) (node (node (lf 130304007577771) (lf 1130531060825522212) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 828753601907441700) (lf 16040845519) (lf 16040845519)) (lf 141303419314353) (lf 136354743648356))) (node (node (node (lf 1188989885118226436) (lf 109963377180726) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1107989974220161190) (lf 118753161543688) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675162) (lf 8781623061066245931070) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227913)) (node (node (lf 10404368998033204142098) (lf 125358553464916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 97926090784102505085681668) (lf 792710503452540940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1062977070778040516) (lf 3359067)) (node (node (lf 6778363941) (lf 138004682096660) (lf 6778363941) (lf 6778363941)) (node (lf 5302231115) (lf 792724797103849492) (lf 5302231115) (lf 5302231115)) (lf 925805) (lf 125355869110316)) (node (node (lf 7449485359) (lf 1130511270018580522) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 8560262117887677497380) (lf 14430150867) (lf 14430150867)) (lf 1728691) (lf 94568469331996))) (node (node (node (lf 253969) (lf 8486457142587358347328) (lf 253969) (lf 253969)) (node (lf 4094009373) (lf 101166075904008) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 8781623065464292442182) (lf 14832804045) (lf 14832804045)) (lf 3162391)) (node (node (lf 87971467575436) (lf 136354877866086) (lf 87971467575436) (lf 87971467575436)) (node (lf 7822338331541218279556) (lf 6051252709085342334988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407143526567) (lf 3457383)) (node (node (lf 100067236438178) (lf 1130493676758532122) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344827939107644646129676) (lf 1044953867785797652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1080994217999302828) (lf 112163608428616)) (node (node (lf 16040583343) (lf 138001998348358) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573217476) (lf 1071957877524906022) (lf 990910679573217476) (lf 990910679573217476)) (lf 16577650871) (lf 7896125283639350624284))) (node (node (node (lf 2214731785) (lf 8412670170690432434248) (lf 2214731785) (lf 2214731785)) (node (lf 1441187619047702576) (lf 855780690384781320) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 2105567) (lf 3457325)) (node (node (lf 10805829787) (lf 138001863180296) (lf 10805829787) (lf 10805829787)) (node (lf 127007486173379) (lf 855785093665898508) (lf 127007486173379) (lf 127007486173379)) (lf 8121032807) (lf 3473785)) (node (node (lf 1400875) (lf 1130500274231050272) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8560262112390119358490) (lf 1695823) (lf 1695823)) (lf 1657386792662171752) (lf 119860995244116)) (node (node (lf 864788446912544912) (lf 1130534361507938372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571270) (lf 8560289142783976652842) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056411) (lf 131951865233436)))) (node (node (node (node (lf 1409359877) (lf 8043744281021662281772) (lf 1409359877) (lf 1409359877)) (node (lf 65425170161687) (lf 891789696731021320) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885001) (lf 972881985465417790) (lf 16711885001) (lf 16711885001)) (lf 3219847)) (node (node (lf 1243039678521843716) (lf 8412697194487219961932) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 15235326147) (lf 972888576092618760) (lf 15235326147) (lf 15235326147)) (lf 107598678076773038304280644) (lf 3211591)) (node (node (lf 1335331) (lf 1130525561656688652) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 891797393312530452) (lf 13490512069) (lf 13490512069)) (lf 1080992019110461640) (lf 119857237147676)) (node (node (lf 130304007577765) (lf 138001058676774) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679561) (lf 7969759141945038684196) (lf 1679561) (lf 1679561)) (lf 974947) (lf 136355548954736))) (node (node (node (lf 9887797112474236461060) (lf 8486466144289054965814) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16711688377) (lf 118753161560072) (lf 16711688377) (lf 16711688377)) (node (lf 6241869901) (lf 8560181070686570725444) (lf 6241869901) (lf 6241869901)) (lf 3195149)) (node (node (lf 119857371906203) (lf 9150566962934502342742) (lf 119857371906203) (lf 119857371906203)) (node (lf 125907840311491) (lf 891789696731086860) (lf 125907840311491) (lf 125907840311491)) (lf 1062977070777794724) (lf 3244383)) (node (node (lf 11611185285) (lf 137999849668630) (lf 11611185285) (lf 11611185285)) (node (lf 6107553867) (lf 882802288551657492) (lf 6107553867) (lf 6107553867)) (lf 7584194661) (lf 109963377180726)) (node (node (lf 4228243495) (lf 1130525563669954602) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 828759099599880230) (lf 14698602707) (lf 14698602707)) (lf 958549) (lf 7379562406379015110684))) (node (node (node (lf 1216014783430770704) (lf 119859653066816) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 4228309039) (lf 1071946878649925640) (lf 4228309039) (lf 4228309039)) (node (lf 12913148743045081579550) (lf 8781623067663315697738) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326231)) (node (node (lf 120957017759884) (lf 137998104625160) (lf 120957017759884) (lf 120957017759884)) (node (lf 8412670172896167501956) (lf 7305631306099873546252) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9076870068535266394310) (lf 3309935)) (node (node (lf 1035927981531652258) (lf 138001058578458) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15906480331) (lf 909820588183601174) (lf 15906480331) (lf 15906480331)) (lf 7449927759) (lf 125357748158536)) (node (node (lf 4362477613) (lf 138004280049768) (lf 4362477613) (lf 4362477613)) (node (lf 120960776315076) (lf 8560172046994641551398) (lf 120960776315076) (lf 120960776315076)) (lf 1693419988264583272) (lf 9150503880653881835548))) (node (node (node (lf 11879456909) (lf 119860189937736) (lf 11879456909) (lf 11879456909)) (node (lf 106115691323553) (lf 104465953177608) (lf 106115691323553) (lf 106115691323553)) (lf 1810593) (lf 3522871)) (node (node (lf 14966579355) (lf 138003608223752) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278210) (lf 8781532961585907662860) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7584161893) (lf 3219847)) (node (node (lf 95669055742114) (lf 1130514567882424352) (lf 95669055742114) (lf 95669055742114)) (node (lf 6375989319) (lf 8560054950105794822176) (lf 6375989319) (lf 6375989319)) (lf 16175194349) (lf 1736788)) (node (node (lf 1080969475564863632) (lf 1130534361642156102) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1108007568621101254) (lf 7231979457584931782704) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1711431637323710524) (lf 7822284272944942678060))))))
set_option maxRecDepth 524288 in
private def p27955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1326a8c119051d353e07180c900be00fc6a6c6450dfa18f26a1c3851a85352e1be838113f118a6352805f0c52193a6a4c6231a8f192402f4d458dda1a826a1c5f719c1350630085b10b4a08cc14782669a7f0a5c69ec3e905d934ee00981849a73073c0c24d3799ca25da69ac5f706fa0e04699c9cd194e272a698cca713f534be1c18479137d189e044808f19e2256a30fc17d0c3e189c4e241e983d2017a694c3e913ad27162d88212903f0e1403646279a1a337c0e986050bee089c67d826f02ae01a408080fd002e048c06d834f0c4e25dc4ae8913131626c44e789cd0192109c0c687ac8c4f189c2958d291325189e30280db0bee24444c4895b12ea26ec4df818f0192109c3d6461f83a6187c091881f02fa180431380e1020203f407c828f04ce08644e24d2d9a4e017a4f0c9e100bd34963768658938b34944e24d278cb21bb43244d25928a23cc0db807912be349468ec08f13c3192c64e80a08cf319e4479462783a6278430f81231a3a05f4300826b04de01b4147821919ca0564696895f138a16b42d28627070e137a33cc17313bd189e0db837709aa2514047862700f2017c4eb86490c46196405483e907122772313c8ef070a349a0f4c64d03d2189c33c4d2d928a03ac4af4cc58dfa195a30fc61f03a616c4662815699b7017c66d86329a570fa40544d2593ba0e0c02f4d2183a6207e11381568c3f180c0e98d1d034e05f42fb800f0026005c6788d2500c201a4070810101f201341a780c5103e004c67881bd1a42187c694852b139934a60b68d278a5623ea30fc98b12ae25c44ca8993011e01ec30f4d2583a609bc113898d138a05b44794d2183a63484691c26f044e2512690c0170bee01a41a78d1f8a56253240fc81f12813316113821093c31804030807d1989207e4ba89b112b626fc4dd807b036e023c30fc3830c3d05f6301881f02fa33640e989e1034e3476095818493c3336468a89e09a370c7c16c4d1989820bb268bc271020d345613d8d13844e099a66cc17d133226bc0b1890284d309c410c826682fb05f440f819d13a609a466c89ae84d3074c091826902ad343e07580a099cb035467f4cdd82ce274a0bec921103e3434682898500e6343c4e18ce5020203f4506896f0192335466e8cf702fa017a672c81f1a1a0724672826a8c3f109c30f4d118dfe198a687c921103e3434682898500e633740e481870bee064c0c289990026005c0138cf112de032401e863d0c361984687826b00d204041a78a0d12a6281c0478427016d343e40f8ce51a1b180c0d481ad039e3422685c1ad1a1304940c2469d8dfa1a7230fc0b70cc6187c683c64700bd341607c81c904fe09aa40fc81f13c1340e135806d04e20ddc083805f1a03336c3334cff8bee02fa67ec06103ed33ee07c827d04d533e602f8cf78c8a186c67ac667021133ce0b389ae99e303f46614ced8cb61b743384ce98cae1bf4319481f99d233b411c881f19be270c302826b00c203f407c81f713a606240c58999124200b4677c0d9009933a6676822719d133b640f8cdf138618141338cd104e209f413d898513a6337403d818903162664490802d009a24dc06280d9120603f4661801f0112026e083809b19d719a4671c6ff0ca5207e40f8ce313c208e4675826e99c7207c675826a903f338c40f4ceb83a633a60e489af13a633660b38902903f17dc2d785a5020203f407c8a0d12a633645038ca713fe10041f4881e99cf1c3c3734ce38bee16bc2d2810101fa28344a9896f084e281c6538ce313fd339613d89e099c710041f4882099c30d841a546738c4e19ca36cc7050db1337e0e7818099bb03944a94cdb8dfa191266cc96f130a335c30285f7084e03643d64cd7818e24da66ac5f706fe0dec669c9ff194e281a668c061199f018c1374ccd83a6332e09181569993074c663c12302b11b8e2bc862d8c5a1b8a662c28f04d5330e2fb80c284d3089c4f0426784d2019c1334cc183ae15c465fc06904d50b0e161867f88ae0f5a318c6310cfd32de096812f0b71145e28b85ee8c5f18bc37c4691996e1a02315c6f30c561a4413b4cbd840a084a11ec5d10c2608f42f94cb58c1e32d265dc45907b11a36346867b8e1e19ea2f0c5bb0bc132e6226860c996f1c3c3774cb58a2617ba659c1f503de01b22bec57d0c1932c60e6817e995f106c656c6110bdd32ae006801505ad32a609281cf02fd0ffe15083fe994f0e34150834e994b18442fa4ca38c2218542924ca185fe174c17e4c9f8d46327636e865a99370bfc265c4cb09a216e264cc5ff0d961bd43834127824e04a42dc4c97871a0bf264ac39700d9324e2d385b307f5324630985f48d771bf435d4c8f81060a040fe456f839615ba1ffc38d068d0fe61ff85a907f11216242847f0c1911de23b84710c19323647d842711fd322614d8c8899170e1c18f829905fd32261ad8385068d1a3e2ff82770e061c143474c87828a04f400c46b788b61832215c43f067a14ec21585ff0d6e32163878700990716ec2ef84a119031bc4364c7050d9119de2ff86770dca1c2263fc5af18fb155463dc4530c1931e62db821298ef025c06c43ab87360eac0364c75812e02f2639c5b30b52139426f8c7183aa055a637c5bb0b8e1782636c3bb077a0062635c54303c615ea634c20304b609341234175829a05d22eec5bb0bb9) (q (ReplayFast.packedGroup 6 0x58c0b58e0100ce01a407080ff1a7a018434281fd1bea37c436e81210a56381c2cc8a0a9c0f06fc69e80f701c217dc1c1805f0c921bb4337814f098a37e4702c97f194e25f26fcc66d0cb603842fb80a10112030406281089beb37d46e98599138137d62cc89968d0b03dc0b1816b1c0234f407f80e100d2019c1388df5037e37e47028989132a061408f86849c0b03fc6e989bf138216646e980e100d2019c2b689c30706017c130864b0dba1a1a701c9751ba625c2700c06100ce01dc03889711306242c0ce8dff8b3207ea6fcc1bf1a7a03fc070806900ce37c436e868704c137d669e80f701fe03f4070806900ce17dc4bd898f00ee374c4da8df10dba196c33680a1020e02246fa4d3d81ee03fc07e80e100d2019c2fb8df9043a25ec4f5816702c605ac0a5814d00ee271c4c789ed1ba626d42cc856d13de0e0c295805f13ce1924653834f0dda279414886a11a79340602f8d01021937f603080671b8937e607e8df902ce36a26fdcdb312a537e668b8907003a03fc4a78df701fa251c0df80f7127601dc070806700be191c37f861d0c8a1bf4333863d00c217dc0a4833b01820314083803d04e2061c0fb433b81ee24ec03485f7002a02241a7800b1246253419d80cd007d345e07f894f1bee03f44a381bf01ee24ec03b80e100be191437e866702c624f468b8d529bef17dc1bd837f129a329c4a54df5818a03026f9c0fd01ee25ec03b80ff13d603842fb892f0116028c1f489e5194e279c1bd805e9b53271c10e89429a2f031407b80e1127a24ec68b8da89be306e4090864b0ce2017c0a784c10abe15c46f84de780de01dc038895512120a040ce8de69be333545064d9983923662684cd250cc9262e4c58d09136137be09086858d0a09826f6c1cb0ad91a1634286890dda1b0c337864d029e017c260838319aa072c2b84deb9bca25ba6e9c1251ba537a61a789929bcf16640ff4de5848a270a6f1c34f13991a962c38c8e8c9f193c175868b8d161a926f0c1af00fe377c4cd81bb037a26844d7827b0b0e07f26efc195030137761bb8d71135e072c6edc5870ad935366a6805e9a5301dc03889731a52243a6ecc08b127d361630280df1bb200dc31986fd0cae361449d89231282241c066817b1ba136162fb8d85014202240604dd981c233fc6ae4dd7936209144e34dd5818a03246a989149ba7064c0c14d21824634826e8c071007a00dc320cd6d0c81373e04780a09b9b03f46e5c1c904d537260e281848d071c143414dc780ee039408380a11a4a19aa6e2c59903f9370e4ab8dc180fe06740fb4d5380fe06746a94dbf9a0a25724b4c48312d136f609581cd030936ee18689629b73071c0ab4db78bbe36d62ff86f10e0a1c0a6d9c58d0ad918be31786b09b63071c6654daf82da255a6d4c60500ce018407b8da903ed36b613d82669b5716c410a4da9833a037a6d3c61b13391ae638286b89b4b079c13b46f38dea1bca6d1c64d00bd1abe38286ae9b4309ec4af4d9f82320a326cecd6113cd366e4f3837d13dd366607e826e9b2f060c0c0801300ce330a694c0f719c932360a3821491e7075c1c585850ad9194e32986ff0c691cd64ad852b12cd07960ed81e50c3e1cd447941e58e6a0794479c99f02ce23ca410cc8d11cd07960eb81e504d61cd4410838b0ae1208630081db051e16942d784db08f210044a289dd1a5220820f2c1d70e6a076c300806901c203f408080f90ae20a3c6a084db04ce086440489d713ba0dfc0ee81e5128a257c1f4808f1ad536561c5806c9b1b06c40d9899a8c4f26fc4dc86271a5703cc695473583b61cd430d8d8d1b2935be1bf837b1add36560eb8cfb0c0a03646ca822719a2055c007804d124a1eda6cac60501b225cc4ac8929018e1c426c6c1db0c36075c07e8d8c9b2705b44c349259b26249448280c71211249606680c91249364e49389550196242a39acd9319e235dc0eb8cfb02ce239c30285f70e6a02c406c87109b2716c42d78d9301fa02626c9cd7703ae36326c8c97f01ca25326c6cd8d04dd35766ae893901c624ea6c7c97501ca25026c2c0a1011e022c4924d7783b636126adcd771ab624426c6c23904d5362e1c2834e9b1311bc6c3c47307f936160be861b02ce187c6c288ef1b12362c0c58d8711bd362e0be85f70b5a169429588fb0c46329c26284e9105536266868d878a56350c47d4d85839e060468681991af1360e2fb89bb194e26e26c0c5f7069635841a8801d007d35fe376866e9afb02844a04d7b80f201d446f4d7982c2059c4754d77831e062c4c44d7582c225c26b9c66b1adb1bb431b46238bee23ec65388f88c37187c311893f0c3603940798d6d12e5188e03c88ec8c37187c49f8d6502fa35c40db85f700be1914324861b0c46199c32c8d7312e603e467d827d00d6099c10c8d6b07c211bc4d583e5090626a26b9cd65014208641338271021935c62fb837d070235be4d38ca7134935b623c89aa9ad7017c69380a89acb02240478d649ad317dc1f083e908de26aa340c70f0d01359e03c80751a86237a6b2ccf112b1358e034826e9ac317dc653834b06c2246a6afc07b00f223a26aec0e501d625526adc189121935662d885a501f233ec119826e9aaf269c26289f89aab1bfc31f4c858bee25644b384c5194e2592373c5a30bfe32143734ce78b46339c3634d53805a) (ReplayFast.packedGroup 6 0x26521d0c06900ce17dc2d885ad0b4a35c46b789af135615c408082371342382413a833f133a269c6ee8ca709c9000e12e806100ce059c001895d02d607f42cc896c800703840b380771b9e196c36e864b0ce2000c0b187fc800703846e7865b0dba195c37e863d0742249c03b806100ce058c0b581f703fa061c001855f038224a42c389c11ba6265a001c067023e000c0c28911132b032401e455f8c96038402f867100d2019c0a784c10ae2157c494c9c31ba62662493c0e11b9e196c36e86710c9601dc0348067024206e402f814f098215c46f8855f048a04044f743a180ee038403080670742373c32d86dd0c9619c40b3816302d61ff46ef81fd1b8226244cb81210372161c02f814f0abe26623fec0e100d2019c4c581210372017c0a78d35098215c44e9464d80ce377c6e0899513120404122898e87430974033816702c60e8219dc10506750e866e1895c8677181406c825d80ce17dc07e80ff01ee0cec326825d074234a44d089ab12e638446f9899b1b2e06140c38013018203143fe8275133a37e46ef86dd121e190c01e47fd9b8e376449443a181ee03f403480670bee18043018dbd13ea249c1bd838306fe33546c185710ada241c26d89fd12fa27944fc858d069635846a1835b051a06a44e583a113e209d40c583190ff9381e6a189ba924f36f407b80fd01c2381c4da897500ee3874493805e9c3b36f40348067038606d44e18e159b6626c2493c0f71b7a25d403b89269c0f38544fa825d0c9a03f4070806900ce17dc70380c100260054044834f0142196c36e864b0d46017c0dd81bd02b2279c4f784c109b634fc4f24e1581ee01dc6af80711c2a25da703c0f71c3a381c07e8e1d1c3e0384493805e9c3f06ec0d889c69c3b03f4070806900ce387470a892700be06ec0de8db313dd249e12e864d01ee0384324864b0dda1b7432c80a1011637e44934e1581ee01a403380771216350c70a897e9c3b03dc302803901bd27d66de825d0c9a03dc07f80fd01c227ac4c089bf00ee06ec4fa805f0c921bb432c80a1011624d24facdbd01fe26fc03480670bee386c5018ca7069e27ec00a829b070203044fa8a0d018a008c1868d430ada247c2c68dd10316273a70dc06900ce0de41be89fb141a25c626d857084bb097407f8219067626ac70689951b7a26fc03480670bee05c40ab8a0b002e241c1a78a0d0a56280a12ec33b01ee03f407080670bee25c469489a112e635bc7088df31336365c0c28187002604940608987018a097437f863f007a243c6ef8e1982da267212ec6470cd2017c12e81069be70cec6b7864d01fa268469480e100d2019c0dd805f0c921bb43508df3134e14ac4d785710ada130469f89a5099a26b40b9858d1339384600f89289bf7008c18c80369be70cec6b7864d00d217dc653834f134a0a4414d83e905ce0c344d14d6f8bee35ba4b8c06900ce17dc6de897106f60e0c1bf8cd51b0615c42b684db120e27e44fe834b069e35841ad858d002a00744f889cb01820c640c580c51ba125c66de864d01fa37ec35086a30dda1b74324865b12e238444da8df3037a27bc0b8890713d938464b88dfb0d421bb43248dbd01ee0384708897500ee05c44e0890700be385e0e189c29c2337ec35086ed0c9203dc070806900ce06ec02f80771abe25dc7088e158a5636cc4c249719bf61a843768649043203dc07e80e11c1a384c4c78971037601dc02f4e139b7a38344c44dfb9bf6384268cc06900ce17dc4f38ca7069e279400b829107d234640af4e119b7a086407b80fd01c201a403385f702ae004c00b80c1069e03144bf89e7137601dc0dd805f0c8a1bf43338e0f84b6041a6fdcdbd043219340338dfb0a5638344c4817102ba270426084d51a7e26e2706c067199537ee10c864d00ce055c0ae8123098234fc6fd89ff133213540b88a0e9bf7136c483899102e227f2342c16d02e6265a326c33b01ee03fc07e80e1127e24ec4a3894f1b7a01dc6fb89410376017c32486ed0d42193410c8dfb129a14ac4a9890712a21a140b989429bf701a403385f7194e0d3c4a5801705220a6c0af8949098234f618682e89a2f13040ac464d81fe253c6fb80fd128e0cec49f8dbd128206ec07b893b00ee038402f864b0dba1a1c326894304ea0982326c0ff129e37dc07e8947067624fc6de8941037603dc49d807701c2017c32686c30dbe192c36e868700d2019c68b893d024605642608dfb01c20184033856104c215cc13881fc9a2f03fc4a78df701fa251c19d893f1b7a25040dd80f7127601dc070805f0c961b74343806900c2019c2fb8603026a05c44a8890712a614ac130894d04e20d2c1a781f7002a06ac02580c0920f01a403384cf0ae11a1619d893f1b7a250403480670bee36c46dc815d127a005c0b8834f12a22534267852b12a50cee07b80ff01fa03842fb86851276251c4a78077037e37dc69e8d1700be241c3228647003a1bf437f863d0c3a058c49e8dd31282048419d80c1018a05ec01e4d3d8d0a059c4a1468581ee1a1469e8e0780ee357c4bb4d3d8d0a34f407b80ff01c201a4033816702c625dc4c58df10dba37e26fac38319a91a1607e816b0d0a37d46fecdfd13d937d603380610d0a07f407b816302d6380469e80ff01c201a46fa8df10dba381c07b8df91c17260c2c389849c1317dc4224e0781ee))) (q (q (ReplayFast.packedGroup 6 0x19e6034827513de19e41be83811b3919e613a825d12c2000c070864d80be05b4324898f0dda38344a386590432373a0f4c10504ba000c6de80e100ce180430185730cf2187c2ce828d0d0a19340c381a70352048c6a1815902ae135410c891900be07a432482750dda258448a89469233352c4ff8379140d193612e816d123200744ab818b13d225844a3864d019237424f4c2751011255e302810504ba00e406d80031b7a256c4da80c904ea1f1248cc105000636f412e8919131e255c12289889233000c6de8067024605640ab84d50a1a08640a3801b006200b448c891b061a361233cc1050006241c4f481010cf127d6322805e93d327a4001890704ba05cc4b6824513d927c66a189e693d3000c4838dbd02e627024d6c17314091a1670f81b5136919e6001825d0d0a19e470682270205265e03c858d12ed26564e884cd1395263603480671b65262e2fb837b06fe279c65389e492d325a40e081c3134125a64d781bf13dd252e6988a0290bf09d442f492392b2059c4ae48f39ba6058c4ab4843884e11821d0c9a3121e008c064803e8677131469e40038006019c49f833b12820614092816312790cee001893f0676254c0b3816b12860e844a8433b800624fc421894f1bee347c19d825d127201a42fb8ca7069e252c148829b098a2524011830d05d21a7c37f861d001602344914843800609740808947127224fc0b38163128624f46e9824512810e8603480671bb50cee033811f024206144a040038b621694001833b0742210c12c823711e5249e2fb837d07023812479c21d037e0974070806902ce058c0b588f30ffa257c4ae895712da374c6f38def12b523ce0b1816711e625dc1228e0291e7058c0b3821d00ce09144c588f3050220d2479c9b31ba62632421c33b0006210c4bd816702d627544e3828111e5210e0338003130e210c19d8d5904ba2554070806100ce059c0b1816b12f225dc7018dad04f6249a1d0c00304ba019c1d0898712d225846ac8954930f03ec080897a92d30e84138833b0006038403080671086059c0b1816b11e6356413389771c06249e10c81fd1c0206e470583831a3a017a48ac6591b9d23ce6fe89c68dd31c1437485a2908727ac6ac8980874309c419d80030b62169412c82370742210c030806702ce05ac4e78dc51415210e07d806100ce059c0b589771b8a260a3fec96b01f625521d0c21d04b2097422e8103074209743fe83e512d11ff622e85a50b5e210424183fa8743096412e845d0206382405881110f790cee001825d00d2019c2fb85b10b4a25644b98d5901f608dc4d089ab067618dc21389a7069e005c0c283a08c6f096c704461b8bee217a19dc00312e6019c6ac89a104ba256419d83a1848a266a19dc00312e603ec4d5806704ba256403485f7030a005c092834f130e269c213885f133e0a0470c400386760e84001861b0c6e08646d6899e8c6f186c19d83a1000604044d58d6f1aca09744ac807701c201a40338dcf1b8e196c06486dd121e192c6ef805f133606f46d989ae8c370e8419d8003020a26746a0861b11e605260b989ac8007040403b825d01c201a42fb80030c6e1ff4335866d0dda1b7431086590c96210c0b3814b029225744e7808f00be002c1bd82911bc5210e03b80e100d2000400e80a302ce052c4e7805f07d20dec6b089cc8ffb038403b810c8c6f000c10c81011b5a277431b8163131918de12e895f00ee03840348dd31baa26cc0838cf7037219b402f86dd06f60dfc3218d8113b1000e12e81670c6e25744af827b000518de070816700ee023c6e78dc70cb6031406486dd0006192c33881630ffa09ec48a8d5313190e8619d807704ba03841d0863702ce210c4b089c7011e373c6e38657018a032437e864d122e18cc01b8d530042263a421c3a10c6e059c19d810500ce18040b1816b10860604493808f1b8e03140648003051a09144888d531311249e12e806700c225746ff896c908718dc1d0816302ce16c42d282370676097403480670bee16b4421895d12ae374c4ad800303e215b44b787350a56329c64284e91091210e0708077037e058c082806900ce17dc300808f1b9e371c32d86dd0006192c14681f100be15b412280b11252157442143a1874218de4d08637121e09744ac8067048a266c0c28ddf024a364c4ce463784ba256419d807701c2019c06481070cda091436e899b0c8606040c3855f803a00f21d0c10504ba181406c821d0c6d0cee138833b0432099c1d0821d0abe18de326863700c2006c00e8023122e249c4f1463784ba258403b80e1006e18dc376866b13291936082825d02060c1c32689e3062e11cc4f4464d84ba25840478105020601dc070864d0146195c37e8667132b0424497c0c7125d249e1b5804e8c9b01a41f0847313d20f9c32689e48abf097410c8267043a25840478105020601dc0708069018a042433586ed0c6e19642af80a3060e0f8423989e907ce0c5c4f289e30c9b0a6417e455f8c0a041412e80db0432099c10e89610206117403b80370042059c3268da8874309c419d821904ce096c4d0433b84e201dc12e80e100c2019c19d800312b2373c32b865b0dfa1b7431e864b0742017c2af8987004205c40b689ad133a267c0fb8de1030e2654487455f84ba2564138807700c2019c0ee899d1aa607dc4878187003a) (ReplayFast.packedGroup 6 0x36f4230868700ce01a4056897902fa06f40f48d1513651186343800303d202b449a81031b7a038402f84611a2a05f44c689890bee329c29589d8931b02b44eb4989800636f44d9446181c217dc230824513ca27bc653821e88c3192c36e86c108c125f666b898488c311844df4103815a000c6de810301f203ec32782450ab925464a784271299040e056800300d2019c2fb8103020225e44a8897d1306329c4b88987848a366a4c1c101015a000c6de894492fb36f44dc8971126125e64bc81bb037a27944b889ee92f336f44da89b912e2255a4a8c0e100be040c05889490c8a1bf4333810101c20914084897a9293192437686590c8a1bf43338101000636f44da898312e925164dc824513c924c66c1837d138524be4be80c7126109a60018dbd01c2017c32486ed0cb2191437e8667015a07a403389b5137225044c68d531b9e262410c817102ba13544e04103815a07a412e80031b7a03842ae8935020625140be81bd00be191432486fd0dda199c32c892f1292253c1348980929324bc0018dbd015a157412e8103128a05f40de81e9126a03842fb84271292329c67c897e929302b40708cf912f924be49780ad0bee109c4a48ca712fe031c4994949884e01a44be89f9019235824a2c1e9000609740818d15015a01a4033897113ad24d603480670bee36cc6fa89fb1c36263a497c981018e24d23fec5f719a5193e2fb89e513d6329c21389e68abb360c21389be815b09740018dbd01c21a1c3fe80ad12de256c4fe81bd00bd02b605689510d0e000c6de80f9136a27bc2ae821f8a56279a056c0ad12a21ff4343825d000636f4070864f043e017c4a282e10bee16942d78401020633dc0be421f92a207a400180e10c8e1bfc33180b7011e087c4a3464f815a25443fe8687000636f407080b50c9e017c4978945820226d40de89ee925f000c6de825d01c201a42fb810302fa06f44a089bf07d2109c05189bb0cb60d3c36e829105361a8c173830d136d193e4a880e10c8a1bf4333864f0212261a327c6490dda196432286fd0cce07a4001825d01c2040c68a89790c9e09a608382691b9d193e3fe800300d2019c2fb894f084e25341a7894b053625222aec0031b7a1ff407089510d0e27bc4da81bd00be01a403385f7069e252c14d89e2815b254434380031b7a02c4056892f020a03e43278947136a27bc0de855c925f24bc0808687125e05f417080031b7a17dc2d285af0802251467bc1bd141725044df83e91181251649781e9000634543fe80e100be19243768659128a028c1f489dc925f2544497897a93fb1ff4343800304ba01a403385f713da0d3c4a5829b12c5259e1a8834a92a3000c6de87fd01c21a1c4ab805f0c961b7436086490dda196432286fd0cce25444f689fd1376259c4ba8a0b1305335642189be9417000c6de80c7125527f63438951048a27b60018dbd04ba27a639a896e930709740018dbd12b603844c1498d800636f44ba825d12b6038448880c9130725047078dce92cf038407d8941137e0fa4213846492af06ec70b49518ffa1a1c0018dbd01c201a403385f706960d3c1ad8951138626dc0e1894b00bd25463fe825d0006038403381bb00be252c12289629297192437686a10522005c1868d1705d1241e10c81568ffb1a1c0018dbd04ba0e044b789c302fa1b9e12289ee8d0f26340f4464f930e27ac07c89808c9b34544ee421f9a2a25120f4c00304ba0384034806703d2257410f89c70202187c4a189cf0ae2241c4b8808f098227444e5831306fe0fa40518c9f05d5087e0018dbd03d226c412e824512b907a600180e100d2019c2fb81e9043e15c448384c109b619340da864f01f61a1c02f86490dda1a8437381731416254469f83e9140a0bb4148834e8dcf05cc4fe4687800636f412e868712ca09144dc4687800636f412e837f0ffa19e612289be8c9f087c001890703d205cc4c1464d843e000c03480670ae2136c260890703d236f407089870c9a25d44c1897d130206c4189837f1276017c1f4864e8c9b07a44c3821f000601a4033857109b613044838dbd01c203e44a3868513da27944f5831307d20dfc31482ea843f07a412e80031b7a187c342864d03d2255c33c837d043d19e60018dbd0c3e1a14070805f0c961b74343867904c20864373816d1c251b9e12e8003048a38346d74679800636f430f868503d2097433c8deb04ba000c0f4861f1b7a1a1433c80e100d217dc4f4852b043e017c32486ed0d4209143fe8967194e0d3c49c896505220a6c1f48dbb05cd087e2fb89270706252a10dc21f04361b9a4f4c0e112ea256c69780fb00be25044df86490c96023c37686dd0cb21b044218d8307d2096c054494b870203ec4a5498f994e280a33ccdbd0c9b261c4b089ef136a27ac4a3808f0abb14ac070898b00be192437686a10bee279c68c8ca7043227941f48d6a83d319e40f381e9000601a4033856d0c3e19e46de868504ba19342ae8dea92af000c6de825d1bd51576001806900ce17dc0b6855d02ae384c00b81230a5637a22aec0e10aba017c32586dd0d0e0864130464d84ba000c070896113de157432646798c020414001806900ce07a42b6861f051a19e448ac1df10cd19e60018dbd00d2019c0f4856d0c3e1a143008105051a0974302860310ce09d433c89610072032406d81a90f65)) (q (ReplayFast.packedGroup 6 0x193e33780ed0c9d19be03886e68c9f28340de85f7194e27ec1c0805f0c8a1bf431e866f139e350c1c2864f123d19be2fb8ca7141a27ec1c081bd00be1924376866f118228340de89fb13560484262814f043a253a343c0430cf226fc6de89ab0d32000c0e286268cf3010c343807700f201c44c089cf123e34144f58679126b07146ef46878166010c501868713d624d4326c9ab0c9a187a49ac04312271a6400181c912f209aa343c0430d0e36f433c46878166010c50686870a5626fa343c043135602cc506837d01da070c02f86870d33059c4e746878c8e1bfc30e86450dfa18f402181c51bbe06040c2891f030e047c00e833b930600f419c80af815e002a021c0b300062544021833b048a1a64038868703a6189c30f4699808602cc4a8833b048a15740de8df501de17dc02f86450dfa18f4489861f138e1a64343464f8316193a489c9510676230600181c70c4d1a660c583850c9f259c4c143a180ca07f219dc04312a20e84122833b00e21a1c0e48912867702cc4a88043074209142ae85f700d60d3c14d8291035e329c6fa80ef00be192437686a1067607244a48935098a25f219dc0b30aba193c4d0833b13c50e864a880030742189c48943a1808602cc34c855d037a17dc4a88ca71bea03bc001805f0c8a192437e86ed0c7a252c4a48d4319120e141a5834f06a20a4403688c1010a13141d0897292fb369c4cf494b92a2000c3134699848a010a313c3850573021c03640438166000c02182b91b7a26d40e9826f04d6187c10c82711a0a25044ba808f0162371a15cc0430572189c0e781c51342198e0b389c68c4f0ae44a885f7130d15760be89ee8573010c2fb8951194e02cc6fa80ef1386266c4da81c10aba262c6a482b88abb010c4da81c90d7d0ae632c800304de08643138940808725440598df501de17dc301894b00d606bc1a5834f06a2005c00882910536010c6de81c70aba26dc4d88023061a01e4331805f007219140d486fd0c7a1a6402082b91ab612740a3404392a217dc4a5806b069e005c0d7897d038a060c02189139a8624ba021c187016625446fa80ef1a86017c32286fd0c7a17dc1a583510162010c48781671225262666e89ae92fb25f40388662929725440598df501de17dc4c589891b7a15744ab805f19120e144db894b069d262e001806f103d26262fb895112fa261e0c280171b15260e00e804092fb02cc6fa80ef04b225a402f86450dfa18f42fb89510162198c1c2801d12ce00fa4a8c42712a225f44f381d3039211824bec42712fa254421381c5139a36f41d3426980ee01e4134897e92fb09144dd49518166109c503897d137606f46fa80ef12a2017c03b807912fe2734682824513cd2546213897d137603bc00186490dda196412289e704de08644a8497d884e25f24a8cdcf12a125f66de8185134e04940b18992843f0e4410f856c92f309ec4ee4949934a25160b389ca926b0dfc6a488c0925f01e4038891291831a84174830d1346059c4e446bf9362059c4cd4461939a0e9e0b389a684d334144e6421f8bee0e9a05ac60303020614036812504d102ce05880b50166087c0eb846113d5087e4a7800308c227ac137826b043209c46e3898119f62772059c0b10166087c35f81af0396075c0e88687136a262c4e38071003a062c6a6803c8d7f0e2c00185f70ada1afc1d3c3a706951afe1c5856d0b0a163421389ad139911960c481e488c3000c3018245137e07440c08185024a0e2c23043a7874e01b210fc4270006180c122821f0aba07440c08185024a09744fc838708c315b4036858d04d302040d6425d83a2061400b85f707220d3a10fc245084e02c405980030bee0b841bf821f010a0e2c08189bb0cc60d2c038801d00da0d4401f81af1a99087e1bf82e1084e17dc1c58103137625d4331834b00ee00741a88d4f035e06d470a4103871616b42d28dbd03a202b62b685710b0a1392001c06700d20974056807900e2000c4ae89091a8636cc4f6400388ca019c0348003015a01e410f826900e2358408180f908c111960348003043e24bc08180fb1b7a17dc4dc8941137e119446083e5137a0c9443f82fd06060a6426a89b706322702232c003015a36f408180fb137e2504047892f00b603841f084650d7e1bb432c80a284d315b44b8858d1395087e08180fb01f202b403880031b7a09a44978935048a087a48bca0d07d2254a10fc9ef122e350c10f49358b5e169417084010bee282a497c10301f603e40568071000636f433182450d0d1b9e6a1891e8d0f27ac48b842713e1198e4df8911084e381a134c10301f202b403c80031b7a01a4033856d0b1a375a0f4c58d1361040e056807700e2242c6a1897f000636f44ba81030a562612081c0ad00ee01a403389970ad902b6001825d00d2019c2fb80ad02062594653897113d9040e05681e9000636f4070806900ce040c07c80fb12f224d402f864b0dba1b044a289710bee2514653826908c32624373426999aa360a081c103015a000c070806900ce17dc230810112f21a1c1348983194e24bc4a486630dfe191c4c3805e929302dc0478245128d24be0338069000602b408089791b7a0384498894900bd09a606282690d0e02b423081010bee25f44978ca71313091410f42698d0e019c0348003015a118408089791b7a24c413444618006) (ReplayFast.packedGroup 6 0x192c02f807700e225d467289109243265c2fb80030186022450689d71bea196c36e864b1242017a484c6270bee000c484846f05c224c2484c64f12d2189c02180030bee265c4a28333069e0054148829b1986258c4b78c85061a0e0417486a10dda192402f80711a8624224a2c5a50c9e16b417084e912d2189c00185b10b5e24644a2891b046e10040e289b3135614ac6ab8a0313b225324d5c5f70006030c044899712a6245c4d7821d1ad6248603b80711241251600186e71215246e30289aa9217010c4f44627800601ac4db8dbd0c4e242c4a2462780d6193c6de87350bee000c061801302b2022467f80c50b6216b42d282e109be36e410c82310c4e01940358599191e07f413889dd13c614ac48d49e392a6371c4c249dd9282371c4ba47358086000c4b786270e6926de021838900d6000c2fb89b7128a27740618013030a242e485852b0c4e0e1c4fc49dd870e25924dbc06b0006189c4db49d987d2230a4dbc9970c9e25a403580030bee16c42d288f3018608dc0098089030a272403b807113662484295897f19ca24724d9c5a50b5a0b8427489b7136523ce021896f12b223cc39a49c986ee272402f86490dda19644eb852b134e26f44a649d792a626f44d749c986ee266c4a0821d00be349c6be49c781e2254c4a689c18a5625024dec21d014124864c28ce5124126de4e184c5133526ce4cd8941043a21224d6c3e9014526ae67f806d00fe020c06f49a98d3a18ca327c38b0c9d268e02180030bee25844da8d3b0185265e07880f5129d26560eb8d948087010c2fb87909327059c6b84637939a0dec4e7461b8c6e186a4c8c9c31b7a33ca4c7cd3513a526361c5856c93170f842374989864e135418149878bee34ca4b8c9cf07d2250a3dfc9690f7e33624b3cd8d037226724a2c38b070e27fa485c3871371232610e88448dcf021c0f946a98dfe1aa20f9c1c500d907a60f9806c815f131446440438006010c05781e900de01dc03c894912160724337c38900d907a602180030c0219bc37381e903a609ac137822708f20a3a0f4c6e70cde36f44a281e9015e17dc4f289c7194e1a643428d9b12cd1b9e337800303d2021c486466f8bee010c00181e908de0f8405586e70ab225c44c387bf08f235746a08da70cde059c69a466f80be1924376865902ce19bc4a1498792e2260e00185b10b4a0724135826f12fb09ec11949718dce15644a280af0bee27944b88ca71b351b9e0f480af0aba1b9c4bdc55d03ae15b40018979875a01b2373c0af03d217dc001864f128a27944e38ca70dce36344f3833f12cd25c64b48967808617dc00181e908de0f840578947011e03ac4a8c05f1a4e028a4a5c05f0c8a192437e86ed0c661a8401b800505cd02b617080ac929311e44bd40ad8b5a1694056494585c2010c00181e90bee11bc498c5a50b5e361a494c1c90c4d247e2fb834e923725fc6e3894c8f7f06dc0e0899c815f010c057807700f201c448582450f7d24360e3806c921711e44bb47bf88f225d449a890a815f0914057421f83aa087a34cc1d512e119e623c828c8cdf023c051464d82ce0cee0b5899484c303b4326425d862211cc50041e98712010a057c0ed008617dc0578ca7071e0d3c00b81e904c236f412e8185038a25241c0898884c317dc1c7834f0536000c1a5833304b202ac30286011b0626dc1c0830d1386350c10f8479073e244406d81cb12ea0a3406489b104ea1efa0f4c5f700060e3c23783e1069e0a6c1488017194e09640f48dbd04ba06144b481c500be192437686a11312252417382ed061a13144d141e98bee000c1c7834f05220ccc6c182610d421bb4324805f035e087c4ab40af8086000c0f4866f015e0e0448c837d126236f46b88167139a071448640af8cde070c0768043000617dc02f86490dda1a8432c80af1b7a26ec19d89b90726246c4a0433b9b7a0a5c1c48261800617dc23783e105ce0c4434c40b584e20982057c66f038603b40218679015e0cec02180ed0386017c32486ed0cb202d400185f7134a0e4c49f891b88de023c489c3e1014502d60e1805f0c921bb432c8259000617dc05a806b08de0f840b38da9014e250a05ac003128a0e4c05a433b838603b4230805f0c921bb435080030bee0a5c19d899d122601ac23783e105ce0c4423989a8922706140928d9286770a5c02f86490dda1a8400185f7122502be02f8043000607146e98935030206140c3811f015e243419d89f8921b0e4c15c433b8c8e1bfc30e86450dfa18f44c8891b00420cea057c05f0c8e1bfc30e86450dfa18f4486802102c6269c4878297015d243632386ff0c3a191437e863d1326243414b801d015f02bc01e4679838603b402f86490dda1a8400185f71376266c48f89b9072619e44a0491f800617dc14b8913898a0bb41f08687871211ba337c04303d2270c6de89af0cde337233cc46f011e08741f08d6a8cdf270c6de89af02c624a20f4c0ed072e19bc6de81d512e215b44dc86790d0e1a84376864900be06d40f4466f80060e5c33786e70d7d19e633c8103137119e617083790cf123060da81bf13391b9e0e880b48d0f17dc001839708de0f84343829705da0b9c26083110ae2074434cc47313791a1e1708679820626ea337c3970c9f072c6d9464d811e02ce10e8d6a808702cc02186790d0e193c4f589130c99)))) (q (q (q (ReplayFast.packedGroup 6 0x2941d3800303a609bc113826b1b7a1804322804319fe195c30f828f022a265232bc5f70086000c061808919fe0314052826f043209ac1388d0513ba06f4327817c8087010c485895b0362193c4ae4645814a0e9c00181d304de089c13585f70c02191467f80c3011205dc147811500da0ddc02f80a50006074c13782190c921bb432c80a1014a000c0e98d2282ef17dc00180c30112004c67f80c5014a074c682891b00ca0ddc681805f02ee24ea322c0a5074e000c31bc1d304de089c021895e874f02942d885a5074e1184484855d9b9a25f46cc446180f201dc05280431b7e25521d3c0a5000617dc2d885a5074e06bc135826f04e208642308cff0186356411980c50026022413d818512ce2772230c0a5000606bc135804312b206cc6d0895c874f029400185f70292030c0098d39074e02b4052846102fa264c3264461874e0ddc0a4800319fe02940eb8460874f02b4052814904ba073c0eb864d02fa1afc29583a684bb17dc00180c3011233fc06280a504d609bc6ac82710432017c32286490dfa1bb43338659020e028449d41498ce202b64c180a58086000c2fb80ad12c2030c00a8657008602b44a389610bee000c0618089002602944848149134236f44da86270a5615740ea825d067603cc072894913d50cee0bb805e84bb0ddc1bc869913c905de32486ed0cb2241c0504149814a198c056c0a5000617dc0568ca702ee36f4313821f0292265c1c7892c829317dc6538043000609740a4896484bb17dc00181490086000c2fb895d127225bc03c838100be192437686a1070a247c148829b12c60c3417383e107d211bc4b54177814a02b42fb80030ce2052606180151b1502b605681491b7a271c05681491b7a242c2fb80030186022400a8013014a2424326895704ba18040bb87fd13f22534499801f0676017c6fa8a0308f20a3449382750ea90cee32286490dfa1bb43198659006e028c050830707c2086419d4177815a05246de890b0bee000c0618089002a004c05289090c9a255c12e860102ee017c1bd837d067e283423c828d10be26120bbcdbd0cf2191432486fd0dda18cc32c81770a5626e44958d7d003e086401b80a3060e0f8419dc15700d60bf20bbc6490dda196432286fd0c6624dc4ff801f006e028c0b9830707c2283c26a830082930cec052825d02920e9c4c34149815a25a4052825d0ce224242fb80030186004c04481490c6e05dc32d898f06fa264232dcd97030e17dc00180c3011233fc062890900be191432486fd0dda18f432c865b02ce384401e890f0332364a32dc943137a267231bc5f70006030c044801519fe031448889451241097605680a50c6e36f44858909138e242c4ab82e11232196c39a8933003e017c32286fd0c66097401b47358bee000c061808912ae19e402f86490dda19641c4891308dd1a1613a81068cb7242c2fb80030186022417089190cb6017c32486ed0cb219e4342852b122e028a342c9ad137d19e64e089528cb7253450183e912a119364e689b10a56274a31bc2e10c6e265c1c4892c8c6f029405689690ce217dc00180c30112004c2d2890905c216bc0a48d89015a25a40528671121217dc00180c3002602240a482e11232017c32486ed0cb223cc05680a512d219c42fb80030186022448482e11232059c6d4894312e235aa0a4c06b030a2722056c04300060e2c056814903aa1a644b2846119fd05260a4833b81e2039c4cb847912750526052838b0ce2000c48485f701860224460814908de0f8419d893f134e028c32d86dd0c9618dc02f433b871617dc00180a5015a19c406180150676159c0b389cb07520bfa19dc0ad02ce0cea31bc5b10b4a08dc0528601067e19e430d433b814a0cea0a4c0a5071602b433880030bee030c00a8637133a269432684cd029118de052838b015a19c400189090bee030c04480151182059c31b464d8b4a16bc17f8305064a0fea31bc0a5139636a44a186371ad619341f0830488c301b43028460815b0e2c00186050d0a33fc05681d500da1186042808101bd02b61c582e10d0a24b40528909015a074439a8460925b000c2fb85a50b5e03c40738997127611bc491c47507f92426001807700f234dc4974735852e0de446085f70006030c044805f0c8e192437f86ed0c3a196435f873511e724fc6b480a28e6b17dc00180c301120484005801f02ce24b2342c38b014a010c4ae868503aa15c4267817312d91a1605286718086248a313ce1f0d0a26c2052c043000617dc32780a512c2157406180150c4e14ac32bcd8b13cd189e05289a3038a26d2052c64f0006189c0528dbd038e246c39a40a58c4e010c00185f712120294653834f12ca005406140a59212193c4b48627000617dc2d885a511e633fc061891b046e031400a8089038a24c423783e1128a250429589a713f22534499812107de087400f8a01014a195c32d86fd0dba1944338809d029e0f3c26084c313e60bfc1918a04928326ec4a080f1122125162fb800308de254c49b89c3135e27fc078821d003e04841f789d71412195c32d86fd0dba1944338809d029e0f3c260816b13ee0bfc1918a0e926307142fb8003018602244cb89211222360c4d3894d02420874050817b0cb61fec36e81ed0ce2212c2ad814e922317dc00180c301120df4295899b12820874050865b0dba) (ReplayFast.packedGroup 6 0xcc411a48e5854a0a8c2dc48e3853e0b5a46fc38705fd2376141860c91b709ec0e488c09193081410848c1810e371242fc32305fd1906320803e8d1b1a3413b4845998a33d241ac1cb03ed20860e5858703f51ff6033811c8f7f19b4084459b8b36164c30647bb8a9a183239ac4570c191c3e0fb81fd0a9e06aa386c1c902020452381c1010e051c2e01882d68e13042401f87079aaa19a2382c29f05b51c0e0eb8c948e03317c1c18c5a8bff35b432a8d250bfe00da37fc45707b11bf61c382fc8deb083c2dc45958b2a163c30646ed80c6018413546eb83461832372c01705b11b7e09381468dbb0f3c04e46db8146342405b46d781f20472369c1d704d51b36040836b00a117fe04e8405014509e62ff869504f10a7e14f829d0b711b2e01681a306e601422fac60f0be908d62f68522845f08bc2d5823484c306fc13046c586f634fa361c0e50145128e2de84a2894b16f425245df8b76177a2f1c5bb0bc50f462df83d0894f16f4253449f8b7a127a250c5bd09411b0637a86ca8cb71c1432d46218dda188235ac6ed0d69195637686548d2f1bf44fa46958d2e1a5233ac6970ce91ac636286b08d5b1b1435646a78d8a1a9a35fc6e50db51aae37286d68d431b94355469b8dca1b32344c70f0da519e636186de8ce31b74360466d8dba19b230ec6ff0c39198e37f869a8bff1c342ff46618e1617fa32dc7030bfd196638085fe8caf1c242ff46258e0e17fa2d1c6eb0b45002e312800a8c431884005461d8c3a002a326c08f1a1d188e1c38988886f17dc21b44398bee10e221ac5f70869009e19980268007000c311464b8b9a32d2324c2a1192d191e00188fe8c8b000c47e463f800623e231ec00311ed186e00188ec8abb000c47545298006238a293c00311bd10ae001890088530dbc24244258c3231ea19fc0ed043a373a12ec085075d086e3618688804f017c2d885a50aba2714052805f039209ec13581011a0a357410d8dd3126a337c0c3800311ce23a441088eb11be023c01380c900e600f405b863d04871bf4330421b8006090a052c00311c9017e10d80a50006097447d88f501ee33fc0628ce5000623c44728d7b11be238c0da80f1004a0cfc01e863f0dfe191c02f837b08f223fa19fc003030e062c6cb88ee84bb000c47a800311f6086c12e8dbd0c4e029400188f11abe239447480f104ea238c045833f01fe23fc1bd8d00867f000c47285f719fe0314083866b0cda1bb436e86590c96028c02f83e106ee0dec23788fe84bb000c47a800311f616c42d282370c02086c146861b067e230400188ed11e2357c472821d01e2017c32486ed0cb2238c04580a08437086c6de825c84e703fc08a421b814a17dc10d80f70186004c6e4825d800623ec121c8ef0a56193c481421b874e02942d885a5046e000c2fb88ed11f623a447281bf01ce0874327890306fa14ac4778d971ba624d40c388eb11be01cc0138041067a2112052c0a5033102be0918146814b000c47a80a51b7a02ba052c0a50333000c47340a5814a0e9a0c0c57509862352052c0a508f20972052c0a50b621694300828d0302269c4e6897f04ea08dc338894c830319140338601014a0a3432b865b08ba19340c086630332086c4b98d7512ed086e2d885a5046e186c212842904e609d421585290a4e19e446d893f106a090c10d467982c220d410e893c885726bc0b0899884e716c42d282370c3610a44ce88dd1b5220d4139842b0c3602c43de804b107119362d885a5046e1804146864d0cf209144ba467984ea19e46f2852b133619c610e88348cb70294338865b139d191600188fb014a195c31b86710c8a1a6600188e88c8b230400188ed043e01ec1be80030bee0e2423783e10c8919c630080a5051a000c2fb88e91042217a331c6031a16060232dc5f7084e1e4232bc0a5015e07440c281250c6e000c6bc88ec8c8b09844724637800623c2230c64b00bd029600188e7014a0e9e00188f4814b0294134c00311f502963278969014a18142d885a5046e097407d80af1ba624d406d80030bee23b4472890311d223ac46f821d06fa009c06480731a9e0cf43dd425d8b62169411b80030bee23b447288211191087e0018902815f000c12288ee814b02940e280af02ef021c0a4c38700d902be05281c50c9e02bc08ac0870cdd02be2d285ad09d2000c2fb88ed120623e441080ae8083353402040a58006193c4f48043048a23d2021c8ef00070294021800303a609bc056c2271389010e05280030bee010c0a480c3002a0d3c035838f04d609bc6ac827104320452021c0a5000617dc0a480c3002634e40a48003015a02940bb817d0c9a010c6728d0d03ca087c295818b1239087e05686be8087010c6c7852b1b2105de052800304b215640eb826b04de35641388219022a0e5c4bd41158bee000c061808919fe031402181151b8e03cc4c04115927603a44a74043814a000c021825d022a05dc10f861e82ef0294021825d022a000c0e9826f043209ac1388dbd0bee34141348cff018605dc48d80c501120e444ee81bd02f909a60018043014a097431b811484bb029400184611252242208ac043000617dc0568149018600541a7806b06ee0e443df825c8087029400185f7074e36f40e9826b04de09c410c804304d2118467f80c3121203140448d050c9e2774295817c8087)) (q (ReplayFast.packedGroup 6 0x1d26b0c5f70182005405f8069069e03f402f49b98c2226e2217c0ff085d35761cb81d100d9356e1c983ef0641356620d85f29aaf0ee44af496589e204dc2a389649a9f071c0ae4d4d844a056a6a5c12302b5263e2bd898f0bc53526040805293f704844fd4d4384a21fb23ecc43d0fb12dbe15a84a4914f14dc29d8539114d1f6622284430fb12b5638d871708161c9a4d9cad513662dba6a0c45107b134fe3bb84410e3534f63ca876f056a1dea69dc5d70baa0c0269bc55b111934d62ea849109bd34ce28384f5111534c62848507110934be22483b9086d34b624c80189a530a6437e4a0d899a2832658c12b1961349e2598031028e066c66b4d2381d621143264d1f83ee153c0fe4d1d88aa15a630a8c0e8acf159c03585689a33151424f49f78b86122c4fb85de9a1f15146414d0b88b6037a669c0cd19a5342610282149a0710f41da83d08e1300943844cff895e1492315c62b0bc533de072807b12a133d613d826c99e70db42ca4ce5879216e256ac0cd018e2b5266ec5510d6d33662d485b7046d335e240847b0c1926b607989ac99ab059c5f14cd3831e00f265ac0cd19691876090861c996b01cc01f4709819a1c2264fc4b70b660f7264bc6f70bc5325623d85948d4f05ec634431d8d4e0c72642c5c50bc1317e1878315151d315662a8c3d063630fa62ac3170632315262dc30d06260c446224a95953a0c2454a4c0f8a9e1832603c0e5021900a6014818b00811196232804297db009c1344bbd927e11ba5d1c48d0a7212825c0c49109712de62d985a707f9291e5238a688d4f1a9c37c4b6d8a4a148c24884bc8b13122c24f44e78b121832271c4e70b4e138a569cad316da032c56f4ad3819a031c5694a4388b20f72514c44b0c1928565098a29142203245134a13942628540658a42942703340638a1296d315341a44b5f8a9612da596c1f1051d2c6e2a9860c960f0ecc1e848f7852623da53ec16102c629ea523c16114f929165228169148d2b860b5817316f128be5a08a2f02d62cda56dc16702c62e8a567c49109c9283e149830905cd28361ca82fe941713546634a099702059c5be4a078256065c6584a0585360d1a501ccb702ad2806075808f015127fe15485b893fb10c41ff49fb8372053a4fcc0f101511b6e075808f018e1b6a4fbc6f10d92127a4fac5c30bb927ce1db89f18bae16e24f7c2b313b3123424f435984ae0d624a4c60b01b11a8624889d88caf12e425b803112910d662a4803b0cae1a841ac49ed8bae0fda4f5c209042914be2ad848f0a5d27a615d82cb0031279e017805493cb298c5e5830d1799278e2e689dd8c2617c24ecc511096d275e25c85b50421274e2cc828e939f17342f849b9882e26e24e6c6b107a1272e2a5860c87af10641eb492d88a224b24e4c5610cf2368a4e3cb2901922ac2488c9110c49270e2db8214938316ec6da89bf8a0e177a4decb051556032458349bb82f60cf45f68b5f043a2ef2371c6e30cad04ce1278132936f16d410a49b5936e26d459680cb15b519f6341867c936f26dc5b446318c621bea4dcc5cf0be525164a283d0936f2c6c0668ace936b031c0648aba9367032c57049b1839a04ac0ac49af9bf633a40504681838e331a32cc02f00a1091e1c98c9a826714f40bd86590d02091a098c131026616e24d5c1b11b45217e14c885e9353020c14081f6934f0dec34b49a582e62f5203ac07500f628524d1c0f900d92686644847b086d26760e2817e933716641c383ae933313ec25389979902177a496c4111259129624684a4932b00c4382499384a6078c34749918af2263e31686f69313059c5594987839207da36ec02b0db926160e7806c93073224560498183a6055a329c317079e194c01b497f8116023c55646538ca602724bec36f129d25ee04a80c292f300c400c4977892e25d62ea85b892e70fbc4b8c393060525561c6895492df039469680a692db06840ffc07f00a107e60ff806303f125ae22d804b01bd25a60e4826e92cf1c341474965891612824b1c4510c192586228890a92bf11441eb495d8c1e17c24adc3bf086d25662d2860c85870ee41614957883624fa4aac2a105fd0b7e307860c85ab0b5400882de92a7195c316857a929f0204028494d805e0d944a4c29b05ad251e2f785a70971251635886609287184430649418b4e17ba49fc44b07720f622d0c6af0d92127c2d083d0927b0ee41ee493b8282085249cc51b096d24de2eb8400926b175c1184933858e24c61db83da8d7f0b1c1ef45338cae1afc299492f8b6612e425b8031053a0b5a496c3b707b124ae30a860c9253186408c828a924f125400c49218d621be42f0491d839e09aa216c495092600620f6c3b9086907a60f681e8822f10f42164111822e0444036491b8a6a183248ccdb50bb9245e092817e9227041414649118de61782487c38912f1242e30c860c885b0ed42164909889a10e2190c29906420bf22d1c6ab0b45240e017804e920303dc08b842e91ff03ec042866e91fb0fa43628c9f015123ee066803c91f3115406f48f780460c3417489a9006d23d647a8c0f062e301a47ac30d06223022479c55506e910be2178c7491e3025405d432f81e226f216ec4b305b20b74197844b07b123be1df844908ce10d2476c147040e084a475c0bb017e025c21a48e983f6239e03583ae846b) (ReplayFast.packedGroup 6 0x16c42ca4aef8c8a1652571cae317d22bcc0c68ba695c72b8c0c4818f15dd2b8e571818b173d27c61df89f09bc338e46f04e7b80d639ea73ec031096d33f60338cfc930f1bb44c34e7b80ca07da73cc46519bf115408c80de83cb337c0f2818b008539de0928182917f03f4061489d913a22fa73ac29b0031369e00780171b4d390604580a288cb390430b8e7508aa119401681411ce139d62a584590c1a16bc2d883dd1bee08541668141129d39ce5ee8a9302ce30224a6c59d073a39ba2aec61703e2069c69c828c88cb152c30b860d0b5a27142ae84bd129a017c13d827d0c6e03644a6805f19e239ac655804b03061192735c017002617dc0618cf100d2247e48f805e854f0a9c1a34e099cd6378e7308e0897f7094c6f14a8195022fec0b38bd09c83152c720892b0b6237dc7384e2980c238a2738c3a3129d39be0eb8570909b096c4264e6d936e12f26bcc5bb1af139ae10289f09c833904734c5b51275398e1858a9a8173113c05c4e418a96398c72040b9878e02e47348def087139a6227843701720062733ce5d042539962ea820b0b71300627b888c95b70a6472e416182c2295c56d8b96975f30045d7818917dd398e72d86cc9cc3175c6b74e5f936e12e272ec2070412006253ac2c11ca9082e1058e5c8d9b00bc366416182c229d272ec20d0031396e0a08e4e9cb307540ac4e5797ea30d41228b769cab27ac10a8207003105860b6816114c52ff65418bfd02ce2f52729c5d7078608342dc4e5188b2362a495c4551255393e10b8215040a0902726c141035929d65df8adb14e9392e22a89429c8b39145df816b14e939262278434918717142e188c29c8f072c0fe4e4582d205cc5314e438a822702720c141097922d622a890a880b1d343a584050e9d229645288b48eef1ddc20387809c7f102c3bf47318e62102c3974e3d8efe102c3b34e3b873e1dd671d8e3d08161dd271ec75b1c77101c20488788e671cc420387329c73174c2704e359c6a1df271bc77f0ece10143c54e358eca10143c448c58b8a2312425c5c7109538ce14c83009c6311544a780de9c5f2f9460a81671549227619e889c9c5b186470bc11908aa385c06f48bd9bbe17721dac3b5076622f2367c1350d9d13ee2de84fa90e30ad44384e1788aa385a252c4a51a0538ae1b78d0a8d9f090410845178b9a145a27ec2b309fa1b3a28bc611083e145a714c06508dd21c615988709c4f0e941cc806c99d7380c6754e258c2e32cc1474e238ba616e4696c4971a5937066e080188d37171c34d4e21857a0f7264bc03105b227b600b81468d37123429c89ec89431a6c25049ed8a0627b234dc69b192d387e12082129b0f173428989dc894b361c2524e1d88c219c422f4e1b88b6382a70cc2b31135209629b853d0a72209270bc36f0c19382e2a682de98d7382c2bd41e383c631ac70582768993123c2e4855b029a132270ac29f05b1384e47283049c230ad46818d87094d383e15a86ce9c1b07545014e0b8c5a1a4a704c3c1190d381e28381e7131d3816129865a9c070e3c1a54e0183c215e26fec3c10b711a7e671869e9bf308ec65e4df7828a08526fac2af0cc137ce0f185788dc30b2c25d46898d121b826f8c12309c937be1c783489b2712446c949398a9624e26f5c4910975364e17a8d929af717146bd4d9b8a96366a6f4c54b097d379e06c80dd00fa01426f2c00f002e0b5a4bac49112e9378e0ef82769bc30bf42714ddf8b8e170c4244531891e156c29849118b7624426eec0f901b1376e03f81fa9bb301ac03281fa99d7329c200409d813a33ac0844dd785360d226eac53b0a7a206240ac53b0a7a14dc40a48178a7614f440b4dd18c0e17ba6e7c1531b9b1394270839505f935f62a88d7c9b8f07542b64dc585360d326e1c1c70b3937062ea84990b7124662dd89189b7f0ab41ee4dbb990217726d9c54b0922143425b4daf8ba616e24e6c44b077200c41ee48b5916a10fc44d49978a72265c4ec46cf93b227343674dad870a0d2a4a2c3851289229621e844311492dbe01882da8cc30ed433045a1856a16824f6c137190525161d1834a924f2afc1f48ac486af110c12983568ddf1a2437742d1897e12e416889268d5b0efc4f646618b7e25121fbc5d305ea0fda299c02d00a90d5e15a853b0b7e198431285330d5a1b041ab818d16dd27fe15389fe9b5314e429e853b1025369e25e84b90a360b5a6d1c02d009d3686008804e9b3b0204027449b8552126a6cdc4910a1a12e26cbc3850691364e2e984de9b230a841c683489b1f32642504d8d8ba613a26c5cc6d07b109b6034826c9b13115c16783dc89f714fc27d4d878d621b3a6c2c34f1b070aa414d84b6822f02c408b4d818b66169c1fb4d7d858a1a826bdc407122113ee27d8d798cb61bc42f14d718a1e12446b84d75810e07f26b8c5cd09bd35be1e185b8926f0f0c49b48b98ab622e26b4c4e90a45348e16284bc93330acc4cc4cd38de217724f7c4fd13dd316e0e8859c8a6714e4246853286b3111c1ac42dd80620b724fbc0771a4513b627689f695c301ec669470980e61c22504cae1141123f607988fc96df14e45b74c5598b631524f7c53913dd266e043899a9acb021c6ff48fb804a23ea1ebc45107ad35360968d4c996b009465a46a583961a92596c6171659129629c84a48a5f14dc297407580f2))) (q (q (ReplayFast.packedGroup 6 0x2c740648b2e821f2cc40648b1e819f2c540648b2a813f033c04f410b819a032c5b840cf89ee140c28388ca813f027c46784f51199027e27884ff11a5024e28288ce812301cc0668cb50e0e043a01ec16715d5008601080368073075c2b6400180e602440008025079609c4087866b0caa027a000c619012200e466f8105000200f4228801d0126121c20c87d2812709c404981050c3211cc2178b0501c63462049c0e51a3100f64968105007a11cc1878a33063e1c5a01ec92d08a2121c51c84191a521f2c51983e91449000608280730072337c49680910c3209c42288001085e100c20d83d308e6024c4d3810b007a199c5128a390d760dfc1f48462807b024c00e807304e2042c33486671aaa00f40c3871d06260c1c694852900e60b8c3188697019e08843c440cf84422c42049c3071a520ab45848b4d0e3a1c9c28583eb0639000649683071a5201cc01c8cdf012209c406780e3021619ac33486671aaa1aec0008a33003a00fc01e80931a5e2d346448b4906f6210a049c18706a2038c228847307120f6449f8b09054e023c5a4871f06720cd43108697023e05e40d7817f167900061388073012224b406780e3021619a46aa86a91a2200e466f812b04b2097c0008473061d00064708d2f147232241bf8a35052e109c05b83410002024c1aa81330079097e095827100e60244228892d020a033c071810b0cce1aec3348d551a2219ac692803919be186400e803f007a097c2438d2f0836322414380e3161e2c2c1bf8842850f1524189831101c6023c4fb824f016e1b0c2e58727087e246212fc92d08e60e240808bbc825709c40398091125a033c071810b0cd2344433383070072337c143812b08e624fc644830f06222d0c5a88b0d06f227dc12f8696861f28dc51283e70e390a1e22f808f016e108c644828708e6244c51b830f1475244e188831316ad117e512831316210a1e14383131472109c51a428796b2109c5aa412b84e201cc04880e3021619a46aa86670a52041430c8451090e34bc20d8c89025628e45a9801d06f200f41438696825709c403980e30216199c294837f0d2e06bc22f8a31037e070c0dd8a2b147a28b409584cf02b1117e138807301c6042c3348d55003a00f4143c187044306bc0828221140e0a32110c1051aca0a1a067c3071a5200e466f8a27163e0c445918473164a2c141f4871c8123041430c80c5019203340678307125a34a422f8091085e2c8c1888b1e8123033c183892d1a52244c12c80c9019a09c4228840308360f4c2398221163e2c94074837f160a0fa404849a781d20394587422181fa0314110478996b20fa45a7463181fa088605f843502970d6c6eb409180e604343c4866b0cce349434b80a3014e142c0a580910b8e1774318822088bf033c183892d1a5204140398913018a0324066861904e228cc51380fd144a0394217847314720dfc1f4810d0cd6199c69286bb0146117c0448423017910be228842e9343176c2924913820a1864489828a885f121c21783d8922703140648ecb019e0c1c082861908a23b3c24383d31342244c6038069070a23aa489c6191225268606280c91d9603340398039020a2c944d089b5134e2c82503c59b19fe23724d3c0e904e2043433389a7036a06fc0dd8b19162a2c5c50388dc9d9f031430c810508a2033c18380c91d960e24603828c9d9735840cc4c078c1a0da42cd89bd810e0eba27dc31f1a51034600e8036819f033430c84510a5218344de8d410832100c06780d106d23b2c603854f0aa61d8c27d875e9d9b018403483ae980f1d5c01d872e937b041403980cd0192031401c861904e211441e98487085e289c00e80370c7219b460389bc9d9724b406680c9018a041430c84511126106c24383d9053a10bc37e8b1f160a2c8c1f3875a9baf0e146eb4ec7801a3b1a124c20304913b2607f80ba9d8f005416c4ec5825607340ab4ec3838e07f2760c54f034d32160ea815c88d311a41c284348c5f18bc64244178c22105a4aec23b12b93afe24b82f909c90aa62d9843708720aa46f74ebd871e0d1a399c5b70b560fea35ec7330e75168e22f80b71a221af2263c5a3098d0c7618e85dc9d7708e465e4eb98472232275bc1f10c2e0a3265cc5f719713ad60188e749d6703dc05d4eb18a9a15540fc4eaf89aa217a709cd4d060a384c00b822b02b53ab607983e51c81283e1bf8a0e9d570de414b82e68ca7007c3294d738406088268cc077020e35cc01b4c9999323462754c44512313a9e101825b04413a962a7861703e21672570c2c70d41173e0128ae0882f173c20b49d98a7227624cdc327133523ee03988fa92b711244ad4ea3994e017a750c0e51c813a7e21f8624882f105c2f74e9d83ce1a3a74dc1ad035607ac0c24e9980ce01a42b64e6398aa2a4c7318aa49d2f082c7304e95845216e2749c493058212da748cd0500bd3a3e2da85a7046139e62ea84e494eb0b4c53a446588ca050473c8e4e9d1b15940c24e8b81ee030a05cc0b90031213642688689d132f240b18a7e9d0f0d2c02f4be9892a2fa2742c3c1055537f62eb8dfc9d072edc552816317c93a060a28e6692ef08144bb495b88ce256a232c3a30a9639e4232892b0bee36b402f898703cb18dc0f285269cff36b402f4da785820eec1ee4d6f8ba635ba5f4c54b1b4d2e7e2a58e5e95e7) (ReplayFast.packedGroup 6 0xbac56380a715762ae446d80b481c30e0c1bd8ac901c22b02053c0a7155503861508a0c816b059c55b40a7800a2acc10e82eb158e03840338905016a0cfc0538aad01fe059c5628163156e0f945588d651586067c66b40b5800a2acc10e81bf05d62b1c07080670cba086c0b38ab7016a23020c9c1931ac90bae002812f82d62aca07dc131030900d603c8a1080432c1455d400987022b22002c067142200145638009198e2ac40b68ab7155600d446040099556001456384cf1592135455f8381142204bc0048ac5020203ec010412f9422018403381571d8a048c558816d156e1c3c01aca11157205b455b828104f600860108aae80132afc1f48ac90982038410c80a70cbe1a2c17582ed006a00244f081c3037a158455d40059422019c0b8817315622ae455b8ccb044e2aac55d8005155e03dc4d48aad032604ba231c3e3141e118c33886a2867711441ee42eb87d20baa097c245156904b65878156804300145638a1100ee2aec070806100ce241419d82191996055c762815d15722ac40078017025e04b455a84c109aa134c267816d0b722afc5648ab707022c4c47b8d6d157a0084183831115860f4c460859905ae0a0c63f81fa867700145638a1100ee2aec0348067120a0cec558816d156e2ae44a58ac90386135c55f84d502b2384c1f08a61158a0e0c4b7494b80d2019c2c38679899e15aa26bc0e103860e044b783e9158a03fc4bf89e0867700145638a1100ee2aec03381231416331c55f84cf1592070c1c0833b155a03fc56283e912dd001650880771576038403389050cf22b24584817115622ae40918ccb0d022b9c11582250432130426b8abf0b720c4c4a58ac501fe2ab44bf864d135e197c64e8abd0d1618e45888037078e0014174837913052c264d58a108cf3284433c89ab82e62ada33cca1100ee19e455680ff158a0e0c4d58abb01c2019c482817115622ae40918ccb12961a041158225157e13642dc809716222af466d8dfa95cf019c26d8cc6929701dc070806100ce0c4c1f4837f1296070c0da81bb15922adc55a858d032607ea33cc9ab14222b9c55f83810cf20cea573ca1115ce19e6091867895cf023c4d58a1106760df45608679054203840348067142224146658219135e2af40188c8b063e39d410584d91cc20bf219dc08f01c2019c19d49ab942206f40db8ab5156e374c33cc171156115d60438ab68ac32c2455a414f8982073455a81c7156e075456481af00d6018c4d58b130cf235142b085730aea14ac5638ac109aa2afc17582ed060e0a4c57383ae800f03c410e8d471ad635fc003814e966706bc0e381c915662aec090821d1403053c6768a00965709d434b8667043209145558aad13c2295c0448b14965303945554b259422133c0b88ac696470c9c5088b2182e62b1a58fcab91a422ac258cc311162f11cc5614b15818a02ea589c1bb1a8d1b9e0d981b9156e1b9c55a4b11853e25e2587c123025a0852586cc8f15712c2e1408ab896133b14582c22715712bae0b38a1095cf0d6c55e4add82da2ac2491c92308010c8e1918a0c808b011406f486382e605b45db484990c6096c4244ad9908e096c4304ad787e20fb42dc4a839012096c3fd4a6187e60fd465b4a5f8e92096c3aa4a5780ee041a52ac5d707f5294604589e08f7f03ac3df4a4593621a040d54a3d86c23642314c9510c52287600482e6943305945d68bd502c62a0a0b2ca1902d6059452b4a19972e05c4531403d807a28f450e8169143128f60b5817315cd00f657a803d144528be7228bfc941328245228a4e945705940b58a5e945328bc5148a3b02ce2cea514ca3d02d228aa1f5c3eb14c228a452883eb14c228a452a4ad382b208da568c83d04b6216a42ec84104b62172530c3eb02de05c40b28a6094a305a45284acd849a2142536c65705a922662228447113129761db8dae8d2331bc3488c689367152c4b1c61512c504ce4d981328d7f114420c86be94a710646a04a478376278251ec16b02e62cda51cc5f70892183251ac5550d6d28c62d585b509bd264e2a18992938f271c5894a2d95ae2d940658b28945305ac0b98171172925762e8895c9437032c56c41f79d7607da087cad3021d285e50d8a29142e062450e4a298316063452a4a1b9436294c0c78a6c85a315441684a278b560842512c551096d281e2a782de93ef14ec223865a921300541e289091d9210d203fc07f009d26fe15a89d88947320425149a7811603cc05149138d3a1aca470c5990a49234e1b08081070a0eba467c119090d127e673849e919702041b58902908703c472047cb8aca16723c4c5d5046d092e0bd824a8e0f38e46c682f50a491b966428d4f0b391b0e6c183488aef156c2bb46bb83a633340ab812d04211aa61f786488cab074c501422d8b7213a465b822c8c63003c372422d83a608b40ab46218aa605045c0445f8aa612e2217ce970031109e0a68d7287d70fac5238a5c87d70fac0b3816317510fae5cd816d178d0f2e2fb8a28813b022c072809c86ab00b44a74341923e0a6c02f43398b8e26fa19ac39700710c762a884be861f03340638acc83a307440c242e38b92053475342a7870e0c0a143c45707bd097e0428486844316fc222865a82f305e406580c715b905e656880cd16d5043e0878abe819f033c559413395862c8c0648b328257)) (q (ReplayFast.packedGroup 6 0x266c645838703f202a4479423d8b0e391a0f5c021158e16640bb8ab30982008456381eb104207ec564806b098a2afc42f82250a3e25544cd80a90aa20dd2112c0211305028617580a083d705dc559802103d600140598ac9098a18720bbc4c100422b1c0e386811362353c2cc88c103f606ac2a9851f0ce20cc411e4021804213040bb40219422001c002890502d605c45598ab1157224346d8812304560ddc112802116222af41c388f7157d05de508816b02e22acc3408ab0814f02ec556401b80362adc0e381bb165201dc10c80051556029c4b78a4712fe09cc0bb8926814f021c00283771219006e0dd8b2900ee001c002817302da2b1c5588b2b02460ddc176801b006e029c55e80310609006e1bb80070036008c55e83059cea3abc5608379157d0bb613a82ec814f0c1c1868317014e2afc5618ac509aa25ca176c007000a18e433682450573295c58a8aac83270e040db80350cbe2b0c1888d2115762aac1f380f10c51053e55a80e7162502ce0a78a1101662adc563838b0b0a26240318678829f02cc55b838b000a197c0ea806c81c30a6419140b3958e16141c58905010e072c05980e1075e02a4097cab9010e230446e855503f503862678ab314220c1c1968abd00462ae43528aaf00ee0bac0c98163156102ce5638585071615ba054c453075d00865558035156e00140108177157e0c4c03b8aaf08f2120c56283f907d20eac3ad40a196162aba010ca11006a04ba003c005002a028455f82b9155a001c1bb838106fe0de45648ac5158210c41a389a91c4d001e1828ac5065e0cfc0a78ab301422afc5558021015202cc56484c5000e0bb455d40a980d60cfc0a78ab3060a2b140508abf1556022402b8035156e130c0e581c501522b2455a865d098a0382059c33f029e2acc55580210112075c55d80f101650cfe1828ac501422afc19f8aaa85db0724176414f89ba1b9c1828ac5039a2ad40ea8ac9038e2adc01a8aab03a62aec078867300d600144c5814e8dcf0c1456284dd039a2ad40ea8ac90042071c55b80351556074c55d80f10ce601ac0448013000a262c4d7467385722ab4218866f8a562b0226ec305158a0cbe19780a1157e2aac47f8aaf01ca19cc19fc3e7162d0cbe002806f0cdd0c16009830515660cbc0e98907060a2acc19781d3155603cc0508abf07d200840448d6b00261372197c3051566004c55d832f067e00d455b81c709bb345c47e433f9576028455f808915560cbc07983e9004235aa197c3051566283455b803504322aac07980a1157e0fa4009815b029e055a182caab060a087419f8aba860b2bac55b80a1157e0c1456484c5065e2aac07983e90042022447e8d6a867f2bac55b80a1157e0c1456484c5065e001410c8900865f028455f8aab011207140e48ab5157608745738d2a860b2bac55b81cb09ba2aac07980a1157e0fa419742b985720c1455b42b9867e2b2400281cb05720cfc1c58ac8860b0c1432fcaeb15650cfe1828ab305da0cfc0508abf060a2acc2628aab038a072455a8abb02422ccc10e865f07ce2c5c562433f81422afc1828ab3098a2aac00286e7067e00d447e8ab7043a2aec480ccf515710cfe1828ab305da2aac1828ab312022ae410e8abb0dce0cfa480c0a1157e0e0455580eb004202244f046e781422afc1c083051566131455580eb00420224002821911fa35ac1f486e691fb028455f8aab01120014037806d07120e1456288fd15810c16009830503a62c140ab4305957609146de8ab4816b025404b818481432aac050830515662ae410e8abb1422086400280b515d633d455b40b5839202d2182ca11060a028410c801309aa36e44d58ac689872aac00289fa860b2aac0448015070e0c1417f83e11422240402e805b014633a42614901802a0e1c17f8a11064e2b1c555800513f22b14079890100de01e4036812f956e071c09749f9870e0284555800513f22adc4fdc70d010e2aec486821d156527e600a838716460bfa480c015070e0c141f0867395560cbe010808912a102861c38a11065e2adc00a80a105fe059c55984d5164102860508c9d0c7228441978ab7006a130e193831f158e37ec55e40a189862aec050832f156e28444c481d31201028655580890141130e555808901e20282197caab0112005453081cb038e07240e28ac915662aec55a89f9064e2b1c26189fb0ce6197419749f985fa0bfc1f084c113f22b9e67689fa94c300140bb4901800a01b45558013120a03cc07280eb158a2abc5568901012a06140ac4a0d838e004c48349af9ad608640ad49a983aa2acc0e582ec93070c9c563494b82d62ae446d8ac6886f0d3c1a4844d086d1b9e562811505d91376002806f1b29061626c84dd0b71008637381af0026055c37381851592070c01041858dce06bc0098185156a06ec55d8159164a2c7a373cab303830704564800507161b9a387c3270df919c628e809f158d197e0e083e9098a280230ec177157d15860788aaa832718cc34e8635060e0c9c1968abf157a0a4c0c98ab50c3a02242b081cb15920e0426282e88ac3064c55a88db1576166431c866d000a23046478271155e09140738aad162a041a0c9c1c50325135e5868aae867f001467a42ed95d62ada175c077006d086e0cf848481c319cc4fd4005800a2842053c37f01c22afa002c0051566) (ReplayFast.packedGroup 6 0x243603b807115bd1a362d585b509c119f61c88a0485c7096c34682e28493092433e82e29213041413c490788da2952482c7eb08161f4a47fc8ff0f89097e12f811d090d240604c8d2c8493096c12448ff84b61ef247ec5b509d106fe29b85390f2906ee0df81bb177523de53f8bab02da058c5fc8d4f1791088e111826691e716ac2d885b701f5233e2da85ab0b6216dc0988dbd03a2138221cc40d0871025604a80c09083171c42048c988ae1eea43bc65509c1217e2a18df28b4315142d04671810a19c210dc38504350d161a2890888d31124234485182ce2692340c4510d0119ce30c86728757185c1d541c18ba6070241ac0871069208622b8e2083cb34340f240d180e2034240fc1f11d811ff62e98ebe8f9b0f8c5074413882624ca0f6c44b03d90e562d285ad0ace13941ca85f7194e00e402f47a7840a378a3bac1251a4d15762a7855c8eb716fc6bd45ff811617fa27ec53909f9078e12981e28deb14e470746e78a8a3842370c5f713e11b163ba8e348abf0a6415183dc8317062c2af41eb870a07aa07ac0f51391162e309858a8d6b074c0ae45c98532346a213c5c9084d1ace1b388dc8d4b0804374468188360f6233cc61912ce24a233bc9910bbd168622185a08ce7115446746718716006a337c2551d39197e2fb83b9139a1b7a0bbc61702ed197612f83ae8ca7235c2ad88d88323095c01d84470cee0642326c5bd0b7e21da264c4f5099118a628c86238a9612e230ec1c903f601844b4415f83a6057a2cbc23b11911646257851e8b1708fc2c0c2110b5617ca2bac41b194915be1028e088ac3039408445318b16160430642c5858a0c72280c24f049a1e9a206c0bb018203fc21a42e791ca0bf2168c0630ff901f600980171bca0b4416d405d80fa014a02dc40d0d661ad434e866b05ce017402d810889bb096c42844d7811a194a269c02d01b904be0bd812e899f11ac261c38707f112ee102842d92ee37021d5c54f07950dd6216814102450cfe0a08e5486632394180432f8a06221a191c141060b182c53a8e6c85db1bd42f842e9878e0f1464342b99cba247c2dc40f181e214046dd42978a7e2662149c013001a051a139c251122108f622b8e0a844b153430a8c7a83ef07dc5f38bb902c62aa20fbca2b14d605c45ce41f3936e12ea0e6c5b71bed071624885110dc1070624b82f909bd064e17a8ace831f10541fc418d888a1f320c4c38519c100260048af515ca0624578417d8c0e0a220bbc1f1051105462a78555075d052619a817c825f14dc29841238aa612f208ac17b17e903c628084a6816700346f340a1827e0852010c0810099006e0eb89a2801300245f5818d175100260c7818b1741001e0e381f71b610016508800500422adc0db8ac902e602ca002c021156e28440b38ab300422adc0028a1115ba048c00d8063142205640108ab702e62b1c50584cf00122afa002c005000e2acc582801b14223334558816d0ae90086043801a800f006c0108a10800b006c2ba8005142205b40b380071562048c55940078036018c508816702ae2aca002cabb04322aac078801b00de1a5c6a386671a4a2aac078801b1422001c0028085010e2abc55b864d04ea0ae201ac123162100860b385748037008432f80a103aa2b240108a11003605b45588173158e2ae4193833103262afa00dc02114222c84010890500362afc26a862311be0a9401a8d4b1bfa353455c403595ba284200dca11006a008400d8d4b15b9006e50880a103aa2b240e68ab503a62aec010801b155e05b45588ab90906064a01ac0a103aa2b240e98abb035e00842698151022a2b040a58abd052600d208acac9052e00d62608381006a2844003890502da2ac455c80a7157a0c341748d450ac2351a053c20f1621028601080351422001440f8ac101422afc1bc829702e605b40598ab115722b246638d21036e130455d8aab01e2351c6a282e90d8a2c6456240a1800a0522010cab7000a008456380a1070e243455980a70b320c9c054899b1d6207e4508890502c62ac44a181410a49029e0108ac70b3202841c3832701662b2400281f3156a02a40e0899a814305dc0108ac7120a2afc05380b30b322b2408a80a1075e02a409781c5156a070611e835f0cdd02861968abd052628441968abd00460c1c1c082e90d1618ec050414f875e02a42aa890a822b00845638599022a3b0c559411580422b1c2cc80a7157e284408a8ac104362af41868abf00422b1c0538599022a2b0410d8abd052602cc564838102ee28441748d45129607040fe8abb155e071403b814e84370cb40f5c35b075d07060108ac70b322844482816303f2086c5584115804202cc5648ac70b3207f40e2852b1569029e55f8021158e01ac05388c102ee07ac5598a1116162abc03b837700d6001408a838503822b1456080e91a8e35143628aaa83d707ac0f8860b004205dc1bb806b158e2914139822509ad09ce7628db10355089650880770c16054c47b8abd065a0d9c22882d509663a6a0f5c02100d637fc56340a7804201ac5638905014e07ec73d859103d5029e010806b158e001c00282250b22347c0cb8ab51572323c13d80df157609140534225804201ac5638905044908f648281ea844b18342cb81fd03d7237455c417782ee2acc2608021158e07ac11e8ac9098a2afc11289550b32))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3466f45498a92142c43c4549815a0cbc2b185491b660ab42ed84650a1618ba2a4cd9b027a36cc018849109d6174c2a48b1704ce0d042dc83c31621158e2858879065e142c6d982ad0bb611942b1862f90f618bc3e9482989f6138a2b1c4eb015a0cbc2a58d9b0c2e04f43488db3006212442e987fd0ac615241e28c87069e0f0c2dc861b17da05a431b47cb889210e2348cdb10f96055a0bdc17b0d21158e2b182fb09c5152627584e505f239721e8c451085d0f262568b3c84cb13dc132439b805a037a174c491159e0a646e642658a6e20a2105c4f70a6e14ec45441cd85822d320c2c2cd144902e63708495017102d62a9890a816723bc6c88548815b099458780b3015a1afc44440ad961e0994059892d0922114427580ad0c0608144ba83bb039a0ef41e48c8702a62d445a740ad961e12442ea84eb15c23a4c48384b71b9a082c1668153162a02b45a640b384ca2d641028265161e176c275862107a214d4301860b0aa225d44508b6b16a2054c10a814505d20e6c0c280b501663aec2808507118a22ec5a987d912210e6e0aa8d35073615b2450c4eb09222d242b7856515750f462838b0f04ca2dd42758b81028a04f45b58491096e17546be8205078a0ab445d8265118a0ed45a989211a060f4422188a096eb09945b8c5070a1622425b5c5d509d60bd469a8acf0736371a234c8ef08d20d225a8c4910baa2b3c27082f316a12d4e2038b5296cb154c7264b6189d607ca5acc50711ab13dc46a4b55838e021c0fd48298a7a20a2444c50b0bb634cc27b888896a7141c3c34b5180721e22056c34d01592d3e24885d509d612e46f5860305a60b046e783c896933ae47274abb8baa2aec5a44b4d89220b4c1e44b499a6a2b3c0aa856c8acb0e1c1c58d3484cb0ea4587854b09d609942288e93120e0cfc2b2490785a6241a2b2c3a30bb62c3c2328d4904ca1594594490789d6327a2b2c39d075a152c2758e930baa36cc6cd849100621594036870b05fa373469a81530b1a31b41e481e505711c2e1db8411120d09961328b0f0282099458784eb0a960afe73484b884cb176c5878465165213ac2ea8db31b3600c43858015057e0a7414c829b13ce2b3c69a84bb0ac6017c0f28e911a2a261c1328e248e17124427583a30e152d1e0ac8e591b852d0e09987288acb17542b2815509c11c2e2a58b5f0e1612e259ec3d30b711b4e07e86d2966f368c0d44b33990e124c2b74b2b9d4a19c40bb4b298a163002578caf10f052c96390876d00761cda3eec4430fb9200612788009007093c401450184a21402591c0170022051a44bc447112d2c86127882a9103140c2858880963f185c0be859c96331bf47314b178ac60bec26f47e3887e1f8a58ac5f7077216e2589cbed03c90f266368e64830b0bc41e48184961f0cbc356c3a90d5902b6056805e961b11642d983d8865f142c1974047801a011c4994b0b93ee3a7c3f14b098b6613642004b058c1618242ce4af58f16101c3bf496f870e0b9a356c50312dd152623386ac832315240c84af1880e1de2575c445087a1fba573c1531cf125be28388d08443095411043c18782388a431caa51d06218c6dc8c148f8f1f1c4b7886a95cb0ab456fc411126121d623389668ceb19d46a048378cea0f62419c6191b3d1f2629283ea8cf3046433c8672831b06343e48445088221d226ec83709ba20ca41bc25b106d04c6098818295bb239464d4acb806231b2440c4f711012b261db8e22958f02646c48018958b0f7451883bd077604fc09c801891cf018c4734ac389ca084a560cec716212ace55980dc957f054c2928dcc8da303f46ee46758b6e387a0bac13712ca077c368867502e91b5636c86d4957b0ad43ab486d887a110c43647c7888a110c3e34abb840a0b9a2d0c5a119a5063621e818c9573171c4c84ab7849e264255ac403127d2ace74580de8cff0af433f4ab1847e085a557c613155b17cc555c5ab042529ae0a0855313ad29862a8842494af18241474a478c323542522c541131d28c64fd8214945b08542db8a42945708542db83d8927b24f410a458989e2162249ec5b71a81112e225893c942318544e54a0f995e106c2d48d40941b2824066803c941708dc502c5b707f923362ad885e89e713cc46649fb8b6e0f72466c5c30a6e156c33b405780ae00da317c4070c5e1114466448b8a8a122c64c49f981d204224f8cc79148527862e685f2939b2d8460983e7182d23362038b06911705b45334885910a2334282888a910b13e4278888489cb16d42d585b10b6e13947068a3091db00c447641cf839e23ca344c0971bcd05d627881748af313243448578938f11641ef49af935e271a4e4cb8716ea031c5a349af945a03340638aca9107112422883c88127024c2818d310a16220a049c9af0126223a4d7c4ff1a61187e30f805e9357175c1fe8b790b5e16dc1e3482d83be079c41648418b8a21024d4c419134b11441ef442f98da0f721e3cdfd085d0f162fb85b9078e0f1400c40b585e202d400c49018b6624023ebc7d50fbe1f5c3ec875a8293052402f49a386e2240a4ccc4070ef526462dd8db69317144469a4989992638e24c1c0fd11e125fe6248bf10a5631024b9c0e901e62d6a4b7c44708861f224b3c3bf07f5252e1058e949267035c06f844f117d249e65e8266868b025422683451cb9) (q (ReplayFast.packedGroup 6 0x172c24f879884071e843bf84eb047e3aec28f83d7138a298419a82030f150cd62df87130e821d3c3954203876616fc2e582030f3a123c2ad8334893f16fc29b848d0566080c24f44c780d6358a19ac2e5098d08b619a822c8f032aac4ee474f855e0d623a6c5a50c3b08fc30985f30b9a16a4648845112be16443064415851e187414540b3882a02ca352c5fd0d4a1f8c3ea46fb8df6111c21f87ac8df71ea422088108d9f2bac45984410fc91b2e29e8d78832714440c946a78892119c58346a58a762c2a34ac5f90fad14e66d38a3105a639521e6c1391ca90c8e191814106ea24ec6d382d31cb90b264d482c9027224f218ec55116da0c72197c32f04250b16166854882f71d240bd85c7025a1d542ef86fb0d2a1cf452f8bfa84430b34143417b8bb6396c0bd41ad8a360b120bdc17b079a1d5439481ad0a721e620d6c5c7025a177c37882210efd05ee0bd84030d96171c09685df0de21b240d68adf055a27643cc41ad8d4e0f342e3817b025a06b435282550d9e1c763c184090ebd1b3e2018539132e264415684411aae1d742048780835b06b43cc46a78b8e04b43a886a702f61d3c0d6874a8d97050449e41ad825a171c2ed8539091a06b464182010d9d1a9638e84090e2d0f362ed8e5b0bb605ec20186cb1c7a171c09685df0de2176c0bd84030d9616ec1d481bf0efe1e6424689970e9a0f34352474d8b8e176c24686cf19051b2e22c88368d4f2b944cb41ad8bbe1bc42dd848d132e1ba415681ac84ef17dc224856882f71d240bd82770ea905ee0bd87a087af050410b43b193e20b0453541ad87620f5a0d5c1ab1b9206b213bc5371c0d05ee09685c70bba1bec34a85db02f61b2c72d874d0d4e095439e81df04ed1a9e09685c70bba1bc434186a70bb6396c3db474d8bb605ec3658e5b025a171c3e288010a021cb43a6853d1d5120062ed824102f6152c40047ff85823972365c17b0bb611940bd854b0bb60904096851b13be24aa25fc51b08c905ee2e3812d0ffe1774378868302f612fc430417b82f604b42ed87ff0482185436588130876114c55c853b0ed9204e2a7860d04ce2b644ea4801938a258a0bdc12d0b8e176c3ff85dd0de21a0c120885714ea21644e28801025a24ac1128535157205ec40d8443102529d62ed8241138a3472479c16717f1216610b88ed13e1215e3ff8860834f23cc0d347ff8b8e176c120812d0bba1bc4364812d174604d410b4737888210fc3f0412f8ffe21640978856897f1a9c39b437593d60dd409185b501410cfe2a98e93097e0b4c19f47a78b5e1e9a197c5b7065d22162d38b08849309341244881910222120c5c071031528ae53a85489043116451545a387762082077c0ef0b451e9e2d987a68bff007c2ff407d801e01f2231c37f08c51bd622186f494d73a0410b47ab84a2093c3d547a584a21e9250dc54f12c526666178a8b061a30a217cc5d30b6a0be472e485591de364442a48d585660ac43b4489f8142385244cc2c907ad1d3e204874e84ef297c13b4049809200ca17cc2f909d1225e2fb83bf1c45129e09a8dbf094d1f062db8821065f362472e42c9859231b452942bf90822642096cb0f025a154c275826582820afa096cb3d16b20cbc58787c109d609940964507849e20ba096c507167a1ce459e812d04ae1fda44ac13d085d1f0658780ad09d6176c1208a6b167a04b428388048d13182c30186890b711ebe12782510f5d1ece128824f0f651b2e12682510f810fde20a83f6825b141c0964675827a2aea0c9c19318e2364a2a4ca2d148605142a445638832116433a8a2b1a8226a430c811919be16bc2b1860d008a1b2a42ac46715c104b609688948eb70e6c0ffc19d03fd04b6056832f0eb6176c0e28855025a387a3c3c8ad088622ea096c12d09d60cbc132875b967a2352132c119038a18846be8e308417005c1518c72825b2254096832f058e2d840a2813d18da0f5a096cb3d0e4a22541058b3d065e02b4275877b11aa11143ad87870326364c0ea812c84172cf419784eb112e082c13281410589225e6be86211029225659e85030f29215627582f0838b05140e242f189ca0bc472e47ef8fde111c44f43f7877e119c1fb47e793321e1a3ebc7d90fae111c3f1c44111291f763f388990fb91f5e2fe87d90fc61f5a41dc721088e1db2401c54f166e207a187c24d1005033e067830f14362d9a400c24d100117ee2fd8896903720ec40d86a710a920fe2e1883e967b0ea41974b298b66290a49cc5b5040e08244f48938912f225c3f247e791321f9a3d8c24f04a21ec258bc01700223232583c3bf086a36441fc4ae1877e1002404c24f049a20223a1c7430fd6110c3f04743888a111c44d46af8e86111438945fb888a110c3ed45e18bf621042f086f11a861abc58382730fd503d61c180f49577081c10a4a259be231ca0c9c5d303250cbe1978b289243050422fce6908bd20fe2e285c7107d222659b81a68d2301ac0ab4549827a31b2285c4591b4e28ac1ec83bd190d0cbe28588890a920cbc0568690920f14f429d880a901b14e429e880c8e6b155439a418589220612462c6fd09c522a60408da28d23185422884eb0a96366c6d9813d0c1a1a442d2892d05d122860f2828c8fdf1fbc21f87da913f110444f45498a922dc2444c50711212016126824f100918be74c826e8ac7) (ReplayFast.packedGroup 6 0x1d1674186558a0a2cf43cb458b847e289c4ee407580ea001c06986550b161d1232ac48300e917866dc89810519045608a8a7d14b6059c5d34115978a222c5cc4075822a001c55d80d30c2e1664146887b047e1084362858f00ea060c73681a791962b8c10a898302661c4208ac87b01a6185c2cc828d047e1084362864500ea001c55d8183022a1c3c27d87d50022260c448813315c61c4208ac87b047e14840038eb91576034c30b8599051a26042c281150b5623f208ac007042901d600380d30a9e01d43c1881f02ee073c108407581a6001c55d855c800f01d400381150f0214b436280d30c8a069c32a820f0bc21f5637e8387060636cc58b4655806209cc0fac54b0909069e03a87810a5a1b1432280d303ea152c2a6857f0b26084c16a8b1f0b6e16ac10286550ece1a340d341f5800e01d43c0852d03e91e06210823f0f011e0e11f842103e901d6069800700ea17643a2c6c50c8a1b2e2c784848bb3185c11f8aac822b01d400380d30a9e04540fac6c50c8a121208ac0d30a9e01d40038617047e17cc2d2848480eb120c003c0d3022a08fc21086c500ea001c30b828d1a4207d4322820f07460eb41ce83550cea2c144e585d905aa21ca33ac1d700da03f45a145d981a6185c30689cb0afe2c5c46241f58c2e0a343228139027e153c6078d3903520db46ce400780ea045411f86c50842001c008803101372c643b34007822a034c0f881f5000e01d411f84210d8a19141078ebb0b36026c15385d910ae1786731876681371634271883710521bf42d38b5f162d01d608a823f0d8a10840698617111e0a3469088b3195201d4008803109d619142ca809b08761b2a04dc6450b0a19d42ca407581a6045411f84210d8a223c30b828d1a4222cc3a284eb0c8a09c42ca889108761b2c3ea850d054e17843c18a4d14f62a4c51f8a21146e01d401580e5019a022c04d47d581a6045411f84210d8a19142ca8585041e223c30b828d1a4222cc3a28ca9162e19d637e86750bc21e0c3ea48b38c2e0a343228139027e153c69c81a9112333cc6ce488f8b32034a397c7130e221c644dd871e8d971c5c397876504ae1b2a08ac0d30c2e2cb4147828b0426354c0e789830b5621ec4ee84210d8a04cc3938711167a045243dc0d30c2e274a439c1a70ecd215e1b388e2906f16344b784e290370e8c2c98cd70bee36b45f647e386ce0b523c1c16711e91d1625982728dd301cc680467586ba365a2f0c83714cd14b611f8c9084e727b416d42039b62333414441a7854e398a069c2730cea080c2ed86c5025a10840d38aa50c8a034c75c8bb7042e298410a85ab0b6a01fc25c860b10b205b41408c1481a709cc10185db0d8a1084322814101a612d475d8a61121618642e88ecd090a215a1dac52b18c9034e1398141028a080c2ed86c5025a10840d3864504e23aec4208a61102a015458183b50f8e24645ab80d30e2d0ed66228e630c9231741c38353075e02145ab809181222e42139c2030bb61084362864504e60b5419ac369084909ce0d382030bb61b14210812d04e63ae44208767176e2a942dd8e630c92317415386fd0416005410a8201119e1f2c2ee8bf5037e1bc40b6852d131e1ba41da877a84e7186410185db08421b14322827300620b5416d8c7d13d909ce10185db084204b436281a7188a186432282730ece398c37e80170022051c63e88d5066a34f2139c239034e09cc10143358e8a1de419a878284e7176c3628421025a308203fc1230aa601fc48541a7840604b42ed86c5103608e442085dd0de62684210864514c218643f18523092219d42dd81a7102a060c13982ad095e183421d85e10c4909ce40a85db108210845b6860b10b20a0402e87430bb61b142108ae304e61c4242cc619090e17447668389051a0dc666783ae834f048c2a988cb1d3501fe74d802f06e2268c03f88e300c6069a3f1c2031342176c21086c50c8a12c424282030bb61b1440d8421047226842588645121629843f18ecd10b121860998e730e2e1c6c157871890b3186442bc28d098e09bc03180a8906f2f741868be09037085c10189a10bb6108436286450962121440d8619051d206e10185db0fc5204e0e48ecd04dd20465768afb0a562bfa247c74d12fe0c3424748019a66223a3f2c8e500311f8e29281410ba2298421086c50c891f5e75a829b027a0b6a317c483051d10560eb862e84ff09fc20a47d594e22a9c2958a9e8f8b29bc54b852b15211eb601882168e9b2a84539852b15511d0662a8a948deb14243cf43cb8c320a046038389090d0b3611c84510c32149416684af12160f2c6e2805f0d6b334426383ae8767080c1d987a28d5f0fac35a828c8c3b16cc2d48a248ba3021c47445cb88a212c41ee85af121513f61ee855f0b5216cc18082fd1b9a01ac665449f98ce2fdc2958c608003293c0008a22891f3164627852b17e50cbe15e832e876708fc30983b308061d342f943d79a6e22421d9c23f0836276c30e4263847e3ae410285d104c6331c11942039c6e1e8c11f8781040621ec30c823f04060f5c28785cd10f20ecc27589c5091e31f443986f5110d123e30c823f0be63aec24f43d784061e8411f8ebb0c32159c69b8c230a3e0f5c24f4203847e1e0475d87a10efe080c287848e893f120c20a448f89d61e2c1d983350e8a1abc27e43358766))) (q (q (ReplayFast.packedGroup 6 0x40af823f148e115408c82170eb6337a0afc00102be046422a8a47125232f46cc80d882bf057c0008421052e0b14000829719be001c292809308560dbc45a42978002057c2108cdf052e152419186cc852f00040af842108b2046466f86190472001c2928093085622d414b802f0c6225b42f087c90dd6325a14bc459145a2b141aa415f82be05de11f8aae82bf05dc0af80010232342c4b586cc82ef057c00082bd0a161b143228177096a22d20bbc00102be0af414b845f1d72001c0bb42bd82060b54318882115960f6214bc001000e1494285815f095e1b1432288b484c70d5466f417788aa046442c415f8c3200044e386c50c8a385c00080070ce60e2404dc3af0102337a003c001000e026c0bb823f02be152c28c89dd0b4a392a0afc0070002026c0bb823f0f5a361c14b82d505b6291c4948e1b002e0a6c5f6826302bd0a5e081823f042e0cbc1098c970b62281a0bbc0010842046466f8465005e05dc22c80d90c2e232415e896b1cd6051c72a417788b2046406c84651d8e05dc64b8d1d19e23ada0bbc46519be00bc08c86310aba39c204dc5d90135040e22c845b05a9026e00386170002026c232810310420f441ec41038002119400386170d8a0b5432287ba8137001c000845908b6119416a40078136001c0008103047e361c523892903de098c0ae881a820700042108a2d0232337c562839b1ce1026e00086790002001c081852d08ca185c0bb89c70d8a19146078b23013505de11c8001000e040c2968617145a1b14322860d0ece398c10a85b70b5616d42cd82a70afe21dc4194103820619e40004103800e000411f89c70d8a2bba003c455000305dc00380010c2e0ecc225820f092a0f541e98103052e272c6b080988207001c1d9849507aa112c1d580010c2e232c27d83a3192e3a940f8854f181e040c0d444958766112c01880010c2e001c24a83d90b5e0eec46489cb05b1112e1d983ab000205dc11c80070c5e085430b84510b6213ec241859b09ca1aba1d9c3ab0002185c0bb823f0472001c2ba844b08a213f41ee8ac50c3a16bc1dd88c9139618341a68e770ece22042bf848e8757001c25383b307550f462d783bb0062232416c43b3827a12cc0a283d0875705dc25380010c2e08e400383b308a2162c1d581f1181e0e8c6e2805f1a1a33446d1458b800e05dc11f8001094e0ecc01885210c2e0a4c5918c97015e34b446485a50b150ece0038001092a0ecc1ee458b8b0a12ee38784e8894f001c25384031279129e2ba80070002129c1ea8af30429129e00086450b2a12562288006876716bc2ca43358a96125425e400182ee000411f84a7027a1494049842b07660cd431843b3800e26940038177094e08fc000813d0a4a024c2158139026a08e42018451121613f41ee85350c3a0ecc2c5883f03b617744c786f111a21b245d144a79576000600384bb000200c46368d41000e00040bb84bb006231b41ea82cd047e184c049842b0b9614d410781470aaa227c2e084030766177437886c9094e3b1c75a843911a21fbc4e082510e410006000862f927a001a000c00702ee08e425d82cd047e184c049842b08060f542e582150f8218bc008802f0ce2056c1f581db0502000406981631d9a23c2338c5b50b5613946e68691064118be10a87c1047227ac4e1823f1cea2b6c20684e502b60fac0ed828112da00040698163935e058c06746138c2604b41d946138976001c0bb82c105a6395425a8c6d059a10ac6a085cb800e0f5448542cd847e0b3210eca41043a29a225dc4bb0aeb001c2288a308977001c1e8800d002212ec1ed888307bd12ee25d800707a2051409f85750b17001c0bb823f08a2024c215890b0aae1d9c0bb8239000e114427e83dd0c3a159c215890b0c320d7c241828d1952123a2bac1770502076c11c8007097608fc22884fd07a20514049842b121614d4201802d001a112c3b380c10766263c3fb89c9021e0c345098a3a897705dc11f80070b9614920bbc177042d0a5e1608c8682fb186440d862e82ef001c14b803102fa05dc4768297800e114430941a7825a20020bec2c11ccd05de10b8007028205dc30c817d0a9e2cb44b18b2b0b4a3564290417d800e05dc0a0851f0aea22042158961033e05f46648a2e82ef04e40d382970a9e2cb40bb811b1a720e8c4444297834e04fc09c8141000e162c33a86030c0e15540be828f1d8e0b6463684bb0532080c3c082970a4a19c42714781883614945614675800e27144b0458b800e162c305861398f20f722c5c1a7000e18644b0828f0b5e120c4af42978c2627820d3c141000e07c40cf81a713c6024c2158960834f001c0f881410a4a184c2e68d5881a71c943938a450e3101d630c828c80bb1c9439087270e261c6c2e38296800f069c03a80d3000e3ae455d858b0cea01741f580d3000e3ae455d80750b16069c33a805d05021e0c2a589d680bb060c36284211b72056c6cd87670746017457188630a0a2cf44134675903e074475241a781a6001c03a858b08421b1430b8eb9157617842ae87d50f060a340c181a701a6001c03a858b08421b1430b8eb9157617842ae87d50f060a343b38e630f021bf41c381d7002209bc030804d0ce91e0e00380750b161e0c06947d5800e2e7c06947838d8a10843b386450b1a166c3f187819cc60e1c181868d0fa9) (ReplayFast.packedGroup 6 0x33e62e83b517e9015601e80551242033a02ac00100aa042c091c41105a9043e0e38a02821700240438055007a08fc06781f1029e024c1c283870716335c0cb848f0ecd033e00480550ba211ec2cd407587ae07da02ac07500aa00f400480010796182c72f820f028a04f41628c8b08e20fe203ac001007a01540f9820f027a0514162814100120a0c2e889cb16be0e74238849305fe360202ac00100ea1d9c01e80550012021c00082391b62034c1c383af196607c42c6846d1646262446f4055807a00241418281047e08e400082150b56081c50285e100aa01d649682d480ab1d9c4988087070e0ebc0f8859b1a9211243a2809500a900f6004823f000201d4107803d028a04f416285990a4502f63ed87a90fbe1a6c3dc4075807a2984004803d042a01d405e84af19ad02f62da84bd0246152c2e84075801208542d580011336281202acad5009b058c50a403d801208fc470400984720024026803d0856015413e805f0666000c21587670616052c31e40558c6e18041468ccd02d2186a01ec03d14c20154142827d009a00f4004820f047e08e400080cf012601d46658ec51a96075403585d30ece070463e8293006a3acc4ad834f0906042c72b407580aa120c11f80cf01260154142804d007a00240008767021e109463e829304fa044c1f0836908f20d7c47780bd00ea0c5c5ef81671815043e11f809304fa08e4545821d0e91033e1d1803c80eb2a9460a8c3517ca31746318b6316ee01e41bd826080ab00f45308075009a00f40048135047e08e40008ccd044a10943b3836f065d01360048239000201540a28141019e16bc2d285f7021e1804146829719a20132067c05514c200f202ac03d047e08e400085210a4a174c30b854d197201542d780cf021f09f402f8ca71245033e31b85af0ba60a346688d77099a1c0c2004055847e1494112803d800224b401e827d00aa033c08786030b5a195c02f410f8012033c09e814500aa000401e811b041e08fc11c82c51a9607d42418485075e12d41c381a701a7398c62a8c5f0e81033e01e827d019e000401e811b09060ecc01e8113090a11fc2418009000224b416a805504fa186411f839d181e15fc353834b052602f43b38e7701a6043c18a831b0f89043e16a8e3f0f2e1df4438897e81a7195472b4055801200f413e847f00aa12c448580cf8bee39fa02ac48304fa08fc00085250d4e39fc365403d8c320a34004803d028200041078239028a015414b813d058a033c35a86190a962532067c0010012083c01e8145027a050402a8297058a08e430c828d199a08fc25984b1121611242918297125a0e7464a847707f20bfc00a80c110c21d9c56a80cf142a059c18b80d2807b043c11f8619051a00f40048139059a08e40008ccd0ece04d4454832f925a0cba085c97f062e1d3201ec10f0012000411c8619051a333409a8293164614cc6548297069a00f42ab8cd6807b186414b8cd708060a3449684731b2e15fc4778767117e042c01e85051649042e24f8973145200f4504810b164a1c2438d86e70e3d0d3630c828d00120a4c299810f04723334000892d047e1a9c16a8767117e218456a8a15062e0c6c4e4432f80ba2834514432395aa272417cc3171429043e0048619051a08fc29282f9021e08fc29280090a660a5c64a410f847e14940048619051a043c17cc139059b0eb469c8802821f000411f8009041e186411c86a70a42174c146892d1646043c1a680090a6618641468001047e32a4292892d05aa16143b38e3f060a2b543cb877d0ee221c401d8810858b124411641a78ace0f5c0d38c191552059c5f342978c022282123c749029a1e72087c64505aa33341498b230a66218407e80bd077e259c12383fc80ff043c50a830d02f2001403f80c9163908b66b783c10031034e0bc8b3e80ff2cbc1868b3080130a5c0048dab14c1002611c80d315760cbc241829701a6000411c823f042a24b455d85b10b6a16ac03f862303e6279c004812d0dea224a069c297047e0004166841115760c8c29185d3092208542db85b100fe060c069827d0236044c49184cd09aa0bec16240d380020a5c166823f0646148c10a85b70b62104455d85d3092201fc0c1840309d6186411c828d0bc2260c11684cd05f20dc44f3873d142e058c39281e101a50dc66a48032845b174c1168400864708542d88c94859b0a5c11f80010646148c2e982cd042a281426a823f022a1d9c71f87a2859b00041668ade8647366c2a589b7097a08542d58c8b14090a5e11f8239052e14941918abb07550c8e11f82970a4a024c2158619064631f42128239000224b455d836f0013060c004830510c50c8e11f82970a4a186411c83711576120c1914371852e08e4000821506e2046c1d943718c320a3439984cf08da0dc21d9c47909860eba14bc3a3157608e414b82150b6232541d5c483065d0a5e55d82390002085414b832f08f21cca197c619064717841f542978472000410a85ab140a16c414b82d5157608fc29084cd09aa0be401986cb0c320a34399846d04de018c2ae8052860b1cc439d42c583b201b214bc92d0001067600a82da82bf0c1429c40db8ba61ff469682b8800f3ae413740018002001c0af823f156224a452381c901b606746ed40db8002057c14b823f148e116c49481c90232036c07e8e26852f)) (q (ReplayFast.packedGroup 6 0x215457a40ab832602f4515812d097a182c10a81ad117a1bc434185fd040220540bd81190256036422180ab049620620d6c8151af2141c12781ac8397082408c80d912f622fc033806103f620ca0d6cb21042e1fea0c9cd09029d042e404879d114a042a097c5e30dee18b437886d9025e072c45d414f82f6000416582bb1ca904ae6ef814f117604ac40e41378c2a28e2085c5c304bd02f668485db017a05ec0008d7d035a09fc2d68a60817b02f40c9812d04de36a410e810b125a1d0a085c9910b3e171c08581370ff508766d487af10762ae44234193817a08740bd800104de1d0c55d81931bbe375412f426f849e09443db425f932213dc3ce421d817a05ec2098000817b02f43d141179d122eaa05ec117043a36a412f850315ea1d0c42089110f56168405e425f90821ebc2fd8af11221087610a8e4f000216dc1038898822f085410485b702f6000412f893905561d0c40a81170f960ccc15f87b304de08743d842bf825a0afa155c5b50412081c00089e9097a182c4fd429787520002147c51b1bd1014613e8ab3005a0142145c1df0c550a262c280d2850b35e429e871084ff154413f84b885071e3c19e8770850331d41fd426d905a2194416826c84ff348c291427d89a6379a0ffc02d03fd09ee51583b10a16152410783c884df093c3d2426d83c2201a130c2610fe210fc3ef4261888e1104451425f838a1444178425b8b6a240205ec2510179095e2dd86e284ab05fc48b8aba847f04dc085421d8a5e1b54264421786721bbc26441798b1205e4363421184b619ba0e0c2b5091505e633d84268257078433b41178d2a20fc09681170d7a04ac0e04117825a20fc40a85dd0de21ae40bc81170f1a0cf43b74179907e04b42ee86f70c5a1aac48887b10992156c700872a8257150c55b41178ef61e3408b8724800b05e4095800484070a9c06941f788a2120c1ef41f183e2170c3ee41f18b7624642ee87d90de21bcc352405d83e238a402e41f5853e33920f8c65d00d2097a0f7c6e1093623ba0edc0ad1af1072e0a7885f1039052620183f90d89046e08d8807023605220c7c2ef031d07063f3879e834f335c239835f086906864cc81a1150a0c4c61241a186320c2c54341978eb22af43af40fb8342065c07d41a1984a2a141888c26833f0b4c3ff4197862e0c2454340519566014403080c282fb01ac136416389ba0f5c61b414f917222ea0a4c2550f69048e2de85bf0ef1046e12b82530f85044e6188bef0a5630da087c33d06ad042e2de8d8e81f72a241868c2c81b734fc222843d0e3d020e1a182aa80ab03ec0d24009842e04fc73340018012271475d8000800f0da430640018c32002402a8007051e07d4000854f0909000630c8009000e0a3c02a810b0512044c35d80011646084c2db85ab0b6a248c13784c705fe075c3658de0800f01540038113073a32ca003c055000e36c400080090c320a2c109896908da020a003c0010012015430c828b03de084400385b70b5611b4087808382fa1cca02ac619001200044dc810b00aa05041018525145e002408580550c3231f40cf848510260a2a02ac10b0c320024000805505120a3c08d82130b6e16ac2da8923098e020c53083ae81071864263820316460bfc08d89b9098e006c38340558012186413f8009042616d42d585b7021600046d8861913720a2c04181fb0396248c06d870700a9042e004821681b729842e8409b8966148202acdd916460bfa023cc871d26182c6d34009800208e40048047013604641d1805501b609ec02f85f7194e16942d784730801036e4198637082a35da02ac6050bee169430085af090e01541d2839908da052402f8269130a14ac021409b808e17dc2d285af04720004675805f19a2131c1d785f70b5e1694675805f04f618dc13e84c719a2026c2d285af08e635dc2c28e6f085610040b484db0c35026e3028601090e1c0c6bb4047808e38b40044047808e002445a809b19be06842e8409b88aa166a02ec389075d011e02380090002046422a86191066036458d86d104c608542d5885512f5011e0048001008e048c15e404780120174000883308aa046466b809b0aae337c02280470346234c0a78e55042a16d41c38e84813708fc004805d08aa00f466b8833023208e468e894901fa09bc0e9826307d5024644b88be80bb0004004811908aa186441984870712119c04d88b5023234744a488bf001a39c466f403d8b2a1492004c23f04720004004827b007a16bc2d285f700be329c675805d06b616b42d28603096e12f46d883a30c9e35a202ec05f0bee329c3b3835b0c7e18f418588e10855015665383fc807b002402a803d06d21aca01ec05514c20154004828318fa02442018055007a002414081db047e08e400080870216058c1d1809316aa07ec033841111de02fc412876701b604d402e89c9032e263c3d141978f2a0acc3bd40db847e2094049840300120a040ed80db131e013439240db847e1e8a048c00900aa000406d8b230526354c01e8281047e09c40cb83871942069c0488766834f015411f83a301250246498835110ea03041918b5701222c0a0cbc0d30ecd036e02a803d001209ec1418281047e08e40008215157616ac50287670bc20e1c06d816386de0db446e40db841216dc498803301b60d1444083231d05042e1af835d11b9) (ReplayFast.packedGroup 6 0x297c1d7838701f50b4e6d082fc847b19343a587c70ec6229c39f82110e2d082e1338a5f175e1cf20f1c9b503c61c920b7c16f02e629620e0c5b904163732089cb830626292205ec1f91aea021c089405580d60e82010c0010042099c02f8333074e02f4001404d970a2e2c1868a4c80430154107804d0042000412081c10bda179c1698031053e1c1411e82d885a7106c198800105a61d9a101c47b181d070602a80010482013430780210382080c11e8c9708a2303a0e0c9a50002013417b8acd044a00843af876109e2070215ac9ff1b2d015602a82b485bf165406942d384ce06844248ad110ba2b6417282b309de30fa15ac0010482013416985ed1576056c23d82b505bd0b4e3b3804d0042000411282d505ed0ad62c983ea83831d7c3ac876103821d5a139c5ed141d080e11282d480ab00041208a0f000209042f6893c809b008400082410a3e0154026820300620b345918273028e04a41698cad0b520ad2166c20f006204e416685eb0bce28d456042cd82060af415f8a350bca1c12101c0550042013400082410a3e085410485ab0b6e040c65685eb0c1a040c50782d506e60d8c06f8ab308ea3922026c0550042147c0008241009a1d9c10181a39c96120c16681a311f10b36725848311f20dbc1aa418388b22b12026c51f000201341538182822701ac0a8404d842a35340264055804200041208055022600c410782cd05aa09cc38285550bca0d9c4ac42d38bd6179c1e982ec8227008402a851f0002090408982d500fa056c1f581f9059f184463e419d801a0672089c51f0002044a166c0010042147c089ca0f0481015601080010482044c2f38055041e0cc43b3851f033f00040c1416393fe0d1a02ac0210226000412085e70bd6147c3b3805502c63534198818280ab147c0008c7d042a16dc0c18303060201ac032801103fa013c02a41638002058a0c1c26714be06820b1c51f03f20faa089c0210a3e080c3b3407587b60f7c2d486090bdd013628f856700e90086089854b1256000412081130042058c2f3841b009a0514107822511c5013628c89210c1e152c372800100fa12e41d185b30306232c0a58473090611ec6558435081a099c026872e82c7000412081130042152c16f860f0a32251c0a086e50002232c0a58367136632ac73b8267147212140608a5f136a1cba089c0210002090408981630bda17ac2f3892119ba09ec0fc8de51956056c05383ea82c7044c01080010482058c0be84b51c9505f64db8215097216ac6e84163800209042c88e4a8227000412081130bda24840108113000209042f585e70bda106c0b18145041e0b3c4714163800207e40cf41138042044c0a085531576232c0d541138042000412081f902fa044c6a584b3096a38dc0b182cd06ce250a166c8cb19563b3424280bb026638bc284872482c7099c2b38162833f01f40ad83ea82270084000824102fa07e40a588cb0ace38dc08a800104ce3b145718a83022505f60cf82150966283a010c0010482085c010817d0bda17ac2f381f319ba392c22a8145027a083c2558689078a01420bec00104820c3c010800104820b4c15386110ace152410b800119ba0d54725845501be12c423c825d0bde034c0be83850b520f5c72484dd059a30ac57c835318650b4e000821705dd0086000824105a617b42f585e703e6083c010807f8a96335a010c33103e604f40a2821700020c540108cd7059e120c2558ecd05da0f1463a826700fe23fc0d043158ace000410b81f907ae099c26e8c39180a05cc54642d380020904169830f8a32183c4a08b5e85a7000416982f7854e099c17842d38ace000417b8145027a0c3c1eb826705a50c3e63683da85ef085c000824103e61464177c26703f20a9c17782f194be03ea177c56704ce0f5c26e8c05176605b454642d389ba38dc61b42cf8aa231ea0f1c71103c61c52166c86b1016213c43785bf10da264a165c7670f3a0b943c541a9923a372c0d442c5858e2ca425b408385ee020a155ccfd1cf611ba106c20d055509b60eb84e8813f027c28e826d03f2159c3298c18838316f422181c0857f394416783de856b1bfc16c83da835b06b470c42b192ca1d4a155c3c301310a3e2d88a3484ff019c0348570847f151c11f425184a205ea12fc02d04290946000839f093a140c0bd825f04a202e409a88390b8e1234641425f852e229a128c5030e92171c05c8135091a343a05cc5db0172393a125c76d0ef20abc3af421d801e0f3210bc14106e908060a0833e83f70eec33f41cb8b462b1a0c9c3bf08d103d60e180f4832307840c840b99d7202e42e3874881731dcc05580010d5a3ae42ed80b90ac6064c2ef86f10d9226fc3bf419381561e6205cc00103260a5c75c87490b8e02e20d6c2b5056221e20c9c4191279053e3c584090ecd04be0358cbe825711640068ab282331da4203876a8217340c3f940bd90ba13741728848815702ac0c9837481731d0c3b987290f42094472140ab9a1202ac0a78deb02f6144400040ab817a176c0c980ab051e1192055c5db017a28ac09680ab040a3ae46fb812b102a046457a810b0dc2124c05c412b936e09fa08cc12f0232110c45685e310321bdc3168853119a22aa08cc8150bc61bdc3168d79061e15dc40240ab832602f451585db02f626dc13f84bd0156182c10a85ab0396)))) (q (q (q (ReplayFast.packedGroup 6 0x2220d2c08516f603a4093c47317a503b64288161096600c4044c0891646061c47d8b3881130b641a88cb5167101d60438bbf036e02145bd8065133e0c7c14c84fb19420f8403a8d5b07da2f4c5ae838319ee0584044812712f101d627d83e1063e019414c8ca1010e2efc0db808516f6267c0d28b5d00ea0df45e7835b191203b42118b730db62ce203ac3e1053233dc0b0808900ea25e20d2c08516f60f840438bbf036e0204574806f00c22f4c1c180e919f2387406280c908460a045b941a3936e18a20cfc3a908c9065e30789ce831b31ac6d241838b9a174c210418180be2c4c69089c482fb14842328b651206085a0b9ce870c1905be232851b058905ae1ad8c8912ae0b520abc07719f1048e22e837b0e0103d627585bb0a36143409189071b6903b62188ebc80cf0f4c16d4029802e1d9c014806702ae186c2b985f70b5a16943008011002a005c1998ca71cea000c31e830b031210ac2cc85850c6e079410f84e91ace0e9c262884901ea0a3423c864680cf17dc4c0894500bd00a64e28015002e05ac0148767002217dc2d685a5002a005c0768bed004e329c73a800309d218f4185806681db00a43b3863701da055e0b4805e81db087c30d85f70b5a16940088015002e0ccc6538e75000613a431e818100cf0c2421582350c8900a600885f7002a005c6de8db91302055c02186370c4e0e9c02f806700d607546b383331cea330c1a5821f000618f40cc83510702234c07680290a4d05ae20a81d11d320e9c0218cc3048a06620b4c00104cd050e2fb814310fa11943e880b11d95050e28c842a82770504055413184ce2f22095c14f15be38f2091c5df0b862232089c14302760062088c11102262a740b48a64822705cc66a4111982229e40b58bc2821f0004120410586f2351a081c5d7141501460968050812b0ee4529405184a217541d1825108b212742ed8ebb1c9e0254149865f00a102562ed82511d76393c09a8205197a0e8c24e81390306028463682ad1976100c08185b909120252081c4590b5a17dc2158dc50a2a017c16c8d130da209ac2af826c81f7160c2be40958946178a041c11306160c64525407d858e152203ac3f507e6049a034c02d0dd6051a02eccc50d3a0fa41bf8a1d13590116022805d0e590086033802080bb079c0ef8738808b078448a402180c207f2003c001000e099c52f83a6800f000412080210b9a0174003827b0922143c022861102090116287807d02f9001e000824100ba0084003804500d201142e6820f00ea00c41668147015e04a40e04075948601d42d985eb020901a610a8a2d104227ac10384e50532356c00c864903da00bc095404588b217a42f6860d104232ec4e383bb0062078a003c001048200842e68007041e2654022805d0c22068c2f74045800209042f68021000e083c2e6800101f5001e02e80010482008410a8007008a392c10385b70b9a01a404183eb1406018c03583af090638aa041c0551b7237b43464069842a115427282070b6e173468e806907d6280c03582fd0906004473888f880d336e4298868c809301245d88c0302da2a2a024c16f14ee05c45d2404584821734656400780ba000412085e90bda0114081800705790116000805d042a008412085130bd2392c03484cd09aa16d42db85cd04460114024828f1d623974098808303b20444715404588aa155c1c3825d008a0eba034c001048217b410a876704460bc202ec001048200842e6805d0bda17ac04a81050b66124424b8069021e00c416c87350dbd043e0008241004201742f685eb012a04142d98491067601a2082c20f0b9a0bb40e0861d199601ac1734069812a083c0008241004217344ca8095041e000412080210b9a25bc01080010482173402e85ed0bd6025410780690c3a00040cf81050e96112451c8535034e19343e387170ec6084439f41058002099c09a8acd0c9a1374087818d0e960b3c14986df101a041434780c1005a26d40d540698c3a16e424b82250b7204d40cf810f089228e4154827705261f2c05d806916d1043e201888710f2065c252887e812b0254000824104e6017204ac215041201742db8021000209042f684e50c921f2c04a820700fa1d9c2f58483021e0694000850103e6114c306882506de099c0918a5f01b618944da86c10e4a1c844f7871a83e707e41f588e702ad0696000824100ba0b3c01085ed0bd601f410a810f09ca081c23d860d119e02f41f581a502ae018c03582d2821f120c10485b709ca19243e58095040608940008d4904ce297c4da87190e3e1c8438a871b021e1c4203ec5cd03e60ba403e815703aa01ac1908d70820b041423e891b04f106ae0f387ce80bb000412080210b9a32b400082410bd20084287805d03561a044d283bb08a200c430681e386d20b620d5c00104820084287805d041e17340d58b2316de03ee07d87668357000412080210a1e0174107864b0b9a04fc1678705000208f407dc26714be25bc07d405d8002090401085cd195a00041208215127a08242db85e90042143c275864b0b9a088c02e81f90a02209409881ab0c16155c1af836f0f9610340918a5f01b6082c0f18909080906ae00084eb0c1a28e4229809514be352424281e280bb24f410482070b6e143c3258001059e0b5411e81ab0c16017421c8a5f0c9203ea0d5c1ab0102) (ReplayFast.packedGroup 6 0x1cc5e5899f01960c644f28bd5070e0c0c26684d117ae0b9c0e181bd1792073c5dd40cb80e6032c05b83e11796016c0708bcd070e1bf418182a30676060c0988481067617c421040e1967200ac02c80370c66017602e8b5c816f02dc5ae40cb94c62f2c59c8bd1079e0c5c4d28758816f2ce47508a63013b327431c8d250cd601640d780731796016c0748dfb17aa043413881dd11822efa039c05b167201cc5ae809d1d42349433580b700b2158205bc05b16ba027459c808b00122f3c1bd80e901ee254204ec3e107d213ec5e6408d87c213ea039cb39018a03340d5405b80122f3c59c812717a2016c1bc837d179a2f5c0398a63003e0bac3198cc5011a2f2c18f829916ba03b4750408d824e00245e7805b06fa2f5c0398bd11672298c00f82eb0c6a198c1e78295066e0ada039c08d17a1016e0398bd7024e2f4402d808d81c2298a02dc07317ae016c5e480e7024e2f445e98b39003a298c00f807705d6027431a8639036a06ec6aa866d177e357404680ff15d22dcc0ca80c709ae1b345e5408d81ce2ce406688fb0382041c0c38bbf04e220d2039cb39011a2ba4066807300b62f240e180e7024e2f445318d470bfe2d72046c08d1796049c5e880b714c600bc00e8311179a232c1b581a4816f016c5e481c301ce2ce4531801f00ee027666d82ea811b016c5e481c301ce049c5e8808994c60c5c03b807999b606c2032c08d16e5016e5e98101003a0e244c28bbb00122f3c381852b17ad0096289819680130024012832500b61aa45e9402581122ba403c8b7b167203340128bcb00560024071835114c627940c5405b80f22dec074808915d22ce4039805b07c201945ae408986c201e45bd8009147a038a03cc4830011016e00483330c92052c065402583c200260048bd300b62dcc0128ae917a20ccc531808900f22efc1b0816503fe2f34188809d018a03ba04ec3e31672232c05c8bcb079e03943e64009804a2ba41b08009002237ba004c00917960e3c59c805b16e602340128ae917a2007402780c50dba1944121834b084602dc0758b5c801300940048ae880b70094574801d070a0d8402d80c503b1016e00e802515d20d841c281d9004a2ba404e8bd306c20e145e880d516f60d2459c829105360a845e58bcd079e0c241f1805a813b10c40c4402597a22ce4012816b16f601cc06681d117a607545b9843119122f2c1e7809d16b907560b58b7b167203340ea8bd082d70ccc0b5847917a50746199816b94c601c4044416586c205ac1938bd514c601e45df81ff02c905ae1b083ff05420e344698b69026d052e2418b7b01ef01dc53140cb864a02265e78bd11672298c044839f06b60a1c5e58317079e1d62044c38514c600740658c89127e022410d81eb145e286418f81ff179a052c57440cb97a22ce400f8bcb062e00dc319869d0f9a36445e6408985360ea401f8b6914da0b542568a18807f298c044832d133e12cc01f86150b1e07b4306403f896600c4196803f05aa18c4636868102d500fe00e821b09660cb459c835106ce0dac574803f018a03340658b7b16e611e407b88ea807f01c459c801f007e190c33681d102d6147c65189e083db0d9c22882d483c72ce41f089a716b9074624181d116f5002600e83650536002432c41e183c20d6c071807483c30d6c6c8410989062f42071ca6301c60e1459c801d00ee042431c866d03a203140668ae903b3013c008834883a311cc4fc8bd2821301dc59c801f179a0e1400e8037060e279418983af053632245ea843305ba0222071cb3916e6023406380e314c6007c03b81090cd619a46b68d11006e02dc0e889e48213298c03b8b3916e6038c063810883ab038c59c808d16ba298c03b85ff09ae19945e580b703a3108c64441c180f61a120a5c1c116f6120c0a580f316b9052e5e8846302962f2a0e0cb3901d201cc06681090cd634945ae83e91c8103be59c808d06fe0f8c077842319122f2c3e6869f0db906c601182ea8357232c574413180020e1c4cf81ab0dfa0a9c1518977026106ae4cf806f040a04c652f8130834b0c7c27d83871372172423283ae83170344038864082d714940498bd481db0f841f282fd07262f4a072c913081d02262cc816080eb120c5bd406f86520fc41f68adc80cb03344228ea0803b01bc4cf8087010202145df8ae916f6298c00e807517ae03b40b68037172e0c1c07280e110a22a042c28065179a279404484b30eea35542928bbb02d606c45e783791a0d019603a8bd7010e2efc53188510b0a019403184cd0ad5038618b831b06222f2c5ea80e1179903b631a8d5514c602145bd808115d2021c5df8063167203342e788fb03162e5c0c38917177501d603a8bd1024e021c5df81b701022ba40428b7b00de0e0c0748d070d2e35543338b39019a23ec0ef810680eb01d45e58087177e06dc531808115d200740428b7b00de0c5c175863301da2f4c1c180e90d2d03b6037808115d202145bd80751796298c00e831705d603b45b980c909ae2ce2076c633010e2efc0db808516f601bc0d2806100c60e041be8bcd179e389c4fe4075810e2efc0db8a6301022ba400e808516f601bc03a8bcd070203b45e8831105d618cc0d2c69701cb03945ae40ed80ea2f341c08087177e06dc531808115d202145bd806f065606946838d5501d9022601888510966)) (q (ReplayFast.packedGroup 6 0x14643d140238052008c2cc83a9005214344aa851900a60e8c03a854b0c2a0eb4153807711be12a400884bf009e060466b848712aa06043998dfd021e352c52b800902f61d1c0a688d6804700dc01485190752014c1d180750c2a00fc24389450b0a166422a805b015612cc454802315322a6c5478a1f00e20d4c2058768804724340118b89189a31446258c0d187603a41c181b7062e01e2011c07111ea05244868c3d1602314c5c58c5700460d4c0748123036e01040ef86e880b71df43b2877105060abc54c8c0d02da30ec2598bb4807f18fc03f403b8002393a01bc0370a9600ec25e85ad12c500ee0a2803b006e114444a403b806e114419a842e806f1854029807508a200a428683a9007e0a9c28c84eb074612cc055803711ad00a602980750c2a00ec01484510836121a014c03b12ba152c046805b07520e8c03282d7005200ec20b83a9011601fc2fa408d8076105c1d48615011901c63ae833d0ead016e01d84170752152c30a808d096d00fe2288411090d00ee1d483a308ca00ec055812d027614cc215803f00b601fc71e8b0280b70e8c01d80ab027a18542a5812d08560ea4000817b040a119409d803f125e25d45a3805b0c1a10ec038812d0a022b5414240718432014c1d180750a9602745278b7d17262dfc59a807103722d6c4b98a5106ee0dec3618b8e813b0ea400080cd019228ec59d8b2702ce2d0467e80be807f10ac4d9403b8752119400083a30a9615cc04e82011a9200fc1208267109a00ec57b409d8002099404e87270ee21d94182877d0b7e1d3a04ec8170236098404e8765102e1df43b885bf055e19841ac8822813b09843e887f10fbe37d43f440659cfa12e201dc7f9106200ec457405380a601941d18e030202017c286827f0a961854068859900a50196032868680a70194343809d0746380c080805f00ea014c75b80e0813b014c2a586150b3a188413f405380a60274239864a813b014c28c829700ca152c30a82ab0d0e09fc2ce405380a60a5c03280a305560ea404e850d12e2231c343827f08e6273443481df106102760328e2907460a5c155854b0c2a16741cb870308e205ca029c47107460194701854b00a61a1c080805f1215014e2a586150746014c0328e29055616741ce870302e5014e30a83a31c06176c25f80651c52014c06280aa80cb0e8c701846b0a9618541d483ad08e201942c28599019611da032c54b00ca16b423b4065875a0e8c04e8065075211940298e030a9612e40c08476813b0eb4032846b08da07a40cf83a30a961854238809c81a3167423885948147028c06880d481c311c430a8b1b19f90356238859a81a30e8c701870d00bd032e2a5859d0a32187c02f846502022c4c04e8d4881470ea400086150a9611c41ce83a3014604040b940a38c2a15642a5890f0b3a14641ce83ad074611c41d484650a1a05f40298e030196028c0e98172819714342a58077018b06044e540a38ab2152c30a859d0a320e8c23883a908ca0e7423783ad0a1a05f402984731c06028c0818b131395028e2a5861507460e741338172813b05cc4c2888880eb0e8c2a5809d00ea028c0c084848147152c09b8944813b027403a819f1151027628c84170752120c0458ca480eb068c03a408d8b4e17c4045c95d000d01de46f8c8b054a12f203ac0751a0a01da03ac3a9000201d203bc54b026e18541d1839d08fe05ca03ac3a908ca120c1d682d1023a03e41d180ab0752366c2a5857300ea0904102803f17d2056408a82370bae1b1203ac0ab00ea3a3c11784bd02b200fc6f2407582ba0582039c8f314fd019628c841680bb30445f181671539016e092817f133a316a02cc4190591015e0968996807f057c6fc88d90a9605bc0a08533027a0514636833b027a051463682c11a820f545088d97030100de2a58a11026e37140a1863f04d20b9444e402f8ab6079c2bc401f9cca280a00ec0131355002602b802f00120c7c5e54009805e0c1c5318057006e2dec4cf832717aa05c45cb80090c6a03445748a2f085207fa004cb3900b22f441e78a6300122f3c14a8057005e007c183832717aa05c45cb803716f600743318ce3056e0d441a98ae91b46031406a80650db900be3b3802f1796298c01b8b7b062e0422017c057011a00bc02b801d070e016c01f83ae80b7267c01b8b7b06d21212017ca6300ae00dc5bd801d133e2f545ae802f15d2016c18d810880b72ce40458a6301a218cc66280a3108603cc5e48bd30e1a28ba017c36b005e02da02bcb5d179a00245e78b3914c6007c02d805d00ae3aaa02eca63179a00dc5bd83110211016e5ae8bcd07d20f9c5e98bd1006e11d45bd40578d461a2c64e863b00ae390202cc075006f016c0748009179e2ce40398bcb0056016402e809d060e0c945318bcd00ee00dc6b68104813b01cc5e5805b01d200245e78b39013a0224574409d80e602745e689e50195027602e805900122f3c02d837b01d200744cf809d03c6327407b84608197016459c8073179600ac02d80e900122f3c07b81051ada00dc531409d8dfa00441c3809d19ad02de1c3809d075e24ac027409d86de05444a7408986a61c2202ecbd100122f3c0398bcb00b60dec074808900b3298c02c8b3900e62f2c015805b013a02dc18380370c66032c02e8bcc81972ce41928bd11d5a2d7205bc0b707c2) (ReplayFast.packedGroup 6 0x39ac3768026801b32f40058031026a000c1028001027200347638b111a5a181402f8181044e33c4376812f1b4613a400d80d8801b081404e80030002072c0088227001a16b436984e8801b08ec37f84030b4600344a5401184761bfc20185a3040a1e2402f8155003e003611284890019002e65e8003040a12b409e84b31cf2137c113800b162a061433e805f0399002e65e84ad000612cc73c822709be04f4102800b1622014c02f400b997a12b400184b31cf2089c00a800b00be0e4448f400b995612b400184b31cf2055425a856506ce139c2b64005815a13e446b4003800a00440098299000634ec10280010fca00c4005401385321bf414c8d3b040a0004009806b025e0bec56940138532000c72982ff092224b40ce40039a76081400089c500ea08dc09782ff05fa0f840014011800a0a6402c800f053234ec102800100260bfc17e815307c208cc11b80030022252a009c013001e0a6469d820500020e34097805f046e08c401a815304760c043d189f301560b6a008c013001e0a6469d820505fe0bf40a98ac904660b6c11d87a30f4e02aa006c0930f4606fc25087988017165c7274005840a001400b801500220a8415182a50016017c006400b800a0a941518011002a005c102800100162714006c3c7085a0a9a005c2a10522005400b82050452089c472863d014a186c6788bed0dda04bc69c81990c6e010c04781211aee14a400d802b0d32357c00580c70f7d0016050820500020e1c37e88df07c2000c0028061001a0064016400d840a003456b4061840a13543c4402d8dfa028446f8001070e0f840018005005a08ec69d82050f1221d426d8255194e0214067804b82561e8a019c23b007500b611d820500021e240a984d9045a04fc727401982aa1e22006c4d90f11001600080a1070e237c37e83e1000601841138005039207f446d80710b1a1c3471c8cd71925001603083870002028446f86fd07c2000c102802d001a001407e8019006601e400984990dc222fa019c00102a206a200cc001014208ec72740058142018401686fd000a0834499847f01b9001600680a100c200b41c3800111be1bf41f08003040a1b5c106825b00322b5c10e8501000900360508061005a00cc0368001014201841028387005a34ec37e88df044e003402586d707c2000c11d813f0a02001420183ed07de0f7421b843519ae14d40408085815a1e8a040c23b0f4601be06d8d78800b096411d80011262001456a87a30e221c54056828a80db00040508061040a0e1c0168d3b0dfa237c113800d00961b5c1f080030476182c21d80a91b66020403681a903ae140458284eb099601bc1db8453000a36a456a8d790f450206102804b006636cc21d860b0476000409f850108a636a43858cd7000a2b540ed87a280970854269847f01ad003600680fd0da622fc05d844f0116037c23c848314a900b6102825f0dfa00b407e83870002237c1f080030476081405b83611c9e02440098079009623bc05f4079845a12440a3402d8476000437e8079041a00640168e4e80f30e1c00088df0dfa0f84001800f016e0db42148027843a33ba001c4c105c208640018075123e009c30d8637014a06cc03c8199140235dc08f812103ae15b4746804280f31b4c6bb4061870e0204043806103ca247a030c06111be081400086ed0f11018646f86fd014208140a984d509b2394c1168a5d0dc22b5c10a8227010a0204030823b027e1e8c05680c301ae001456a807881431bf40508001124d02861028934813b0284636408d826a2e8a045c5b3077e12ec270408391ba07e2020c5a50b5a10ac1ca812d09c2194c10f4025804a144c02040659102148421540598932237a02bc05709e213d43ca40578f2613fc3cd4005800a0be4099405188062bd40288057134901460288af500b2053a028c48d00a204b439e823f0e7a09441298ebb0ea9014657a8ab500a1015e3cc82c7029d0146028808d0f2210fc041840300ae04b43b585c50116265a028c0830806015c045840300ae020c046839f0ece1024128806503f612742fc85db09da1e140288b0d0baa2afa046c0830806015c046839f0a161c72046c0830806015c2858791087e1db2045c2ad138d020e3bb843f1c76046202bc0570e5211043c84057829e100c04185c515ea355c16182ad058e015c41d4083880624fc3f68445116101fe38a87130e4a1c8c0f382e280f332c472b4077815a177a017c53709ea00ba03ac5f71a263a8a014c08300510076006801c80cf0a7403340718b2602f2032c459057d016e24c8ae680ab114c0d3405380621f5a027c5f1008308ec28b8417000d00fe15d86a0806f01544de4029971a2e1c1868a4e8047152c09b8065009e00a41d1803f015600dc28684eb075200040a08501004617e40f8402380ea0e8c1d48029007e02ac254804f000205ec10281411a9204f40a2802305c2014c020805b126e0f1c060892480b70e8c01f83a9000202ac0a08029009e13ac28680650a0203d402085bb0046230c2f1805b0de2244417289f70a7a203a032c029007e02ac25983a90255016e01f80290a1a13ac1d189910a7622aa027c0290a3212fa020c0370052146425f87eb0052146425f83a3007e00dc28684eb0752010435886f90fea24144fa404180821f8415787d280832414085403f8052))) (q (q (ReplayFast.packedGroup 6 0x375400586f1004616ec00e88670f0e381200ec03100460114006800b1baa1bdc316812d0af500360078011004e00c4007844902f617dc05a8033006a00c400784490bee05ec05a8037108204b402885dd0de237543a1826f0019003e018813b003a003c39e401d805a00c4055826302f5003e1278031005a3754007801d114900b66ea879104de1cdc00787910e6e09bc01880ab1baa04d4011812d005a16ec4c885c710961ef40c88838805b00b437d8990806f00c435f8010806b253c66f403180621e62019c145015500c6128802b00161bc436480ad011a02e2016c5c70ff500ae1cf80108053107c0bb402788ce063c0c9401f83ce063200ec07d0021006e2268790803306b43b340158b9a184402740078006001a009c2b30ecd0046000800302f5001600286bf000500160118005092217540018511197a089c56784e105e600e2002c0230276000c65e823903f202ac2888d7d038a04f410284910baa002c37880ad0b7601144e88011000a140440a865a800b08144ba80031afa071409e84910baa115413e8097190e0f140fa8cd905460012008c3c51149003e00586f1001b16ec32d400b815a178c028892d001e000c00887911d76002c00a843d001a1e843aa80130f31003617a800d015a178c2018018802b0bd400680ad0bc6100c00a80198aa602ac00e803f022500560088015073e229200acebb001622ec45b885b002709340f3853f015a16ec4a9400d801a003c0088791087a1dfa008c0ad0bc60fdc71e400d801e1cf4008800b0f42150c00640119d762022007c0770b861e72006cebb001601dc2cf80ad0006011417a82570ab2262c11f879880170ea4001400582aa14442488b5f131a34d2001c7670026006c66b8005197a006400d823b0006182c007803d0006002c00c8005001e182c3038535197a08ec0098015026a100c00d800100b611cc2418069003e23e42bf838b0126003473c856d0b661224031833b075e054402a87a30a0212843678d78801b15fc006400f804612442588e791a6a00360aa898c800b004c00c801b000600340028473126e2cca002c00b001a2b7c65e823b000a004c00c8403003608140008cd7090611ec29a80270052003c09480110dc223e42808080805332f400c8013001608ec23d8483004e051c1cd80010036335c29a800d15be001420182050f4607bc280806e804f006c65e80190026002c001823b0a42335c0028015040a153c2aa819b0ace0ad4247400d997a0064009823b0016108422883dd07760ef46438ac50002002c0018cbd0476148400d801319ae01c421081f70052100c00280270bc61bc4364800d03421cf4000802b05621d42015c27505963042006ccbd0002000c00d801319ae01c4113800c804f32f411d87a2802b16a42eb8014803f138c26f85b3110a005619d8420802732f4005823b003e004c0258a92802732f411d80011c9e002c4d28013003e000c069801b197a08ec0138525051216642ca858f08ee11fc47a8455115205240058003002a30f45a28c4315fa311c074837f019a06dc0ab40278016000c0008217004607e402288f48027007c005800301a6006c65e823b00020e8c0098525042e12a411081f90ade1b140228c08803f002c00180d3197a08ec000801f00560e8c292821703f2009a015ccbd001608ec00180d30036007c4d2803b040a00ac011839d0b2a163c09b852108ee11fc22a85d51152058c0168a9b1496287c51980cd15a900b618b8b8b16962c046298c4b01d20222015c0d30002149401b8217004f011447a8a7880270e8c009401f86120c34005800301a632f411d80010076007c1d18525042e07e4013401f997a002c00180d3003608ec102801f08aa0b7c29285231d9a085c0a2813d096212a42ea89751bce12141e28c770185007e65e8a370016000c069823b000222a4510801f0a4a00dc10b8027808a29ea00fc00b0006034c00d82890b3216542c7847708fe2a9c53d8aa3002a06dc1c0807b01d2033467c401b8016000c31f863d00360c24322401b8c0a16bc65e823b0016000c239801b07ba108200dc5a50b5e100200cc0331979005600580030099004e18e85248023120466b86eb12f9002e6848cbd04760ab409a800b0b5216942e085d70022004c3d18051037e03c43cc4013802610841d18a1b192d004e1d18d4105a900460a08001004607e465e823b0016175404d822b0bae000c00282cb00b9002e65e823b040a0004005809b002212b425a8141002a089c00985b90c02330402089870b39004e008813d197a002c11d809b002612d42d787a7125e029c21086c5012e0d9c1b580dd090a2d0a00accbd001608ec04d8011002612d409e84ad0062081411b89b1198e396403583c5068236142b784210d8a02140674013896a04f42568031040a0b040098237198e01ac63682b8802704f411d8205044e011c63680990b7235840b78040802308140058cbd047601944ca8031053e0b6422b88810136000400880af0dbe019c1db83690746027c04180511c5d00461028065132a00c414f82d908ae04e42aa8cd71b1500361658110801700c4102800b001a067416a870500a60dac0c0400d801632f400180110272003475a835b1d8d0046018823b040a000405781471646325c11b805b0932115c29284e903ae161c07d8cfb03ca) (ReplayFast.packedGroup 4 0x24b40038a53006e00442d4800d00710046000845100220cb41ef4001804e0002010c02d02d100560108968800b00540024025804a0012014c02900fd00fe1678004804300a4010403d8052297a01dc517000900e62f78004806f184400240358052099a019c0290ea900c62878004805700a40fc40278bda001200ec029008900464968006801b0014496841d000f001c000400b8a82002a004c02915a100060008029005a297a000c0290001000e0018009150e00446164009801a009c5444003984e2a1400e8c24800300b41338005005a26e43088001138a000c004807119ad002600285f30b9a29fc60f801d002230747198c1a80070014308841f1559000600080090282000a004c005001218444ea8c7d042616dc2d586810be6107c16a802b183500260008003800a2fe402280251a9601cc0044001800a1844000841f0b010006000800314be00140018033002a000413380050a26045c01881c71ae900ce001800104ce23dc001800114bd00c653f8bab02da2fe2016cdf90009002e005857a805700641254029800200a40024027861a1d9a00ec3110ecd004618b8766801f13e43b3400d86121d9a005c5090ecd00163d1802b006204ec006800f0062008c00880b3000a3aec022800b105e13cc415400b801a003c0088031012a)) (q (ReplayFast.packedGroup 3 0x6000879d0f4200b401e80230f321534010802d074e00d4394874902ea092439e80b1003615a2000c79d00020044011802d0012005400e8027000e15140bc40018f3a1e84016803d004600ac010802d001e1e640098a8518520004001859911be2ffc00b816702b62f62003c007003100de01b8cdc8013001c0044035806e1ada015c00705a9009e003889a803b001c41e4015800e22da008c007117500160168015007a00d400280110091001601680051a9d0056016803d003a009c0168015000a015c1238bda804f2484015401d800a00b4123802d006a00f45ed8bc100ae248400e4011800a352a006c77f000f) (ReplayFast.packedGroup 2 0x401d879d000600b4019802f0e91000e3d083a9000300b401e80330002079c1268da50d2618b40058773000215cc00280030a3e093400685bf00420e9c0168037005211144c9803f0e79000e0008573000a00c4001853f0f31000e12680010ae60014275801e800300cc00080250f41))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27955 : (runProg 6 (evenMask 217) (s27955,get4 s27955 0) p27955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h74 h75 h76 h84 h90 h93 h94 h104 h112 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u29 := (R (R (R (R (R Z4825 u12 12) u63 63) u76 76) u93 93) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s27955 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5241,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1235,Z6660,Z1235,Z1235⟩,⟨(R Z2241 u75 75),Z7701,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5693,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1649,(R (R Z6844 u28 28) u68 68),Z1649,Z1649⟩,(R u112 (R u104 Z2497 104) 112),Z3589⟩,⟨⟨(R u71 Z751 71),(R Z6024 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u67 67),Z7018,(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2680,Z3873⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6340,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z7442,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2908,(R (R Z4868 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5284 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1363 u28 28),(R Z6727 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2292 u76 76),(R Z7764 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3321⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5729,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u65 Z1698 65),(R Z6872 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2582,Z3645⟩,⟨⟨(R u1 Z823 1),Z6100,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,(R Z7062 u74 74),Z1846,Z1846⟩,(R Z2716 u84 84),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1118,Z6416,Z1118,Z1118⟩,⟨(R u104 Z2068 104),Z7510,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u57 Z2945 57),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5480 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6762 u68 68) u75 75),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2358 62),Z7806,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3375⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5795 u63 63) u127 127),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1746,(R Z6895 u74 74),Z1746,Z1746⟩,Z2613,Z3754⟩,⟨⟨(R u90 Z908 90),(R Z6188 u75 75),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1893 u5 5),(R Z7126 u74 74),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u62 Z2786 62),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R u7 Z1148 7),Z6488,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z7579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3018,Z4985⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5642 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1578 u63 63),(R Z6807 u68 68),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7840,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3441⟩,⟨⟨Z705,(R (R Z5957 u68 68) u74 74),Z705,Z705⟩,⟨Z1765,Z6942,Z1765,Z1765⟩,Z2661,Z3826⟩,⟨⟨(R u20 Z971 20),Z6260,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z1954 104),(R Z7247 u75 75),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R Z2850 u63 63),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨(R u20 Z1195 20),(R Z6568 u28 28),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2189,Z7614,Z2189,Z2189⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5011 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5246 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6700,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2250,Z7708,Z2250,Z2250⟩,(R u126 Z3202 126)⟩,⟨⟨Z387,Z5699,Z387,Z387⟩,⟨(R Z1654 u94 94),(R Z6852 u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2507,Z3611⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z6040,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1820,(R (R Z7046 u74 74) u75 75),Z1820,Z1820⟩,(R u20 Z2685 20),Z3877⟩,⟨⟨Z1077,Z6356,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7468,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u104 Z2912 104),(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5304,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1374,(R (R Z6733 u68 68) u74 74),Z1374,Z1374⟩,⟨Z2313,Z7774,Z2313,Z2313⟩,Z3328⟩,⟨⟨(R Z519 u3 3),Z5744,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u65 Z1704 65),(R Z6883 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2590,Z3663⟩,⟨⟨(R u65 Z847 65),(R Z6120 u74 74),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,(R Z7068 u74 74),Z1852,Z1852⟩,(R u53 Z2731 53),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1126 u94 94),Z6436,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z7520,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u121 Z2956 121),Z4926⟩⟩,⟨⟨⟨Z291,(R (R Z5502 u63 63) u127 127),Z291,Z291⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z6785 u68 68),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7817,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3385⟩,⟨⟨Z654,(R (R Z5831 u63 63) u127 127),Z654,Z654⟩,⟨Z1753,(R Z6900 u74 74),Z1753,Z1753⟩,Z2635,Z3776⟩,⟨⟨(R u20 Z919 20),(R Z6204 u75 75),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7152 u74 74),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u62 Z2792 62),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z1163 71),Z6504,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,(R Z7588 u28 28),Z2131,Z2131⟩,(R u57 Z3033 57),Z4992⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5652 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6816 u68 68),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u112 Z2429 112),Z3470⟩,⟨⟨(R u7 Z714 7),(R Z5972 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u3 3),(R Z6961 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2665,Z3835⟩,⟨⟨(R u20 Z977 20),Z6280,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1962 104),Z7298,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z1206,Z6588,Z1206,Z1206⟩,⟨Z2207,Z7639,Z2207,Z2207⟩,Z3115,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5260,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z6713 u68 68) u74 74),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u112 Z2269 112),Z7716,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R u1 Z401 1),(R (R Z5706 u63 63) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1659,(R Z6857 u68 68),Z1659,Z1659⟩,(R u121 Z2535 121),Z3616⟩,⟨⟨(R u112 Z788 112),Z6056,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1827,(R (R Z7051 u74 74) u75 75),Z1827,Z1827⟩,Z2695,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z1102,Z6376,Z1102,Z1102⟩,⟨(R u71 Z2019 71),Z7484,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2917,(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5312 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1390 u75 75),(R (R Z6739 u68 68) u74 74),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2336,Z7783,Z2336,Z2336⟩,Z3339⟩,⟨⟨(R u29 Z609 29),(R (R Z5760 u63 63) u127 127),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1724,(R Z6887 u74 74),Z1724,Z1724⟩,Z2599,Z3713⟩,⟨⟨(R u65 Z854 65),(R Z6144 u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1861 104),(R Z7075 u74 74),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),Z6452,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z7537,Z2083,Z2083⟩,(R u121 Z2960 121),Z4932⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5597 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6793 u68 68),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7822,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3412⟩,⟨⟨Z667,(R (R Z5861 u63 63) u127 127),Z667,Z667⟩,⟨Z1757,Z6924,Z1757,Z1757⟩,Z2647,Z3783⟩,⟨⟨Z956,(R Z6228 u75 75),Z956,Z956⟩,⟨Z1924,(R Z7159 u74 74),Z1924,Z1924⟩,(R u126 Z2815 126),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u71 Z1171 71),Z6528,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,(R Z7593 u28 28),Z2157,Z2157⟩,(R u121 Z3048 121),Z5000⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5661,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1606,(R Z6825 u68 68),Z1606,Z1606⟩,(R u112 (R u104 Z2482 104) 112),Z3503⟩,⟨⟨(R u7 Z722 7),(R Z5988 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,Z6980,Z1794,Z1794⟩,(R u20 Z2670 20),Z3859⟩,⟨⟨(R u20 Z986 20),Z6296,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1968,Z7305,Z1968,Z1968⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z1223,Z6604,Z1223,Z1223⟩,⟨Z2223,Z7665,Z2223,Z2223⟩,(R Z3119 u122 122),Z5034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5267 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1341,(R Z6718 u68 68),Z1341,Z1341⟩,⟨(R u112 Z2279 112),Z7732,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R (R Z436 u74 74) u75 75),Z5712,(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨(R u65 Z1689 65),(R Z6863 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2548 121),Z3632⟩,⟨⟨(R u112 Z800 112),Z6072,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1834,(R Z7057 u74 74),Z1834,Z1834⟩,Z2703,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z1108,Z6400,Z1108,Z1108⟩,⟨(R u112 (R u104 Z2058 104) 112),Z7497,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,(R u104 Z2923 104),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5463 u63 63) u127 127),Z247,Z247⟩,⟨(R u90 Z1421 90),(R (R Z6745 u68 68) u74 74),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2346,Z7796,Z2346,Z2346⟩,Z3355⟩,⟨⟨Z632,(R (R Z5782 u63 63) u127 127),Z632,Z632⟩,⟨Z1735,(R (R Z6891 u28 28) u74 74),Z1735,Z1735⟩,(R Z2608 u122 122),Z3735⟩,⟨⟨(R u90 Z895 90),(R Z6172 u75 75),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1876,(R (R Z7097 u28 28) u74 74),Z1876,Z1876⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u7 Z1141 7),Z6468,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z7566,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u121 Z2964 121) u122 122),Z4955⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5614,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1553,(R Z6797 u68 68),Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z7832,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3425⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5872 u63 63) u127 127),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1761,Z6933,Z1761,Z1761⟩,Z2655,Z3803⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6244,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1950 u40 40),(R Z7170 u74 74),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2825,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z1177,(R Z6548 u28 28),Z1177,Z1177⟩,⟨(R (R Z2185 u74 74) u122 122),Z7597,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R Z3069 u127 127),Z5004⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5671 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6832 u68 68),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u112 (R u104 Z2489 104) 112),Z3550⟩,⟨⟨(R u71 Z739 71),(R Z6004 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1805,Z7008,Z1805,Z1805⟩,(R u20 Z2676 20),Z3863⟩,⟨⟨Z1024,(R Z6312 u28 28),Z1024,Z1024⟩,⟨(R u7 Z1990 7),Z7412,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2900 u64 64),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R Z1230 u84 84),Z6632,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2237 u75 75),(R Z7688 u28 28),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u62 Z3191 62),(R (R Z5056 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5242,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6664,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2242,Z7703,Z2242,Z2242⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z368 71),Z5695,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1650,(R (R Z6846 u28 28) u68 68),Z1650,Z1650⟩,(R u112 (R u104 Z2498 104) 112),Z3591⟩,⟨⟨(R Z754 u75 75),(R Z6028 u68 68),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1816 u67 67),Z7032,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u20 Z2681 20),Z3874⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6344,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z7461,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2909,(R (R Z4870 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5290,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,(R Z6729 u68 68),Z1368,Z1368⟩,⟨Z2295,(R Z7765 u28 28),Z2295,Z2295⟩,Z3322⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5730,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u65 Z1700 65),(R Z6878 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2584,Z3647⟩,⟨⟨(R u65 Z840 65),(R (R Z6104 u74 74) u75 75),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R Z7064 u74 74),Z1847,Z1847⟩,(R Z2717 u84 84),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1121,Z6420,Z1121,Z1121⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z7512 u28 28),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R (R u57 Z2948 57) u61 61),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5485,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u29 Z1450 29),(R Z6764 u68 68),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u62 Z2365 62),Z7812,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3376⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z5810 u63 63) u127 127),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1749,(R Z6897 u74 74),Z1749,Z1749⟩,Z2620,Z3756⟩,⟨⟨Z909,(R Z6192 u75 75),Z909,Z909⟩,⟨Z1898,(R Z7141 u74 74),Z1898,Z1898⟩,(R u62 Z2787 62),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R u7 Z1149 7),Z6492,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z7581,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3020 57),Z4989⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5646 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1584,(R (R Z6808 u28 28) u68 68),Z1584,Z1584⟩,⟨(R (R Z2426 u48 48) u63 63),Z7849,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3443⟩,⟨⟨(R u7 Z707 7),(R (R Z5960 u68 68) u74 74),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,Z6955,Z1770,Z1770⟩,Z2662,Z3829⟩,⟨⟨(R u20 Z973 20),Z6264,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1956,(R Z7288 u75 75),Z1956,Z1956⟩,Z2857,(R (R Z4846 u12 12) u76 76)⟩,⟨⟨Z1197,Z6572,Z1197,Z1197⟩,⟨Z2194,Z7616,Z2194,Z2194⟩,(R (R Z3097 u28 28) u64 64),Z5013⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5247,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1276 121),Z6704,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z7710,Z2256,Z2256⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z389 1),Z5700,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1655 u94 94),(R Z6854 u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u57 Z2509 57),Z3613⟩,⟨⟨(R Z782 u48 48),Z6044,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1821,(R (R Z7047 u74 74) u75 75),Z1821,Z1821⟩,(R u20 Z2686 20),Z3878⟩,⟨⟨Z1079,Z6360,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7470,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z2913,(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5306 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1376,(R (R Z6735 u68 68) u74 74),Z1376,Z1376⟩,⟨(R Z2316 u61 61),Z7775,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3333⟩,⟨⟨Z599,(R (R Z5746 u63 63) u127 127),Z599,Z599⟩,⟨Z1706,(R (R Z6884 u74 74) u75 75),Z1706,Z1706⟩,Z2593,Z3675⟩,⟨⟨(R u65 Z849 65),(R Z6124 u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1855 104),(R Z7069 u74 74),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u53 Z2735 53),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R Z1127 u94 94),Z6440,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z7522 u28 28),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,(R u121 Z2957 121),Z4927⟩⟩,⟨⟨⟨Z293,(R (R Z5507 u63 63) u127 127),Z293,Z293⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z6786 u68 68),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u126 Z2380 126),Z7819,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3386⟩,⟨⟨Z657,Z5854,Z657,Z657⟩,⟨Z1754,Z6918,Z1754,Z1754⟩,Z2642,Z3778⟩,⟨⟨(R u20 Z922 20),(R Z6208 u75 75),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7154 u74 74),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u126 Z2809 126),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u71 Z1165 71),Z6508,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z7589 u28 28),Z2136,Z2136⟩,(R u57 Z3034 57),Z4993⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5653,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6817 u68 68),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u112 Z2432 112),Z3471⟩,⟨⟨(R u7 Z716 7),(R Z5976 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u3 3),Z6969,(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2666,Z3839⟩,⟨⟨(R u20 Z980 20),Z6284,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z1963 104),Z7299,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z2874 u117 117),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨Z1210,Z6592,Z1210,Z1210⟩,⟨Z2208,Z7641,Z2208,Z2208⟩,Z3116,(R (R Z5020 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5262,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z6715 u68 68),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2270,Z7717,Z2270,Z2270⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z404 1),(R (R Z5707 u63 63) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1663 1),(R Z6859 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2541 121),Z3617⟩,⟨⟨(R u112 Z794 112),Z6060,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1828,(R Z7054 u74 74),Z1828,Z1828⟩,Z2697,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z1103,Z6380,Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z7486,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u104 Z2920 104),(R (R Z4889 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z5431,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1391 u75 75),(R (R Z6741 u68 68) u74 74),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2339,Z7786,Z2339,Z2339⟩,Z3351⟩,⟨⟨(R u29 Z615 29),Z5762,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1726,(R Z6888 u74 74),Z1726,Z1726⟩,Z2602,Z3725⟩,⟨⟨(R u65 Z856 65),(R Z6148 u74 74),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z7078 u74 74),Z1871,Z1871⟩,(R (R u53 Z2744 53) u61 61),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),(R Z6456 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z7538,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2961 121),Z4934⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5607 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u62 Z1515 62),(R Z6794 u68 68),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7827,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3413⟩,⟨⟨Z669,Z5866,Z669,Z669⟩,⟨Z1758,Z6925,Z1758,Z1758⟩,Z2648,Z3784⟩,⟨⟨Z958,(R Z6232 u75 75),Z958,Z958⟩,⟨Z1931,(R Z7160 u74 74),Z1931,Z1931⟩,(R u126 Z2816 126),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R u71 Z1172 71),Z6532,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,(R Z7594 u28 28),Z2164,Z2164⟩,(R u121 Z3058 121),(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5662 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1609,(R Z6827 u68 68),Z1609,Z1609⟩,(R u112 (R u104 Z2485 104) 112),Z3505⟩,⟨⟨(R u7 Z723 7),(R (R Z5992 u28 28) u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,Z6988,Z1797,Z1797⟩,Z2671,Z3860⟩,⟨⟨(R u20 Z989 20),Z6300,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1969,(R Z7322 u28 28),Z1969,Z1969⟩,Z2878,(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1224,Z6608,Z1224,Z1224⟩,⟨Z2226,Z7671,Z2226,Z2226⟩,(R Z3120 u122 122),(R (R Z5035 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5271,Z35,Z35⟩,⟨Z1353,(R Z6719 u68 68),Z1353,Z1353⟩,⟨(R u112 Z2280 112),(R Z7733 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3318⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5716 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z1692 65),(R Z6865 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2556 u117 117),Z3633⟩,⟨⟨(R u112 Z804 112),Z6076,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1838,(R Z7059 u74 74),Z1838,Z1838⟩,Z2704,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z1109,Z6404,Z1109,Z1109⟩,⟨(R u112 (R u104 Z2061 104) 112),Z7499,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u104 Z2924 104),(R (R Z4895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z5467,Z267,Z267⟩,⟨(R u90 Z1424 90),(R (R Z6746 u68 68) u74 74),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,Z7797,Z2348,Z2348⟩,Z3359⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5787 u63 63) u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1741,(R Z6892 u74 74),Z1741,Z1741⟩,(R Z2610 u122 122),Z3750⟩,⟨⟨Z897,(R Z6176 u75 75),Z897,Z897⟩,⟨(R u53 Z1877 53),(R Z7105 u74 74),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u62 (R u53 Z2780 53) 62),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u7 Z1143 7),Z6472,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z7568 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2966 57) 62),Z4958⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5616 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u29 Z1554 29),(R Z6802 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 Z2394 126),Z7837,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3427⟩,⟨⟨(R Z702 u94 94),Z5902,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1762,Z6937,Z1762,Z1762⟩,Z2658,Z3806⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6248,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 Z1951 104),(R Z7200 u75 75),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u53 Z2826 53),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨Z1182,(R Z6556 u28 28),Z1182,Z1182⟩,⟨(R (R Z2186 u74 74) u122 122),Z7603,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3071,Z5006⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5679 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1637,(R Z6835 u68 68),Z1637,Z1637⟩,(R u112 (R u104 Z2491 104) 112),Z3572⟩,⟨⟨(R u71 Z740 71),(R Z6008 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1808,Z7010,Z1808,Z1808⟩,Z2677,Z3864⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z6316,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u7 Z1992 7),(R Z7413 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2904 u40 40) u64 64),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R Z1231 u84 84),Z6644,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2238 u75 75),(R Z7693 u28 28),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u62 Z3192 62),(R (R Z5221 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5244,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6668,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2244,Z7704,Z2244,Z2244⟩,(R u126 Z3198 126)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5696,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1651,(R Z6848 u68 68),Z1651,Z1651⟩,(R u112 (R u104 Z2500 104) 112),Z3609⟩,⟨⟨Z758,(R Z6032 u74 74),Z758,Z758⟩,⟨(R Z1817 u67 67),(R (R Z7037 u74 74) u75 75),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u20 Z2682 20),Z3875⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6348,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7464,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u104 Z2910 104),(R (R Z4871 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5300,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,(R (R (R Z6731 u68 68) u74 74) u75 75),Z1369,Z1369⟩,⟨Z2304,Z7769,Z2304,Z2304⟩,Z3323⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5731 u63 63) u127 127),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u65 Z1701 65),(R Z6879 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2585,Z3651⟩,⟨⟨(R u65 Z843 65),(R Z6108 u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1849 104),(R Z7065 u74 74),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R Z2718 u84 84),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R Z1123 u94 94),Z6424,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7513,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u121 Z2954 121),Z4922⟩⟩,⟨⟨⟨Z287,(R (R Z5487 u63 63) u127 127),Z287,Z287⟩,⟨(R u29 Z1461 29),(R Z6780 u68 68),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2367 62),Z7813,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3382⟩,⟨⟨Z652,(R (R Z5815 u63 63) u127 127),Z652,Z652⟩,⟨Z1750,(R Z6898 u74 74),Z1750,Z1750⟩,Z2632,Z3763⟩,⟨⟨(R u90 Z910 90),(R (R Z6196 u28 28) u75 75),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1902,(R Z7148 u74 74),Z1902,Z1902⟩,(R u62 Z2789 62),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u71 Z1158 71),(R Z6496 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z7584,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3021 57),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5650,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1585,(R Z6811 u68 68),Z1585,Z1585⟩,⟨(R Z2427 u63 63),Z7851,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3445⟩,⟨⟨(R u7 Z710 7),(R (R Z5964 u68 68) u75 75),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6957,Z1773,Z1773⟩,Z2663,Z3830⟩,⟨⟨(R u20 Z974 20),Z6268,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1957,Z7293,Z1957,Z1957⟩,Z2858,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u20 Z1199 20),Z6576,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2196,Z7628,Z2196,Z2196⟩,Z3104,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5252,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1277 121),Z6708,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7712,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5701 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1656 u94 94),(R Z6855 u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 (R u53 Z2512 53) 57),Z3614⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z6048,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1822,(R (R Z7049 u74 74) u75 75),Z1822,Z1822⟩,Z2693,Z3879⟩,⟨⟨Z1082,(R Z6364 u28 28),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z7472,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u104 Z2914 104),(R (R Z4880 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5310,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1378,(R (R Z6736 u68 68) u74 74),Z1378,Z1378⟩,⟨(R Z2320 u61 61),Z7778,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3335⟩,⟨⟨(R u29 Z605 29),(R (R Z5751 u63 63) u127 127),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1712,(R Z6885 u74 74),Z1712,Z1712⟩,Z2596,Z3677⟩,⟨⟨(R u65 Z851 65),(R Z6128 u74 74),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1856 104),(R Z7073 u74 74),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u53 Z2738 53),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R Z1128 u94 94),Z6444,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z7529 u28 28),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u121 Z2958 121),Z4929⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5508 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6789 u68 68),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u126 Z2382 126),Z7820,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3388⟩,⟨⟨Z663,Z5855,Z663,Z663⟩,⟨Z1755,Z6919,Z1755,Z1755⟩,Z2645,Z3780⟩,⟨⟨(R u20 Z926 20),(R Z6212 u75 75),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7155 u74 74),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 Z2812 126),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u71 Z1167 71),Z6512,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,(R Z7590 u28 28),Z2138,Z2138⟩,(R u121 Z3046 121),Z4994⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5655,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1604 u127 127),(R Z6818 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u112 Z2434 112),Z3472⟩,⟨⟨(R u7 Z719 7),(R Z5980 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u3 3),Z6974,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2668,Z3854⟩,⟨⟨(R u20 Z982 20),Z6288,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1965 104),Z7300,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z1212,Z6596,Z1212,Z1212⟩,⟨Z2217,Z7654,Z2217,Z2217⟩,Z3117,(R (R Z5028 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5265,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z6716 u68 68),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u112 Z2273 112),Z7728,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨(R u65 Z430 65),Z5709,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),(R Z6861 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2542 121),Z3619⟩,⟨⟨Z798,(R Z6064 u28 28),Z798,Z798⟩,⟨Z1832,(R Z7055 u74 74),Z1832,Z1832⟩,Z2698,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z1105,Z6392,Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z7490,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u104 Z2921 104),(R (R Z4891 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5442 u63 63) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1392 u75 75),(R (R Z6742 u68 68) u74 74),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2342,Z7792,Z2342,Z2342⟩,Z3352⟩,⟨⟨(R u29 Z618 29),(R (R Z5767 u63 63) u127 127),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1729,(R Z6889 u74 74),Z1729,Z1729⟩,Z2605,Z3727⟩,⟨⟨Z864,(R Z6160 u74 74),Z864,Z864⟩,⟨Z1873,(R Z7080 u74 74),Z1873,Z1873⟩,Z2772,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u7 Z1137 7),Z6460,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z7546,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2962 121),Z4935⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5611,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u62 Z1516 62),(R Z6795 u68 68),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7828,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3415⟩,⟨⟨Z680,(R (R Z5867 u63 63) u127 127),Z680,Z680⟩,⟨Z1759,Z6928,Z1759,Z1759⟩,Z2649,Z3786⟩,⟨⟨Z961,Z6236,Z961,Z961⟩,⟨Z1933,(R Z7161 u74 74),Z1933,Z1933⟩,(R u126 Z2818 126),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z1174 71),(R Z6536 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,(R Z7595 u28 28),Z2173,Z2173⟩,(R u121 Z3059 121),Z5002⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5664,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1614,(R (R Z6829 u28 28) u68 68),Z1614,Z1614⟩,(R u112 Z2487 112),Z3515⟩,⟨⟨(R u7 Z725 7),(R Z5996 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1799,Z6990,Z1799,Z1799⟩,(R u20 Z2673 20),Z3861⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6304,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1975,Z7375,Z1975,Z1975⟩,Z2885,(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z1228,Z6620,Z1228,Z1228⟩,⟨Z2232,Z7683,Z2232,Z2232⟩,(R Z3123 u122 122),(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5276 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,(R Z6720 u68 68),Z1358,Z1358⟩,⟨Z2282,(R Z7734 u28 28),Z2282,Z2282⟩,Z3319⟩,⟨⟨(R Z462 u12 12),Z5723,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1694 65),(R Z6867 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2560,Z3642⟩,⟨⟨(R Z805 u76 76),Z6080,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1839 u40 40),(R Z7060 u74 74),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R Z2714 u84 84),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z1114,Z6408,Z1114,Z1114⟩,⟨(R u112 (R u104 Z2064 104) 112),Z7500,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z2926,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5472 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1427,(R (R Z6747 u68 68) u74 74),Z1427,Z1427⟩,⟨(R u62 Z2354 62),Z7799,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3372⟩,⟨⟨(R Z647 u69 69),Z5793,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1743,(R Z6893 u74 74),Z1743,Z1743⟩,(R Z2611 u122 122),Z3752⟩,⟨⟨(R u90 Z899 90),(R Z6180 u75 75),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u53 Z1879 53),(R Z7111 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u62 (R u53 Z2781 53) 62),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1145 7),Z6480,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z7572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5624 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1558,(R Z6804 u68 68),Z1558,Z1558⟩,⟨Z2401,Z7838,Z2401,Z2401⟩,Z3428⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5910,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1763,Z6938,Z1763,Z1763⟩,Z2659,Z3823⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6252,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u104 Z1952 104),(R (R Z7217 u28 28) u75 75),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u53 Z2828 53),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u20 Z1187 20),(R Z6560 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2187 u74 74) u122 122),Z7608,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R Z3092 u64 64),Z5007⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5685,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1638,(R Z6837 u68 68),Z1638,Z1638⟩,(R u112 Z2493 112),Z3574⟩,⟨⟨(R u71 Z745 71),(R Z6016 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1813 u67 67),Z7012,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2678,Z3866⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z6324,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u7 Z1993 7),Z7421,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2905,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R Z1233 u84 84),Z6648,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2239 u75 75),(R Z7695 u28 28),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u62 Z3193 62),Z5235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6672,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2245,Z7705,Z2245,Z2245⟩,(R u126 Z3201 126)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5697 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1653 u94 94),(R Z6849 u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u112 Z2503 112),Z3610⟩,⟨⟨(R Z779 u12 12),(R Z6036 u75 75),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1818,(R (R Z7038 u74 74) u75 75),Z1818,Z1818⟩,(R u20 Z2684 20),Z3876⟩,⟨⟨Z1076,Z6352,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7466,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z2911,(R (R Z4873 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5301,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1372,(R (R Z6732 u68 68) u74 74),Z1372,Z1372⟩,⟨Z2310,Z7772,Z2310,Z2310⟩,Z3326⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5740,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u65 Z1703 65),(R Z6880 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2586,Z3658⟩,⟨⟨(R u65 Z845 65),(R Z6112 u74 74),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1850 104),(R Z7066 u74 74),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u53 Z2722 53),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R Z1124 u94 94),Z6428,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2072 104),Z7518,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u121 Z2955 121),Z4924⟩⟩,⟨⟨⟨Z290,(R (R Z5498 u63 63) u127 127),Z290,Z290⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z6782 u68 68),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u62 Z2368 62),Z7814,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3384⟩,⟨⟨Z653,(R (R Z5816 u63 63) u127 127),Z653,Z653⟩,⟨Z1752,(R Z6899 u74 74),Z1752,Z1752⟩,Z2634,Z3775⟩,⟨⟨(R Z913 u84 84),(R Z6200 u75 75),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1919 u69 69),(R Z7150 u74 74),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u62 Z2790 62),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R u71 Z1161 71),Z6500,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z7586,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3022 57),Z4991⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5651 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6814 u68 68),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u112 Z2428 112),Z7852,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3469⟩,⟨⟨(R u7 Z713 7),(R Z5968 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u3 3),Z6960,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2664,Z3833⟩,⟨⟨(R u20 Z976 20),Z6272,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z1961 104),Z7294,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R Z2872 u117 117) u127 127),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z1200 20),Z6580,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2198,Z7632,Z2198,Z2198⟩,Z3107,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5259,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1316 90),Z6712,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2266 u12 12),Z7714,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u1 Z398 1),Z5705,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1658 u94 94),(R Z6856 u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u57 (R u53 Z2518 53) 57),Z3615⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z6052,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1826,(R (R Z7050 u74 74) u75 75),Z1826,Z1826⟩,Z2694,Z3881⟩,⟨⟨Z1088,Z6368,Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z7477,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u104 Z2916 104),(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5311 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1388 u75 75),(R (R Z6737 u68 68) u74 74),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2334,Z7780,Z2334,Z2334⟩,Z3337⟩,⟨⟨Z606,(R (R Z5752 u63 63) u127 127),Z606,Z606⟩,⟨Z1723,(R Z6886 u74 74),Z1723,Z1723⟩,Z2598,Z3708⟩,⟨⟨(R u65 Z853 65),(R Z6136 u74 74),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,(R Z7074 u74 74),Z1858,Z1858⟩,(R (R u53 Z2740 53) u61 61),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z1129,Z6448,Z1129,Z1129⟩,⟨(R u104 Z2079 104),Z7535,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u121 Z2959 121),Z4931⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5587,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6791 u68 68),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u126 Z2384 126),Z7821,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3390⟩,⟨⟨Z666,Z5860,Z666,Z666⟩,⟨Z1756,Z6923,Z1756,Z1756⟩,Z2646,Z3782⟩,⟨⟨(R Z943 u3 3),(R Z6224 u75 75),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7156 u74 74),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 Z2813 126),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R u71 Z1169 71),Z6524,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R Z7591 u28 28),Z2151,Z2151⟩,(R u121 Z3047 121),Z4999⟩⟩,⟨⟨⟨Z334,Z5660,Z334,Z334⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6821 u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2453 u127 127),Z3501⟩,⟨⟨(R u7 Z720 7),(R Z5984 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1793,Z6978,Z1793,Z1793⟩,Z2669,Z3858⟩,⟨⟨(R u20 Z983 20),Z6292,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z1966 104),Z7303,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z2876 u127 127),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨Z1217,Z6600,Z1217,Z1217⟩,⟨Z2220,Z7656,Z2220,Z2220⟩,(R Z3118 u122 122),Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5266,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z6717 u68 68),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u112 Z2274 112),Z7729,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z431 65),Z5711,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R Z6862 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2547 121),Z3620⟩,⟨⟨(R u112 Z799 112),Z6068,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1833,(R Z7056 u74 74),Z1833,Z1833⟩,Z2700,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1106,Z6396,Z1106,Z1106⟩,⟨(R u71 Z2023 71),(R Z7491 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2922,(R (R Z4892 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5453 u63 63) u127 127),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1393 u75 75),(R (R Z6744 u68 68) u74 74),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2344,Z7793,Z2344,Z2344⟩,Z3353⟩,⟨⟨(R Z621 u5 5),(R (R Z5778 u63 63) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1734,(R Z6890 u74 74),Z1734,Z1734⟩,(R Z2607 u122 122),Z3733⟩,⟨⟨(R u20 Z877 20),(R Z6168 u74 74),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u53 Z1874 53),(R Z7096 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u62 (R u53 Z2774 53) 62),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u7 Z1139 7),Z6464,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z7562,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2963 121),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5612,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 Z1520 62),(R (R Z6796 u28 28) u68 68),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),Z7829,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3422⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5868 u63 63) u127 127),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1760,Z6932,Z1760,Z1760⟩,Z2652,Z3789⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6240,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1949,(R Z7168 u74 74),Z1949,Z1949⟩,(R Z2821 u117 117),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u71 Z1175 71),(R Z6544 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u122 122),(R Z7596 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3060 121),Z5003⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5666,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6830 u68 68),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u112 (R u104 Z2488 104) 112),Z3531⟩,⟨⟨(R u71 Z733 71),(R Z6000 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1803,(R Z6992 u28 28),Z1803,Z1803⟩,(R u20 Z2675 20),Z3862⟩,⟨⟨Z1023,Z6308,Z1023,Z1023⟩,⟨Z1977,Z7393,Z1977,Z1977⟩,(R (R Z2899 u40 40) u64 64),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R Z1229 u84 84),Z6628,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2236,Z7685,Z2236,Z2236⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5055 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5277,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,(R Z6724 u68 68),Z1360,Z1360⟩,⟨(R u112 Z2285 112),(R Z7737 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3320⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5726,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u65 Z1695 65),(R Z6870 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2581,Z3644⟩,⟨⟨Z811,Z6092,Z811,Z811⟩,⟨(R u104 Z1845 104),(R Z7061 u74 74),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2715 u84 84),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z1115,(R Z6412 u28 28),Z1115,Z1115⟩,⟨(R u112 (R u104 Z2067 104) 112),Z7508,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R u57 Z2939 57),(R (R Z4901 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5476,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u90 Z1433 90),(R (R Z6760 u68 68) u75 75),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2356 62),Z7801,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3373⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5794,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1744,(R Z6894 u74 74),Z1744,Z1744⟩,(R Z2612 u122 122),Z3753⟩,⟨⟨(R u90 Z907 90),(R Z6184 u75 75),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u53 Z1885 53),(R Z7120 u74 74),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u62 Z2783 62),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R u7 Z1146 7),Z6484,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R Z7578 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2971 57) 62),Z4979⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5631 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u29 Z1564 29),(R Z6805 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2423 u48 48),Z7839,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3430⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5956 u68 68),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1764,Z6939,Z1764,Z1764⟩,Z2660,Z3824⟩,⟨⟨(R Z969 u67 67),(R Z6256 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u104 Z1953 104),(R Z7232 u75 75),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u53 Z2837 53),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u20 Z1193 20),(R Z6564 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2188 u74 74) u122 122),Z7610,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R (R Z3093 u28 28) u64 64),Z5010⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5686 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1640,(R (R Z6839 u28 28) u68 68),Z1640,Z1640⟩,(R u112 (R u104 Z2495 104) 112),Z3579⟩,⟨⟨(R u71 Z746 71),(R Z6020 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u67 67),Z7015,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u20 Z2679 20),Z3868⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6328,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z7432,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u104 Z2907 104),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1234 u84 84),Z6652,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2240 u75 75),Z7697,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5237⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27955 ok27955)
