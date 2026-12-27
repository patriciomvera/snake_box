import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22377 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 137997836255240) (lf 286725) (lf 286725)) (node (lf 12349489316) (lf 972888576092618772) (lf 12349489316) (lf 12349489316)) (lf 6241869853) (lf 3244383)) (node (node (lf 2214731785) (lf 1130494776672829472) (lf 2214731785) (lf 2214731785)) (node (lf 125908377182403) (lf 104465954111536) (lf 125908377182403) (lf 125908377182403)) (lf 135255904018598) (lf 7822284264148849655836)) (node (node (lf 121506840682637) (lf 630578715964833800) (lf 121506840682637) (lf 121506840682637)) (lf 1679437) (lf 140753461969072) (lf 136353669906516)) (node (node (lf 15436464295) (lf 76970511728652) (lf 15436464295) (lf 15436464295)) (lf 102762974726248130400632900) (lf 3178761) (lf 9150620994035402981440))) (node (node (node (lf 4630585349) (lf 1130488178260787212) (lf 4630585349) (lf 4630585349)) (node (lf 4362575901) (lf 855771900465643546) (lf 4362575901) (lf 4362575901)) (lf 12913148743045081579550) (lf 3482023)) (node (node (lf 1812111379) (lf 1130525563267301412) (lf 1812111379) (lf 1812111379)) (node (lf 8412670172896167501956) (lf 111063425941578) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407411962059) (lf 9150539909450900865052)) (node (node (lf 14966595743) (lf 7969669054559328321544) (lf 14966595743) (lf 14966595743)) (lf 114912724033677) (lf 991349) (lf 136355146301546)) (node (node (lf 59926672416811) (lf 720652910891106316) (lf 59926672416811) (lf 59926672416811)) (lf 135804653084887) (lf 3211559) (lf 8412670172889455689804))) (node (node (node (lf 13422952585) (lf 138000118136852) (lf 13422952585) (lf 13422952585)) (node (lf 106115691323553) (lf 882809991307231264) (lf 106115691323553) (lf 106115691323553)) (lf 15772475619) (lf 3441021)) (node (node (lf 14362534034) (lf 1130517867088445482) (lf 14362534034) (lf 14362534034)) (node (lf 57729259986953) (lf 972891874627551302) (lf 57729259986953) (lf 57729259986953)) (lf 15906726093) (lf 112161729380396)) (node (node (lf 105563922088092) (lf 104462732017672) (lf 105563922088092) (lf 105563922088092)) (lf 6375989319) (lf 140754200232120) (lf 9150503889449974857772)) (node (node (lf 1062946280693858444) (lf 720658405899026452) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8120901719) (lf 3359035) (lf 9150548947436481200212))) (node (node (node (lf 253969) (lf 137998776467478) (lf 253969) (lf 253969)) (node (lf 15235326147) (lf 765702103586127908) (lf 15235326147) (lf 15235326147)) (lf 129757741859012) (lf 1277980)) (node (node (lf 87421711769747) (lf 138002266832970) (lf 87421711769747) (lf 87421711769747)) (lf 114362699776136) (lf 16040943791) (lf 119860189937736)) (node (node (lf 15235113123) (lf 8191291192222633558024) (lf 15235113123) (lf 15235113123)) (lf 14027432081) (lf 3129438) (lf 7822320312737077985344)) (node (node (lf 16040452263) (lf 104464342319124) (lf 16040452263) (lf 16040452263)) (lf 52232909840411) (lf 3342663) (lf 9150621006130030886998)))) (node (node (node (node (lf 1161964990027153412) (lf 1130496974085505032) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 2539558) (lf 6493974572352735019030) (lf 2539558) (lf 2539558)) (lf 12839352759550854397980) (lf 3391845)) (node (node (lf 5436088337) (lf 138001461280800) (lf 5436088337) (lf 5436088337)) (node (lf 125908377215173) (lf 12752191592) (lf 125908377215173) (lf 125908377215173)) (lf 66527500755017) (lf 7896107269240841109532)) (node (node (lf 120956816408716) (lf 675614712372822024) (lf 120956816408716) (lf 120956816408716)) (lf 42336231399437) (lf 203417436569682) (lf 1785946)) (node (node (lf 7181033515) (lf 999876089398591500) (lf 7181033515) (lf 7181033515)) (lf 990910679573217476) (lf 3260685) (lf 8486421118188385828936))) (node (node (node (lf 11074084997) (lf 1130496974353940492) (lf 11074084997) (lf 11074084997)) (node (lf 12886466718) (lf 7969714100451206758426) (lf 12886466718) (lf 12886466718)) (lf 1004422578034032798) (lf 3252619)) (node (node (lf 14161207443) (lf 138001058676774) (lf 14161207443) (lf 14161207443)) (node (lf 12027736550504854519879) (lf 122058542219358) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 9224444023324234498218) (lf 8486484144393913319452)) (node (node (lf 12819095703) (lf 6125039683181291503624) (lf 12819095703) (lf 12819095703)) (lf 8117504253868195217548) (lf 16712130775) (lf 105564659515436)) (node (node (lf 90673421238059478307602444) (lf 7969732107153134878732) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1108007568621101266) (lf 3195179) (lf 9150548943038434689100))) (node (node (node (lf 9887652997286160605188) (lf 1130491477466808342) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1153027620231119024) (lf 999903581619077152) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8634112179769926238370) (lf 3359103)) (node (node (lf 5972877333) (lf 138000521019440) (lf 5972877333) (lf 5972877333)) (node (lf 57730333745221) (lf 122052770775110) (lf 57730333745221) (lf 57730333745221)) (lf 1941677) (lf 1409068)) (node (node (lf 1335331) (lf 104462732296200) (lf 1335331) (lf 1335331)) (lf 14966989007) (lf 892989) (lf 117659287601196)) (node (node (lf 7449485359) (lf 972859988789870612) (lf 7449485359) (lf 7449485359)) (lf 8120901705) (lf 3522875) (lf 128657088397396))) (node (node (node (lf 1302673) (lf 1130496975293464602) (lf 1302673) (lf 1302673)) (node (lf 1613893) (lf 8191327236412815376420) (lf 1613893) (lf 1613893)) (lf 129757741613220) (lf 136349911810076)) (node (node (lf 86871888846994) (lf 16845881448) (lf 86871888846994) (lf 86871888846994)) (lf 58829979623499) (lf 1076488969238724782) (lf 128656283091016)) (node (node (lf 15369281699) (lf 999873891047030792) (lf 15369281699) (lf 15369281699)) (lf 5839167571) (lf 3187075) (lf 8633995066380284166208)) (node (node (lf 1369121227842879504) (lf 972865486348091412) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 121510733439179) (lf 3457357) (lf 128657491050586)))) (node (node (node (node (lf 1335443) (lf 1130511267736879112) (lf 1335443) (lf 1335443)) (node (lf 4093992987) (lf 720658410730946582) (lf 4093992987) (lf 4093992987)) (lf 14832804045) (lf 3342697)) (node (node (lf 11879456909) (lf 1130517866417356832) (lf 11879456909) (lf 11879456909)) (node (lf 117111747289221) (lf 972885284402954308) (lf 117111747289221) (lf 117111747289221)) (lf 13282196222757368004680) (lf 8633977032190565351452)) (node (node (lf 2214846487) (lf 101164196724744) (lf 2214846487) (lf 2214846487)) (lf 114912724082885) (lf 2023603) (lf 1867876)) (node (node (lf 95669055742114) (lf 855768600991186956) (lf 95669055742114) (lf 95669055742114)) (lf 120960776315076) (lf 3260687) (lf 117661166649416))) (node (node (node (lf 13221798021) (lf 1130514566540247052) (lf 13221798021) (lf 13221798021)) (node (lf 1581121) (lf 738678304516898848) (lf 1581121) (lf 1581121)) (lf 1004422578034032798) (lf 3449251)) (node (node (lf 5704491029) (lf 1130525563401519142) (lf 5704491029) (lf 5704491029)) (node (lf 48933166964805) (lf 107759119417412) (lf 48933166964805) (lf 48933166964805)) (lf 7315742821) (lf 126454307012636)) (node (node (lf 1318945) (lf 7231844327605877866504) (lf 1318945) (lf 1318945)) (lf 8707854109071898083468) (lf 1693419988130267224) (lf 7822320301741961707564)) (node (node (lf 97318390243469) (lf 765688909446594572) (lf 97318390243469) (lf 97318390243469)) (lf 1108007568621101206) (lf 3211569) (lf 126457528238156))) (node (node (node (lf 112711552868493) (lf 1130500273559961622) (lf 112711552868493) (lf 112711552868493)) (node (lf 1597507) (lf 7969876233336327274528) (lf 1597507) (lf 1597507)) (lf 59930430971973) (lf 3539327)) (node (node (lf 2214764553) (lf 1130534360165761072) (lf 2214764553) (lf 2214764553)) (node (lf 48933703852041) (lf 999917871512141912) (lf 48933703852041) (lf 48933703852041)) (lf 1957999) (lf 136350985551916)) (node (node (lf 11208532131) (lf 882780300735184904) (lf 11208532131) (lf 11208532131)) (lf 16040845519) (lf 2056429) (lf 8634058105779951190060)) (node (node (lf 11879702699) (lf 882790193923571732) (lf 11879702699) (lf 11879702699)) (lf 136903762026697) (lf 3440961) (lf 119861129461846))) (node (node (node (lf 1695903) (lf 1130511268944838682) (lf 1695903) (lf 1695903)) (node (lf 55531042086981) (lf 1071961176059789350) (lf 55531042086981) (lf 55531042086981)) (lf 57731273252903) (lf 7895981168451274506268)) (node (node (lf 119857371898002) (lf 138002668585030) (lf 119857371898002) (lf 119857371898002)) (lf 129206375243971) (lf 17248936113) (lf 119860458373196)) (node (node (lf 15369281669) (lf 720652908340871180) (lf 15369281669) (lf 15369281669)) (lf 14698586323) (lf 3293443) (lf 117660629778496)) (node (node (lf 12953460911) (lf 972874282441244692) (lf 12953460911) (lf 12953460911)) (lf 122610245001371) (lf 3342673) (lf 128658162139236)))) (node (node (node (node (lf 1089541) (lf 1130525561388253192) (lf 1089541) (lf 1089541)) (node (lf 532541) (lf 82470351978518) (lf 532541) (lf 532541)) (lf 1826911) (lf 3244399)) (node (node (lf 14026940553) (lf 1130496975964553252) (lf 14026940553) (lf 14026940553)) (node (lf 7822338331541218279556) (lf 122058542137414) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 59930564976683) (lf 9150503880653881835548)) (node (node (lf 6375596055) (lf 5903633718300100444168) (lf 6375596055) (lf 6375596055)) (lf 130305886871749) (lf 1859795) (lf 126459138850916)) (node (node (lf 128654538793122) (lf 7969687071156861091852) (lf 128654538793122) (lf 128654538793122)) (lf 52232641470487) (lf 3277083) (lf 128656283091016))) (node (node (node (lf 9664798852) (lf 137998775795732) (lf 9664798852) (lf 9664798852)) (node (lf 175926223011872) (lf 765699904562872352) (lf 175926223011872) (lf 175926223011872)) (lf 15504023779) (lf 3219847)) (node (node (lf 712727) (lf 138001461362730) (lf 712727) (lf 712727)) (node (lf 57729796874311) (lf 8191327254005001420868) (lf 57729796874311) (lf 57729796874311)) (lf 7315693613) (lf 9150611967044938924060)) (node (node (lf 106113677910173) (lf 7674593206973476683784) (lf 106113677910173) (lf 106113677910173)) (lf 6376005711) (lf 136905775325369) (lf 7822338316140471222316)) (node (node (lf 792728653582860428) (lf 104465953816588) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426882133) (lf 3359031) (lf 9150611993433217990732))) (node (node (node (lf 918820095555379332) (lf 137998776188950) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 5570650179) (lf 936836690403262496) (lf 5570650179) (lf 5570650179)) (lf 107598678076771388835266596) (lf 112160655638556)) (node (node (lf 1269787) (lf 138003608961118) (lf 1269787) (lf 1269787)) (lf 114912455598217) (lf 7449927727) (lf 125357211287616)) (node (node (lf 11476983971) (lf 74773770584072) (lf 11476983971) (lf 11476983971)) (lf 1513254010252492816) (lf 1941725) (lf 8634103141776224976940)) (node (node (lf 11745452199) (lf 1071941381091704852) (lf 11745452199) (lf 11745452199)) (lf 1117012018962530504) (lf 3162439) (lf 126458199326806))) (node (node (node (lf 1140957193) (lf 1130525562596212762) (lf 1140957193) (lf 1140957193)) (node (lf 117111478853827) (lf 104465954062378) (lf 117111478853827) (lf 117111478853827)) (lf 135255904018658) (lf 8486276978811053899804)) (node (node (lf 51129505521691) (lf 1130525565817438282) (lf 51129505521691) (lf 51129505521691)) (lf 1053955576194228418) (lf 140753462198480) (lf 128656551526476)) (node (node (lf 127005338427555) (lf 792710503452540940) (lf 127005338427555) (lf 127005338427555)) (lf 14430134467) (lf 3449251) (lf 126456722931776)) (node (node (lf 864788446912544912) (lf 972885277557686292) (lf 864788446912544912) (lf 864788446912544912)) (lf 9224371956382669815962) (lf 3359063) (lf 8634112179761805312100))))) (node (node (node (node (node (lf 548869) (lf 1130488177992351752) (lf 548869) (lf 548869)) (node (lf 1507506) (lf 114356189265940) (lf 1507506) (lf 1507506)) (lf 6241820749) (lf 3277151)) (node (node (lf 3288473609) (lf 1130496975696117792) (lf 3288473609) (lf 3288473609)) (node (lf 117111747322053) (lf 972881984928546864) (lf 117111747322053) (lf 117111747322053)) (lf 1108016365720846502) (lf 105563585773596)) (node (node (lf 87971467575436) (lf 5682227753418909384712) (lf 87971467575436) (lf 87971467575436)) (lf 44535388921925) (lf 140753327751344) (lf 119861129461846)) (node (node (lf 126455515504802) (lf 909804095509004300) (lf 126455515504802) (lf 126455515504802)) (lf 102762974726248130400632852) (lf 3227913) (lf 9150639008433912496192))) (node (node (node (lf 2483134469) (lf 1130491476795719692) (lf 2483134469) (lf 2483134469)) (node (lf 4094009373) (lf 7231844337501482516506) (lf 4094009373) (lf 4094009373)) (lf 122610245099727) (lf 3359091)) (node (node (lf 1812127763) (lf 1130534359360454692) (lf 1812127763) (lf 1812127763)) (node (lf 12027664488512367419458) (lf 114361960824912) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 131407411962027) (lf 117658213859356)) (node (node (lf 10671579287) (lf 675614717875765256) (lf 10671579287) (lf 10671579287)) (lf 121510062301325) (lf 958565) (lf 7379562415175108132908)) (node (node (lf 24741897609229) (lf 7674566187574735667212) (lf 24741897609229) (lf 24741897609229)) (lf 122610110881943) (lf 3227943) (lf 8634031101774372962380))) (node (node (node (lf 109960827576452) (lf 16845881364) (lf 109960827576452) (lf 109960827576452)) (node (lf 106115288670369) (lf 104464342630432) (lf 106115288670369) (lf 106115288670369)) (lf 15504007363) (lf 3473789)) (node (node (lf 14362591383) (lf 1130525563669954602) (lf 14362591383) (lf 14362591383)) (node (lf 48933703852101) (lf 999913472794427462) (lf 48933703852101) (lf 48933703852101)) (lf 15906726061) (lf 116559775957036)) (node (node (lf 864779649745649808) (lf 936853185225162760) (lf 864779649745649808) (lf 864779649745649808)) (lf 7449731143) (lf 2056427) (lf 7896161321232462676012)) (node (node (lf 1433647) (lf 792716001010696212) (lf 1433647) (lf 1433647)) (lf 66526426865737) (lf 3391803) (lf 119860995244116))) (node (node (node (lf 385055) (lf 1130534358420930582) (lf 385055) (lf 385055)) (node (lf 14161633475) (lf 855780697229885476) (lf 14161633475) (lf 14161633475)) (lf 129757741858980) (lf 125354795368476)) (node (node (lf 120407194837147) (lf 138002669486160) (lf 120407194837147) (lf 120407194837147)) (lf 118760746287240) (lf 16040911055) (lf 1638472)) (node (node (lf 1351717) (lf 936823496263729160) (lf 1351717) (lf 1351717)) (lf 14027399313) (lf 2105593) (lf 7896107289032050409536)) (node (node (lf 16040583343) (lf 882793492458504212) (lf 16040583343) (lf 16040583343)) (lf 12765570287955625000986) (lf 3195211) (lf 9150639020528540401750)))) (node (node (node (node (lf 1204357) (lf 1130500272620437512) (lf 1204357) (lf 1204357)) (node (lf 2539542) (lf 828750302432985110) (lf 2539542) (lf 2539542)) (lf 14832853205) (lf 3424613)) (node (node (lf 5436219409) (lf 1130511269347491872) (lf 5436219409) (lf 5436219409)) (node (lf 117111478853765) (lf 12348883014) (lf 117111478853765) (lf 117111478853765)) (lf 66527500738633) (lf 8043681221830785957916)) (node (node (lf 120957017759884) (lf 693629111150739464) (lf 120957017759884) (lf 120957017759884)) (lf 44535388872717) (lf 2056439) (lf 125358956118106)) (node (node (lf 10994736874783114616866) (lf 76972793430028) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 120960776315090) (lf 3162383) (lf 8043735289215570313288))) (node (node (node (lf 13221568645) (lf 1130500272888872972) (lf 13221568645) (lf 13221568645)) (node (lf 105565935485086) (lf 104463940255770) (lf 105565935485086) (lf 105565935485086)) (lf 122610177982622) (lf 3375481)) (node (node (lf 12013756563) (lf 138001461329958) (lf 12013756563) (lf 12013756563)) (node (lf 12027736550504854511682) (lf 130854635290728) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9224444023324234301610) (lf 8634058096983858167836)) (node (node (lf 14966579351) (lf 6493974564656153624584) (lf 14966579351) (lf 14966579351)) (lf 8707800064226900869260) (lf 16577781975) (lf 8412580083304722071596)) (node (node (lf 97318390292645) (lf 738667311682322444) (lf 97318390292645) (lf 97318390292645)) (lf 999917878962176150) (lf 3326251) (lf 119860458373196))) (node (node (node (lf 9887797112474236461060) (lf 1130493676490096662) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1153027620231119008) (lf 104464342908960) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1876069) (lf 3383707)) (node (node (lf 2214780937) (lf 1130514568956166192) (lf 2214780937) (lf 2214780937)) (node (lf 48933166948361) (lf 130849266532422) (lf 48933166948361) (lf 48933166948361)) (lf 15906676941) (lf 125355869110316)) (node (node (lf 2617548835) (lf 882780298453483528) (lf 2617548835) (lf 2617548835)) (lf 16040730831) (lf 761917) (lf 9150548925446248644652)) (node (node (lf 3154468903) (lf 82470351585300) (lf 3154468903) (lf 3154468903)) (lf 119311441764553) (lf 3350935) (lf 136353669906516))) (node (node (node (lf 1433745) (lf 1130500273828397082) (lf 1433745) (lf 1433745)) (node (lf 46734412161093) (lf 972867686445547556) (lf 46734412161093) (lf 46734412161093)) (lf 1892455) (lf 7084324429206577840156)) (node (node (lf 981871590655615122) (lf 138004682752110) (lf 981871590655615122) (lf 981871590655615122)) (lf 12175256455500821782594) (lf 16040960209) (lf 136352864600136)) (node (node (lf 11611185285) (lf 1071931485487693832) (lf 11611185285) (lf 11611185285)) (lf 6107603027) (lf 3195139) (lf 7896161332227578953792)) (node (node (lf 1369129474381430800) (lf 87967909806100) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 121510733373595) (lf 3178833) (lf 136354072559706)))) (node (node (node (node (lf 1597587) (lf 137997836664840) (lf 1597587) (lf 1597587)) (node (lf 21072674858) (lf 972878684648833046) (lf 21072674858) (lf 21072674858)) (lf 14832803997) (lf 3359083)) (node (node (lf 14026940557) (lf 1130525562998865952) (lf 14026940557) (lf 14026940557)) (node (lf 125907840311429) (lf 107764891058244) (lf 125907840311429) (lf 125907840311429)) (lf 1621361843598295112) (lf 9150485866255372320796)) (node (node (lf 6375612447) (lf 104462731608072) (lf 6375612447) (lf 6375612447)) (lf 121510062301387) (lf 2056419) (lf 1884262)) (node (node (lf 1053937981860438178) (lf 7231817308207136849932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1761367) (lf 3293455) (lf 119860189937736))) (node (node (node (lf 882795696314450053) (lf 1130517865075179532) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 35738221944865) (lf 7453223284083444187168) (lf 35738221944865) (lf 35738221944865)) (lf 1859683) (lf 3506553)) (node (node (lf 1237015) (lf 1130534359494672422) (lf 1237015) (lf 1237015)) (node (lf 57729259987013) (lf 909834883848290372) (lf 57729259987013) (lf 57729259987013)) (lf 7315742797) (lf 128653330300956)) (node (node (lf 35736342749213) (lf 720650711867850760) (lf 35736342749213) (lf 35736342749213)) (lf 1695823) (lf 206716307144808) (lf 7896107278036934131756)) (node (node (lf 130304007577765) (lf 855780695619272716) (lf 130304007577765) (lf 130304007577765)) (lf 1108007568553951382) (lf 3244337) (lf 128656551526476))) (node (node (node (lf 112710479093893) (lf 138001058545686) (lf 112710479093893) (lf 112710479093893)) (node (lf 4765294659) (lf 882793494874718240) (lf 4765294659) (lf 4765294659)) (lf 57731139018789) (lf 94568469331996)) (node (node (lf 5972959253) (lf 16845881528) (lf 5972959253) (lf 5972959253)) (lf 57729796874249) (lf 7449960551) (lf 116561118134336)) (node (node (lf 11476967587) (lf 936823494653034504) (lf 11476967587) (lf 11476967587)) (lf 1712209) (lf 2056413) (lf 125355869110316)) (node (node (lf 11879702695) (lf 84667093172244) (lf 11879702695) (lf 11879702695)) (lf 1117012018962530504) (lf 3522881) (lf 8634058128869695373398))) (node (node (node (lf 1695919) (lf 137999044624410) (lf 1695919) (lf 1695919)) (node (lf 97926681079912863791333380) (lf 855780697632538666) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029808136231) (lf 8043555121041219354652)) (node (node (lf 1286173) (lf 138003608223814) (lf 1286173) (lf 1286173)) (lf 129207314784459) (lf 16040730801) (lf 1671244)) (node (node (lf 1026915284114751620) (lf 738667307118788620) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14295916739) (lf 3318163) (lf 119859653066816)) (node (node (lf 12953460909) (lf 107764890763284) (lf 12953460909) (lf 12953460909)) (lf 9224371956933029675210) (lf 3391829) (lf 136354743648356)))) (node (node (node (node (lf 872488965) (lf 137997836943368) (lf 872488965) (lf 872488965)) (node (lf 499757) (lf 7969930271034297679894) (lf 499757) (lf 499757)) (lf 6376087639) (lf 3285391)) (node (node (lf 11879587985) (lf 1130500274499485732) (lf 11879587985) (lf 11879587985)) (node (lf 8412634141899923931268) (lf 12751536198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61030076604459) (lf 7896161312436369653788)) (node (node (lf 10805829787) (lf 6493929528659879837704) (lf 10805829787) (lf 10805829787)) (lf 112713566560397) (lf 1859763) (lf 128658162139236)) (node (node (lf 1417261) (lf 6125039685380314759180) (lf 1417261) (lf 1417261)) (lf 52232641372183) (lf 3293467) (lf 136352864600136))) (node (node (node (lf 109960827576452) (lf 137999044263956) (lf 109960827576452) (lf 109960827576452)) (node (lf 106115691389105) (lf 792721502327144480) (lf 106115691389105) (lf 106115691389105)) (lf 15772459235) (lf 3375485)) (node (node (lf 118208171532435) (lf 1130511270018580522) (lf 118208171532435) (lf 118208171532435)) (node (lf 44535120453641) (lf 972885278631592004) (lf 44535120453641) (lf 44535120453641)) (lf 7315497005) (lf 8634112140179386712092)) (node (node (lf 106113677893777) (lf 765686710423339016) (lf 106113677893777) (lf 106113677893777)) (lf 5302214727) (lf 141303956054201) (lf 112161729380396)) (node (node (lf 1062946280693907620) (lf 999903580276899852) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 5973401685) (lf 3408183) (lf 9150639015030982262860))) (node (node (node (lf 918828891648401540) (lf 1130514567211335702) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6644392003) (lf 972865487422292000) (lf 6644392003) (lf 6644392003)) (lf 107598678076773038304034852) (lf 116558702215196)) (node (node (lf 6107144219) (lf 138004682702958) (lf 6107144219) (lf 6107144219)) (lf 119310502109321) (lf 13503516619794991923246) (lf 126456722931776)) (node (node (lf 12013854883) (lf 7674755336560062316552) (lf 12013854883) (lf 12013854883)) (lf 14027448525) (lf 140754267504860) (lf 9150611975841031946284)) (node (node (lf 12819226795) (lf 747685501624123412) (lf 12819226795) (lf 12819226795)) (lf 136354006221000) (lf 3211591) (lf 128657222615126))) (node (node (node (lf 2214731789) (lf 137999044902938) (lf 2214731789) (lf 2214731789)) (node (lf 125907571876035) (lf 972881984525893674) (lf 125907571876035) (lf 125907571876035)) (lf 1108016365720846502) (lf 8633850931400998748188)) (node (node (lf 15944730714125) (lf 1130534361910591562) (lf 15944730714125) (lf 15944730714125)) (lf 1053962173398221003) (lf 140753462198448) (lf 1736788)) (node (node (lf 11678310562) (lf 101164465160204) (lf 11678310562) (lf 11678310562)) (lf 14430134419) (lf 3514795) (lf 128655746220096)) (node (node (lf 1466531) (lf 118753161953300) (lf 1466531) (lf 1466531)) (lf 1810525) (lf 3490139) (lf 137998776573974))))) (node (node (node (node (node (lf 548883) (lf 1130491476527284232) (lf 548883) (lf 548883)) (node (lf 1458340) (lf 999917870841004052) (lf 1458340) (lf 1458340)) (lf 6241820701) (lf 3318163)) (node (node (lf 5435957257) (lf 1130500274231050272) (lf 5435957257) (lf 5435957257)) (node (lf 125907840344261) (lf 972874283515314224) (lf 125907840344261) (lf 125907840344261)) (lf 66527500755045) (lf 7527172387765978988572)) (node (node (lf 120957017759898) (lf 5903588682303826657288) (lf 120957017759898) (lf 120957017759898)) (lf 51132727140427) (lf 958547) (lf 1753174)) (node (node (lf 1400875) (lf 936825693675880460) (lf 1400875) (lf 1400875)) (lf 119311307530437) (lf 3326217) (lf 7896125307828606435400))) (node (node (node (lf 4630814725) (lf 1130493675819008012) (lf 4630814725) (lf 4630814725)) (node (lf 105565935485086) (lf 720660607472500762) (lf 105565935485086) (lf 105565935485086)) (lf 122610245099679) (lf 3391859)) (node (node (lf 10403111059) (lf 1130496976098770982) (lf 10403111059) (lf 10403111059)) (node (lf 12027736546106405347394) (lf 118760007336024) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 131407411765419) (lf 9150548916650155622428)) (node (node (lf 12819095707) (lf 5903651732698609958920) (lf 12819095707) (lf 12819095707)) (lf 121509793800333) (lf 958549) (lf 7527136367765052981292)) (node (node (lf 26941055082509) (lf 7969714092754625363980) (lf 26941055082509) (lf 26941055082509)) (lf 135804250415255) (lf 3309863) (lf 9150539935839179931724))) (node (node (node (lf 1155085) (lf 138004682096660) (lf 1155085) (lf 1155085)) (node (lf 141300197695665) (lf 909831589071503392) (lf 141300197695665) (lf 141300197695665)) (lf 15504007331) (lf 3506557)) (node (node (lf 2214780949) (lf 1130534359763107882) (lf 2214780949) (lf 2214780949)) (node (lf 57729796874309) (lf 114356189265990) (lf 57729796874309) (lf 57729796874309)) (lf 1941733) (lf 117659287601196)) (node (node (lf 105563922088080) (lf 972881982244192264) (lf 105563922088080) (lf 105563922088080)) (lf 7449862223) (lf 2056411) (lf 116559775957036)) (node (node (lf 3288719403) (lf 101165136265236) (lf 3288719403) (lf 3288719403)) (lf 5973385289) (lf 3440955) (lf 125358553464916))) (node (node (node (lf 647199) (lf 1130491477735243802) (lf 647199) (lf 647199)) (node (lf 15235375299) (lf 7969786163542802956324) (lf 15235375299) (lf 15235375299)) (lf 125909249589412) (lf 126454307012636)) (node (node (lf 120407060603027) (lf 118760007442520) (lf 120407060603027) (lf 120407060603027)) (lf 118761216090248) (lf 16040911023) (lf 125357748158536)) (node (node (lf 11611185315) (lf 8191327221019652587528) (lf 11611185315) (lf 11611185315)) (lf 941365585509941392) (lf 17249018049) (lf 109964048269376)) (node (node (lf 1450033) (lf 87965628104724) (lf 1450033) (lf 1450033)) (lf 122610379350219) (lf 3342667) (lf 125358956118106)))) (node (node (node (node (lf 1335429) (lf 138001058430984) (lf 1335429) (lf 1335429)) (node (lf 16711688377) (lf 855771900197208086) (lf 16711688377) (lf 16711688377)) (lf 14832853197) (lf 3228009)) (node (node (lf 9731940489) (lf 137999447277600) (lf 9731940489) (lf 9731940489)) (node (lf 125907571875973) (lf 107764890779716) (lf 125907571875973) (lf 125907571875973)) (lf 13282196222757368004680) (lf 109961632350236)) (node (node (lf 1302559) (lf 720650709317615624) (lf 1302559) (lf 1302559)) (lf 100344827939109294114947140) (lf 2023651) (lf 126458467762266)) (node (node (lf 129204361732267) (lf 1071933684510261260) (lf 129204361732267) (lf 129204361732267)) (lf 118761551708356) (lf 3211535) (lf 116561655005256))) (node (node (node (lf 11074117765) (lf 138001461116940) (lf 11074117765) (lf 11074117765)) (node (lf 105565935485086) (lf 6125057710773940551712) (lf 105565935485086) (lf 105565935485086)) (lf 122610177917086) (lf 3408249)) (node (node (lf 14161240211) (lf 1130511269750145062) (lf 14161240211) (lf 14161240211)) (node (lf 1646665) (lf 936856480001867844) (lf 1646665) (lf 1646665)) (lf 9224435015574619766954) (lf 9150566931048665137180)) (node (node (lf 14966841503) (lf 828750301493461000) (lf 14966841503) (lf 14966841503)) (lf 8707854109071898132620) (lf 136356019618006) (lf 8633941012189639344172)) (node (node (lf 97318390292621) (lf 855777397084340236) (lf 97318390292621) (lf 97318390292621)) (lf 9076798002144061571222) (lf 3457325) (lf 9150566957436944203852))) (node (node (node (lf 9887797121270329483268) (lf 1130494776001740822) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1153027620231053472) (lf 1071961175657136160) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 59930430972003) (lf 3408255)) (node (node (lf 5972959255) (lf 1130517867491098672) (lf 5972959255) (lf 5972959255)) (node (lf 57729259970569) (lf 972891875701358672) (lf 57729259970569) (lf 57729259970569)) (lf 15906676909) (lf 126455380754476)) (node (node (lf 2885984291) (lf 7674728314962298044424) (lf 2885984291) (lf 2885984291)) (lf 14966972619) (lf 1711431637323710524) (lf 119858310889516)) (node (node (lf 7449468971) (lf 747682203089190932) (lf 7449468971) (lf 7449468971)) (lf 136903762043093) (lf 3375425) (lf 9150611997831264501844))) (node (node (node (lf 1695889) (lf 138001058578458) (lf 1695889) (lf 1695889)) (node (lf 55530505183301) (lf 104464745283622) (lf 55530505183301) (lf 55530505183301)) (lf 61029942616135) (lf 7379472334386467536924)) (node (node (lf 119857371906203) (lf 138001863196740) (lf 119857371906203) (lf 119857371906203)) (lf 12175328519692063703115) (lf 16040960177) (lf 116561923440716)) (node (node (lf 15369347237) (lf 675616911396077580) (lf 15369347237) (lf 15369347237)) (lf 6107619411) (lf 3219847) (lf 116561118134336)) (node (node (lf 1369129474381414416) (lf 1071944679626637332) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 122610245066955) (lf 3211601) (lf 9150612001129799385178)))) (node (node (node (node (lf 1597603) (lf 1130514566271811592) (lf 1597603) (lf 1597603)) (node (lf 21072674842) (lf 972881983183716374) (lf 21072674842) (lf 21072674842)) (lf 14832738461) (lf 3441003)) (node (node (lf 10805715081) (lf 137999447556128) (lf 10805715081) (lf 10805715081)) (node (lf 125908377182341) (lf 114361960628294) (lf 125908377182341) (lf 125908377182341)) (lf 1925227) (lf 112160655638556)) (node (node (lf 2080595991) (lf 972852292208459784) (lf 2080595991) (lf 2080595991)) (lf 114912724082829) (lf 2056403) (lf 1917034)) (node (node (lf 128654538801323) (lf 693631313126834188) (lf 128654538801323) (lf 128654538801323)) (lf 52232775721031) (lf 3326223) (lf 125357748158536))) (node (node (node (lf 1122313) (lf 1130525561656688652) (lf 1122313) (lf 1122313)) (node (lf 1441187618913386528) (lf 738678306798600224) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 6913040483) (lf 3539321)) (node (node (lf 188435) (lf 1130500274902138922) (lf 188435) (lf 188435)) (node (lf 40136939708425) (lf 7969930296323065118788) (lf 40136939708425) (lf 40136939708425)) (lf 7315742765) (lf 136349911810076)) (node (node (lf 4362346525) (lf 7969714090555602108424) (lf 4362346525) (lf 4362346525)) (lf 5436465227) (lf 206716307144792) (lf 109962706092076)) (node (node (lf 130304007577741) (lf 7969786150348663422988) (lf 130304007577741) (lf 130304007577741)) (lf 1777753) (lf 3309873) (lf 136353133035596))) (node (node (node (lf 112711552966797) (lf 138001461198870) (lf 112711552966797) (lf 112711552966797)) (node (lf 5033730115) (lf 8781532972581023940640) (lf 5033730115) (lf 5033730115)) (lf 107598678076773038304280644) (lf 105563585773596)) (node (node (lf 5972860937) (lf 16845832262) (lf 5972860937) (lf 5972860937)) (lf 57730333745161) (lf 7449960527) (lf 119859653066816)) (node (node (lf 12013838499) (lf 972852292208869384) (lf 12013838499) (lf 12013838499)) (lf 12396576851988690042896) (lf 2105581) (lf 128654404042796)) (node (node (lf 12819243183) (lf 936833390257324052) (lf 12819243183) (lf 12819243183)) (lf 119311374647496) (lf 3547567) (lf 9150566962934502342742))) (node (node (node (lf 113261375897744) (lf 1130514567479771162) (lf 113261375897744) (lf 113261375897744)) (node (lf 97926681115941660810297348) (lf 7969786166841337839658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131407143526567) (lf 94568469331996)) (node (node (lf 18143888236565) (lf 16845176902) (lf 18143888236565) (lf 18143888236565)) (lf 129207314768067) (lf 15906513073) (lf 125358016593996)) (node (node (lf 1368103) (lf 747674506507747340) (lf 1368103) (lf 1368103)) (lf 14295916691) (lf 3350935) (lf 8634058116775067467840)) (node (node (lf 11879686289) (lf 118760007204884) (lf 11879686289) (lf 11879686289)) (lf 9224371956933029675162) (lf 3424597) (lf 128658296356966)))) (node (node (node (node (lf 1409359877) (lf 1130534357481406472) (lf 1409359877) (lf 1409359877)) (node (lf 499741) (lf 972859989864153110) (lf 499741) (lf 499741)) (lf 6376087583) (lf 3309935)) (node (node (lf 14027071633) (lf 138001461313572) (lf 14027071633) (lf 14027071633)) (node (lf 8412670170696942895236) (lf 130854635290694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 58830516477995) (lf 116558702215196)) (node (node (lf 10805829783) (lf 828744803935240200) (lf 10805829783) (lf 10805829783)) (lf 121510062301381) (lf 1728691) (lf 136354743648356)) (node (node (lf 26941055131685) (lf 855771899526119436) (lf 26941055131685) (lf 26941055131685)) (lf 12617996333166656897046) (lf 3326235) (lf 7896161338824648720460))) (node (node (node (lf 109960827576452) (lf 137999446966292) (lf 109960827576452) (lf 109960827576452)) (node (lf 106115691389089) (lf 104465953980448) (lf 106115691389089) (lf 106115691389089)) (lf 15369789635) (lf 3391869)) (node (node (lf 10604437650) (lf 138000118366250) (lf 10604437650) (lf 10604437650)) (node (lf 57730333745223) (lf 1071964470836527172) (lf 57730333745223) (lf 57730333745223)) (lf 1941739) (lf 105564659515436)) (node (node (lf 864779649745649808) (lf 972878683709308936) (lf 864779649745649808) (lf 864779649745649808)) (lf 6375989323) (lf 140754200477912) (lf 8412634126500250615852)) (node (node (lf 1062946280693907596) (lf 8191327223218675843084) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426882121) (lf 3424567) (lf 117661971955796))) (node (node (node (lf 918828892453732493) (lf 1130517865746268182) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 13624713411) (lf 855777398694952996) (lf 13624713411) (lf 13624713411)) (lf 125909316706469) (lf 117658213859356)) (node (node (lf 6107160603) (lf 138001864179780) (lf 6107160603) (lf 6107160603)) (lf 119311039013001) (lf 16040943847) (lf 112163608428616)) (node (node (lf 15235080355) (lf 909801898499457032) (lf 15235080355) (lf 15235080355)) (lf 14027448521) (lf 25636487262) (lf 9150638997438796218412)) (node (node (lf 16040452267) (lf 792721498568917012) (lf 16040452267) (lf 16040452267)) (lf 136354006204616) (lf 3227975) (lf 136353804124246))) (node (node (node (lf 3288473613) (lf 1130534358689366042) (lf 3288473613) (lf 3288473613)) (node (lf 117111747289283) (lf 882798992432857130) (lf 117111747289283) (lf 117111747289283)) (lf 130857387704486) (lf 9150359765465805717532)) (node (node (lf 18143888187405) (lf 1130525566220091472) (lf 18143888187405) (lf 18143888187405)) (lf 1053962173263995074) (lf 130857723101360) (lf 125358553464916)) (node (node (lf 126455515504802) (lf 104463000043532) (lf 126455515504802) (lf 126455515504802)) (lf 14698569923) (lf 3547567) (lf 136352327729216)) (node (node (lf 1466515) (lf 6979895316) (lf 1466515) (lf 1466515)) (lf 6241869909) (lf 3178845) (lf 16845881461))))) (node (node (node (node (node (lf 548899) (lf 1130493675550572552) (lf 548899) (lf 548899)) (node (lf 1507492) (lf 118754235842580) (lf 1507492) (lf 1507492)) (lf 6241755165) (lf 3514795)) (node (node (lf 3288604689) (lf 138001058627616) (lf 3288604689) (lf 3288604689)) (node (lf 112713432342661) (lf 118760007991384) (lf 112713432342661) (lf 112713432342661)) (lf 57731273498697) (lf 7822320292945868685340)) (node (node (lf 990879889489084556) (lf 630578721601978376) (lf 990879889489084556) (lf 990879889489084556)) (lf 44535388921869) (lf 811091) (lf 128657222615126)) (node (node (lf 7181017131) (lf 972854491231715340) (lf 7181017131) (lf 7181017131)) (lf 121510599237829) (lf 3178765) (lf 112163608428616))) (node (node (node (lf 9463472261) (lf 1130494775330652172) (lf 9463472261) (lf 9463472261)) (node (lf 12886466734) (lf 7674566195271317061658) (lf 12886466734) (lf 12886466734)) (lf 122610177982670) (lf 3424627)) (node (node (lf 12013723795) (lf 1130500274633703462) (lf 12013723795) (lf 12013723795)) (node (lf 12027736550504451858498) (lf 1071975471321563224) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 9224444023324234498250) (lf 119857237147676)) (node (node (lf 14966579355) (lf 693629116385280008) (lf 14966579355) (lf 14966579355)) (lf 8707854109071898132676) (lf 16712130791) (lf 7822284272944942678060)) (node (node (lf 90673421238059478307651620) (lf 855774098549407756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 135804653068439) (lf 3326247) (lf 117661435084876))) (node (node (node (lf 42334217805837) (lf 1130488178931875862) (lf 42334217805837) (lf 42334217805837)) (node (lf 141300197695649) (lf 972881983854805024) (lf 141300197695649) (lf 141300197695649)) (lf 15772442819) (lf 3539325)) (node (node (lf 1543675913) (lf 138001461411888) (lf 1543675913) (lf 1543675913)) (node (lf 44535120437257) (lf 118754235842630) (lf 44535120437257) (lf 44535120437257)) (lf 1941709) (lf 119858310889516)) (node (node (lf 105563922071696) (lf 999903580008464392) (lf 105563922071696) (lf 105563922071696)) (lf 14027448523) (lf 893021) (lf 8634031084182186917932)) (node (node (lf 3288719399) (lf 104463671148564) (lf 3288719399) (lf 3288719399)) (lf 8120901717) (lf 3506491) (lf 126458065109076))) (node (node (node (lf 1216014783430770704) (lf 1130494776270176282) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1017928978064244931) (lf 792723701350400036) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1062975421309026468) (lf 128653330300956)) (node (node (lf 120407194820755) (lf 138003609010270) (lf 120407194820755) (lf 120407194820755)) (lf 1663051) (lf 131407411994831) (lf 126457259802696)) (node (node (lf 125905692565667) (lf 972852293282758664) (lf 125905692565667) (lf 125905692565667)) (lf 1728595) (lf 2105537) (lf 112163071557696)) (node (node (lf 11215908654132681342992) (lf 936836688792256532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122610379350171) (lf 3375437) (lf 126458467762266)))) (node (node (node (node (lf 1597573) (lf 138001461084168) (lf 1597573) (lf 1597573)) (node (lf 16644571321) (lf 7969714098252183502870) (lf 16644571321) (lf 16644571321)) (lf 14832853149) (lf 3309929)) (node (node (lf 10805715085) (lf 1130514567882424352) (lf 10805715085) (lf 10805715085)) (node (lf 125908377247941) (lf 936856487383924804) (lf 125908377247941) (lf 125908377247941)) (lf 1621353597059760200) (lf 8412616103305648078876)) (node (node (lf 2214846491) (lf 792708304429285384) (lf 2214846491) (lf 2214846491)) (lf 100344827939109294114897932) (lf 2023635) (lf 128657491050586)) (node (node (lf 129204361715875) (lf 6125012663782550487052) (lf 129204361715875) (lf 129204361715875)) (lf 120960574963908) (lf 3244303) (lf 8634031099575349706824))) (node (node (node (lf 13221601413) (lf 137998105100300) (lf 13221601413) (lf 13221601413)) (node (lf 12819218590) (lf 7231862355198526914592) (lf 12819218590) (lf 12819218590)) (lf 122609909481630) (lf 3424633)) (node (node (lf 945853788618670227) (lf 1130514568285077542) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 44535120453701) (lf 972885277557702724) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 125354795368476)) (node (node (lf 8191210140627843104918) (lf 855771899257683976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8707854107422429315212) (lf 2039929) (lf 7527172396562072010796)) (node (node (lf 95119232770189) (lf 7969759128750899150860) (lf 95119232770189) (lf 95119232770189)) (lf 1108004270019068054) (lf 3178801) (lf 125358016593996))) (node (node (node (lf 112710479126669) (lf 1130496975025029142) (lf 112710479126669) (lf 112710479126669)) (node (lf 1153027619828400288) (lf 882793492593016864) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 59930162520133) (lf 3441023)) (node (node (lf 5972877321) (lf 1130525564072607792) (lf 5972877321) (lf 5972877321)) (node (lf 57730333810761) (lf 999913473465630800) (lf 57730333810761) (lf 57730333810761)) (lf 15906480301) (lf 128654404042796)) (node (node (lf 2886000675) (lf 7969876220142187741192) (lf 2886000675) (lf 2886000675)) (lf 16040714443) (lf 2105595) (lf 8486484153190006341676)) (node (node (lf 7449468967) (lf 104463939616788) (lf 7449468967) (lf 7449468967)) (lf 136903762043081) (lf 3408193) (lf 9150621005030519259220))) (node (node (node (lf 1433759) (lf 138001461231642) (lf 1433759) (lf 1433759)) (node (lf 55531042054213) (lf 104464745562150) (lf 55531042054213) (lf 55531042054213)) (lf 61029942616103) (lf 7527046286976412385308)) (node (node (lf 119857237680274) (lf 138002265882694) (lf 119857237680274) (lf 119857237680274)) (lf 12175328519692063694914) (lf 17248936145) (lf 117661435084876)) (node (node (lf 125905692565637) (lf 693631310173995020) (lf 125905692565637) (lf 125905692565637)) (lf 14430150867) (lf 3252619) (lf 9150539929242110165056)) (node (node (lf 11879702701) (lf 972868784883023892) (lf 11879702701) (lf 11879702701)) (lf 122610245066907) (lf 3244369) (lf 8634112174264247173210)))) (node (node (node (node (lf 106663500726404) (lf 1130522262853320712) (lf 106663500726404) (lf 106663500726404)) (node (lf 172627352436762) (lf 7969876227838769135638) (lf 172627352436762) (lf 172627352436762)) (lf 995415378645057692) (lf 3162479)) (node (node (lf 11879456905) (lf 1130534359092019232) (lf 11879456905) (lf 11879456905)) (node (lf 8412670172896167502018) (lf 118760007204934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61030211084331) (lf 8412634117704157593628)) (node (node (lf 6375596059) (lf 74773770174472) (lf 6375596059) (lf 6375596059)) (lf 121509793849541) (lf 2056371) (lf 2031736)) (node (node (lf 128654404575394) (lf 7674539165976971395084) (lf 128654404575394) (lf 128654404575394)) (lf 52232775720983) (lf 3195163) (lf 126457259802696))) (node (node (node (lf 1188989885118226436) (lf 1130534357749841932) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 175926223011888) (lf 8781388857392947822624) (lf 175926223011888) (lf 175926223011888)) (lf 7181475939) (lf 3187075)) (node (node (lf 253975) (lf 138001058709546) (lf 253975) (lf 253975)) (node (lf 48933703852103) (lf 936856481612562500) (lf 48933703852103) (lf 48933703852103)) (lf 7315693645) (lf 8634103132980131954716)) (node (node (lf 35736342732817) (lf 720650714149552136) (lf 35736342732817) (lf 35736342732817)) (lf 5436465223) (lf 141303956299961) (lf 9150485875051465343020)) (node (node (lf 130303739076749) (lf 792710507210866700) (lf 130303739076749) (lf 130303739076749)) (lf 48934106603593) (lf 3326257) (lf 8634103159368411021388))) (node (node (node (lf 774704907479523460) (lf 1130511268676403222) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 5033746499) (lf 87967910117408) (lf 5033746499) (lf 5033746499)) (lf 107598678076773038304280612) (lf 109961632350236)) (node (node (lf 5972959241) (lf 138002266783818) (lf 5972959241) (lf 5972959241)) (lf 119311039013061) (lf 7449960495) (lf 1572928)) (node (node (lf 15235063971) (lf 999873890375745544) (lf 15235063971) (lf 15235063971)) (lf 12396576851988690042896) (lf 2105565) (lf 136350985551916)) (node (node (lf 16040468655) (lf 972862187813158932) (lf 16040468655) (lf 16040468655)) (lf 136354006221012) (lf 3195205) (lf 125358687682646))) (node (node (node (lf 1187857) (lf 1130517866014703642) (lf 1187857) (lf 1187857)) (node (lf 112713432342723) (lf 792726999885283370) (lf 112713432342723) (lf 112713432342723)) (lf 135805726941351) (lf 8412490002516081475612)) (node (node (lf 18143888236557) (lf 138004682096710) (lf 18143888236557) (lf 18143888236557)) (lf 981897982156300482) (lf 17248690353) (lf 126457528238156)) (node (node (lf 1324114368627269666) (lf 765688905285664780) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14698602707) (lf 3416479) (lf 125357211287616)) (node (node (lf 12953460881) (lf 122058542137364) (lf 12953460881) (lf 12953460881)) (lf 9224362949183415074970) (lf 3490133) (lf 136355146301546)))) (node (node (node (node (lf 2483101701) (lf 137998104690700) (lf 2483101701) (lf 2483101701)) (node (lf 4362575917) (lf 6125039693076896153626) (lf 4362575917) (lf 4362575917)) (lf 6376054815) (lf 3342703)) (node (node (lf 14027202705) (lf 1130514568150859812) (lf 14027202705) (lf 14027202705)) (node (lf 8412670172895966150788) (lf 972888582937837642) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13355938164705535475786) (lf 8412670146501176623132)) (node (node (lf 12819112095) (lf 855766401699463176) (lf 12819112095) (lf 12819112095)) (lf 130306155323589) (lf 1126035161941164210) (lf 136354877866086)) (node (node (lf 26941055131661) (lf 7231844329804901122060) (lf 26941055131661) (lf 26941055131661)) (lf 122610110882003) (lf 3162407) (lf 116561923440716))) (node (node (node (lf 13422895236) (lf 137999849668628) (lf 13422895236) (lf 13422895236)) (node (lf 141300197744825) (lf 972878685319921696) (lf 141300197744825) (lf 141300197744825)) (lf 15369789603) (lf 3416479)) (node (node (lf 117658348609682) (lf 1130514568553513002) (lf 117658348609682) (lf 117658348609682)) (node (lf 48933166964745) (lf 111057654333510) (lf 48933166964745) (lf 48933166964745)) (lf 15906726117) (lf 109962706092076)) (node (node (lf 88521290514576) (lf 882809989696618504) (lf 88521290514576) (lf 88521290514576)) (lf 7449731147) (lf 140754200477880) (lf 8633995055385167888428)) (node (node (lf 1062944631225090188) (lf 972854492306014220) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 5973401673) (lf 3522871) (lf 8486466160781729382484))) (node (node (node (lf 918828892453707908) (lf 1130525562327777302) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 14161584323) (lf 7969759141945038684196) (lf 14161584323) (lf 14161584323)) (lf 130307497435301) (lf 119857237147676)) (node (node (lf 10404368998033204142098) (lf 16845881414) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 118761216090308) (lf 16040943823) (lf 116561655005256)) (node (node (lf 12013887651) (lf 7969930263337716285448) (lf 12013887651) (lf 12013887651)) (lf 14027432137) (lf 3129454) (lf 7527172407557188288576)) (node (node (lf 12819226791) (lf 101165807435796) (lf 12819226791) (lf 12819226791)) (lf 1794139) (lf 3293511) (lf 9150611998930776129622))) (node (node (node (lf 5435957261) (lf 1130493677161185312) (lf 5435957261) (lf 5435957261)) (node (lf 125907840311491) (lf 93465468256298) (lf 125907840311491) (lf 125907840311491)) (lf 135255434215590) (lf 7379562406379015110684)) (node (node (lf 88521223397517) (lf 1130534363252768862) (lf 88521223397517) (lf 88521223397517)) (lf 1053962173398212802) (lf 1153052362329948336) (lf 126458065109076)) (node (node (lf 15436406946) (lf 882782497342128140) (lf 15436406946) (lf 15436406946)) (lf 14698569875) (lf 3383707) (lf 8634103152771341254720)) (node (node (lf 12416606373) (lf 936859778536783892) (lf 12416606373) (lf 12416606373)) (lf 6241869901) (lf 3211615) (lf 1130480481410842632))))))
set_option maxRecDepth 524288 in
private def p22377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa45ac8b831046041c43f883d10ca03ec0d286528b0718a42c146ab903a15b45e2812916c208bc03981db114a02f45ae88671102154c2a2854300260bfc41f8105115e03d424d86ab07c210b44584bc58ada21345e18b6111012f0e062883e9783023401c4bbf844e08c40f54bbd8c9617025ddc09d02892ee6038822e976f15142a182fb105e0c544784bb5810e020c40245b18b5216c40f44bb38aa2153c27d4bb181e6037a5d7c11f045d2d6e5ad81e8975b219c579c47310e5188e284854d15e6188a5d5c521175315845d3c54d15e619225d2c02d00ad2e8e2c586370b0d2e860138056807700ec5cfc553173b009c0844b6d868e2db2459c33f068623ba2bac5e100ce15d42ca45738b3e16942b485730b02177c459456f8ade2e6e2c780669733019c2c5858f0ad215bc2c085dd116722cc01b4b978c5217725cac5a50c0a177a5c9c14903312e464498b6111b12e3e0a7817696db15142a18b6c971b093c1134b8b84ae0e6c155489f83b6066244dc8451109212e24d825707c20bba2bbc19f00fa212a2b6c81d0aee15b444cc517040516c631c85b0904b0d1c03a456d97062da40ef85530a8a150c5b88227045e05ec1188071021a04b409280150292054408382ff0ada2214435882b113622d446788cb01ee0f840d186728adb226444f856d033a067c41248998aa6041c2a28829113221a444188bf1186069407b83e10ce515de0ef857702a205f45bcc5130a1611e22dac5730b69236e58284fe9167000c152484b8392079a2bbc5770ea3077c0bd45998c3616622b6c1cd0a8a150c19f849b0ea2062c2d4856d0b1a019c043886507c2224a2bbc577103920de2a186cf09a61b322bbc01116b20054006855103be20dc0dd81750a8a150c1138b55045e08c402b8071021a04b4094811f01e60bfc2bb8851109e212442f884b0392236a2bbc551037622cc2bb889f839a232c44f888f11f2236e0ce8087068a079a2bbc5450a86126c367870f043608242dd85770b8608541f088a1033a233a459c883116a21a446188bf010e0724051834516f120de2a18b8a903b15442a18837103a22cc0ef88db03762e2e0ac8198971311ac1554b5f8476089a459c81d106e1544459810d16be225c5bb81bb16df076c11748b39166234446dcb6f044d22ce40e88b3106e066c2a881e50376076c5c48b65010e225c5b888da9713076c5aa833316ae01d409688fe96cb071c0f38231044d228e0ef822e908b03fc5ba481d96ca228c40e8845005a2d5401c4b878c6e167a422c83717062ddc44b8b870252218c0628844970f20dc5c181d516de08aa5bcc3e116f12e1631c8596970715442a181bd0382076c5bf4b8183822dfe0a9819896fb18dc2ec4b7b866e045c033858b0ad217ac1aa4b7981be165c2b6858d00cd2dde08f81d5048208aa41bc83711b52dd62a280ec96e701a40fc4b71823e08f41154b59824a08a2451c0d1108920de5ac8b69118a089c5aa823d0476225c468819d033e228c41b802d108a00e4068881c96df08ec46d4b6d862a0bea5b1c5730b492d662a285150a161b1c5b18b59025a23fc20d83b30d892d665ac822696cf009c01c4b5991b608c42a186cf16d223140c48b67047a08ec44b88d1010e079c1998b5896c71514363855302522d7443e80db16c604143294b6b8b4a019c2b9859296bb15145ae4b698a86076c0ca4b6796be2d9644b8b6391b62d8611e822696bf04342a2810f022221f44318b5d814a03c20f3c1e716b7019c2d786370b152d662a2808703ce16bc2b4858b00ce2d5c21688fe96af0d0447b4b5580d22d4e035822e96a3077c5a7c15102f52d360158b00845315140784227845201bc11345bf850610441c4457d8afa16fa5a5c15b02ba147a2bdc175041114d61c185f70a6a15ec31945cd8b9a08e25a4c04f06612d0e5a1862a96672ccc2e04b478ac614f22bfc57f0b992d162e68b438afe19242b04b4182a600b40b94b3f86de0f341c54b3d86de104c1c54b3b8472082c59cc5cd0b73192c2dc4b37881a156a59ac0b90415189e263855a8bf7189c28445f58c6217d22e3c5fb0c0e171a599c64b0c5516f604d81f88af315e42de820a8bf3192c2fc44498892147a598c1f703e201d2224c011002611221cec0b907392cbe2898af4965b076c0c84b2b83b2064a594c41109960a3c1934b27898210341798326964b002c00982989647025c01c4b219642257c15c895496430b3c4b182bd12a52c7e0f48b1d8b3e18dc2d74b1b80da01c409f42cf859e0adc4ac415582aa055c28f4b19869a0bfa58bc529084d2c5604e82dd00752c4e27c850303ae2c461a88074961f143428c83ac961b025408e813e9617025401c4147812a0b6c01d4141828e01a40a04b0980de050a583c09700792bfe31b85ea87630ec428783aa903320541f088188857097457f4427885601c42134b0582422c0e1a4842c9603026416c803a95ff0c4457ec34705ed2bee2a682370c7a18fc2e74af982e205a400b4af78a2a2bd620a855a95e7192c31d4af183ba0652577c15903212bb6290853308ae2bae31686098c7e1822574c1a715cf15342d686210c852b9628e820295c714cc570c55f15bf18ac56ec64b0c912b6e28c850f08fe11e40f0817a95b3148429a4ad786e60dd400b4ad58432084a569c15903b2060a298c5210a61) (ReplayFast.packedGroup 6 0x16cc47385a5046a1fec0028345021a019c2c586370b5e04a403785431172231c0ca819b03d1001611a8129176a001443747fb868a16945da810d00e215142a187fb1742219c4238b1f00ce0bfc2c78bad10e6094412e862910e2177460c4847976a043403785430332052457985928ff708d408e812911120d142d2810d00ce00142c586370b0e08d4094806f0a8622e40ca81ad033630844164005868a169408680670b1e18a42d185dd0b1a18e42f185a90b2e162c31b8587046a047409480710a8a150c00282fb05fe0c0412887fb04ba0d4c5b6884710b2213441780f7115d21664568827004203dc025484d88e62e3a423c881111a222c41cc47318311fee11a811d0a8615140388129068a0434033858d0c72165c2d485e3000a0bec180858b0c6e17ac47188df05760d52002c345021a22244558b710ffa23841f0849b03160bb417782110009169611a811d025215de0408888846b08d45da88470b66217c03885450a8601bc2bb884f0332005417f885b07c21c222c9cb6b02ed15de11a85b310be304c4268577021a01c4037854303961fec43184e908d605dc2d286050b26019c041808510a213cc42e47fb846a21340e585b310be304c2bb8bb5108e1fec086806f1072216c1f0849b042221545d788490102019c2c686390b2e16a42f1818b05da0bbc002c4bb000a096412d862301f2037a41cc577176a211c03885450a860bfc42c825104ba11cc42b8021056a0a942ed86390ad6002405088388b6708d4095812d10a915de03785430292053c0cc884e8ae30d0c44642358b66032c4448c2700de166c614823511a615dc2b888eb0eeb01c42a1806f09d2144c285847e8ae32ed44378b71021a01bc2a28543039e0d1458e88c70ae205dc2d286050b26177c0338c2d00f2238441683e1035a30743ba4b1d839e020c60a457796e20434034806f0a8604e412188c70106071c58e88eb068a079c0cd8195117215dc0ce882d174a227258ec1c700e201bc2a184e908d605dc58e81ea8b6701bc065859b185208d46138baf044e16cc0e381cb110a220c44bc1f316d116ce086807100de150c443823b110a020c611889709d211ac0f585b30c52168c0bb8b8f1725308e44283450ad108d60658bb500de166c11a886f175e21922cdc121025a222211ac06f019630a41188c2700e2154c2a285510a86089c11a81c70396073c46388b911d606640d68015105a13cc17f88e3065a238418383e10de108d65b8810d00e201bc2a1823511c6021419c80670b1e18a42d1859b02ed08d65b880a3184605dc2d286050bbe30b4470833d07c208d2616c0710a8a150c17f88df04a20e6c1a082aa984701c403785430b3711ac27488eb0ae311bc47442358ffa04342c985710b36019c06f808301e6088461182350012173c12c825b185718fc31285089853239c5d78892984f032c0378881175e22aa611c0690032006c010882d184623725b8c06f0a8605240a78b70984b03d44214c2386420162610c01b01ee012260fc34111bd2e260e288c6830701c403785450a86238417f88df002a09441cd8b890305307624d88b8983701bc5a74c19856a0a9260bc46b02f92e4e5c9888296af0d145ab4c1188fe13a25dacc11024a2ed260ac0670b1618dc2d781ea98270d0442c4c11823604940658888907b075441e4c0f83ae13a25ffc15317fd303631b8c0b8bd60d62604c12b074602fa603c595055217862e585e0835b150c0d6819497472e8c0334c0580ce2bfe1ac8aff0b15300e0eb84f8980302440fc4bff8a8606ac0cb4bfd83aa08aa299c5210a652fee2718b7897f3086411c4bf7843208da5fac5510a862fce0e081bf03a206625f8c54317bd2fbe08c856117db08545f5c64d0b8718fc2e14be981a2032c41c4be7812206c45d24be596ee21aa5f1c62f0ba12f8604d814497bf05640ec819897bb074c0bd4bdb8a661534316863f0c792f660058027021603ba29ac52106d60f1c1fe853497af074c5a74bcb8a2e08122e6cb0b101d170610a85c10c961732317c6310c5d2f0e2c98066977f21bc5dac83710a92e862a187148be718fc2f94b8d85fe23825b8c199117115fe11b857f0b812d762428aec906f048c5ae467383ca144c2858673103a15b423d8836963f21a424d887490332064401441d81ba107443c467383c608bc33981e50a9e047c5c6483f869601d2411c351085919ce0f2883f0d562c7c0f18ba116e2154c2a2850b0a2a04145da8b55045e05ec096800d0766015c41186730ce202e420d885e976b21345e18880974304a41174b1f83ca1aac0f1883d824a08ba41dc08d1741208e411883b103e03d4410483b81fa03dc41d4823907a219407d8822907f2ed45e58bbf03c62dc40f285530a2a2f3c0058027005620fc5ac8107071e021c5b48b1f0ca61b0c0588840979f153c2a880390132140a5dacbcf176a2f5609480bc976b2da45df81e316e22ed45e58b1f10122f4e4418b658196213a58fc1e3038e150c5b2833309d211ac58f8b8e979f145c28a8bcf02522f4609280ae979f2efc5e6c1e3045d2f2e5df81e3021a08ba5e4c88f0222216a5e3c10d1106043c088886916ba213a5dfc1e5176515a60e480670b1615a42d78bbe978b076c2a1819503362d92457c5450a860bec5db83010036012a43fc6290b4520fe2a9800b004e)) (q (ReplayFast.packedGroup 6 0x8ac453823b1151096e2a285430332005417e830105fe0d1c0ca819b16ae045c2a7855100ce162c31b8587009a1fec0d684fe825f22e44258045118a22940e788bd0c4615142a1807305f60bfc180825d04b604ba413c82b16da23322bbc00500ee020c03c80850aee01d41a388cd035a20ca026c01b00991fee4198827105e0aec2398b988c470f840228b57022e23ec3fd88e103aa217c04080830c46223a431c24311ad217e2b488ca90b7020c19d823490af0cd412b82bb0549214e11d88d890970014117456f868215bc425482b810601e4415484b8bba168c15282b5171e22b2097c1170aee22f445d807900360d0415a812f00cd20d615a8b989043153c2a885028c472ddc46540498a8a150c3114045808a01240f188e68093001411788e6808b036c06e804506a620840e181d703c607742ca88b9183e231c03c801b033e2e8c0244821808a0d2c00285450a861fec311c62305f51fee1f08005045e2382022c5530a8a15442a18821069e0bec17f830104ba0cc402287fb0386078c2ca825b11bd1fee2a88543104215141a782fb0aa60bfc12e87fb066120a60ce867290430f840028bcd11c11fee002854f00ea1f4e04885028c470d8403a459b8a8607740cc80150a8a0d3c17f44d78696144c285854317e20774608425b810a0aec5bd412f8b1e160c01b4005976a04bc0418079010a0014435882110ee2db4279886284b32fc445c4211919213cc4784005800a084412c400584b2048408f811d025e021403c800517e2096c2cd88b90a2a142c1d985450a86239c42a88eb11c620b41cd8b6d09ae1f4a2cdc2590242047c097808500f216522cbc83516da23f22cac8e711c620b41f088808aef230c41488c107c22db445f425b84b2047c09780850106238c27988c684b304bc0418081110a09645af888684b315dc09741838b2a019a097c183025e084608f88de825f04bc096818311bd04be12c8211176a04bc5af818311a909660c1812911bd060e5da800517e2043412d8623030621f44348883039a019a0c1c2590305135e24d88e084b3212c12d800517e2151428585430a2a04c408f81210ae222e4475885310aa0ecc1cd88e109360f843e941838306212c311825b176a00145f8810d0b36096403388570a8a142c2a18515076604bc26b881c84b3212c108810d0b1a18e42cb80df0146096442a459b9096188c12d800517e204342cd80670ff6215e09688499172073447547fb800a2fc45da812f103a07345e9459b9092106409687fb0b3521264258211176a04bc5af88870196212c311800500e201bc2a2854310be0f8442d82ff1092097442b484b8c46096c0028bf1021a02cc0948847117223ac0e680670b1a18e42f1885310962382429c00517e2188c086825b11d622e40e6806700e201bc2a2854305fe212412e88dc8307096c0028bf10a8a142c2a1851501b6214c098811d023e04842b88855076622e4475839b039a1f4c24d818289af073442788c30736135c3e94853911604a41088b5f110e032c429488b984a2222441c62304b600145da807100de15142a1886305fe212412e887090db0c0417d4863800a2fc45da886197422c7c43e485189360bba424c58f0c5217741288015056a305c152462384b60d0c2d4c81d11d5096e10884f304b60d0419b88fd025a238a12dc211176a096c4378b5f10d9096e12d88e9023e04a444a80cb10c1096e10880710a8601bc27984e908d604342a282c104b615c42d4888911c6047442a80a307360aa42ec85db0c6e18e42f5859706ae0c0417d88d311c2090c1f08bb1028116a61088b5f023e221a2b8c59b11ce047c449425b84b6106443142ed96be236212dc2c1042201c42a1806f09e613a423582ed0252032c12d42ed80e215142a188e306b217bc31485dd054a094412b8b8c84b704c41088bb5025e09665af885284230844463811f025222140658850846b0b045cc421184220014038806f0a8613a4235823517e204342cd82591106222444a888d1126071409482c106822124033839b180d096611a859b04220014038806f0a8613a42358bf1021a047408f885510b223a446f88e705820e6c1a085750551084611a8bb5000a2fc4086856d10b2166c444886f0ffa23ac45c88e7023a15c442a8067014616340c1863909360f842cb85a90bc6037c17682ef0422101c003825b04b2188c0c545718ae20d141a1812111e5188e0d086228307043460f80670b1e18a42ee818290bb22cc47b833b11f5211e473812b10a908d611a884710ba067444548a18b16019a445c00517d204ac60d88a091032db4470485d800a08d45f888c3025a22e2423c54f0aa20014281823517e2043442381bd16da217446188bd117e04b419d885916b521762a78551000a140c5f88847037a2db411a81c510ba218e09687fa90bb043447988f906762d6a423c2350ce61fee473812b0196215211ac131000a2fc45da80710aa615142a785510a861fec19c833d068208d445e850311de23d417d8b6d08562edc1af8107037a23b407b819f059a19b23fdc00517e204343fd88591836211a42ccb891171211e5ad88b9033a22723fdc10d044e08c43fd81c518291fee002812917e22d923bac8690b67053c2c94235868221ca002c775046a04a400285a591d6073c4554005846a04a447582350252) (q (ReplayFast.packedGroup 6 0x1145f2886484a315a411a8ba104a2135440e42518ad20ccc128800516ea08d441581e30e1d15a65d0882b046a20cc0ed81e30fde15a440e4833800a08bc11a425190560114435887510ce20cc199833d04a221e2419c235000a2f142b6cbcd0ad920ae441823484530cec46f4211808a00141a7859b0c46004c12e822910e221ac439886710d2008415a8083006e160431b859f04222e3a3f7c8cb116a126c468470f8a9e154403a85030aa60274049810a8d5700140408083113620aa2c3c8371082031c427456d808a218211ac045177e031c421421188e221ea026cb7d0b0101160028045009a01dc0418085042208d4466888b083b078c41f4235842201340408880842308d4022804d00f2021410888e30a8a150c41685a916da238424d870e84b322ac2d485450a26142c2a1848311be11cc3f74235809a020c463804d00f2165a108c21109e6013404188c68423013404288e2809b0114108804d04b220bc026c8df009a0ccc002854506822242026c211008a013411a8259903a15b42a285130a16150c38784d310bd08d6417804d91be096411a841d10661aac108883517e22164033858d0c72178c2c586370b0e01142a2854311c616a442888e116da0d1c026882c84b3096441a4235883a20cc108883517e221642a181e111c60d2c274846b11be08d4474483591be107441988350b4a019c2c786290b4620e4455884d0b5120e641a85a5083a20cc3558543115622e42d484730b2605240cb819b16b520d620e8833106a237a419c10f1066223241ac83504222e2403388ab0b1e18a42d18839171d20d641a84d7117120d620e88e28d57084402286ab106a222e464856d114e23442a285130a1611cc42fc4830e1920d6355882f800a2f32355c211118d15de0ca88b8883b0d4c4108211800a079441a86ab10be15dc1088b57083a23ca2bbc85f0666074c1a0882f0aee13cc42e482f8a8a10b447e46ab906a074c002888b111e20bc5bb86ab1119223e41a81d3000a08bc46f883503a60014117888b106a074c5f88045000a223c27988e2911f2124033858d0c72178c45c88e30b5215dc42888e0911720d40e98005111e222c417809b00e9222e4458835000a074c115888f1661224621688e6911f223c41a800503a608ba428c25710a1223e44783530b29223e1a8888d1117222c46f488d822e239a445c83517e201144458067031315142a187e9031222e2445c2bb15fd217e1998337025e217a443c49b116d22162908ae2910700144254881800a0754115823b16ee221a41ac005106a212e0ea822e906b0114002883511c6027c42583331101212e41a88e3013e0114002884b11ce0d24440484b906a238c04f8045000a045c425888189e6237c3a7c5a911561514289850b0a8611cc24187ef00ea074445c81ef030e1d3a425c83511c622ac1a3834b11c2237c2d285a904ae11cc033858f0c52177415282c111d120d641a841d115620d40028545085a01141a8834d11be16a4470847304ae215c425887d8bb618e42f1486d83a201d241ac83511bd217e19c88f290a707d403a484b90a20bac45c8307035a20b241ac337057620d412d85a511ce045c602483585760cdc47388ab022e20d42d28c04906b0cdc022834f11c2095c41a8857107311c447448358bb6177431c86290bc6163c1758067060e072c2cbc82d035a22e2022c0450a8a00142cb842c906715144718b05111120be087822f1111209e048856e8ff7075441946ab8a8a2c145bb88e28c4715142a182fe8bb330342ec4597808a0d441a485958a9e154427c456f83a601d212dc5130a16150c12d441d8a8a0014199842c85db19342ae425b83ae3042128c005025f15142164045808a04bc12d88f304a2107447382ed021e2e42176c8ff05da07341a1814f08e6164a20ec079010a165a128c12f11860944473425b825e096c04080831126233c5bb88e6835b07440d6425b808a04bc47f88f9067e096c47342ed91620bb42b6425b808a04bc47f80d904b6233c20e856884b700140ea8853045509460028b6e825f0114002862304a204bc0408079010a16540ef88330ad904be09780450c4609442d481cd16ae045c2a2854300ce162c2c786370c52161c2f585dd0d5615b446388df04b6238c2b78594809b067c02646ab808a2d5c08b812f0c4609442d481cd00ce163c31485dd0b1618dc2f5800503a620ba2b7c19f068e0136436804c84a3188c3fd8251010601e4042859503aa209a128c0450c4604bc3fd85a90a8a150c03982ff04ba09440e18b57022e019c2c786290bba20e40ea88350ade11cc3554839808a16a446f88ab107223723fdc623000a1fec040808300f202142ca8827106715dc5bb88908ff704bc02285a9039a188c5ab811700ce162c2c786370c5217ac41987fb10691aae35588a88ff71774002825b00921fea41ac5a911be15a44644833808a2d5c08b812f0b520734033858f0c5217742c586370bd6188c002882f8aee1fec002825b11be08ac11d88d48ff7001411788e280930d1c0244577868e027c03a425b857615142a1841b05460d54128830105f904be002812f17e2228c45c412f808a16a43118b57022e15142a1812f04b601cc0e181db03a20bfc46f88ab118e09742398083106a237212dc12f008a16a431180050aee096c2d281c9039e) (ReplayFast.packedGroup 6 0x148c22a44578a46115a2fdc6310bf5180e318860a8b5318fc2d445fd8c5218322fbc6371141175631b86168ba717542e945c98baa17222f8c6070bed17a631085e88bcb192c30945cb8b96187a2f1c5cb0c2117762e585f08baf181430e45cd8c0a183a004c639001116be31c85d68a9b191c2a645ad8c8a15322d4c63d0a99169631d854c8b47190c2a6456b8c821532004c56b001112b62098b3e8953150c25443f58a8a0fd2255c54309590fde2a283f687e715141f944a78a8612aa1fcc543094d0cf62a283f885cf0b9c19e459f8a4e2d1a2cbc029160d051e01581468b2b001440b4591800a20522c7c0051025163600288108b1700144054587800a20222bbc005100d15c600288048adb00144004569800a1ffa284c0051005135e002881a893b18842d64499848e156c26581728907047405e4409879e14a429e433d8046089c44b8ba100462d7c19e802303aa08bc038825a867b221c40e42518b961792033c35f064d008e01180050a8a019c08d80f100161732033c023000a203c03d855300722f040348066846b049c06e4233800a203203dc5530a8a2f62033c10b16e9008e437802300ce01ec4638005101e02545f888b911c2154c2a88045007222740dd8027173e00ac0ce8843105a08cc46e407b800a01ec4074233865e03ec184866e80f701ec0068bdc8453047403a407b813600e2033c02300f623845d988c71112021c0878005101e2fc442c854303c208a446f825700ce163c31485dd10420d2c274846b11d20a941598b4d11b906260a8817280f7008c5f880050a26142c2a8854303a601ec40788e1117216a424d818911be11e4474817d08da00340a88b01113a118c46e84530ff106262ca807b80f6008c0e9854309e60d44274846b11c208a4471823511be23a412b82b9025f1764152407b80462fc4002888d101e238445c888911ce025c19e83e1025e16a442488df10a2178c31c858d00ce01ec5b3882c825f239c19e8005101e025c5f884f311c608d446f818904ae019c2c686390bc60bac18188dd01f300ac01c402390de008c2a2854f0aa2238407c823311b604ba119c545025e0484411412f91ce0f84002880f008a0944463889d0a8a154445c81bb033a1b1a07cc02311c22ecc4638889010e22ac0e38005101e150c07c83511042026411981ad113a052c097806f09d211ac0bb859f0c6e16bc0f4819b033a15da182c1dd09d108ce1a885450a16145416e842d084e04ac1d741ad805200f207cc889021e239c19e80f909ae231c04381c700ce163c31485a3117223a45c7847111bd03e6444810f118e021c0e388e7067a019c2c8861b0c06162c31b85fd07c213442a7824d000a203c3fe85450a86238c2b68773084208cc2af86490c9a192c31f863b0c4a03e445c81dd033206b40068bc081f3126424e854d0a1203e418283690811096604a814484a302542a18045007200340138bf5032d06b62a8854317020652022c0291615008e011886e807700a4591402380760434038825b10ba169447088ab0b52237c5b8825708e6011442a80a3035a126c45c859717fe227401180090ad618e42c685db00ce2e2c03d8570835b142c455807104b616a446f84730a26120c2a9854304b20f8406d88e70d7604840824045915601c412d85a911be11cc28585130906154c2a280b3023a211c44483e104b2126c45c8597035a03dc08386a880770014407803b0a860744022819881bb027c031c34900e9011604b800d007100ee01d804510c2238445c85a90936037412c404590de0944446403b917200ec430850b000a144c2a18483101e238445588df0b52025c239849b00c6096201dc86f0076142c2a2851504a20ecc47088df11ce21541cd83e10e0500ee45c804510c200ec2b4456d8a8a150c3f445698a16144c24184d5012e150c47088ab11be16a43a784730936018e06d86bb173e00e201dc03b0d56135201dc8e10a16011428988b909aa15a42418349066601b403185431156237c11a85a904ae11cc033849b0b1e096431480db0bba1aec15282ad007515a647088e707c2096424d85a8808b096c02280050ad2200c2c380bc8ad30d44022809b0ada15a40a2824311b115b604d8863028915a62b486390bfe15b2355cb0d173e2c2a2c3c00b161515b61f0833308420e4c061456987c20ccc27985e309aa238c46f825705d60c1c108882c89ab0014407404584b613cc0318045046b238c0448888808700ac0214211804e2f02031c8b9039622aa022c33300ce162c31b85eb09e6238c46f88e905720d62002c2350ad208d400285450a86135402280f100260bfc039822e808b08d4022800500c62dbc43440639056011443384d510e60844032806100c608d45d085130a1615b440e8483175a061c3668b8f170615cc5b682bb10ed135611a80050a8a150c26a80f10022227c26a8005106e20ac11a8ba10ada20743f786ab108a2e0c33985870936067c41846ab84222e845e3849b179115b6417823489ab08d40028b6f046a00142b6425186a2096a108c23504a213541088569800a228a26ac235000a020404284d50ff61aaa108c251000a15142a1821101e2004c17f807310650846128882b046a0114433887310d6071c108881d068611cc5e2877484a308d400288a3046a094426a883d0d5513560418081046a)))) (q (q (ReplayFast.packedGroup 6 0xdc41fa4bad888a005a5d2c56709fd2cae0ac8b2a84e70094162845304e52c7e1a68b1e9747130422382f107f12e7e1dd83c10f95115621a84550a652e5625b8aec811b11cc0464b93882a042a5c8c3fd06d60e0256fc55d15be2b625c7c4dd08f92e361f880ea97170ad455b499981fa03d44cc4b7596ea0b1c1668ac4971310341964b8188c214641c74b4b85722d2a5bdcaf7082a0e3a5bacaad05a62ac25b8c4c511f90b2615e82c912952b1e5638aaf05aa2ac2563c2cb158d2dae15a82c1057e2aea5b3c2bf05760b045664b6583962e3a5a1cb430a6520a64ac82b112a11646414858685cf0b9c2c84ac7859a2b1a5abcb5705a20b4c5634b5795820b545624b4b8566253222bc4370962115a512c43908c5120628c850d075d11f6240850d08f926862088862932b265451280fb1341265607e80f513292cfe1b7841110a12cee17983f896470e4c2174b1f87e210b258ec4cf00aa0cc2588c87d05d52496209838e9217095c17549058816156a481c04d121a240407b890a809b013448280fb1249013607e80f512050006003800100992c36262846092d30aec15c8968960f14a4580493d86d20e0248ec93d019a24724efc0c5123927164ef80cb01a227124efc9df018e282a580c20d11252bfe293889295e7158411b8ae38ba61942531c31d0ab5285e0d581f8939f10e423f49b3801a05ea2b9c57302ed269e0a5808d839e05da013c02701192696038806d02892386036806b09d1192618d85cb84ba0bda1f7c3ef01e115565a5817a8a03099428f44fd89fa1554280408d811a00f22d5c4730936053c32481768317062c2d585cb09b517d647084da8ba317d42e84997869e128413282f888ab18b43048454932310dc22a430f84460c3a47fc2f3065d23f621c84609103118c2308031110117a621d818d09510c3e25d80470b4617a418748fb83fa081247cc27b051a005a47bc02f00bd236620280b111b123d6231851b040123ce2b2853e91e304fc12548ef882a0cb2476c4dd09f523ae2d488e98c5a14c2473c54d0b920852471c559037923862eb8bc291bf068c0ce89b291bb269c0cf8a62908308bc126456b908215aa46dc913019e27d246cc36907760e0a419c33b1065233e5d3855e918b086c46248cd8a360812327c8cf119a278407d899c8af315e432748cf919e288246bc20b15b215f431a48d586ee0fda469c2191675234607e80f5132d21de43b8380919f273c07e8990919b03d407b897c919703ec4d248c9859a114c37248c383a6230a463c02f00b509b637e86ed04da1b7a462c4b5030e16945de821282bf057c0b0851e918705440be42ef8676095c155887d05dd230604d824303f10cfe19f825708e60aaa45fc473055101f603e8087120922f604d88bb823e01d245cc09b024201d245bc1d1035622d60a981909167087c11c48b1860e0c0c4bf48af813a023c4c248ad85a20b1c50b48ab83aa07e2454c1db00e9229e26084a8914b00c400b48a3868611b415248a18246029405f4855824a21520dac1b5113b024402d41b7836e081244dcb4315b1225e20a80550215225621a84569127158c29f489186ee0fd2447c1f3049d22361b88388842f086410b488b897a156a30ac4c90ab5180e3018614854313142814297852e003c15048898ac6156a443c09300b5220e017831b1103097414c487b8a7a143423148798a36119a43bc5f10b5921d626284610a1a14f2439c40b06e20e2a438c5f30c121154283838090df13142ad486b86e20e3a434c16d0409219e1b7838c90cb146423184610062097c14c486386de0e2a430c41907e9217e21d83f890bb103417983f28bcf10f423045e58bca179a42cc43f002d18ce2f8863315b121560ed822a8bdb16bc2f648538ace156a428c28f071d213e21f843d002d21361b883f2909307bc429484797c608e2422c1f30a05210e1e88b46908318bc56c483d811e01d241cc40d07ed20de0178058906b02740a1483384ae0b04026c2a5009a00da418c121013a018a417c02101060b3401b482d88820fe2415c0a50905207609180a501d1206e23684da903302ac0744817824602f240ac17303f6080a409c0e901da02b41f945b1833a05342d8481189da156a407c2dd008120361ef8426901701bc0a248098826156a403c32302020162402c2610531200e122855a9003159c12547ff8bba0d623fec12b01791fee26084aa8ff308ec112463f897a18fa3f7c00b00711dd621d84608ee7075c0fc44f589ee13d42ad474f83f21c3e03983648d7704b411246ab8822156a354c51b040503760ea812d01b9190609686408b7f0f2c1b785be8cdf137c03a464b872602fa324c4db0b96169a20ec1290839191e130829c8c8b05dc00382a48c87071c23784da8c83078c588463f887612aa31ec4bd095518ee208838a8c7307fc28f463780d601a41154631836e156a2d0c015053512460aa817284eb05dc2d085a70b5e17842f18275054e0ee42484629811e0512312c02900711886238861f84a60a9230ec35f0a05186e08f81448b6307142d8818a8c2f024c190805a8c27027409f46118a9a174c11c426184c2097c28f460f8ac61502306c09d06c9182e5ca82a48c0f04545f7460586720d62002c00510310b3e16882ce88b3148c22c43838a4a0e0a1c0c5250701116e291845a88ab) (q (ReplayFast.packedGroup 6 0x2fb42af4d0382d2337a680ccf5040533e66808ceb0c2e009c67c4d01876a0f741478ceb0c2e231c04884fd09a22b843ab4cff898a05b4512431b8636066c30b8cfd02d233fc1ee8027059e1b8a67fc617005e104c1478281118e322c0368091002e13f407288e105ee33fa67ec4c511992b3e262819719ee217a324c0a90a3d0c6e017802719d6185c18d809100b60a3c3244ac9959225a4567464987ba33e218dcceb0c2e00bc26284fd0a06155c67e825d06360d3c4cb864908c62be40728c8a99ff131421d84ab182633da67ec4c519d6185c27e802f119a05a422e8cf711c2016c13f8cfb99ea32ba67cc2cf0e6933de25584e103212336466846299eb07ec0fe801699e70a046724617805e185a678c377199d30366068c7e99df0d2c1b24ced86920d92675c16d19b533a61e3878c99cf109c20783f701c610bc1a8834909f931fe63f87ca99cb23ec10281fb002d338e10c8bd299c303840814cdf8826337656b838a99b7083c1034cd982da0702477c05511dd335e3be876d07861d9266ac1010ab5334e053851e99a303c40814ccf881e0fca666c0a7075d308e1ff8c228ed70dfc1fa47638ed60f143b1476b8ed60efc3b0476387761d8a171c29f05c530361e383c90e611e3e60683c90f1d332e10f8ba88e870f1c1e08742999314ac23d47fd875e1ff41d44cc785ca30a401c449f886e127a1cec34f00e90db620d836d073933161078200998708341254cc195c6157a64cc3c10fad307e64c8c1e997f0ffc3d94cbd8a56147c5d6c4431759019e263828300cd32ee13e838e99730dbc431838f079632de018829b196b00540b94cb38796218a658c4850e2532be1078202995b14a41e78b4699571054654445984d21162654c4c71111329e04a810a994b0d3c28082fe861b0ba4186473f84c20a6a39ec73d0e7d328e281803b05c132860f08554993f0f141dd8790993b01b42174ae195c22b6264dc07106c932661a682fa992f05c41024c958a7e150429483d49927322c0178108992323e42304c8f82a211fa646c34d05f1119621c8464990f13145124877898a11a23d1c7ab190d1d1e13588768e731ce425d84b30e8d1ce63d184b50e71322e0828109011e016a644c00d002a0a62643c79f07fe1f0a642cc810966320e25a873a99031ecc25d87548dbf1bfc24486de98ff0f143cd4c7d869a10ba1dbcc7f18fa0eda63fc7bd0f960ef43c64c7d87720f0c3c84c7b86c20cb21dbc79b076e1f7263cc413098a2e0263bc3c107921e4260fc2fb183e0eca314c1050c52042263ac1d103251eee12e82f88ebb1d7425984b50e811d763ae84bb0f7531ce09d824c98e3143c1c2853c8247132c091483b90760b82637c26508c131b612e82fc98d7134427d46b78d6e12e433d41d38ac6139423e81d309f531a6208805305220cc2633c41b0fad3196134838e95d72bac298456b8a4215aa631c52b0a3d318625884b50ced31362588c4c98bf1ad420387b498bb0d3c27e4b45968a08e262dc4070cc11abe3d784070d5d3166205837100620e3a61cc4c518712f262648bc898af1f0c200869c98ab12e42d44c51880a31425a4c4151691175e2eb85de98a70ff43f44c5187fa1a9a627c4d30ab921de1b5887690e309c443847ab87fa100c3d54c4d896a1caa613cc03184d312e1a784f898930e6c4c44c478b9a177a622c4fd08fa11145ee4c4383f213f25aec43516b92166234846305262162620c4d11875300e6018502981f303c2814c3f8a522d1a43bc52510ed30f61af84f88f6f1edc17c4c3b83ca13f2280c2630a0130e62b184f8986f289461ac47d17ae13f239ec4b10e791ede039806d18691d6604f81f88e7f1d6425c84b70e7d1d663ac84bb0f6d1cf625a84b30e7930d60fc8c328d2b1a5434e84070f3d1a5620184050d291e9601680588d431a8420387a493db12cc25887ae93b327644f680f7131930ce1a3834f09fd30c61a382f8985f12142994c2d8a5611e2614c2df00560b92613c34f09d1309624487189847106c5d44c2188220a441c74c1f80e202f260ec01101e1306613282fe982f14ac1d44c11869e07746084c1584ca09742304c1382c2054c2314c118332005417f4c0d87861e62603c5190a1a0ea2091c28511f903ae09180a501d5301621c8bff8a4e11e25fac37b0a3d2c861ee83a8859f2c841674bf188361f625f7c03905c12fa6258877697cb02c429a4be386b60d3c5d24bd980620cc25e9c84715b12f260f98ba496d7077427e45ab838a16aa187c407061d1156242845491bf025402048dd91be237240dc34310352d5e1a98b5696970b045a54ac796d62b1a47fc40d11fd22fe1a188be917b075445e4bc7824210ba30ec4c70c3918160448604978b056c0bf4b1f824e2c7a5c6c12717192c7620a8b1c911f159c44745e9898617a203ec08300f9205e0528816906b048441a4807811e201a5e0c54501de004c2a180ed00e20bfc092802290bf12fc42f43ef824e0fba577c1d915dd2efe17d82f906e209741c74bb788e600021c4c3cb07112ed60e98180976705440bf4b67887612fc2314a29810600022b9c09300b90006000857293330d44096842c8d03086410e8680919726644658a2896af0aec5ba4b2196ae2c82167cb5712c60b3c4b34b5796ce2d5a137c27104de1b721f7c0ad07dd2ec60a98172975f) (ReplayFast.packedGroup 6 0x11f45a88a7b030e1fda390c52b17e90f4e21c875d0f6a2194440875707a6333c20c83dd0e411df61138a868e43089c3be88e519950a4e3e5874f004213141498721065e0cc41a38a048e430a4c211874f00920084262846108d210f421f817114020f4a149c7cb00921d3c01084c50e420a4c4668169135a1dbe2628a5d0ce62812390c04908461f2c3ab84c50eba1ed4507886507a6333c20c83dd0ede087c11388e50e4215823b7c7830ede1e04627852504362e9a1e9c3d30ef9283e592825d15f2283a3e5c4c50876297c3e5846094bf10ec26284dd09522bbc23e47cb88761d3c26287cb1a16297c31f8c13159d297e14984c50a8610ec0108cf507ba118c57c8109163e02b405283ab0a5a147a3e5c7cb0532097467b8b668f9705c45b347b58f96100c3da4a51983a0642211c0210e9e294452f8cfd02e205a40248a5d098a108c4d6c32d06c20424085811b0289108e262886500421d3c5288a5f19fa05c40b4804914ba0424085811b08462c945b889a5028a183468d4423823603c44d6841919ce2b7c21184d10c1a13f252ec4c514ba26bc5024a5d910210f453249ad81e22be41be8cce91bb237453989ad034a2972532c2fd1403280400b4a5f88762944262846308c233dc440831109fa26d62688ae0935f0d6c62e49a9935229d44da81a314c926a64d4819d034a26ba4d4c9a9033e297a54fc185042d2a0e1a4842e94a31d3c024802110a22f840854a0f88c611a428d8c9705312816502843d04fe1182502c2ff14022be442c4a0181ca04223b5c0e50ed519ce039867293f707440eb84a893e322dc254474f8e9e10542ab84c513e20c6c04e850293f3131447649f18e9e012404d885102891f4e015803e8e9f1d3c20a8413081e155c01084c50fa62dc4592831b00d233423e9c4c50aae10543a788ed13e2105420987d293e31d3c20a8557098a28945b388ec93df0f741078a86939301a464d48ed8636238647084fa8dbf131447643c38dbe0f0c371493583fa33423a7c04910a2103c20984150fd61d3c2ab8021098a040c0788b2516e21dcc27c485180de2dca3f5c7d316cd1d3e04f874e8ee723843b94739898a118a339c06d03f101262b38021098a1ce4209855b009207cc02a8b8302de00fc26a40498ace1314209855b0a8a150c28a810b027604e402085690092162c1ce802310a22fb21cecb690ce6067c2c340498ace13140f88b7700460e7402484f88e73159c01084c519fa1ce42ad816d0a86042c09c83dd0fd601142ca858b0ad230340cf85871107054c0cb47eb8a1614542cb81f703e22ddc011859500ea0edc1a683a88e7310543f5813b0e7213142b381f306351ce63f5813b082a1ce4262856706351ce63f583dd19fa10541fd824304822a1c6068c7f078e1ce23f5ccfd02da10541fd8cfd0ace0084262888318fe30341e38739049a040c092822f00d601cc0f187ea8e73086c290816303ca1f4c3c78739030e2ba2441ccfd004205c401f810307ba205c23347eb86ca13fa3e9c4c50876220467b4591824a03c22bbc25d002d119e3f589e9122a032c4e4405583e60702010c0210ace015426284130ab6145428b838f192e0814147816d00b6221c3e940558042159c01384c500aa00b40b68467027604041ee805b0ab6165457b85430a16145c2a283b704060ebc11e82430906008c0098c3305fd119e0b4816d005a159c26284670ab6150c0cb858707ba165463f8c0d030e1e3a233c567082a016c03580690122210202ac02100aa04042628a25004208c4013840f082a081428e85110a3607ec0fe8bc508ce0f744418577033607cc3fe83b7084e03043f58a0113f60cec2c847eb8e8e24840688a0e8e8f031406389348bcf29444a780d113f116464f789e913e228140e38113010e079a2bbc4c50c2e2b3c46384ab012223845d24055898a159c013855b0a2608cc2bb84671106008c11d823d0b16041444180230a862d6427b8b2500aa065c2c844f7802a00442a280f116b201c4131c6230045097e13182f68043097c0108413071e0e441b783da87a71d5c10f87a30f6a1e6c3e587eb09761d1a193c4d11109013e63e83f68043344c01085e704be1314234840f005a05a457c8cf519de03941bf8c19020a013c0a2431583c613a2010c5e71a0e097c2628d131a32347420a804f08c2144c28d83270ab613dc277831506b600841da83b71a2a2c82010c2270a3614640138af9183210b459083d3154a2a0c5538a97128a2a442368021010620cc54f4c1981c2041408e80ae864f14342898327183232940398c428e4319342d484b50e41347668c802d1a26341c12f8b71110e016c0488d1b91c213f268cc25f10ed2c8628685191641345e09580ae9a2b1204095842c91d714844754d1384be3446262877499ef10ec262885f0956054c67b45e784be13142f34d0f84320852686c21b0429342e21e801505e22b3c3fd4d0987ba0ec2683c25f1a0b13140b684689a070acc4aa4cef881e0dfc0728cef19f332341fb4cef881e0fd4072801697db30cc17d431b8a0633bc27d425f86361314512802f17da340c0178cfb11062fb467c819b0c2e0c6c262802f002609fc12f8c37118e138c03480910a06155c682842f199e03c46454d058a561ff25f6ccf90336185c01783dd08260a3c463809109fa134464580d90436))) (q (ReplayFast.packedGroup 6 0x158c28184f909be079420c8849166213445d2867f15e6087c110866c8cff162c3b087230ebe19fc29284bb18b918de25e856309f209a41da804309a2106431b8427079a15743c688c38c9a17cc5c887928c6f12f42a18889097a158c2a18387081a0f5414b85290876315c29f40438ac612f42818acd008627f4461812d0c6e0b0415c89429187158c25e84f909ba27f431b82b90582140c50c8acd09be300c24a8d1900ea230c048893908e2280c1c985290a7e2e24216803107be2d9c177829705e6256a501c563097a13e426f842e8c6f12f42b184f90a0627f450182bb129219040fb86369407258c2b184bd0a0613e426f8c03117229640688a02959b27f46898b4b15162adc15a896295170aec157895094330b3c04b803d0056286415e82b305722ad250cca19156e0ac45664a19855e0adc55d49fd983212f42b184f909be300c2818d13059e25645ba8d151516346403a8091117214e45c4800b181227f453a8a189a330f342174b898a862e2421d8c5710452e2614b829d04ba2e242164d15983204b454d4d13897a158c6838502983312f42b185031a0e3062021c0970085341e04b8040983312f42b184f90a06150c1678d0712a60b144a58c191111342e440829698330e1c5618c1913322502683c4bd0ac613e4281854316ea0b4c2ad83871a0e266454a4d0795863066206829716ce22dc31f4ac3862e0f9460c48c391862d9c0be800d002a0a724b0c96105822b0a631c36f18c5275e2908afa9197232c4eb4c3d898e30f2681c4cf15e933ce288851b08f1339e00d849300f2178c2c249d385822dd2494c93308e224a24cdc0fb133526564ca89d299bb25cc229897e9623095c19d82b306122c441524cd7972e0a92667c4f308f9216626588588a0f1444100445986ce141c22c8924999b132c2304ccb8992222265fc4b3080e16a2575caeb11fd1fa665f87e899831acc20087e8994b33045fc4321864220da64dc3630a0531f627284fa98bb08744674c5788c2118c0ff803102d2147c130837f002d31565e28bb509f5314610c8afa989f33343fe45a1801a1682621c01502f52ede266846292230d44488482d86a20d3441641eb810607aa571c37117bd24162a28904910f00b44434a2384c6097401143d388820f4a4c7c4cb08d10e261b783888fc3137441640fd81fa03d44c747cf8fc20eec3e749e986862eda03cc079006d276e0ee81988aff15fc56a499f88220e42459c55f15c622ca218c12b0861264e4c980fb01ea267a4c9c99301fa288a4e9c9d3130127364e6897493af261c4eb80f713d1274e4f280f713a527364e680f713b5284e4bf897513020d0c0a582530562182a48ec91d01ae032c5094c3382be064260eca03057627f260cc34d0b951eee1a387ba938703a4487c00b18311f2e4e187cb121d1ea605c87a89833004c14d41eb838a07aa407c099101d304e0958b0283b305640ec817a98232d3c014806b0071303e06180c100d2002c01e49a788de269c2d385e3091d30362ba82a517eb001c2c94bf384ba32322ebc46d0556175c26d4adf897e2b7a5f6c4c903752f7e1798838978b07840c043578252030a19ac33506ad2ebe221847e974f14641fa83f704ca32325d2c545081e22225c6c22104712e1628e851107592e061e387448bff108406f8b850bfd2dde61984df07f10bd617a83f296e70dec1d74b69843a16a25acc521043a101c5ed4b3783e62c862b3824c9633151459b4a6596320ea22e3c0310aed0f8e2e383e294530ee45328ad8940b071c51445798af215822cdc11b01d113b62cd84f109da0774252834f140a066400a8b3705f109ce181827295df076403a41958676095c1514161832a06440b083f895d302945c649c381a2032c4e14adf887612a2553c40b175d2a7e041803694f70a245864a75818e031449b4a738992159c0f984fa94cb18b42f9893c94bf0d4c17048fd898a0a2447e4a5d82be06621e9c4bd07a5127e258849e80cf10440334a0f98a2315a502c4a5182126462b1861c91ff12c44c848db898223fa3b5c40f0ed5059e2668166911b102c446432b818e236a194c32b0ab20ca2305c4730c160232500c52318a926e60cf89b893bf148c2d449c581b204124d6c1fd0405246e0b1845a908f211c299491183ae22e2472cc0f09f12196563894f1a06259a405c4e318591fde2878511015d1f8e21e828108c11f2e06880c512351e3e23b851e8b171e34201878680930d1c1b24021804201240b6858a887f0a546794167887e059c231478397be11ec3c0c4dd09ca06623b7c06b10151da608d80f08e9f33bc00b458b898a06fc2318c1308762fca1e1c9c908590a4e46287e2842f05c468040498e9e131414983b500922dc45128031042e05a466e421780920a4c1db852b098a28940b48439185a11fc272817a80931da41498c7f05261d3c024802119ae0f0c299862d0c6a170c2e982170a6618d42e9862d0b86131421d8bf9110a04c426881070952036454f4217842e04c45fc4217820e0364606878f030e085a2b4c9c5125a277c488439d8b160e742b4429385261da6262874f1702108c024829519f51d761ba8af888470a041b9838e87a71374254432d897612d43b44293884601243a78021098a1f2c1498b71144a05c40b4888307a61dbc1968b4d0eae0f742ca855b09de) (q (ReplayFast.packedGroup 6 0x32c4b642bd843215fa13ac3410147028c4c441cd8ab2140a041c087010606b64b880091201028e096897c813725b4022c12912f9009603780a302f500660ac8977039a263400c864113120e6c4c04019838a026c4bc40098012123c4be400992ea262c04a8009131a00644bc803b008200e44b982ad005633744d3400992ea00244bc80199302262c012898709b626145a6897f04a60af423881c7012a00e4022801912e633740a58274804b262c4078045130a25cc01289808013262c279898500122602012c02509b606b2247c1df13662c2a05fc0bf014e192204dc09b12e2025c246c0cb120105361c9839b0299114e08c8117022625b44b7882b12e10a8e3fc897a84e7025c03a426784c222920c5c2af12fe00ac156803e82b711c44c5414d817e25b2051c15102b60812045c97712e625e40dc819d0d950096129841f066e1234004845312f2022c051847112ea078401282a3029a0d3c4c182670bda09ca0a6c095045201d44b6812118910096229802504a6176c2d78273130617842c285df0b9a107c0c58901091a00241a78979029a123a0c5c085006d0536236898d08e225d40f085e10b0a20bc480809500ea051e08f897c8147062c152400992f6136c4c3814712fe00ec4b98025091a24444c48253083e0cdc1218be1023604744b7896d01460e6c15185db0b5e0024139814d130613b44bb448d89b6261c0a3897f04a6107c4c6812f08da228c4bc85df0076173466e848d0a5e25ec1218cda89b702541a983b509b60b7c02044db80562c2a1acc08b06b1107e15d82b7055e24040d6c987028e25fa0c5cc47091d05de0e6818a829302640a482ad035905260a48087008a25c20a4c98b039e0d0c23985fd0c32136c24a809903ca3034086897d083e05244c4860b0692095c4548177130517f62398343172e21fc15280070119176604581cf057627a20bbc97912ee072c0bb8901010627a415a897f0b570c443dd417792f225dc0e5814f08e605dc2d38029131625f42f08473068616ac4c485d912e22c544c38395057a0aa22ecc08702261d822d5c347025a16ac2ec8971021e17f44b783f105f517662f08b150bb20af44c345ab838a053c23881770b4e1784096812f068616ac3af89851306021c1a489710bb20ab4159860d0c870c444bf441f838e11bc3218495029205dc2d385e1068a1d8420f82a9130105260a4814f113e25da321c6430eeb0d0c4c0476188de1d7e0e3859316b605240a7819b165a25da2fec1310222043c4b6896f17262ba22eccb23117d17563af897a8b6f04bc4c541e996a225f2097c46d0572022c19b81e9025d160e2ec82a883d3022c15c833703d217bc1ac41e984a625fc00380030392022c2db81e9033611b415c83370b0621fc2fe803702ee123c4808975089600ac0c48973033a25dc59584951036175460545b78572022c19b87ff0b6d1d7e3af897116c225f23afc10f102e25ba3abc47304a60d0c15546bb8d76253c15d8ab48d770abc15a895e8d3731fc2ebc3c919d116c61b783b287cb0f1c3e243c5947e24b40678a0a8787033c06a80d713810c2e18b880286132e043ab4303860627fc184898486070c2c1818982873f0cdc15b835885db00c414f426786060cd212ac11d023602ba116c12707ce03b20b0c5630086150c25e83e50a7a0bb42ad83d5045a175c12a84fb073e14fc0b081bd094618e20b0c5630086150c25e825509f61384268816104ce0f0c41a86bb0d12278405886551166194a116c563097a095427d84e102c21a6c034822d0a8612f4021856307ca14f412a84fb0ab605841e1869b0d1201dc2eb81c109c220d417683d5073e125461983c5147628e42d88a34878b010c34d809905da2d9c1b0829707891a6e021856319da0f9429e880f0086150c25e85630ab6103412a84fb13320f0c0b088350d12292c0218543097a158c2ad840d04aa13ec4cc831d0789175e049832319d90f162a184bd008605841e18689106a1b8c49783c5059a293a12ac1610a8612f402183c3106a158c1f2853d05da156c1ea839306921254279809f1a0e33b418e840d06261dd421687e1094e03740378181116e1a6c34482550bae1c4a34dc6891495175e49488c914aa11b45274255945e28b45188a3304aa0cec51b8a35039e175a0b0c5630086150c25e83e50a7a0bb42ad83d50d3613ec539809f03e233b41898161094d1a6e2a184bd0ac6156c1a484e109e61a6c212840d0e471834420469b960a2664126426785da1bea019c51b03fe07ec0fe82670066005a1e1c349174a32ac1e146898dae04d433043c585820ad452943bb87761a6c1e2868887770efc1dd8686809b035402642ed808612f42b182ed069214f41e68d19084e27240938ae28abb12f44fd84e109f50f96294850f06922c5c21789c9024e2f7a021c4bd0ac6157429e804305db241458b40438ac615742a0820d0ac6150c25e855b0aba14f4286804309f213442818419162e10341f284ab116e2d9c176867f84321d92176c2ed0b1619fa2aec4bd0ac61574213890507a919fe3c38795096e277a31bc4b70e5d157625e86370eea0ed4021856309f2134420c83cd0cfe1c8c2b184bd09f213442a1878d0f260dac1fe855d0c9a17cc1c180b119561a32391c78d0e4609bc3ca47239186157233fc043079a18dc5938425097a) (ReplayFast.packedGroup 6 0x664bc8019131501860e88a16803f07645eb81be80330064235807709da006600c806108fa002448080250ade26045eb89730102007a030c06100ef2ed44ba401f80122404160801f0666001c0128833006e260c2c0834d16fa26240a682a880c300644c680091202073c06e8981068600ae16080008033075c0a3400980c211ac0048019010a25e200cc009011226340128019130a0d2c053807480330024030846b130202244c6898b004a0cdc15c809b03c201d41a78119130617bc12b8cd680130184044898d011625d423b84751316025c4bc8099130a260415c833708d6009440f800912da0d642f78b9705520e4c05f4009811625d44c5809712f202644c2898105720cdc03b806108d600244b8800702220d642f785eb172e0a940a582a904ae25fc4be85f7130600ac00c857681172604054898a80c326044c5808b12ea0184054c097013225e40c5898480c326044c5808b12ea11c4044898d004a026c0308978813702244c68025013601d41a5810d1309026e04480a8810b2604044898d13160094030c06102b226144c18085066e0ae412b82a5172e17bc1aa80f91161022e0448bc5131902264c5808908da2602044c089130a2d3440789870116026c5098972813702244c289810686262c5a6897f0566094c15285df16c6026c0458975013200940a48979021e2d944bb410f86ba21b2045c08b15a625dc5da8bb312f206e44b9819d0d99022e268847d03d2134423e809b011226145a68099004a1194045835d15dd022e4c58089130a2d3466e809b01320094045835d0add026e044809b130902264c0898b025e25e46838089130e26044c5812f12f20ae4042800912e20b6c4bf814b06062e5c4c485ef05ba06b2044c98113160ae4042834300120e7c2f785dd172e0a94154825707260e544c18989021e0d3404481828317071c19b82b908e20d642f78b9710fe19120acc34f03ae09ca087c971004a044c0878989055625ba0a5c337055e187a08cc33703160d62086c98112ea071c04283330b6e26341a8898909b6114c0ad8c0c814726341a88989010a0ccc0a8815912e625dc0e28453014503764808081810225c40418979010a2614012897b04862eea046c02503be01d2030c09f0219011605385ae800f2604003896f008a0d0419d8989163e260a022c06112da009408c8989029602344c6835100ea01144c288af013212344b8404581ba01144b840dd9302123c4ba841f011a263408c8989122225e4004890102b62812022c14b02322624151848f12ea2604030896d0386002c08880cb173624040668b97008902360a581191312001c4b781d512f208d44c28981091e25d423982a301ba01844b681c3011a04444b880090b9907564c0848f12ea11cc08c898902960a8c06e806112da070c046811112e2002441889010bb226120a5c0dd091e25d44c0814b014e2634239897d03aa076c4bc89770b6e2d944c285a70bc20cfc3ab8983085625fa0a5c0a9000e25bc08c898907e2260c1ef80dd091e25d44c0847305de25f424d81db12ed037608c898902960214041898501ba25e20a5c98100c225b41c9848f12ea04644c4814b022225c44be8009066a24044c681e7106226142ec8979117209044d241e780e62f1a0a5c48f12ea25f44c0815b091e25d4003896f038600442d9859312ee052c596885512e622dc0cd823103ce25e219ac351178d0aae1a683f108510a8e0128077010a01d41a489848233004408c843112e904664be81190b0501164c38045007d09d6239808c8233020c030896d023226041cd81c3022b056c046c57517ea0aaa003c97d066a02a4247897500c225b408a8981038611cc1a1800704ea25f2003c025000e020c4bc82a312f9001e4c08343091e25d4239806112da04540e18bc303062d8c2f0808d000e02e4155414792f6051c4be41df83be25f2247c01108631d444be427583aa076c4bc8977010616ca06ec0dd12f901862d7806101532634053c1e312f901862d7806104ea25e2030c98100c225d404184311202029c05481c30022123c0bf44318b5e01ac3f740618eea01844be80830ec2262a030c5af00e601ac052896f0152070c0308117021e26244b8897d0c82002445e81df131a24044bc8975130227a42ec82ad057e0ad44c2898712fe33b41d18311107210c22e6c41f13d224022d7c025045e25f22c1c97916be25ea2bfc2ff05f210341fa448f903e123c4c6834308d6262c16085d51731136e15d818b1201123e23a878e838725f40e18335804a08ba181c981060611b44c543039302094c19b82ad054a2e5c2f7860485bb00941a68a5f04e609d60ea897c835b0d4c4c183030669051e01287f8821b075c41f40a3833a2d6a04dc0990081022601281c3039209cc4bc4085810a02240d640259302026c012839b0145011615682db131618844bf4025808a26140a3897101120cdc08680690196240413a802517362e5c15482ad0081009613a8045130a051c4b88337011200944ba81c712f20b74156858285bb051c4b880cb1a0e240213ac02502b625d2022c48f120200244b88275130e0114066896c84eb09d44bc848f12020b7468342759316123c480800912e200944ba810d038e021c26d82ad130211c413a8c0c89db11c44c044db891e24040348040891f25f408f812912e2))))) (q (q (q (ReplayFast.packedGroup 6 0x104c1c843ef87de02ba2b7c8ff0c06127a07dc56f01f603dc4f3456f800203d44d143ed8d4e106c351425f87da0d3412f44ed8a4614943e644e78a5e051a26dcad7071d123e10c8272891b151428f837d86fe0df400b43818a320e02110cc230e0900de1108610803b06640de401b806e006c00e800088f70dfc0574477961e3322092c125103111d655e8a7d09362aca232c6a1080a100c34c44538252047440088508893040c085840f0b210cee63b879a832b0cec43e819482df04d46524167899a05bc0b388f887df0fbc116838a88631444214c51b08f5107e20f87b909761d6a20fc4b9096e1d021f8c4b907c712dc39d425384a608e2075c0ef01d602b41d94127824e03b21e2c4dd18790e8e1a782f6873f244c06789c6873b0334484416f82de11821cdc18507a505be427816f08d10e560b38c9087070f8c10a4381815e2eb21b6c9eb14ea28421b4c819089203a21acc76d080a1a0a1aac3c70f3d0d0e5f4877a82fb2b4c0be81e115bd0d061d1881d1121057e28d85110a2e14740af878283b7076c1fb42a38822189a04ec4b70545009604e8024867f0ae45454307897a2dda008c011060d0cee19d890a8397159c0e54339899e2c620a6c52b029906be0d78b40866f104465d433597060e7203cc1f317d9006e00d8078866714ac5d7405589920152195c40b10990c860498320806b00d41954307801633ba181c0c90e8d0bfe2628c3685df122c61242d1898e2f8a161c5671805023e0478836856f0d7426284e3186d046608c86bb057e0adc158894c8233046416882cb0586254a168caad05a2252a08cc119155d0bae264880885bb0c7440142db8ace07dc155c4c519350aa60a989da854f149c60289cf144a07845a742a585160e32151c40310e109d6295836f075109ce2908bda804b0d2c012411982322b02137c54506e23164248412f8ace04ba021c04311c909b625884b90e5906a61118047080e2b9c0d4426b850a2c3212bcc9f0f1a0efc3de425396720822031c0630a322f7a128cb31164108d62b38182846313c4408422b8aca330a0f6c285131d07ae10d82190cd507a611182210e51076e07480ef024e0fca0ebc1d703b61bd20f3c06b1611077e00880151912216414e41db84da075c13586e483af09bc13641d58662103417f8328839f00b408441cb899224120e3c559087e21e410241c58c7214fa0e1c37f06fa2be20dfccf504c6147a0d6c4c11675068e008800b02e5067e014803e833b08742b5418b882232a20c1c5431115056e2b384c910890566270866e829b110c23c414b880a1a2a0a3cb9f028e0f1c3de4149878e1f1a004c009136e26ac0ce89b0828f2e7c3ee412f83e6092208cc6bb058e255208ac1cb0b65044648e83c4821f0dc4439838f076a09a4575410d83fa21a207cc283133d0376144838d0a322c32041c0830826143c1c583b515b22b8431584d10b7215ec23e4083814e020c2dd864d0412157c0ba80bf89a211f2041c52b01061f5c3de85c3078e2b842688cff0e92086c1098185030e2b7c3ed40838a56020c316870515b20ee437d40b784160e5c2b04083814e14ac04180bf0b861444285874901ba14ac3a480f3078e235c44d8ae1016e02d41a284d10bfe085410c8a730ee103762f9852107fa0dac61584370fb6130c1e38ad917220e0c46b863504e203142e987a717f2080c57a8897048e1dc205fc7bd014f02e41e088d68107170c29580a7017e1e7c06e80830f92037e0c3821b042503763de87c307822b6431585f906d902fe2e1850f017e0ee410d8a0107f6037406f87aa81bb02fc10d8a0107f60ee42e1850d0a1e037406fcd0d01b2218444d40dd842606140c38ae118a6134445340bf814e14ac3d3821b0b8614ac50083fd0fa2020c3ed8187042502a62688c3b046d029e2f9852b0e0a026c37d40a38c5616e459a409b87720212046c5110a1e249410282691235022e1ed838a8113104c1c582d71249020e260852b0a1e2f7c42e80e3010502161b4827108060e02041c82d085d020610f8a0080ff2d3401d850280cb002c645406385e61fea025c16b0409011604980568057133c477402583c622ea001c33900fe0c1c1f080df0b3a1664128858905d6000c0254009801229dc0d18a66801306940cf8a60800f155c085400192fa0024480800712da25ec0658971047a00040358025045500660a88266800f001c01280bc8003260400380250032019400040198012240400c808300c625d40e3815b0056262a000c0450c96020419d8341130600044c440818032018c4ba81c701060452000c001130a0d240048901004a209404082ad056a190c1b240818032018c4ba81c70012240404189e9131a262c0ee847112ee2d942d38b870bc216041538003153d011604080451319020600c806312ea25b40008985038e020c012834304ea0e4c1cd8a831311000600c806312ea071c004890101060aec19b815b0001018e0318073011901de0ff826680c7009403b8985104a260c4c08077130a009404080631311020603b8985131600640048901004a01d41a5898d08da0724229885a80ef0064012898b00ea01dc4c0812f014605f203bc98b130211ac004890105a600640418025025e26341a8834f09ce26244c188570bbe2e5c2da85ef0c0a25c40a2823103d607b44bb819b1655) (ReplayFast.packedGroup 6 0x5a42eb89b508fa0bfc31b817a8baf01cc271817b08f9165e1e485670c92020c5b88295098a1f8c21c8729190e14bc0108cf5120a165c63682030d1e1a2c2b38c8716e21314126802310060e1c2eb84f3059d19261e4848b15b22ccc38d4367841e085a0f4c4cb1631020e0418cff06ce020c29781e908f20eda0f4c08306ce1a1c297802108d6196c0f486490da51a1e1b380830a5e11e41db808306ce11e45b882690a5e0084383854b03d21a1a23ccc8702d22dc421c852b0b0611e41138a230a3e0dec13347078a5e020c010874116e209a439a86330e0d1d0620286608e0f15ac49e86c5096a1c1a2ebc4fb17ae11f21b3c5d701061314643856702d20d9c39bcbd718fa05ea39ac0830a56321c5b880310a5e008421c81690b06123450787150e6615ac25a86c88e67087410d86528107020c388471b8d96037c38d40838a5e122c04147318a5e020a350c45d0d4109fe13f8ccc8e5f00b408546558caa036c36a432d865a1cec259872c8e5708b405741d5898a09ac142843d03a91ca61478ccc86fb0df41f944cd899a33621cac4cd07291c7e2d48cbf19051c7657e8cf68327064c0e88b6a8dcf07ac35346e591f2213c23046bb89be172a22cc4590df51a9e642856a8d470f1c37d42e78a9e0b9c15041d58652075433989ae8d0b015c5f38d1a8cdb19b425d86848d430e1428f46918f4a06f2347c243163618342ef468b8ace08ec6358ae08d0f28a432e467f984e13e22cbcb4d0b2e177a321c88f004b29cc0ad8025025d18be1b0835b00e9122624487128c330c744374607878e0f043df460384361caa300c42d10460d2427c45ff8992212428145fd802a003c0b945fb890a12dc37b45f9880e1e822fbccb10e2117b663387e48b9f100c3e245c598b61bda071c139081e038c08243e5829212141f242ef85de17b417786e48b8316cc4e18aa688f3138c23c458b8ace2cc463e80748a6b2cc4126445988061bca227c0691939113625e84dd09f110d609d8104884326d427c43ad8a8a0dc428f43998a42157c32686510b52174c11b8342854b1464152838086f31464044436b86ba0d8c03a4367936a11f20f5c1e903d50ce61da89b484a7122c38841cb8ab2155c27d419d89c611f20bbc4131965053e1bc8cbc8297020c3cd40a7823e2d4c09f40838106148405385670296053c10e8795033a15140e5866f02ee18642d2419d8f2608742b385210cd612dc258878717420a8a0bbc4af1632180a0a7c0830d19052e05385670106052c321879502ee1e34290814f0f2606742dd862d0c9a0824617855f02ea02fc3cb419d818a2da419c84b70f0d053e10e852106d6036c33582150b8a18bc2fd844d0a65052e053808315b218b431585c30b72052c44d821d15c2235c1048215042603643ca8253029e05de2fb878c829f053c0598345083214840ce80c5096e12c40bb843518560d9c1cc83f5081a34243c2425395b218b42e1821d04a608521cbc2231401052e56c862d0d1e2b842688a730d0e170c2bd866d042a084c0c38a0101b20614348814b00c617f205ac36b089d029e041867f014e0e5c3b287950d1a04d405a43978cfe2b64316862b0b8619bc10a868d04a7036c3c940a78d36029a079c4190ac102d611c8847168a329446985c104a6173c2428345072e181c06d85c30842084c300887f16c9029e11389ee810702d404180f3076a104c43180a681e7159c20981830f2a2b6431585b9041205d457084d10c5a18242908799086e134c6158797096211640b184310409020e34d80b511ae02cc44d841907ba1e54041840f076204c2041c3dd15c2235c059889b08322b64316856701e6060c2908799086e134c615879706ce020c1d640f38262151407940a7814e1e42079c5f30ace18542ad84c70b1603142fc8730818b086c50040b5816a1d9407980c482631e4c20d879081e70ed42098863067503162098ad919c618b409885c3138a343a05ac7650f1a03cc34d8ad911362b8467188d70c5a0d1408980c5014e02d42e185350bfe343a337cadd177a158420c821501b22a9a335c0db0802239a325c1d908f919265708ad917a618b431586351136044c2e185b90ba60d14109820917ee021c08a4643878e1a1a0a5c14b0c861a1a322c5a9175216ec32684190412082c2af81750166134423b4643880a10043c54639942a25140658a468c6f01ac1b2462180622b5a30cc2a30c31187e25c856a8c331a3420387868c1f0e3c2d7837506e605ac0b280168c17243c133413d80da01c409e41b5821600bc0da45eb882621cc1c58375021106561f08194821317ac08446058a3a32ba02ec09100b9180e25c86368bfb101420186848bf31cdc397809b0e6517de202868c86730ce439a409d813a23a20a5c3fd0295113e615844f172117be02a8b7f037917b624286e68adf0ba42b742f586fa0bd400b44ff897a13fa2f5c769021517860b684cd11e9177e2b382a08bbb22dc27d45af8b5e08122edc2050a3a24922ecc2050a3a0e2a2eac56710dd1736425824a8b6f131c42945b5841a183a2d9c40b10d516be28e838e8b4f2464064890c8b3b2b944924599835a146442e45938436087433e45898dd61c74243871e867f0cfc4b18b8b1589160e28d85110a2e147423f8ca119e5160601888148af7086c10e866c867f2d5c19f89588aeb)) (q (ReplayFast.packedGroup 6 0x2c320d0c07b0022020c297841503da09ac289843d0baa0d9a06ec5cf0f5d019e2fc869e80af13a418a806f04f5004602b80110106019c1da80dd0bed03e636c84850db5019e02b8011010601ec53d82890a32019c07c838f07f61b9a033c07b0106015c53d85130022159c03385d507f61ccc0d041a98436087433c4067898e0d7c33f806681f30d7c07c41a18ad605e43248c8082f31964259866680af015c0f58011010605e41f281a101f21a54642825b0dad068602b801103d6020c290835f0d2a32142d4864d0abe1c4c269871482f3015c0f58011010605e40d080f90d2a15ac0d3832c81f3075407c81ec8343015c041835f0d2a1b9a0bcc05703d605e41cc81a082f3015c0f5808306be1a5439e856a81f300b434240578d46159c03d84c50842020c1ae835300ae01ec26280110ace31540bc80f910a6105c16d86950a421a2c13d81a904d216ac16b82df0df628a418742df86ee109419e881d075509ee2b3813f0a6906a643b8b0d02e207fc21e884f186206a207cc4c50a261ce4586827b00fe03e20bcc4c511ea05c40b489ad0dc903e628985450b2a2c3417e82d705cd01ee00885f680af159c04184c706be1082008c08300ae0044209852f00f60ed407c81790716094430241798aea231c2f541238a5e083a079c20f01c7167405fc20301530a2c13c8cf480f701ec041801111fa1cf405b80a90ad502de10d86c881532b6431685c30c5619bc10987e9030e1b2203dc0570022131c041835f05062d246348bee802301ec643808316e209ec02b8123016e1e8c0088af880f701ec1da80b707f6015c273852b0b0602a43d1854506ee0ebc28f8443088a00443a7820509061cba054c057010601ec27383b5016e0fec297835f05ca0b7c05480e3044e138c51182310612084410780bf150102a6263852b0ace2bdc1288c17075e04ac589407b816e020c03d835f08b101ee05b807b0a962b8456c862d0c6a170c2e980a90d92037c3bd40e3988a30b203dc057010614bc128807b01e60f5c071835d198d038e02b807b016e03cc12887a301c60fec5988075085e139427e847d02f2160c56d83f318620814007818881e702dc3d1854500ae14ac1bb85830a3e110c23c8ad9186218ac6788add01e501ee02b82510ace02dc1fd80830a5e131c61e861d15ee2cbc2718b310272214c20283d70b2a00e403d8b9c880b142c23f82b717ba2d7c00a8262856f114c125812d076509b628e8c4e816f0adc05b8c8504da0a92094c12d02520ec215bc0b700ae020c1288405098a0adc5b88c870b1609ec46381390b47338457c44798da626d461a44058d92086c38342c38ace162c345813904990946035806900da04ec1178250834315ac0d381a084b714842d28add13ae31042af40b7816e096c136c21904361af212dc08302460a9436484b509721fc205bc4c700ae020c1af8567058630f430e84e315ea02dc5af8263002a05ec12d40b78a2e080401d823280af02dc1fd808300ae0ce4263835f050620ec1984057816e1a5405b805701060d7c13683b50733152c0d3835884db1a3c0414057810602dc13680570673316c379426d816e09b434a428d880a100c34b426d8ace131c58c8a0e816f09b40f580b704da11e4041812311fa139c353426d816e020c47e8123190e2dc4146827b056e0be426282db0b1605a42b387370d2233d4372852f007206a41eb8147082e165442941a98386039c68b833c834f2b6431a85d301522b8205fc5a3137229e205bc0bf0a5e083c05b41a184da31343bf40b78342069c05f852103d615ac2d483b50b76193432280b70cb906860d081a9017e07ac04183990e7a0d7c07c833909f90e6629085a90b4a2eac2b5866b0b7619343378419076a02dc13a8702835302fc0f581e5035213441cc41a9817e07ac428867303ca068404181a9095e1cf41af841105060cc45f38827086208020d4c5210b4a275c335866f0da906860d480bf03d6168c0d0469d8a42233a2d1c88302be08020d0c227150229e415281a10d910a96290856b076a191427341a9817e214410181fb03fa2f7405e84310e3626d205fc733017e069c0d4856b076a14842d2866f175619141f641a9817e069c399856b078e1a720d3cc610d6d02fe10e81a9034e020c39480570e7a159c29085a90ad619341da86d3034607fc43980bf049a2c6c24182fb00460ed443980ef054a318c24ec3c10e0902fe5a880bf0abd06a60d38567014f0924053824e834f020c39480570da607940b1873d0a4216942d1849d034e19bc335874c834f14840d481a7030e1be2394c21d0e0f159c04187290e7a0d7c30e8c3d03ee13443838ae08e6b07ec10247298da6068c2b583b509ce14ac3fe85190e3f323c56d471b876a139c295848108fd1c1e1da8cc68da7160c10240578ace131c1af861d187a1aac208828300ce07dc27186230662003c02b46918a56273a347c0f90d0f1d0437d429f9852160c16f8261053d020e04186e28cb7088c332408381061222324c52115b21c7c31646378d2206ea2ebc413084617643ae838a8af715ec2b5408381061b8a129c4cf0d55020e0418cff04a5024e04981bc8b2f104463d43bd93a62d2c4a582c512a50cd604987a4861f1b1432e830f0ddd0bfe19a824c810719242cb8083077a11e438240838c92020c21c8729190e) (q (ReplayFast.packedGroup 6 0x9041ec83b70b2a159c29a8507098a0a842d184688a0f159c0b382410a6a0edc1ec814b0a0e059c120814b07b20edc2ca85670b9e0a5c2638a628b9f059c12083d9076e219229ac1670646090c29a84c511e9170609f817a8a0f140c263829703ae141a191c16704820f641db85670b820c8c29ac167048214d22e0c16719f916ee52d89670196287229ac3b707b2052c12a82ce8a0f2aec55a82d3129d09562ca84f50a6a2192120c20d0a0e23ca0cccbdd0ea209320b3c19f02ce0f542da8241048606642ef8596833309040ff816703320f542da83b70b2a159c2dd85c102e22c34309851904aa213a2e0c16703320f542da83b70ace16542c085bb8062126c2d1c86f0c260c744e44589823e184a120c3d50b6a162412084c50b2d09062c4816707aa16d41db85670a060904543458982ce0f542da83b70c26047c543419982ce159c0f9815b02ca05ac012820d07b20edc2ca8615100e04fc0cc88e286af144410141678ace162410683d9076e059c191c24d06270d5c233422f913e08bc0de83231391059e2c4820d076e0f640b3803102e216020b3c31303e6162410683b707b2119c059816700220b3c3cd4597859e052a189c58917ae08341ec83b70b2a07fc27a8ccf0625162e0088692862707cc1ec83b70b2a0c4c432879b0022059c0598466862714b41894589858615a22c0c86502950c4e18e880480930c4c0244535863a0a5a271c313186111d623a8a06893732d414e433186620bea23ac0c702cd04fe035806f027d0ef624d8475056a138a19fc3bd067d126e4ae893b093625aa276cac71051139e28c850f0e3d138e5658abf093629fa23cc7df08361fb20a6c27d02990efe1df87dc888b067c103443f89961aaa214c19f0fa61096102851d07190fde0398bb887e70dc41f9825d07ed02d62f980b4884320641014405884616bc14a8ce4861f09fc57c830e829b053410143f386e233e455343d7896e1eca1e0c21706b90eae21c8c62875302e4362439987ba1ff210bc59d0502085a1bcc041004e329a1bac28119e90d9e262852f041e23d21aec2070b0216721acc52f041e00641138a888687086c39243378a2209b20f3c1e71079059e50e80c3181e0474091410d821a059a0a6c51d02990cb6263859685df0bbc2c4430f84fe2162173c43f18f10b8e20985d884ff10f413f41df8a4213b2019c51d0065003600681de8007045c00142df8c0e1f3a10bc217040d0b0e4d680c08553086c10e867a854b086410d8726853f0874341428d8432086c39642879536252415a8a9284f714ac214427780e2170213ac04b0e7d07d6295836f07961ff20ddc5db015208120d8c54506ee32f20cec16318ca116a0afc51d066e05366108cf48247281c52d80d112cd03e635984070f6502b610d821d0ced020e1e0879c80f706c444e4079815a2be400a8ada80af0f2c13a4051843a19aa00cc0830a5e004402880190826038c307828b04f233940b28cdf05ae056c1074019802200641738083002200641b1835d00ae00640ce801080b30f2c433401980a20044041852f0032056c07980110032056c297820f0282089c3448a3c80330144008808300b2104c1bc860f01120a2c13c850f0a2a14741ba8ce5003211fa02cc01101060d8c1af84c900f207bc2798b7900f6012c02c801f08f901ee28e85110aaa10c203cc36306be132431b81d902be012c02c81c102ca1e0423e405180f2020c028801106be2c74143827702b614bc67d4079802201ec03c815b05be03e410c812308b204ae1f2856a80f301ec008808306ba04ac539830500f205b42fb412b80f6116400882df07ca03e410c856b024717ec152407b8022020c297807b06ba138c0ad8c3519e6331203dc01100f6056c0fa816b02ca14bc0918bdd051a0ccc67d4123802201ec0418cff0992140c27e854f04f501ee00880510992020c1b1807b03e629cc321858b09ca04e40dd8b37083a1c6c161407b8022020c1b181f502d633fc091807509ca01ec09583b5029a139a095c36300ea1394095847c829b0534171412b82ea2b6431585b90411048e00881f502ca089c091806f02f60ed4273871b0a5604ac56d83a8824700440b2806f02f605ac29781231a022a1c19983d683eb14bc2c18cc480f7304423e405180221324041807b06c607d427e829f00a2070415481bc853f020c03d8363002207d403680690bfe153c03584fd09d2056c16f827b936a0ed4273852b053d01ee008808304f601ec1ae82e782b6067616f85f680f7020c008827b06ba056c16f8073033a05ec222880b00f50b7e2978cea854b27b43f8428d8a5e083c27383d70ef901ee27380110992020c03d81e515c2134423e84fd03b20a320ddc1d902f605940dd407b8cc2087403d428d837606f41af87a480f7139c56c86350ba601ec11b8343054909ee008852f04f633fc2f08057041d09ee13d85f680af015c539427b8022020c2978583195e160c26481f314e6056c272835f009601642f740fd939a03f44cd8a1e834308643014067851a019a03dc23706b10046041801100f6068453d82890a3224920d0c07b00221314041852f0342075464b88cd02d21b943518013042e083c16d805b136a159c26281d5192e23340b486e50026085c27c84fb06ba07c446085a31661096e5f887e683ab146c0fd81fd11f2) (ReplayFast.packedGroup 6 0x83402f8093163618342ef8b1b0c1a1a6c1ee815b0069024e106805f07ba1a6c049819904ce0bbc0914199841a017c1ee869b0b2a023c0ff8025033205c40b481b18872053a0ccc20d00be0f7434d85950126023c2b38199049a05940ad8a7309921854272822e8333068c34d83dd0445017e02f8b1b0c1a177c0cc808f00be2c6c3068247012600940ad8cb90ab223920ccc08f00be2c6c306802503fe056c1b78b1b047a04fc5a7833304c60eac3068247196e066202fc08f004a07fc0d8816d02e2017c12483ab0126099e2b389f88493153c17f41b18126023c01281b10492159c26488ec849332e42ac81fd8aae23b20d8c0250126023c0ff852b03fa243c65b85a10062099c0d8831283fb00941b7838f0ab2155c1268b550635072e37580f70cd100d614b823d0346120c01a814a81ef265448182b5132600040e580f713a1024e0498247163618340d2c4bd0a0500d60d280351289024e10680930d360f740fe8d11164a088e1718b2083fb0a5c19d82ef03ae2aea0a7c721029e005a049c6e30126023c25f87e31a22150c012836f03fe10ec28f816d03fa0e94439871d059d07f601281fd070e214a0fec873059e0ec44e48b0283f71afc11184bb0db9072e4f182b513c9071e47586688127023c01281ff0a86071c28681fb04ea183c2ab84c303960c6c28184a3012507ee28681a3197209bc2ab855903960c6c281834b00d202f421685b0838f009404781c70986159c2ae83070636140c0348722838f32dc2fe8cb90b66155c2ae830705ee22d431e414d8a861104631408f8ace0834047820502be0f740fe8517004a131c4298b19029a093409f8483170a20c4281414d87ba2f545c2899903950496009829c811f0834102851d03fa07ec0a683dd02760494123813f1636166c306819904d2023c1c38055030606441f98055058506660e6838e824b08340a683dd0276159c092413b838e1012092c2050a2e053410683dd04f60e1c12681fb024a0bbc30a88f70275049613d824d004a08340a683dd040a07ec0cc8125070e092401785170ab609a428d861503062cb41f98cc909d60b0e1df80190e2d092610281fb03fa09242bb88d484f708340a683dd040a14741c7827b0499092610281fd17aa092213dc5590a06072c4e48bcc8493144413d89990b61053610281fb03fa083401282490d360b0c197813f1636120c5c28121107a13340c8814c865f083410281fd04921a6c590823d05c72f5423342c38d360a5c16181d715210b0e14b823d03ae179a124c025040a14440fe851d0716155c124824d09060eba124c5110a3a2f541d7414d93521b2209dcb2d00121b2204bc3c90e2d00960a68025007e0104013800b0276025c00384490499069650d88ad1241059e12082970b420b8c310838a829b00942b381a507b608340a68217192905360b38025034a0f6c1ea8241041a081c0a68203196e145c6654105882604142b382a304fa225c27b817319c906962da81a48483104c20a8296834b059c2b38025034a008412082e3065e0e2a120c0250042059c2b383b7052e165431341a582ce0094209841500420a5a0b3c167004a0f6c106859d07a9059e01285b5004215d41db8580804b00940b3820d034a0f6c21441a582ce08341ed8249034a00c42b3802504820e2c28a8373054621bc14d424182ce0694012887304920834208847502da23dc1d482cf04820b0a1d4c02502ce083420882411392030c1d444758482243c65b80c114e6056c1a5860d08cd0efe27e800909a21b0436386cb0ade1b3a0d2c02502ce23ec06082490ace08341ed82410b2a0a8c39a83bf10de156c30a88f70332165c2ca84eb09ea11f417781a4833317040cc43bf804a059c106824107b616542b382a311f603040e3814b059e09041ed89c90753184c233424f94ea248a124c1670492083401283db071a146458684e7049d09260b3820d0482059c10683db02ce009443b820d111a219421383db0262092455c8a691192259219dc4dd0c960f4a197c51506e600c4151829a862731b40118b8316aa1e92111c6dd0d7e1bac32b8407044609ca0d2c9bf150a29ac50e81a507510b0e2138131137a1b7435f80470cad059e2228207004a159c12a83db04821654151864302ce00c465b82811a01059e012825507b6059a12ac35711e50906120833a849f16d4177888d049209044324249867604c42138ad0848331dc1df416795ca0e32088c411065d009601280a38ace0104035806903ee025442040258146159c0c1802504822d9c1ec83b70222072c26e82ef049d0446012820704820edc1ec80a316ce159c11d8111089a0bbc5524111876e0f6412a40258146159c0c184bd02220094106824307b20edc0e5850309be183418e8d110b01009608880a30ace12f401285030b120922012c111004a028c2b38183097a22dc64a847507b2141a088c5670222059c12683d9076e0c4a088c0a30ace060c0f981f1022208341ec82c30a0f13cc167814b1a221fac18b8cf6858712f427c83b707b222d456f825584aa052a088c567058632541ec811088eb1aa42544323897a13e402483f8849f11d44b341dd83ba06420b3c20d0aca093a051c1670646009c02a8735088a0104106820500d207dc04a83d9076e20640cb88cb135219f43388011014614c2191c32302ce)))) (q (q (ReplayFast.packedGroup 6 0x2720f1c09f06c9077620685b68397344400c408b82d205c426d8ad70512022a0d8c1090362324a0e3c8fb03e9070605c87d4817f0f2c1b780bf071906e628c844705360e3a0dac9950582240a063c7cb13ba24ac0638a088367056425441b1805e03f20ccc4dd088230b2031c18501b2018a0cbcb350fbd05e60bc80d7019a247a0bcc92f019e28320a6c52b079609b40a6414b977e0caa09cc9f3127e034452041318182119a087c131021d04a60948286825f039c0574129825224fc1608a8c82530b3415989408247039c1fa410f93ee292406889468107048c087808282472a3449f82bf1521046614a8374821f0b2c1588940811f0f6404741058cde18aa080cc6d17e609dc5df40fd8212016c03480f0814311bc2368a6c812702840498a8d058a2a52050ca9b01422a8a07bc219068503d600780150a0212342a182fa819712940cb40bd92c20b4c4b48956816313043fd81dd07f1029e149874a81470fd419e855909c6312c2bf40a1855e2a4a049c2b905662a3a047c3b7150d020e4a282b5152d01d61e38082809f013c1fa405f8a2e00460cf82048003028c0004009837207042618a5c8003000444c8009000200442b3861503e6223c097810111c604e45b74025840e05ac680401180120004012805f0022008202fc0010406000403a85110a3a068c047805f0049023e004800106b901d6000820680bf23cc1cc405d8aa615142a885430046288c19840518d7201443f6404d95f21f8c2ac8422801300240008025002314a44794009801207dc2b38001002201c4478801100e2212c0044011801200440008025009a07cc0f881f700ea114c2b3824b07ba22e41d8404d804a07c40fb807507ba04a2008c0090ace0004008807116361732008c009000200941b781f703e607c42b380750406144422982b711720eca004c567014e0006008800900020834012804d07ba1454492827d1842144c285820d0042041411e824300460b440df404d967a1a6c2ca4011801200942a285150a86142c008802307ee2d541b2823b104100260008009006b10542db40098002083401080090486000401a8241036a200a004c001001208340104009800200d41208297121e168410685670c2a060c0cb8cb7192608140268c73049a231c3b4858305de002436886cf021e1b2a026c23d021609444634035800203d4106802507ba0dbc4924001806a08ec26a80008067163c2c682b309ad004660f801305f9000601a8243041a009400080110066017402f8b2909961a6c40183dd064a23340b682cf116e048c31f804c80bf000401a8245041a017c04784cf0d560f72047c03500020044122808f00620a8c24d408f80be000410683dd02be081202fc03500020044019815b0022000401281c70062268424d405d86320c2a019c31f05b900460008035048a08340128011061e09fc21f81e91a22263c666837b07ba2f9c286848114ca0ca46098c06802303d40008035048a083407e400390d205b428d8bb6800300040088003006a0834019845f10060e1c1ee403399fa000a008c0031a0a00d411d80031a2200cc0b48c75004a07fc0b882450486083402e8d1110de2c3428c850d087a213c02f8817011e0cfc0fd80110c9e1a4a047c05d09e6138c04780110395023e0fd80f7077a1aca02fc72b076500ce43b8003800200d41228033052e0e1c2ad8003036632da001c03503e600040198297006a08340a58205004a0e1c27a890f0b060bbc47b838704760914121818300be205c6048341159231b40018c1d01a20662001c91712c6241c493890312ba0284001405f81962522019c033067e08340a54033806a07cc106803500662f5c12181a309e6272423e80bd05de01260658092806700d40f98035013e15cc27a804900660812000c035023202c4000805f08be200c167803517ce08ec1218025011e048e40b822d0761023e327868c80bf33f408c40018162046401a8025064213d42ac88cd03fe05c40b4845d03620002026c1231196162a000c035004a1564466816d09e62f5c1fd809f04760914121820d19da0c8c1d88817009a023c34680010d7d0136026805f05aa0afc54d405f919605e4334801900bd02c60f18025023221dc0b6803517ce0914121820d016221ba08cc035038e04640f98cb68233083408c81e3838e00d404f802510ce2f9c121820d0d2a1a6c676804703e60ec440b808e838f009409fc3370409046608c814a81eb0834023814a8163219c34d841707f60464047881707ce0ec2047c8cb0cda15ec349405f8e66071a026c903128a0f2435a4035841a00d42b684d7009a08f426a404d8a8600645e085090ae203d43344035806a023c1068025009a017c0b8816902da2cfc24c813f07ba177c317831d106204745878ccc80bf0134123823d006a0834263850310a60a8c18e83dd0d36052c55282ef0676006405882cd1521013601a808f03fe009402684cb061e0dec02f40b1922a1c04058866880bf159c02f824c809b0134590419994b20aec52b40cb86da034406589ca809b08fc01a820d009a03f615183dc8127093c48b404d811e08fc01a81ff004a01341bd81a3099e017e28184fb06c20d6c0f1841d17a201d2026c20d006a00944d0869b05c5011e4328ac7059213b2000c04d132a03f400089d908e6011c3c44035811e) (q (ReplayFast.packedGroup 6 0x150c297802b1a0613bc5d1802480570364045802906b214bc01582f10049022e225852f0052022c1af80538e62122c029408b811600a41ac80d9082a32c422083d309ba13f40d6885103a230042de8a51020d022e014852f00a7089c1078a88804b083c0124051882a014c5ec402981b2112c01484850032159c0c1840f0826105419d83e50dfe1bdc13880b28053159c00080d90a5e00a41da8051082606ec439809d071617ac04585150c61014601483b50a5e02340288163028e0d5425b8b5d15da03140a4843303e605940b58337029e2f3c26b408d8ace000409f88848053159c00080d90052038c20981bb0306058c298862d0c12115c04e83d702c607fc209845b033a0234134851506e2183c07e409d8ace131c1418b7a8053159c06c802900a2058c04e8183081e0cec298862d0c12037c25b879f0a4602d437840df912a08f204ec0d9005201440b185310c5a182422b809d0f9100a620a85b704a200a426b409d813a1eca06dc40f0ed60bd2062c3b5089614bc02881a3028e0c240a485330a5618b43fe83770f46031206cc0db01b20d6419d8cb081b703641ac80df0882036409b80d906b203e406d40df820a086406f41058a6618d42e9862b15ba03641ac80db092a089c06f855f09a204142b0823704720d140e48087022617d4099ca9b08e629ba082c17f15a6057445340df8dae036606f801901b600042a184850916112c2b38039020a0f141518a0f07ca0364099861e820b159c0f9861d0e61037e06f80db00020d7c0ad40df820a14cc31685c301b6148c22580390276037c5b48397047504ee06d8039020a14cc31685c301be031433a40df9982037c09d413f89a230f2082c21d020904ee3a684010ce904162a185330c5a036c2db800107f60d7c5008105064e2f22082c0db0072150c2db84110e8a1d345f2867481f314cc31685c3110a084c2688185114d036e22586f3096e03e42428105043a036a082c0f9020a006409d8cb0820b03e42428019020a0cec099c65b01b1041600080f9067212dc08280190a5e073c0a68cb0820b03e419c8019096e14bc2b583e50332051a07cc0f90266041409bc219053d041625b810504e504ce07c84b70266058c34a813681f303e409f81f3099204cc0b284b702c62d745ca84370fea056c539833509ca007209fc13b096e04cc0b18b5d16b21ac209dc4dd14e503e609d8133096e058c5ca843701f20aa4139413b846a0fec0998163096e09cc5ae833b035104de13985330c5a182422d82710d0104ce111871102660864028829f02671bcc25b8133090a014406dc35918b61b5c24a80db0cc104ce0788695020b101c1ff865f020a14ca078c4b704e5036e290803715f604cc09b869d175607241a285f4815b102c1f940398a8a0772014c03900522f2a033cbc106d101460288223015a036c0788019000206ec0338a7309ba0f92078c4850032148419c8a7309a2137433286f7096e317206dc05103e6159c264832709f5019e0338018815b088c38840678ace132402a854319aa081c3458b3680a30144033833b0031019e00080ad01e2116411180670436036a078c45904461b2c10d806681b71b04361809d076a04fc3a140d98d96121436640ad837602b2028c0d90a5e00040dd805081b3088c0f840b395b218b42f980f1090a1c345c886fe815b14bc02840a98aee0df2053c43b097e12ac35d8ade810b0dc420580850759023e1a58304810b2064027405180a2088c04285210e66029c033823f0b4a02a424280ad0a4215342be856b1756023c46740ad800214840e386650cd619bc38640a98a4215342be85a50ad6198c3358c5d0e162eac337808f8832023a053c0010a8e0fec34a86af071209a40e384550b89021619c81eb0a42019c11f8bab119e15ac2a685a50832174c2be85c9010a023e1da84d10412082c0ba846f016611dc0a4408583d60854337820b0caa03345fc40678a6609cc31680a914020f8a028c067011e02b4102851b0a3a164c0ef841f08ca16b42f8854d0b9215f402881c1042608545d488cf0416065c0c280d9083213443d483f5028e156404284a9014d02b60478067083e164c05685230fe502b662f85a50cde0142047c13b040a07dc113820f03aa023a054c6cb09761bd2033c22319b602a403380ad0d2a1ccc139856701b60062056c73d0ace036a033c23f00ce1a54399856b04e6121416f4067815a019c64c856a847f0fc438840a9840a088c66d80010a3a02a411f41cf839e15aa11fc5af071a16cc1fd83b5047e1ccc2b5423f87e217b444d4223840a0d9c0fbc1d5000104ae095827283832cd43e040db88820f4c2ae81f680a3088c02886b90d5a1a9434c85231845014602885230b4a16e433581c10415014602887ed08f2141406d838281fb104c1028217034603960728109005a03f211dc75509621d4a117c557174d08b6130822c839f127438b40f18dfa2e4438540e5839e322a032c40f01ca0192045c413011608bc084805b00d203c421a405b80b6231c11d407b805a01ea0f8c6fb078e07c211ec7c7013a1ec211dc02d0bb508be0d188fa8117000417384130bae0f2c045421785ce085c2eb8c7903fe1a82116c2ed0409087610e86608447088c35683ff0d31088e20384010f5907ee28d838083ef064445a873483e31c4437986fb1962) (ReplayFast.packedGroup 6 0x214457c81bf03aa1fdc101820f195a030a008c4c5182a2c3445b800709f2004456f85570ace01cc036834d015a0fd4440837f072a07e2008c2f9087627c2003c347098a004421d8b671a22172c12e8031000e070c0df400780b60d8c2628011087634445b383470b96001c225850f00c205a45c7850f06c60b5c16c82ad00620d1c2e585c701b60c8403383f50aae15741b587f7045202ec296852f009e292c4978ce71339019e07380a506d60ec42ae85630a5901865eb815102fa171c36f83d30aae048c577405b898a00445b380fb169e13140088d11068e150c21d8b670b96342c1b88007154e016c5c7836501321834030852d154e228443985390ad10186262801116ce05a426280110a8610ec6888b67068e172c6858371000e2a9c02d852906ca026430685c7014a15a4000820e80b7147c0aa80ab0b8d004661885ab18dd001e6888b6700620d1c12e843b00b62a0c12f8007074206fa003c3471a22172c262843b000e21cc685400780b634445b3843b0a86097c26282d905ae0d8c1b58a8302b206cc2ae818f0bd2159c2e38007028600441d38cd280b73444561854300b613bc437405b80de2d9c21d84c5095205b445a4043898a158c0214051833e0252027c04f01a6035c489404d80520d62016c153009a001c263835f00a22ec4135843b0325001e0308bb1005a054c0c8805b00d601bc2b3800680cb0334067893680c3018402681531106344447c8cf700ca10aa030c153116e02cc27e4007828a001a026c88300c2013420a80211762068c0d7803111b60422030c15300c2064c45a84e103a213f2030c05b0aae01340108bb10e5e159c058405b82a6064445b888309c212f427d4045808a0acc1668932809b016c02680010ac6054c03081911106138427f405b809a158c0a98191110601cc2a184bd15ea0d92026c06b116900d62a28034808f089c011402f88ce0f0c017830301a62462017c3c3073a2432008c1790c710036000820f0022149c0068513044e008c5ff847f069e07846218622801b000410780110a4e00bc0238217087200340ff808308fe147c2ab8c1b00f218a2023c001041e00bc00880470da6149c0268031011605cc0c4815708fd0136492804d0a3214ec041402f8002083c0088527005e14ec02d80830a3210e4221804700ce00c414d82530921019e02d80470b6600040cf80e30002067c03340838a4e139c0e2405b8da60042023c3d5005d00362938877139e00340bd81e11809011652782c1126100be000820f0b3e0046000802f0a2e004411384d4805f000410780450ac600bc02d8cab008e0bac2098cb7034616cc072404787aa00bc000820f00b632ac0228297033e011c371405b805e07fc0228001041e016c29c808300620984323818b0535020e0cf800107aa16cc071806680b700bc0cf8001041e011402d80830316243c06081410192041a041c0df0182032a02dc02f033e000402d88730106019e11380fc80b700bc0cf800104ae05041138a47009f251406889f4805f00041078563008a03540278cab0bb60bac20988fb030616840d8841300ce042c02d802f089e02a2033c9a5178e052a027c6e30002013c02087d300d601a404c82250125013e06a86e30002083c022804f00ce062c190890f139203040748141009206d433040678002038c371404f8002083c07c8539028203543718563008a0cfc1c383850c2a013c263815f0a0613e4601851f10a207e460080c3065a128403380bd0139013e2b18001009d02760a080490cc6121c332404f867e23dc487809d03b604040278851034902760a080ef084e02f41f6809c81f300040a080d5041e158c022842501f20414083c90f026103e606a84250002083c2b1804501f20416638863a81f3243c06080c9844e032206ac001041e0f5407c40cb8282032a064c39f01aa032448f40fd8282109c08740f98ac60814288853c811707fc0188165011614ec29c8d030c15022e12081670116340c29b8646812b08440208379040a01a404a840f1269037e0058124817302e4382404d871a0e4428785570a790116000820f008a1f4c2628563009a2e9465580031112104c1ea8c89164a095c29e887b0182171c28680df0aba217c26f84670c1a16f415040df88262c942b180f90c2e272466880b1934a1832026c001041e0114026853907aa000c2b184c500020e1c08c8281052a0a3c1c286a10a3e2d9c42780f90f6e27240618a83102602ba026c001041e158c26280450a7a21ec286816902da2224026855d01be1fac18b80b081bf05b41478873116a029a026c4c51112158c43d816d0a7a1444287800101f216ac18e804d164a105c4e480e915060cf2026c04d10e603f2022c04518f20f5406f40459a0a000410780df0a76344443b817103fe13144448b0d0a3210f442780f9008a138c1ea81110b6603f64e480c301da02ba07dc06b0e1d03e661c87730541038e113812881bf0004107856310e9020e11380828197119c3b183c3077604d42d340c58d1a04d43b240bd920602f415d8994817b03ec51380fb11a2275205ac4c50ace0d7c1428ca303d902ce57884a301962b3a04ec0bd1591023625e815909f1021637d83fd0e11013e2058085009e03a400581b88117337c1488390809f102c1b8804e805701bc03884e8804b0364045802906b2))) (q (ReplayFast.packedGroup 6 0x23642e88b8c800b011c0028bfb0c45003e25b88ce800f0044000833b00061b8c04b8003004207ac36b8359000e134401c84c506b210ec1fc8d110622069a003c6e309122212001c563000e00cc00080710006003c0b084c5007607a4017400780e2003c2b18007005630e41a88025081210ba015c00700e2003c2b18a8306921024012400780e2003c0018563098a01bc0968121000e08ac029802a807701bc015c02b005100be0078563098a1802012c00f008605842b184c506ca078c470400f801e006e1068254801f006c001885117fa19cc2b1852f098a112c5f0802f08d22dc42308d1117ae00ec21e877311ca2be402284e3009a0ab42048033018600940078055174a012402b825b0079015e01a8a7108e22aaa02ac0ed07be1a24521899d149a29145258a41006a2c42026c4c5005e118421e8d110036000c339856316e22394286853f008a138c234885117fa00ec5f081e3001a0c0420684150726022c09480c514920134521402f80aa006c001885117fa19cc5118563005e18640f1402f8ac6006c001805510a22d345f0840905ae030c017405580e2006c001867310a230e45fe8a230ee62d9c67b8563000e0c5c437405396ce000c67b404d948a06545104049953a2a6401a825a807b26ec4a38ce71551006e26285630a0613ec00d887b0b3e30fc2da853d0a821434230800d169a0aac30e803d0006089c0038cf6807b00ac0618145005d006e26285630a06203c00d803d008a0b5c00683d500020a3c05889c9018615a2022c563098a016c230403d898a158c00d84fb0a060d2c1e78b07044e023c437401b898a158c27d8503101e006c1e783cd0a52325415385530696131401e831d03fa2c94644807716cd00f63718d11062a04a200dc0030ac6131427d80710a06203c1a5852f089600f415682ab0c3a0b5c23484611a22221c286831500562c0406181450092031c249807d0bc6161400d80b9123d00f62a9880f07aa020c00086e3070e011201ac0a1026500a601e84fa804b01ec04888c708d1005e0468afe8027112c009852f0052014a009c04d0026005c0128029006a1d9a009c0290026005c3b8404d809a036200bc0d9002e0136014852f01e5005e0098025002e013403a86ef15b218b42f980250046148410c85a908a224f4376404d890a013401ac0350df5013625b8023009a148410c854d0b922b541cd87d8806b026c1dc8632802f008c10c80f1009a0cec01a4013809a066402a80170026008c25b8cb1091d01560bb80d8802f03640bb86fb002612dc014827108aa01340cc8778802700a40128767004a0134009873b002e008c0cc8035804a004c3d88485185e2d0c4428635068a13642e980350a9208dc423808702262d6a01ac485091d004e01480d90026066c297820f0781004e297802903360364026803509ba0f4c00981d90862331201ac029006a008c25c844b025500d610f86d6802f02fc00b8095041d005e0ad817700b20f2c1b78321066e005c10088fb0ffa14a402a820e802f0f2c02c833702ee0c8414582790b7e0dbc0b288731966080c0398559002e00d403c80570762301c05d8093031a0daa02bcc1307dd00d601a8c1300ad01e610785570ab201e40f988e2812b14a4421409389520e8c25540658b76019449180d71421023e0028262811b0f341e8800c80db0864308406780da03fc09e40398072217c2b38227000d01160a08689008a019a036c11b00d902161ff80848117049c075408589660c32041c563095a0bac00683c0807300e45b34079835613ec0478502806700cc0f64073879a30fa038c4c5054d00ce2b1828506be00ca036c0ff03cd019e52b8a53056a24da031c289039501861448d1080b7144c437403d8eb213e201cc4bd0bba2b7a01ac52b03ea0f2c5b940198032135a019c4c5194500b61ef842a804700b4019802306b21c5a011c459010a0bcc260854b004613442cc84a7083206142b08beb042500ce01a8033010a15141fd85d50052037201ac687006a0212019c085005a00e43da402d88b21a1c04285451955008e2a5855f0c9a170c1098063042900560868000802700b41e9400f8a32146c0574005801e00f40028023001e004c00a85770065008e0278022800b003c01e8233001e00f40028b5f09a90016007803d0a8a153c2a885430026005427d850313b6161c37486e1030e1afc26a81bd16aa16443208b6d0009013e0008226807b009c01e806d01322d5402e403180020d62008c16d0445001e2628007182a004417e82f71a222d9c039806d00e20d3c053808d09fa06ac2b381f880231314003801109fa265c2318b0d006230541a782f909ba0a842b1804f00b60dc455381bf15f214b41d387f680b7013c2628c15000e004427e8997069e0be426e84c508c62c3401882990542158c2ab81c3037e075457c83f50a5a0e9c23d404f800e004427e84c5182a0a842b18997163e177c027876b01ce083c210404f898a2be42314011898a305467e88b70a8a00441f5823115be0be42ad856702da19ca008c4c5009e118c008804f898a305428c843b191a08bc0514011898a30540038545161a00c400884f1120a0d3c17c823107d21134440804f16622be40ea81bf00b60834101405b8a5a02ec097404f82da004427884c5182a0d3c48288810a8a08c41f48b0d0062) (q (ReplayFast.packedGroup 5 0x6e024802c8023002439e803b00a6004429282210de5005e030808f00be01ea005c00900a200ec03c8017118207340048051003601e400b88c100c2015c005803d0236019c031800900ba00da01ec00900a2002c01f8079002e230402b803d173a2c2a01ec0090076140c2a8803780b2001c0248583045a0b82005c00900a2006c003806100ae00ec46f808f0ab6131c14b800a802f0024028803f00c200ec024801b006e00542c18017003f06dc66a40178012014401f80490076160c02584c90a0601dc00f801708fd005628b8015008d00de58e8a231a05005600a8262805b00b423e4011808a1bea005c00b0021009e019806880372d5401b40118036009c008401b929a2adc01e8aac800b006c0024029803600a203dc01b016101e600d876e808f006c0234007811a001a033c01b00cd01de00d8be080eb006c07b407380360a92038c01b034101be00d828c80d7006c45540699996001a032c01b0d11018e00d825880c3006c4d2405f9956001a02dc1d3000d01664c8800680ab006c5dd40538812001a028c59f000d01365a380068093149c003404587a2001a021c563000d010600d8776807f006c0a0403b8a76001a01cccad000d00de00d861a804b006c113400d800e00941e8800d001100c636b801b8036001a016c0070302155428c8bfe804f00dc01c89528017002c021803b00a6252a005c00b12a201544ac4011958a01344b1400b808a01245584009800e0d5c4494001888a001c0138001044e00340cf8051007e010402f88df1a0e14a4005806b00d203a4102851d001230cc32788dd0ca5000e00385b5082605040128031101a155c29e85110a1e15042ac838d001a081403f82e5000600b400385b5044e01944508010805709c417480850bca127a012c073000d005e5d680e1005607ea001c0070006149c00b8b468007001c2b18c7100b20b5c2da80030dae148c1af80890de60ce434480250cc1016600180130e25000e001871080af000c0034055855e1b8a029c2b90dc5013615a86e280930aec3714045858e1b8a021c2d30dc500f616086e280770b14371403985661b8a01bc2cd0dc500ce20787088063102c38440198a8a1c2200ac26501e9001e00387168027121c371401194562aa41f08aa0800f001c00980150dae1c44111801102e205a4364821f00321c5425a803107f6008c14484da8033004c388843b00c209ac01186f3097600c200ac567000e004c3888223002a0b6c05a86c90c4a1bcc00c84bb07f6086c018c2730ad6018c351402f82ca1cd2015c11d0205001e00380130e21009625b8036800f001c018401990de060c00c4021826a) (ReplayFast.packedGroup 4 0x401c803100ae000c006800b0e221c1405c855f004215e432686610836020400886c8800300c402780010012001c0028057002e006c09c40058012131c002801900ae01940058ca48013013c000800f0012135402b84c700321994005816e8013013c00084c7001213542af80190ca208642e980650471003e0078057002e013c00d8a9300261c42007c0150dee015c292800b0432100c00787188007000c011401b8006075a00cc04315e9005e0018296802b000c37f40118032009a006c6fb00070034001400b80160024389400b89a20144006800b006200442918023099212bc00480b700da31442d28ba911ce021c2dc8bbd068a045c104811504250046021801100b600a2008c04309f607bc5bc801a80170144006833b0082008c02184d10fe21bec10c8525118a1d4c26484fb03ca2bec24b82bc801300240cd84d30e2a010c23584d1001500262698009008611ac26886cf001712f462a84fb09f2027c03580348013010c264846b18aa009401a400380060e2c287804c800f0024028800b00aa047c0308079007e00ec02480170b060cec1af8007002a007c264801b09e600bc00e40078012002c028803f00aa047c00b806100f20d4c02b803b00920cec1af801500361344275855b00660024003801100e601c403a802b00dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22377 : (runProg 6 (evenMask 217) (s22377,get4 s22377 0) p22377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h63 h64 h74 h76 h84 h90 h91 h93 h94 h99 h112 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u67 := (R (R (R (R Z4162 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u69 := (R (R (R (R Z4164 u20 20) u48 48) u84 84) u112 112)
  have u12 := (R (R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84) u112 112)
  have u27 := (R (R (R (R (R Z5095 u20 20) u48 48) u84 84) u91 91) u112 112)
  have u29 := (R (R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93) u112 112)
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22377 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5960 u74 74),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7159 u74 74),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u62 Z2358 62),Z3753⟩,⟨⟨(R u7 Z339 7),Z6300,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1746,(R (R Z7688 u28 28) u31 31),Z1746,Z1746⟩,(R (R Z2664 u99 99) u116 116),Z4981⟩,⟨⟨Z693,(R Z6713 u74 74),Z693,Z693⟩,Z1924,(R u120 (R Z2929 u116 116) 120),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z6894 u74 74) u99 99),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,Z2157,Z3351,Z5645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6040,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u62 Z1516 62),(R Z7298 u31 31),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2423 u48 48),Z3830⟩,⟨⟨(R u1 Z392 1),Z6392,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1764,(R (R Z7785 u31 31) u116 116),Z1764,Z1764⟩,Z2757,Z5019⟩,⟨⟨(R u71 Z740 71),Z6760,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1963,(R u62 (R u57 Z2966 57) 62),(R (R Z5188 u20 20) u84 84)⟩,⟨⟨Z1080,(R Z6939 u99 99),Z1080,Z1080⟩,Z2221,Z3500,Z5711⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z6124 u74 74),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1640,(R Z7453 u31 31),Z1640,Z1640⟩,(R u121 Z2544 121),Z3876⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z6476,(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1828,(R Z7823 u99 99),Z1828,Z1828⟩,(R u126 Z2806 126),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z6849 u31 31) u99 99),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,(R u7 Z1995 7),(R (R Z3123 u116 116) u122 122),Z5266⟩,⟨⟨(R Z1128 u94 94),(R Z7038 u74 74),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u12 Z2252 12),Z3589,Z5759⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6228 u116 116),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1695 65),(R Z7510 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2607 u116 116) u122 122),(R (R (R (R Z4914 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z626,(R Z6580 u31 31),Z626,Z626⟩,(R (R Z1867 u99 99) u116 116),(R u120 Z2855 120),(R (R Z5130 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z6875,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u120 Z2072 120),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z5588⟩,⟨⟨(R u71 Z1174 71),(R (R Z7073 u31 31) u74 74),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2310,Z3651,Z5809⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5984,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),Z7191,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59)⟩,(R Z2370 u48 48),Z3776⟩,⟨⟨(R u7 Z343 7),(R Z6316 u31 31),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1752,(R (R (R Z7739 u28 28) u31 31) u116 116),Z1752,Z1752⟩,Z2674,Z4993⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z6731 u74 74),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1931,(R (R (R u57 (R Z2948 u25 25) 57) u59 59) u61 61),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u29 Z1038 29),(R Z6898 u74 74),(R u29 Z1038 29),(R u29 Z1038 29)⟩,(R Z2183 u122 122),Z3376,Z5658⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),Z7303,(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,(R Z2449 u112 112),Z3854⟩,⟨⟨(R u65 Z428 65),(R Z6412 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1790 u3 3),(R (R Z7794 u31 31) u116 116),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2767,Z5031⟩,⟨⟨(R u71 Z748 71),Z6780,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1972,(R u121 Z3047 121),(R (R Z5240 u48 48) u112 112)⟩,⟨⟨Z1102,Z6955,Z1102,Z1102⟩,(R Z2236 u99 99),Z3519,Z5723⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6176,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1654 u94 94),(R Z7458 u31 31),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2556,Z3880⟩,⟨⟨(R u12 Z550 12),(R Z6508 u99 99),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1832,(R (R Z7830 u99 99) u116 116),Z1832,Z1832⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z811,(R (R Z6854 u31 31) u116 116),Z811,Z811⟩,(R u71 Z2012 71),(R u62 Z3192 62),(R (R Z5278 u48 48) u112 112)⟩,⟨⟨(R u7 Z1139 7),(R Z7049 u74 74),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u12 Z2262 12),Z3596,(R (R Z5770 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1712,Z7561,Z1712,Z1712⟩,(R (R Z2612 u116 116) u122 122),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z6596 u31 31) u116 116),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1879,(R Z2877 u127 127),(R (R Z5134 u20 20) u84 84)⟩,⟨⟨(R u90 Z899 90),(R Z6881 u116 116),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u57 Z2086 57),Z3318,Z5604⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z7078 u74 74),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2326,Z3675,(R (R Z5819 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6000,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1455 29),(R Z7200 u116 116),(R u29 Z1455 29),(R u29 Z1455 29)⟩,(R u126 Z2391 126),Z3800⟩,⟨⟨(R u71 Z363 71),Z6332,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1756,(R Z7772 u31 31),Z1756,Z1756⟩,(R Z2690 u20 20),Z4998⟩,⟨⟨(R u7 Z710 7),(R (R Z6738 u28 28) u74 74),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1951,(R u121 Z2957 121),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z6923 u31 31),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,(R (R Z2188 u74 74) u122 122),Z3386,(R (R Z5673 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1606,(R Z7404 u99 99),Z1606,Z1606⟩,(R Z2453 u127 127),Z3861⟩,⟨⟨(R u12 Z453 12),Z6440,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1820,(R (R Z7801 u99 99) u116 116),Z1820,Z1820⟩,(R u62 Z2777 62),(R (R Z5037 u48 48) u112 112)⟩,⟨⟨Z758,Z6785,Z758,Z758⟩,Z1976,(R (R Z3092 u59 59) u64 64),Z5248⟩,⟨⟨Z1114,(R Z6980 u116 116),Z1114,Z1114⟩,(R Z2240 u99 99),Z3546,(R (R Z5733 u48 48) u112 112)⟩⟩,⟨⟨⟨Z289,Z6192,Z289,Z289⟩,⟨Z1659,Z7464,Z1659,Z1659⟩,Z2572,Z3886⟩,⟨⟨(R u12 Z557 12),Z6532,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1836,(R Z7849 u116 116),Z1836,Z1836⟩,Z2825,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z6861 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2023 71),(R u126 Z3197 126),Z5288⟩,⟨⟨(R u71 Z1158 71),(R Z7060 u74 74),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2282,Z3616,(R (R Z5789 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6264,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1729,(R Z7604 u31 31),Z1729,Z1729⟩,Z2623,Z4928⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z6636 u99 99),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1903,(R u120 Z2913 120),(R (R Z5140 u20 20) u84 84)⟩,⟨⟨(R u90 Z910 90),(R Z6886 u74 74),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u121 Z2115 121),Z3325,(R (R Z5618 u48 48) u112 112)⟩,⟨⟨(R u120 Z1217 120),(R Z7124 u74 74),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2336,Z3696,(R (R Z5839 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6020,Z35,Z35⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7276 u99 99) u116 116),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2401,Z3821⟩,⟨⟨(R u71 Z367 71),Z6356,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1760,(R (R Z7779 u31 31) u99 99),Z1760,Z1760⟩,Z2729,Z5010⟩,⟨⟨(R u7 Z723 7),Z6749,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1956,(R u121 Z2961 121),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z6928,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,Z2202,Z3446,(R (R Z5689 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6104 u74 74),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z7432 u116 116),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,(R u121 Z2535 121),Z3868⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z6460 u31 31),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨Z1824,Z7812,Z1824,Z1824⟩,(R u62 Z2790 62),Z5045⟩,⟨⟨Z787,Z6813,Z787,Z787⟩,(R u7 Z1986 7),Z3107,Z5258⟩,⟨⟨(R Z1123 u94 94),(R (R Z6992 u28 28) u31 31),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2245,Z3572,Z5741⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6208 u99 99),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u1 Z1677 1),(R Z7481 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2585,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z599,(R Z6560 u28 28),Z599,Z599⟩,Z1857,(R u63 Z2843 63),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z6867 u99 99) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2055 u48 48) u56 56),(R u126 Z3207 126),Z5299⟩,⟨⟨(R u71 Z1167 71),(R Z7067 u74 74),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2292 u76 76),Z3642,(R (R Z5797 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6284,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1740,(R (R Z7643 u28 28) u31 31),Z1740,Z1740⟩,(R (R Z2660 u99 99) u116 116),Z4932⟩,⟨⟨Z656,Z6664,Z656,Z656⟩,(R Z1920 u69 69),(R u120 (R Z2925 u116 116) 120),(R (R Z5144 u20 20) u84 84)⟩,⟨⟨Z956,(R Z6890 u74 74),Z956,Z956⟩,(R u121 Z2123 121),Z3333,(R (R Z5633 u48 48) u112 112)⟩,⟨⟨(R Z1229 u84 84),(R Z7148 u74 74),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2347,Z3716,Z5853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5968,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z7165 u74 74) u116 116),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,(R u62 Z2365 62),Z3754⟩,⟨⟨(R u7 Z340 7),Z6304,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1749,(R Z7701 u31 31),Z1749,Z1749⟩,(R Z2665 u99 99),(R (R Z4984 u48 48) u112 112)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z6715,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1925,(R u120 (R Z2930 u116 116) 120),(R (R Z5157 u20 20) u84 84)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6895 u74 74),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2159,Z3353,Z5648⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6044,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 Z1520 62),Z7299,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2438,Z3833⟩,⟨⟨(R u1 Z398 1),Z6400,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1787 u3 3),(R (R Z7789 u31 31) u116 116),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2758,(R (R Z5022 u48 48) u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z6762 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1965,(R u62 (R u57 Z2970 57) 62),Z5235⟩,⟨⟨Z1082,Z6941,Z1082,Z1082⟩,Z2222,Z3501,Z5713⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z6136 u31 31) u74 74),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1649,(R (R Z7454 u31 31) u99 99),Z1649,Z1649⟩,(R u121 Z2547 121),Z3877⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z6484,(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨Z1829,(R Z7824 u99 99),Z1829,Z1829⟩,(R u126 Z2807 126),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R Z808 u112 112),(R Z6851 u31 31),(R Z808 u112 112),(R Z808 u112 112)⟩,(R u7 Z1996 7),(R u126 (R u121 Z3155 121) 126),Z5268⟩,⟨⟨Z1129,(R Z7042 u74 74),Z1129,Z1129⟩,Z2256,Z3591,(R (R Z5761 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6232,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1703 65),(R Z7513 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2608 u116 116) u122 122),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z629,(R Z6584 u31 31),Z629,Z629⟩,(R (R Z1868 u99 99) u116 116),(R u120 Z2857 120),(R (R (R (R Z5131 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z864,(R Z6876 u116 116),Z864,Z864⟩,(R u120 Z2075 120),(R u126 (R u120 Z3301 120) 126),Z5589⟩,⟨⟨(R u71 Z1175 71),(R Z7074 u74 74),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2318 u61 61),Z3663,Z5812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5988,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),(R Z7192 u28 28),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59)⟩,(R u126 Z2380 126),Z3778⟩,⟨⟨(R u7 Z344 7),Z6320,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1753,(R (R (R Z7752 u28 28) u99 99) u116 116),Z1753,Z1753⟩,Z2680,Z4994⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z6732 u74 74),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,Z1937,(R u121 Z2954 121),(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R Z1046 u5 5),(R (R Z6899 u74 74) u116 116),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R (R Z2185 u74 74) u122 122),Z3382,Z5664⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6060,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z7368 u31 31) u116 116),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R Z2450 u112 112) u127 127),Z3858⟩,⟨⟨(R u65 Z430 65),(R Z6416 u31 31),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1791 u3 3),(R (R Z7796 u31 31) u116 116),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2769,Z5032⟩,⟨⟨(R u71 Z749 71),Z6782,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1973,(R u121 Z3058 121),Z5241⟩,⟨⟨Z1103,(R Z6957 u116 116),Z1103,Z1103⟩,(R Z2237 u99 99),Z3525,(R (R Z5725 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6180,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1655 u94 94),(R (R Z7459 u31 31) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2560,Z3881⟩,⟨⟨(R u12 Z551 12),Z6512,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1833,(R (R Z7832 u99 99) u116 116),Z1833,Z1833⟩,(R u126 Z2815 126),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6856 u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2013 71),(R u62 Z3193 62),Z5283⟩,⟨⟨(R u7 Z1141 7),(R (R Z7051 u74 74) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2270,Z3613,(R (R Z5772 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6252,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1723,(R Z7562 u116 116),Z1723,Z1723⟩,Z2613,Z4924⟩,⟨⟨(R Z647 u69 69),(R Z6600 u31 31),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1893 u5 5),(R u120 Z2907 120),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R u90 Z907 90),(R Z6883 u116 116),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u57 Z2089 57),Z3319,Z5608⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R (R Z7080 u74 74) u116 116),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2330,Z3689,(R (R Z5821 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6004 u99 99),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u31 31) u61 61),(R Z7253 u28 28),(R (R (R u29 (R Z1469 u25 25) 29) u31 31) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u31 31) u61 61)⟩,(R u126 Z2393 126),Z3801⟩,⟨⟨(R u71 Z364 71),Z6340,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1757,(R (R Z7774 u31 31) u116 116),Z1757,Z1757⟩,(R (R Z2692 u20 20) u56 56),Z5000⟩,⟨⟨(R u7 Z714 7),(R (R Z6739 u31 31) u74 74),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1952,(R u121 Z2958 121),(R (R (R (R Z5173 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R Z1072 u69 69),Z6924,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2189,Z3388,(R (R Z5680 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z6084,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1620,Z7405,Z1620,Z1620⟩,Z2507,Z3863⟩,⟨⟨Z493,Z6448,Z493,Z493⟩,⟨Z1821,(R Z7806 u116 116),Z1821,Z1821⟩,(R u62 Z2780 62),(R (R Z5038 u48 48) u112 112)⟩,⟨⟨Z761,(R Z6786 u99 99),Z761,Z761⟩,Z1977,(R (R (R Z3093 u28 28) u59 59) u64 64),Z5249⟩,⟨⟨Z1115,(R Z6983 u31 31),Z1115,Z1115⟩,(R Z2241 u99 99),Z3547,(R (R Z5734 u48 48) u112 112)⟩⟩,⟨⟨⟨Z291,(R Z6196 u28 28),Z291,Z291⟩,⟨(R u1 Z1663 1),(R Z7466 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2576,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u12 Z559 12),(R (R Z6536 u28 28) u31 31),(R u12 Z559 12),(R u12 Z559 12)⟩,Z1837,(R u63 Z2836 63),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z6864 u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2030,(R u126 Z3198 126),(R (R Z5292 u48 48) u112 112)⟩,⟨⟨(R u71 Z1161 71),(R (R Z7061 u74 74) u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2289 u112 112),Z3619,Z5792⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6268 u99 99),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1735,(R Z7634 u31 31),Z1735,Z1735⟩,Z2632,Z4929⟩,⟨⟨Z652,(R Z6644 u99 99),Z652,Z652⟩,Z1905,(R u120 Z2914 120),(R (R (R (R Z5141 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R Z913 u84 84),(R Z6887 u74 74),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u121 Z2117 121),Z3326,(R (R Z5625 u48 48) u112 112)⟩,⟨⟨(R u120 Z1223 120),(R (R Z7137 u31 31) u74 74),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2342,Z3708,(R (R Z5841 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6024 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7283,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u63 Z2413 63),Z3823⟩,⟨⟨(R u71 Z368 71),Z6360,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1761,(R (R (R Z7780 u31 31) u99 99) u116 116),Z1761,Z1761⟩,Z2735,Z5012⟩,⟨⟨(R u71 Z733 71),Z6753,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1957,(R u121 Z2962 121),(R (R Z5179 u20 20) u84 84)⟩,⟨⟨Z1076,Z6933,Z1076,Z1076⟩,Z2207,Z3447,(R (R Z5691 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z6108 u74 74),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1637,(R Z7442 u116 116),Z1637,Z1637⟩,(R u121 Z2538 121),Z3873⟩,⟨⟨Z532,Z6464,Z532,Z532⟩,⟨Z1825,(R Z7813 u116 116),Z1825,Z1825⟩,(R u62 Z2792 62),Z5047⟩,⟨⟨Z798,(R Z6827 u116 116),Z798,Z798⟩,(R u7 Z1990 7),Z3116,(R (R Z5261 u48 48) u112 112)⟩,⟨⟨(R Z1124 u94 94),(R Z7006 u31 31),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u12 Z2246 12),Z3574,Z5748⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6212,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u1 Z1678 1),(R Z7484 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2586,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u29 Z609 29),(R Z6568 u28 28),(R u29 Z609 29),(R u29 Z609 29)⟩,Z1859,(R Z2848 u56 56),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z6869,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u120 Z2059 120),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5301⟩,⟨⟨(R u71 Z1169 71),(R Z7069 u74 74),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2293 u76 76) u112 112),Z3644,(R (R Z5798 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6288 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1741,(R Z7656 u31 31),Z1741,Z1741⟩,(R Z2661 u116 116),Z4933⟩,⟨⟨Z657,Z6672,Z657,Z657⟩,(R Z1921 u69 69),(R u120 (R Z2926 u116 116) 120),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z6891 u28 28) u74 74),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u121 Z2125 121),Z3337,(R (R Z5634 u48 48) u112 112)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z7154 u74 74) u99 99),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2348,Z3739,Z5886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5972,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z7167 u74 74),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,(R u62 Z2367 62),Z3756⟩,⟨⟨(R u7 Z341 7),Z6308,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1750,(R Z7728 u116 116),Z1750,Z1750⟩,Z2668,Z4991⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z6716,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z1926,(R u57 Z2936 57),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z1023,(R Z6896 u74 74),Z1023,Z1023⟩,Z2164,Z3359,Z5654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6048,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z7300 u99 99),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,Z2440,Z3835⟩,⟨⟨(R u65 Z424 65),Z6404,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1788 u3 3),(R (R Z7792 u31 31) u116 116),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2761,Z5027⟩,⟨⟨(R u71 Z745 71),Z6764,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1968,(R u62 (R u57 Z2971 57) 62),Z5236⟩,⟨⟨Z1088,Z6942,Z1088,Z1088⟩,Z2225,Z3505,Z5715⟩⟩,⟨⟨⟨Z247,(R Z6168 u74 74),Z247,Z247⟩,⟨Z1650,(R Z7455 u31 31),Z1650,Z1650⟩,(R u121 Z2548 121),Z3878⟩,⟨⟨(R u12 Z547 12),Z6492,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1830,(R (R Z7825 u99 99) u116 116),Z1830,Z1830⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z6852 u31 31),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R u7 Z1997 7),(R u126 (R u121 Z3156 121) 126),(R (R Z5270 u48 48) u112 112)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7043 u28 28) u74 74),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u12 Z2257 12),Z3593,(R (R Z5768 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6236,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1704 65),Z7518,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z632,(R Z6585 u31 31),Z632,Z632⟩,(R (R Z1869 u99 99) u116 116),(R u120 Z2858 120),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R u90 Z895 90),Z6878,(R u90 Z895 90),(R u90 Z895 90)⟩,(R Z2078 u112 112),(R u126 Z3303 126),(R (R Z5591 u48 48) u112 112)⟩,⟨⟨Z1182,(R (R Z7075 u74 74) u99 99),Z1182,Z1182⟩,Z2323,Z3670,(R (R Z5817 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5992 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1433 90),(R Z7193 u31 31),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u126 Z2382 126),Z3795⟩,⟨⟨(R u71 Z361 71),(R Z6324 u99 99),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1754,(R (R Z7769 u31 31) u99 99),Z1754,Z1754⟩,(R Z2687 u56 56),(R (R Z4995 u48 48) u112 112)⟩,⟨⟨Z705,(R Z6733 u74 74),Z705,Z705⟩,Z1945,(R u121 Z2955 121),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨Z1053,(R Z6900 u74 74),Z1053,Z1053⟩,(R (R Z2186 u74 74) u122 122),Z3384,(R (R Z5665 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6068 u31 31),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1604 u91 91) u127 127),Z7398,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R (R Z2451 u112 112) u127 127),Z3859⟩,⟨⟨(R u65 Z431 65),Z6420,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1818,(R Z7798 u99 99),Z1818,Z1818⟩,Z2770,Z5034⟩,⟨⟨(R u71 Z751 71),(R Z6783 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1974,(R (R Z3069 u91 91) u127 127),Z5243⟩,⟨⟨Z1105,(R Z6973 u31 31),Z1105,Z1105⟩,Z2238,Z3531,Z5730⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6184,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1656 u94 94),(R Z7460 u31 31),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2561,Z3882⟩,⟨⟨(R u12 Z553 12),Z6516,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1834,(R Z7844 u116 116),Z1834,Z1834⟩,(R u126 Z2816 126),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),Z6858,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2018 71),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5285 u48 48) u112 112)⟩,⟨⟨(R u7 Z1145 7),(R Z7055 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2271,Z3614,Z5777⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6256 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1724,(R (R Z7598 u31 31) u99 99),Z1724,Z1724⟩,Z2619,Z4925⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z6604 u99 99),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R Z1895 u5 5),(R u120 Z2908 120),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u90 Z908 90),(R Z6884 u74 74),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u57 Z2095 57),Z3320,(R (R Z5610 u48 48) u112 112)⟩,⟨⟨(R (R Z1208 u20 20) u56 56),(R Z7081 u74 74),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,Z2332,Z3690,Z5826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6008,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u31 31) u61 61),(R Z7261 u31 31),(R (R (R u29 (R Z1470 u25 25) 29) u31 31) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u31 31) u61 61)⟩,(R u126 Z2394 126),Z3805⟩,⟨⟨(R u71 Z365 71),(R Z6344 u116 116),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1758,(R (R Z7777 u31 31) u99 99),Z1758,Z1758⟩,Z2719,(R (R Z5005 u48 48) u112 112)⟩,⟨⟨(R u7 Z716 7),(R Z6744 u74 74),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1954,(R u121 Z2959 121),(R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z1073 u69 69) u93 93),(R Z6925 u99 99),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,Z2194,Z3390,(R (R Z5687 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,Z6092,Z141,Z141⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z7409 u116 116),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,(R u57 Z2509 57),Z3864⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z6452,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,⟨Z1822,Z7808,Z1822,Z1822⟩,(R u62 Z2781 62),(R (R Z5040 u48 48) u112 112)⟩,⟨⟨(R u12 Z770 12),Z6789,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u7 Z1981 7),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z5251 u48 48) u112 112)⟩,⟨⟨Z1118,Z6988,Z1118,Z1118⟩,Z2242,Z3550,(R (R Z5736 u48 48) u112 112)⟩⟩,⟨⟨⟨Z293,(R Z6200 u31 31),Z293,Z293⟩,⟨(R u1 Z1666 1),Z7467,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2581,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u12 Z561 12),(R (R Z6544 u28 28) u99 99),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1838,(R u63 Z2839 63),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z6865 u99 99),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2052 u48 48),(R u126 Z3201 126),(R (R Z5294 u48 48) u112 112)⟩,⟨⟨(R u71 Z1163 71),(R Z7063 u74 74),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2290 u76 76) u112 112),Z3620,Z5794⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6272,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1736,Z7639,Z1736,Z1736⟩,Z2652,(R (R Z4930 u48 48) u112 112)⟩,⟨⟨Z653,(R (R Z6648 u99 99) u116 116),Z653,Z653⟩,Z1914,(R u120 Z2920 120),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨Z917,(R Z6888 u74 74),Z917,Z917⟩,(R u121 Z2119 121),Z3328,Z5628⟩,⟨⟨(R u120 Z1224 120),(R (R Z7141 u31 31) u74 74),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2344,Z3710,(R (R Z5843 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6028,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z7288 u116 116),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u63 Z2417 63),Z3824⟩,⟨⟨(R u71 Z369 71),(R Z6368 u31 31),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1762,(R (R Z7781 u31 31) u99 99),Z1762,Z1762⟩,Z2738,(R (R Z5014 u48 48) u112 112)⟩,⟨⟨(R u71 Z736 71),(R Z6754 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1961,(R u121 Z2963 121),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨Z1077,(R Z6937 u31 31),Z1077,Z1077⟩,(R Z2212 u59 59),Z3449,Z5708⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6112 u74 74),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1638,(R (R Z7444 u28 28) u31 31),Z1638,Z1638⟩,(R u121 Z2541 121),Z3874⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z6468 u99 99),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1826,(R Z7817 u116 116),Z1826,Z1826⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R Z805 u76 76),(R Z6844 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u7 Z1992 7),(R (R Z3118 u116 116) u122 122),Z5262⟩,⟨⟨(R Z1126 u94 94),Z7031,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2250,Z3575,(R (R Z5754 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6216,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u65 Z1692 65),(R Z7503 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2596,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R u29 Z615 29),(R Z6572 u31 31),(R u29 Z615 29),(R u29 Z615 29)⟩,Z1862,(R u120 Z2852 120),(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6872 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u120 Z2062 120),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z5308⟩,⟨⟨(R u71 Z1171 71),(R Z7071 u74 74),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2294 u76 76) u112 112),Z3645,(R (R Z5800 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6292,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1743,(R Z7665 u116 116),Z1743,Z1743⟩,(R (R Z2662 u99 99) u116 116),Z4935⟩,⟨⟨Z663,Z6680,Z663,Z663⟩,(R Z1922 u69 69),(R u120 (R Z2927 u116 116) 120),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z6892 u31 31) u74 74),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 Z2126 121),Z3339,(R (R Z5636 u48 48) u112 112)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z7156 u74 74) u99 99) u116 116),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u62 Z2354 62),Z3742,(R Z5918 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5976,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z7168 u74 74) u116 116),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,(R u62 Z2368 62),Z3763⟩,⟨⟨(R u7 Z342 7),(R Z6312 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1751,(R (R Z7737 u28 28) u31 31),Z1751,Z1751⟩,Z2669,Z4992⟩,⟨⟨(R Z702 u94 94),(R Z6729 u116 116),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1928,(R u57 Z2945 57),(R (R Z5161 u20 20) u84 84)⟩,⟨⟨(R u29 Z1032 29),(R Z6897 u74 74),(R u29 Z1032 29),(R u29 Z1032 29)⟩,Z2173,Z3372,(R (R Z5656 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6052,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),Z7302,(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,(R (R Z2448 u112 112) u127 127),Z3837⟩,⟨⟨(R u65 Z427 65),Z6408,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1789 u3 3),(R Z7793 u31 31),(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2766,(R (R Z5029 u48 48) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z6777 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1971,(R u121 Z3046 121),Z5237⟩,⟨⟨Z1098,(R Z6950 u31 31),Z1098,Z1098⟩,Z2234,Z3506,(R (R Z5718 u48 48) u112 112)⟩⟩,⟨⟨⟨Z267,Z6172,Z267,Z267⟩,⟨Z1651,(R Z7457 u31 31),Z1651,Z1651⟩,(R u121 Z2550 121),Z3879⟩,⟨⟨(R u12 Z548 12),(R Z6500 u31 31),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1831,(R (R Z7828 u99 99) u116 116),Z1831,Z1831⟩,(R u126 (R u120 Z2812 120) 126),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6853 u31 31),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u71 Z2007 71),(R u62 Z3191 62),Z5273⟩,⟨⟨(R u7 Z1135 7),(R (R Z7044 u31 31) u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u12 Z2258 12),Z3595,(R (R Z5769 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6244,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1706 u99 99),(R Z7520 u116 116),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R Z2611 u122 122),(R (R Z4917 u20 20) u84 84)⟩,⟨⟨Z638,(R Z6592 u31 31),Z638,Z638⟩,Z1871,Z2863,(R (R Z5133 u20 20) u84 84)⟩,⟨⟨Z897,(R Z6879 u116 116),Z897,Z897⟩,Z2083,(R u126 (R u120 Z3305 120) 126),(R (R Z5601 u48 48) u112 112)⟩,⟨⟨(R Z1203 u20 20),(R Z7077 u74 74),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2325,Z3671,(R (R Z5818 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5996 u31 31),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z7198,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R u126 Z2384 126),Z3799⟩,⟨⟨(R u71 Z362 71),Z6328,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1755,(R Z7771 u31 31),Z1755,Z1755⟩,(R (R Z2689 u20 20) u56 56),Z4996⟩,⟨⟨(R u7 Z707 7),(R Z6737 u74 74),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1950,(R u121 Z2956 121),(R (R Z5168 u20 20) u84 84)⟩,⟨⟨Z1062,Z6919,Z1062,Z1062⟩,(R (R Z2187 u74 74) u122 122),Z3385,Z5668⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6076 u99 99),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z7403,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,(R (R Z2452 u112 112) u127 127),Z3860⟩,⟨⟨(R Z436 u74 74),Z6428,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1819,(R Z7799 u99 99),Z1819,Z1819⟩,Z2772,(R (R Z5036 u48 48) u112 112)⟩,⟨⟨Z754,(R Z6784 u31 31),Z754,Z754⟩,Z1975,Z3071,Z5247⟩,⟨⟨Z1108,Z6978,Z1108,Z1108⟩,(R Z2239 u99 99),Z3545,(R (R Z5732 u48 48) u112 112)⟩⟩,⟨⟨⟨Z288,Z6188,Z288,Z288⟩,⟨(R Z1658 u94 94),(R Z7461 u99 99),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2566,Z3883⟩,⟨⟨(R u12 Z555 12),Z6524,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1835,(R Z7846 u116 116),Z1835,Z1835⟩,(R u126 Z2818 126),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z6859,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2019 71),(R u126 Z3195 126),Z5287⟩,⟨⟨(R u7 Z1148 7),(R (R Z7059 u31 31) u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2276,Z3615,Z5781⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6260 u31 31),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1726,(R (R Z7603 u31 31) u116 116),Z1726,Z1726⟩,Z2620,Z4926⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z6632 u99 99),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R Z1897 u5 5),(R u120 Z2912 120),(R (R Z5139 u20 20) u84 84)⟩,⟨⟨Z909,(R Z6885 u74 74),Z909,Z909⟩,(R u121 Z2112 121),Z3322,Z5615⟩,⟨⟨(R u120 Z1212 120),(R Z7103 u74 74),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2334,Z3691,Z5828⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6016,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z7268,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩,(R Z2396 u112 112),Z3818⟩,⟨⟨(R u71 Z366 71),Z6348,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1759,(R (R Z7778 u31 31) u99 99),Z1759,Z1759⟩,Z2723,Z5006⟩,⟨⟨(R u7 Z720 7),(R (R Z6746 u74 74) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1955,(R u121 Z2960 121),(R (R (R (R Z5176 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z6927,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,Z2196,Z3443,(R (R Z5688 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6100,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z7410,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,(R u57 Z2512 57),Z3866⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R Z6456 u28 28),(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨Z1823,(R Z7810 u116 116),Z1823,Z1823⟩,(R u62 Z2789 62),Z5043⟩,⟨⟨Z772,(R Z6791 u116 116),Z772,Z772⟩,(R u7 Z1984 7),Z3104,Z5256⟩,⟨⟨Z1121,(R Z6990 u116 116),Z1121,Z1121⟩,Z2244,Z3551,Z5739⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6204,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u1 Z1672 1),(R (R Z7472 u99 99) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2582,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u12 Z564 12),(R Z6548 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1855,(R u63 Z2840 63),(R (R (R (R Z5120 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z6866 u99 99),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2053 u56 56),(R u126 Z3202 126),(R (R Z5296 u48 48) u112 112)⟩,⟨⟨(R u71 Z1165 71),(R Z7064 u74 74),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2291 u76 76) u112 112),Z3633,(R (R Z5796 u48 48) u112 112)⟩⟩,⟨⟨⟨Z334,Z6276,Z334,Z334⟩,⟨Z1739,(R Z7641 u116 116),Z1739,Z1739⟩,Z2657,Z4931⟩,⟨⟨Z654,(R Z6652 u99 99),Z654,Z654⟩,(R Z1919 u69 69),(R u120 Z2924 120),(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6889 u74 74),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u121 Z2121 121),Z3331,(R (R Z5632 u48 48) u112 112)⟩,⟨⟨(R u120 Z1228 120),(R (R Z7142 u31 31) u74 74),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2346,Z3713,(R (R Z5848 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6032 u74 74),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u62 Z1515 62),Z7294,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u63 Z2420 63),Z3825⟩,⟨⟨(R u71 Z370 71),Z6380,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1763,(R Z7783 u31 31),Z1763,Z1763⟩,(R Z2740 u61 61),Z5015⟩,⟨⟨(R u71 Z739 71),(R Z6755 u31 31),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1962,(R (R u121 Z2964 121) u122 122),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z1079,Z6938,Z1079,Z1079⟩,Z2216,Z3498,(R (R Z5710 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z6120 u74 74),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1639,(R Z7449 u28 28),Z1639,Z1639⟩,(R u121 Z2542 121),Z3875⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z6472,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1827,(R (R Z7821 u99 99) u116 116),Z1827,Z1827⟩,(R u126 Z2803 126),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z6848 u31 31),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R u7 Z1993 7),(R (R Z3119 u116 116) u122 122),Z5264⟩,⟨⟨(R Z1127 u94 94),(R Z7032 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u12 Z2251 12),Z3579,Z5756⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6224,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u65 Z1694 65),Z7508,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2605,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R Z621 u5 5),(R (R Z6576 u31 31) u99 99),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1865 u99 99) u116 116),(R u120 Z2854 120),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z6874,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u120 Z2068 120),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z5587⟩,⟨⟨(R u71 Z1172 71),(R (R Z7072 u28 28) u74 74),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2295,Z3649,Z5805⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6296,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1744,(R (R Z7671 u99 99) u116 116),Z1744,Z1744⟩,(R (R Z2663 u99 99) u116 116),Z4979⟩,⟨⟨Z680,Z6708,Z680,Z680⟩,(R Z1923 u69 69),(R u120 Z2928 120),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z6893 u74 74),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u121 Z2128 121),Z3341,Z5639⟩,⟨⟨(R u90 Z1316 90),(R Z7158 u74 74),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u62 Z2356 62),Z3752,Z5956⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22377 ok22377)
