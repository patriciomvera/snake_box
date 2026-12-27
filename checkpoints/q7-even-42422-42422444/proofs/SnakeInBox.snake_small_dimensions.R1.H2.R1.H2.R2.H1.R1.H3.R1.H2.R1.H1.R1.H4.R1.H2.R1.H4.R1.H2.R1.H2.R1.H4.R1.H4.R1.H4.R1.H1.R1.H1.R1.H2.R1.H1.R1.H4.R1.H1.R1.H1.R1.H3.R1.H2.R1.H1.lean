import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37944 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 972885277557686304) (lf 90117)) (node (lf 90068884532267570048622602) (lf 1053968763756265512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569923) (lf 8855446078252865290324) (lf 14698569923) (lf 14698569923)) (node (lf 1974385) (lf 7969732104954111623176) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 855780697632538666) (lf 1663115)) (node (lf 91882494649641645356941328) (lf 8634103141776224976940) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 136904298930391) (lf 16845881461) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 8781325796003048243212) (lf 2039929) (lf 2039929))) (node (node (lf 1745045) (lf 136347495497735) (lf 14898937936) (lf 1745045)) (node (lf 105015575691422) (lf 117653516124218) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214564942040) (lf 1130514567479771162) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211543) (lf 855768601528057876) (lf 3211543) (lf 3211543))) (node (node (lf 4362346527) (lf 864785690750451752) (lf 4362346527) (lf 4362346527)) (node (lf 48933703852101) (lf 8855419045659984740416) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803303) (lf 16846143582) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408201) (lf 909809593470238742) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335431) (lf 3375485) (lf 1044926384021225508) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 963864884029112364) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 990910679573217428) (lf 8412724221582542372950) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9445818464107210014896) (lf 7305703361494888349704) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1433745) (lf 123151745237003) (lf 12752126000) (lf 1433745)) (node (lf 3691405331) (lf 8412580088802280210486) (lf 3691405331) (lf 3691405331)) (node (lf 122610379350171) (lf 1130534357481406472) (lf 122610379350171) (lf 122610379350171)) (node (lf 892989) (lf 891789696731185164) (lf 892989) (lf 892989))) (node (node (lf 14563860629) (lf 1008923973335646294) (lf 111063425744970) (lf 14563860629)) (node (lf 5570650179) (lf 1053959967663112250) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 138004682096672) (lf 15504007331) (lf 15504007331)) (node (lf 3178789) (lf 855780696156143636) (lf 3178789) (lf 3178789))) (node (node (lf 12013854883) (lf 1116992771199516712) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478159274122) (lf 1008922871206674504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900137643) (lf 1130522266879852612) (lf 130307900137643) (lf 130307900137643)) (node (lf 3391829) (lf 108861986488346) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 105557411561483) (lf 7453376408669798318116) (lf 11074084997)) (node (lf 1433647) (lf 8855301941074556616748) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 8634085152666482901082) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 972881982244192264) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 981890281211904064) (lf 8191246178216592326704) (lf 2214731785)) (node (lf 1396180759362289686) (lf 9150539923744552026166) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1826911) (lf 1130522263121756172) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 7969786150348663422988) (lf 17249018081) (lf 17249018081))) (node (node (lf 86871821664394) (lf 1117012562409111563) (lf 1071964470836330564) (lf 86871821664394)) (node (lf 55531042054213) (lf 1053968763756265530) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070778040516) (lf 1130512369261789222) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457325) (lf 6125012669280108625942) (lf 3457325) (lf 3457325))) (node (node (lf 15369281669) (lf 116553870278696) (lf 15369281669) (lf 15369281669)) (node (lf 5436465223) (lf 1053962166686400584) (lf 5436465223) (lf 5436465223)) (node (lf 7584194605) (lf 138004280361054) (lf 7584194605) (lf 7584194605)) (node (lf 3277151) (lf 11140382752) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1630343) (lf 864785690750451723) (lf 111061815083046) (lf 1630343)) (node (lf 16040583343) (lf 8855392013067104190508) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 8634112177562782056544) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 999873890375827464) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 119855827861576) (lf 111063828348996) (lf 12013707411)) (node (lf 1414163272303001626) (lf 9150611981338590085174) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1008928926708973774) (lf 16845553686) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3383707) (lf 7969876222341210996748) (lf 3383707) (lf 3383707))) (node (node (lf 1279055281669750796) (lf 1053967666459263076) (lf 8191327257303536304202) (lf 1279055281669750796)) (node (lf 98531217785703672605851654) (lf 8043735284817523802176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 104465416757296) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522875) (lf 7969786155846221561878) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 1035945568885194792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223433) (lf 1117021358502264904) (lf 6510223433) (lf 6510223433)) (node (lf 7449960551) (lf 675614713043927048) (lf 7449960551) (lf 7449960551)) (node (lf 3457383) (lf 1556512) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3473779) (lf 909835981346619424) (lf 155659)) (node (lf 8633859947400709554314) (lf 1117021358502264872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 9150611997831264501844) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171696) (lf 7231871349203642138632) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 79174300680324) (lf 1008906381149601846) (lf 12752076842) (lf 79174300680324)) (node (lf 106114751766673) (lf 8855491092258906521644) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 137997836353544) (lf 15101272277) (lf 15101272277)) (node (lf 206716307144792) (lf 84671790792716) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10256632915856606773254) (lf 963886877550231636) (lf 15571026008) (lf 10256632915856606773254)) (node (lf 1441187618913386528) (lf 126450682888250) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 140752589668568) (lf 137999849668640) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326231) (lf 738671705165398036) (lf 3326231) (lf 3326231))) (node (node (lf 6510092321) (lf 981879282806915112) (lf 6510092321) (lf 6510092321)) (node (lf 12101460473106039095364) (lf 9150593972437638709312) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136355080093924) (lf 138001864179780) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342667) (lf 747682203089240090) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 3473789) (lf 96768029491236) (lf 1597579)) (node (lf 97318390292645) (lf 1035922479140782124) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 1153054011597586608) (lf 12751798280) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1695883) (lf 128649974464523) (lf 118759067680816) (lf 1695883)) (node (lf 12282388643) (lf 963870381587365942) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 76973665943564) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056413) (lf 90169349013516) (lf 2056413) (lf 2056413))) (node (node (lf 118757323341960) (lf 1035945571368353878) (lf 999917877283504216) (lf 118757323341960)) (node (lf 14161584323) (lf 1053962166686400570) (lf 14161584323) (lf 14161584323)) (node (lf 59930162520133) (lf 16845668388) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227943) (lf 107762072190996) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 123151745237032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730061) (lf 1080980466318344264) (lf 5033730061) (lf 5033730061)) (node (lf 9224444023324234498250) (lf 1130525565549002822) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3359063) (lf 882809990904578074) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 123154362794024) (lf 8781541981979301953572) (lf 13221601413)) (node (lf 3154468903) (lf 981879282807144492) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631447) (lf 8634103167064992415834) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 882780299124572168) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 1035933474257109003) (lf 1044953872617635888) (lf 5436088337)) (node (lf 105015642841239) (lf 8486466144289054965814) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338127) (lf 1130488178797658132) (lf 6510338127) (lf 6510338127)) (node (lf 17248821441) (lf 107761535320076) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 1026943867054456843) (lf 909835981749305414) (lf 981871590588432522)) (node (lf 125908377182403) (lf 1117021358502264890) (lf 125908377182403) (lf 125908377182403)) (node (lf 1062977070777794724) (lf 1130534359494672422) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244337) (lf 10066591766) (lf 3244337) (lf 3244337))) (node (node (lf 56627600613411) (lf 126450682888232) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989323) (lf 1035951066443415624) (lf 6375989323) (lf 6375989323)) (node (lf 16175177963) (lf 5682227753418909384712) (lf 16175177963) (lf 16175177963)) (node (lf 3440993) (lf 91264834125856) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760605864921497911300) (lf 963864884028997643) (lf 15570616358) (lf 79791760605864921497911300)) (node (lf 62126769446959) (lf 8634040091381441675308) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348809) (lf 9150639026026098540640) (lf 53332287348809) (lf 53332287348809)) (node (lf 974935) (lf 6051198665889813790732) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 123154631229512) (lf 130855037943876) (lf 14161207443)) (node (lf 4094124077) (lf 9150666024534118629430) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926440472734) (lf 1130514567211335702) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260681) (lf 909804095912099852) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 1053968763756265483) (lf 127557845057616) (lf 2214846491)) (node (lf 127008023044291) (lf 8634031095177303195712) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 96764875636784) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440961) (lf 122055857782806) (lf 3440961) (lf 3440961))) (node (node (lf 26940786663461) (lf 1008926169741606952) (lf 26940786663461) (lf 26940786663461)) (node (lf 101553901350691461298454544) (lf 8412679184486756958292) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192090855) (lf 675614716265152520) (lf 132507192090855) (lf 132507192090855)) (node (lf 3457387) (lf 655392) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 122052099571744) (lf 548899)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 12544308434414017740820) (lf 9150639019429028773972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192107241) (lf 7969741112153366380552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253969) (lf 105557411708939) (lf 130853293113386) (lf 253969)) (node (lf 864788446912544912) (lf 100060390441014) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 1130500272620437512) (lf 1794139) (lf 1794139)) (node (lf 140754200477928) (lf 693631313797922828) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12282159251) (lf 1026937269984591883) (lf 15973810286) (lf 12282159251)) (node (lf 17181450430) (lf 1008922871206674490) (lf 17181450430) (lf 17181450430)) (node (lf 7181475939) (lf 2056224) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 882786895388737556) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 1116987273641295912) (lf 2885984291) (lf 2885984291)) (node (lf 7181393995) (lf 9150611986836148224064) (lf 7181393995) (lf 7181393995)) (node (lf 61030211084331) (lf 12751642704) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457357) (lf 891797393312579610) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 12752027684) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 864785691287486508) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641470487) (lf 9150611998930776129622) (lf 52232641470487) (lf 52232641470487)) (node (lf 958515) (lf 9127460872) (lf 958515) (lf 958515))) (node (node (lf 1433759) (lf 136348770959418) (lf 972881984928546864) (lf 1433759)) (node (lf 1458324) (lf 1035927976699035702) (lf 1458324) (lf 1458324)) (node (lf 9224371956933029675162) (lf 1130496974353940492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754267504860) (lf 7231871351402665394188) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14496727176) (lf 1117010364661170262) (lf 7969885260326791331908) (lf 14496727176)) (node (lf 15235342531) (lf 1035951066443415610) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382180388) (lf 1130514568150859812) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424553) (lf 127556100718612) (lf 3424553) (lf 3424553))) (node (node (lf 10773096719422698307588) (lf 136347495383080) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1495254455284219972) (lf 1026938369496236104) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 9224444022773874507946) (lf 138002265931850) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3359067) (lf 7305793443383040573466) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 131948911853575) (lf 8781415882289246978086) (lf 1105927)) (node (lf 11879702695) (lf 1053936877918814252) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068439) (lf 8855473103149164445786) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 7453376393276635529224) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1116998268757737483) (lf 13289111622) (lf 11879456905)) (node (lf 855784546461073558) (lf 8634058111277509328950) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376087583) (lf 1130514567077117972) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 118756651761676) (lf 3252619) (lf 3252619))) (node (node (lf 1812111373) (lf 1080987064931844192) (lf 999907975236288582) (lf 1812111373)) (node (lf 125357547602052) (lf 981890277923422272) (lf 125357547602052) (lf 125357547602052)) (node (lf 13208400242012121219110) (lf 1130511270018580522) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408183) (lf 999881586956828694) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 963886874261880872) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 1035953265466703944) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 7231754255613330292744) (lf 16175177901) (lf 16175177901)) (node (lf 3375461) (lf 1071950177184858144) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138699) (lf 1026915279751708683) (lf 882796791798988838) (lf 1138699)) (node (lf 62126769446957) (lf 8412697176895033917484) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 8855491123045232099428) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 7305577262904345001996) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 125353654517832) (lf 122059079008326) (lf 1220629)) (node (lf 499757) (lf 981890277923356730) (lf 499757) (lf 499757)) (node (lf 53332690018337) (lf 1130534358420930582) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 999876089399083020) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 1117019160754192486) (lf 1071984269159415896) (lf 6375596059)) (node (lf 1035945575395639430) (lf 8265105220901695832128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 138004279984176) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 104463671623702) (lf 3547567) (lf 3547567))) (node (node (lf 1333091880732508196) (lf 1080983764853276712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107619411) (lf 9150548947436481200212) (lf 6107619411) (lf 6107619411)) (node (lf 131407411994831) (lf 855768600722751496) (lf 131407411994831) (lf 131407411994831)) (node (lf 3309935) (lf 15972810784) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 130857453862944) (lf 1204357)) (node (lf 24741897609229) (lf 9150404810258172526636) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 8486484176279750525014) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303419363505) (lf 93467615510536) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81605370723245044590002182) (lf 116553870163979) (lf 909820588586516522) (lf 81605370723245044590002182)) (node (lf 1080969475564863632) (lf 1116992771199549494) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558297154224275482) (lf 137997836746760) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2056427) (lf 792710503452639244) (lf 2056427) (lf 2056427))) (node (node (lf 14429905047) (lf 1080980466318344203) (lf 1071964476205285444) (lf 14429905047)) (node (lf 4765294659) (lf 981902372551442490) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 138002265882656) (lf 15369789635) (lf 15369789635)) (node (lf 3178785) (lf 91269397528596) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 981884780365135912) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 9150639008433912496192) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355938164705535475754) (lf 138003609010270) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3244369) (lf 7453232287984164061210) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 11006509092) (lf 4630585349)) (node (lf 1062946280693907620) (lf 8265006130714777223212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511405016791359471638) (lf 8855491115348650704982) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811091) (lf 130851011411976) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 954868683447631936) (lf 7969876242132420296752) (lf 1187857)) (node (lf 1499191) (lf 8043735279319965663286) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 138001461116940) (lf 15101305051) (lf 15101305051)) (node (lf 25636552798) (lf 1044928581433901068) (lf 25636552798) (lf 25636552798))) (node (node (lf 6107127827) (lf 1035947767908483083) (lf 7969903274725300846660) (lf 6107127827)) (node (lf 1613893) (lf 1035953265466703930) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 1130500274633703462) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244331) (lf 8781541973183208931348) (lf 3244331) (lf 3244331))) (node (node (lf 15369281699) (lf 981890277923356712) (lf 15369281699) (lf 15369281699)) (node (lf 1495254454881517580) (lf 1117010363385823304) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 893035) (lf 138003608223824) (lf 893035) (lf 893035)) (node (lf 3490139) (lf 891797393983979546) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 136347495235595) (lf 1044931881713664038) (lf 581639)) (node (lf 12819226795) (lf 8265096202707324796972) (lf 12819226795) (lf 12819226795)) (node (lf 9076798002144061571222) (lf 9150666044325327929434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958565) (lf 1044943974328483848) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 116557561364552) (lf 14899724382) (lf 1812111379)) (node (lf 1107989974220062870) (lf 8634085132875273601078) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025162959) (lf 1130493676490096662) (lf 123710025162959) (lf 123710025162959)) (node (lf 3449251) (lf 909831587729326092) (lf 3449251) (lf 3449251))) (node (node (lf 4093911061) (lf 1117015862219309152) (lf 8781623065464292442182) (lf 4093911061)) (node (lf 1630279) (lf 1053947873035092032) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 1130525563669954602) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391803) (lf 96767089967126) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120685952352403462) (lf 1053958868151468072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 1053968763756265544) (lf 14966972615) (lf 14966972615)) (node (lf 7584211051) (lf 5682263782215928414216) (lf 7584211051) (lf 7584211051)) (node (lf 3506533) (lf 891809487940616224) (lf 3506533) (lf 3506533)))) (node (node (node (lf 614411) (lf 1053936877918584843) (lf 1044943976341749798) (lf 614411)) (node (lf 91880723694654925561987088) (lf 8486511174787770613804) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691900407449987498056) (lf 9150639029324633423974) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 7231799293808627335180) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 128649974579211) (lf 118760812511306) (lf 14295408787)) (node (lf 105565935550638) (lf 1053947873035026490) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401457315872) (lf 1130500273828397082) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326223) (lf 1044953870201716748) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 1117024657037197323) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 8855401031261475225664) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 16845979722) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 8191237156723686408214) (lf 3227975) (lf 3227975))) (node (node (lf 58827831877675) (lf 1080987063388209192) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 9150566961834990714964) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 90169080578056) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3441009) (lf 118760007204896) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 999906875724562464) (lf 155653)) (node (lf 129204361732267) (lf 1080990361923141672) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 62129856946225) (lf 1044925282630533128) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155085) (lf 100059450884107) (lf 7305703380186586021930) (lf 1155085)) (node (lf 106114751783085) (lf 8855464070661142249516) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272279) (lf 1130480481410842632) (lf 15101272279) (lf 15101272279)) (node (lf 1693419988264583256) (lf 6051225687487578062860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408773) (lf 136348502523976) (lf 1900624) (lf 14295408773)) (node (lf 1581121) (lf 119852807815226) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 84670247731226) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227927) (lf 7231817312605183361044) (lf 3227927) (lf 3227927))) (node (node (lf 6509830175) (lf 94562832187432) (lf 6509830175) (lf 6509830175)) (node (lf 44535120437257) (lf 9150566950839874437184) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 2056424) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457353) (lf 999881586957221910) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597575) (lf 3391869) (lf 93469494558756) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 981879282807029804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 972894631594852500) (lf 8486511197877514797142) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1085498367919587504) (lf 792708306576998408) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1695889) (lf 123154631229498) (lf 107763951239216) (lf 1695889)) (node (lf 1499315) (lf 8633941017687197483062) (lf 1499315) (lf 1499315)) (node (lf 121510733439179) (lf 1130484879725854732) (lf 121510733439179) (lf 121510733439179)) (node (lf 208914994790460) (lf 76971182915596) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14563860617) (lf 1008923970718318603) (lf 118760007204944) (lf 14563860617)) (node (lf 6644392003) (lf 1117010363385823290) (lf 6644392003) (lf 6644392003)) (node (lf 15772442819) (lf 1130494776941264932) (lf 15772442819) (lf 15772442819)) (node (lf 3309861) (lf 7305703368091958116372) (lf 3309861) (lf 3309861))) (node (node (lf 15235080355) (lf 105557411708968) (lf 15235080355) (lf 15235080355)) (node (lf 5436432453) (lf 1026937269984591944) (lf 5436432453) (lf 5436432453)) (node (lf 131407411962059) (lf 1130514570432561222) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424597) (lf 10335420442) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 9060286504) (lf 891802891542118436) (lf 13221568645)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 135804250415303) (lf 8855446081551400173658) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 127556100620296) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 1008911878707740736) (lf 8781541988576371720240) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 8043744286519220420662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 999876090942701580) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018049) (lf 1044931879968833548) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590588432522) (lf 1117012563684425818) (lf 8191327254005001420868) (lf 981871590588432522)) (node (lf 46734143692805) (lf 1080990361923141690) (lf 46734143692805) (lf 46734143692805)) (node (lf 1062977070778040484) (lf 1130514568285077542) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3506477) (lf 84672461881366) (lf 3506477) (lf 3506477))) (node (node (lf 1026915284114751620) (lf 117653516124200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1080983764853276744) (lf 6376005711) (lf 6376005711)) (node (lf 893029) (lf 1130534363252768862) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 882796790993436704) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 864785695783780396) (lf 11140726822) (lf 1122313)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 8855473106447699329120) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 127552476282888) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 119856096297032) (lf 13153992772) (lf 14161191059)) (node (lf 1414163272302936090) (lf 9150620988537844842550) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 8265145767599913156766) (lf 138001461198870) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178761) (lf 1044942875085275148) (lf 3178761) (lf 3178761))) (node (node (lf 1279055281267048460) (lf 1080989262411497483) (lf 1044953874362466378) (lf 1279055281267048460)) (node (lf 98531217821732469624815622) (lf 8265096213702441074752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 138001461411888) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 8781442895090918227990) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981061849222) (lf 1053959967663112232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965257) (lf 1117024657037197384) (lf 7583965257) (lf 7583965257)) (node (lf 7449960495) (lf 6124994647185017716744) (lf 7449960495) (lf 7449960495)) (node (lf 3359083) (lf 13153894432) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 108857020432416) (lf 548875)) (node (lf 1053937981860438154) (lf 1117024657037197352) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12544308436063486623812) (lf 8634112170965712289876) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488510795824) (lf 7305658325498614562824) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774698310208405636) (lf 1008906378532012043) (lf 11409162282) (lf 774698310208405636)) (node (lf 132504104607917) (lf 9150638997438796218412) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885013) (lf 1130493675550572552) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456473) (lf 855768600991186956) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777031044682629126) (lf 981901273039798283) (lf 130856380121176) (lf 10256777031044682629126)) (node (lf 141300197744817) (lf 128649974579258) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589652184) (lf 138000118136864) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195163) (lf 747678904554356756) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516225552) (lf 1008900880973791272) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12101460473106039095304) (lf 8486529200181396406336) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136355549880550) (lf 108864402792518) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375437) (lf 10335027226) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 3506557) (lf 7305703376888051138596) (lf 1335443)) (node (lf 97318390292621) (lf 1053936877918699564) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 8486529212276024311894) (lf 52232775721031) (lf 52232775721031)) (node (lf 974965) (lf 107761266884616) (lf 974965) (lf 974965))) (node (node (lf 1302663) (lf 128652189450298) (lf 122057602613296) (lf 1302663)) (node (lf 12282388627) (lf 981884780365283382) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 137998104789004) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105581) (lf 7969732107153134878732) (lf 2105581) (lf 2105581))) (node (node (lf 14496743572) (lf 1053959967663112203) (lf 130857454518382) (lf 14496743572)) (node (lf 15235326147) (lf 1080983764853276730) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 138001461313572) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260711) (lf 9932767252) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 126450682773544) (lf 1351717) (lf 1351717)) (node (lf 5436383245) (lf 1117009263874179144) (lf 5436383245) (lf 5436383245)) (node (lf 9224444023324234498218) (lf 138004280164422) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3424599) (lf 891817190159335450) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 123151745089547) (lf 7969903257133114802212) (lf 11074183301)) (node (lf 7449468971) (lf 1008900880974020652) (lf 7449468971) (lf 7449468971)) (node (lf 118211661586583) (lf 8855464095949909688410) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 7969876220142187741192) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 1053947873035026443) (lf 8781623053369664536624) (lf 5436219409)) (node (lf 105015642742935) (lf 8634040096878999814198) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338079) (lf 137998641659924) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 108861046964236) (lf 3162371) (lf 3162371))) (node (node (lf 2214813717) (lf 1035951068658057312) (lf 8191264204709729747014) (lf 2214813717)) (node (lf 125908377182341) (lf 1117024657037197370) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 1130500274902138922) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 882787994900365334) (lf 3309873) (lf 3309873))) (node (node (lf 30239724216359) (lf 128649974579240) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 1053965465221333064) (lf 7449731147) (lf 7449731147)) (node (lf 15906726117) (lf 630578716770140168) (lf 15906726117) (lf 15906726117)) (node (lf 3473761) (lf 999890383049900064) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740205152083120300038) (lf 981879282806915083) (lf 130853024677926) (lf 9740205152083120300038)) (node (lf 35737416605737) (lf 8855401020266358947884) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 9150666047623862812768) (lf 66526963769431) (lf 66526963769431)) (node (lf 974903) (lf 6124985642184786214924) (lf 974903) (lf 974903))) (node (node (lf 12013756563) (lf 125351037042695) (lf 111063962566726) (lf 12013756563)) (node (lf 499771) (lf 105557948629050) (lf 499771) (lf 499771)) (node (lf 1004422578034032798) (lf 137998776270870) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293449) (lf 1044946173620207628) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1080990363466727526) (lf 1071975465952673872) (lf 2214846487)) (node (lf 127008023109831) (lf 8855392024062220468288) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 138000521101360) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473729) (lf 15570485270) (lf 3473729) (lf 3473729))) (node (node (lf 22542605918217) (lf 1026940568519524392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 8486466160781729382484) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 693629111553441800) (lf 132507192090831) (lf 132507192090831)) (node (lf 3506539) (lf 14496235552) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 15569911840) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486509076) (lf 9150666041026793046100) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507192107185) (lf 8191102041038283653128) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385055) (lf 105562444922938) (lf 7969876238833885413418) (lf 385055)) (node (lf 1080969475564880044) (lf 963870381587251254) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232909905947) (lf 16845438984) (lf 52232909905947) (lf 52232909905947)) (node (lf 140754200477912) (lf 8781343810401557757964) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14429642899) (lf 1035944469373550603) (lf 891820491110137924) (lf 14429642899)) (node (lf 140750441922736) (lf 1053958868151468090) (lf 140750441922736) (lf 140750441922736)) (node (lf 7181492323) (lf 16845881376) (lf 7181492323) (lf 7181492323)) (node (lf 3473693) (lf 891794094777696276) (lf 3473693) (lf 3473693))) (node (node (lf 2886000675) (lf 864791188308672552) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 8634112159970596012096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 16845881424) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490125) (lf 84667764310042) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 3408255) (lf 107763145932836) (lf 872488965)) (node (lf 97318390243469) (lf 7822284272944942678060) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 8634112172065223917654) (lf 47834326425623) (lf 47834326425623)) (node (lf 974947) (lf 118756383326216) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 105562176553024) (lf 127556100948016) (lf 1695903)) (node (lf 11946721428) (lf 1053942375476953142) (lf 11946721428) (lf 11946721428)) (node (lf 9224371956933029609626) (lf 792710508083281932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986864223) (lf 747674509326467084) (lf 7986864223) (lf 7986864223))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 8191246189211708604484) (lf 1269787)) (node (lf 14161633475) (lf 1053965465221333050) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132963) (lf 1130525563267301412) (lf 130307766132963) (lf 130307766132963)) (node (lf 3457321) (lf 7305793440084505690132) (lf 3457321) (lf 3457321))) (node (node (lf 88255274378863047984037892) (lf 105557948629032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495239061718728716) (lf 1035945568885194824) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1941613) (lf 1130525565817438282) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 882790194729222170) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 131950455947304) (lf 96768163708966) (lf 73735)) (node (lf 12819243183) (lf 1080958476085690412) (lf 12819243183) (lf 12819243183)) (node (lf 135804116066455) (lf 9150621008329054142554) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 891787498379329544) (lf 1728691) (lf 1728691))) (node (node (lf 96766755176584) (lf 1116998270033264704) (lf 13557547082) (lf 96766755176584)) (node (lf 1107989974220161190) (lf 8855419040162426601526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376054863) (lf 1130525562193559572) (lf 6376054863) (lf 6376054863)) (node (lf 3285391) (lf 122055186694156) (lf 3285391) (lf 3285391))) (node (node (lf 4093861909) (lf 1080987063388209163) (lf 127556637032518) (lf 4093861909)) (node (lf 1026937276495052932) (lf 1008911876090298432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400238163494748198) (lf 1130512369530224682) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424567) (lf 91269531746326) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 981901273039798312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198023) (lf 1053967664244621384) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 7305541231908302716936) (lf 15906676909) (lf 15906676909)) (node (lf 3391845) (lf 11811553312) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 1026915282369413164) (lf 7453376409769309945894) (lf 106507)) (node (lf 35737416572945) (lf 8855419034664868462636) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426865737) (lf 9150639028225121796196) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130791) (lf 675616912067182604) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704425491) (lf 126452897726536) (lf 15570878534) (lf 5704425491)) (node (lf 106115691372719) (lf 1008911876090232890) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 137999044313114) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 127552744718348) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1080992560946429963) (lf 6375596055) (lf 6375596055)) (node (lf 1035945575865442438) (lf 8412679173491640680512) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266394278) (lf 1130534360165761072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260741) (lf 1071961174986047510) (lf 3260741) (lf 3260741))) (node (node (lf 1333088032240467976) (lf 1117012562409111592) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14430150867) (lf 8412697198885266473044) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 9127067656) (lf 131407411994799) (lf 131407411994799)) (node (lf 3342703) (lf 107764890763296) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 91270471270436) (lf 1335429)) (node (lf 26941055082509) (lf 864785690750566444) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 8634058128869695373398) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 8781415865796572561416) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187979) (lf 117653516009483) (lf 999892582073499690) (lf 1187979)) (node (lf 1466419) (lf 864791188845625398) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 1130522262853320712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2056411) (lf 9395503116) (lf 2056411) (lf 2056411))) (node (node (lf 118209782145171) (lf 1117009264881107028) (lf 909835989131280454) (lf 118209782145171)) (node (lf 5033730115) (lf 1008923970718318650) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 16844980256) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 855775198597922836) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 1026920777309929512) (lf 12013838499) (lf 12013838499)) (node (lf 1053955576127045770) (lf 9150666030031676768320) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164705535279146) (lf 16846225598) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3260753) (lf 747682205907861530) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 122056797306916) (lf 1409392645)) (node (lf 1062946280693907596) (lf 8412580083304722071596) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110882003) (lf 9150639020528540401750) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 882809989696618504) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 963875879145439243) (lf 7453376415266868084784) (lf 1140957193)) (node (lf 30239992635415) (lf 8265096208204882935862) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853205) (lf 1130514566540247052) (lf 14832853205) (lf 14832853205)) (node (lf 25636487262) (lf 8781415867995595816972) (lf 25636487262) (lf 25636487262))) (node (node (lf 6107389979) (lf 1053962166686400523) (lf 972885277557784644) (lf 6107389979)) (node (lf 46734143692867) (lf 1053967664244621370) (lf 46734143692867) (lf 46734143692867)) (node (lf 130307766132933) (lf 11141029926) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309867) (lf 127553281589268) (lf 3309867) (lf 3309867))) (node (node (lf 11611185285) (lf 1026926274868150312) (lf 11611185285) (lf 11611185285)) (node (lf 1495254455284170764) (lf 1008926169741606984) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 7315742765) (lf 16846225488) (lf 7315742765) (lf 7315742765)) (node (lf 3539291) (lf 8781541976481743814682) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 136348770959400) (lf 12752044070) (lf 1122439)) (node (lf 16040452267) (lf 8412670155297269645356) (lf 16040452267) (lf 16040452267)) (node (lf 9076770979996205891734) (lf 8634103170363527299168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958549) (lf 8781541966586139164680) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 117653516124167) (lf 1900734) (lf 1812127763)) (node (lf 33539064422427) (lf 9150593966940080570422) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025162911) (lf 1130494776001740822) (lf 123710025162911) (lf 123710025162911)) (node (lf 3482023) (lf 104463000535052) (lf 3482023) (lf 3482023))) (node (node (lf 4093911053) (lf 1035953267681312868) (lf 972888576092667978) (lf 4093911053)) (node (lf 56630687899719) (lf 1080969471201968192) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 1130534359763107882) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440955) (lf 855780696290361366) (lf 3440955) (lf 3440955))) (node (node (lf 127005875298467) (lf 1080980466318344232) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1080990361923141704) (lf 16040714439) (lf 16040714439)) (node (lf 7584211047) (lf 666607513789169672) (lf 7584211047) (lf 7584211047)) (node (lf 3539301) (lf 96762392346656) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155211) (lf 1053936880133685292) (lf 8781541983078813581350) (lf 1155211)) (node (lf 91882494582086001678942224) (lf 8634085127377715462188) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 9150666050922397696102) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781943) (lf 7305586270103599759372) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 128652189450312) (lf 122059347443786) (lf 14295408787)) (node (lf 105565935550622) (lf 1080969471201902650) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457250336) (lf 16845586458) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195157) (lf 6051225691885624573972) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 1117024658312331376) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 9150548936441364922432) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 958544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 8781532967083465801750) (lf 3260743) (lf 3260743))) (node (node (lf 58827831894059) (lf 1117015860944044072) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698602707) (lf 8412724220483030745172) (lf 14698602707) (lf 14698602707)) (node (lf 1080995317913600174) (lf 855774098280972296) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3457393) (lf 122058542137376) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 127556502716448) (lf 286725)) (node (lf 129204227498147) (lf 1117019159478976552) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043744303020015894674) (lf 8634103163766457532500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856716849) (lf 6272640657369000624136) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 368653) (lf 864791188308672523) (lf 7969786166841337839658) (lf 368653)) (node (lf 132503030849709) (lf 9150611975841031946284) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885015) (lf 1130485978969063432) (lf 16711885015) (lf 16711885015)) (node (lf 206716307161204) (lf 6125012663782550487052) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 136347495497739) (lf 15972810832) (lf 1237015)) (node (lf 175926223011888) (lf 123151745351738) (lf 175926223011888) (lf 175926223011888)) (node (lf 1153045214564942040) (lf 1130534358689366042) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277079) (lf 7305604288900155785236) (lf 3277079) (lf 3277079))) (node (node (lf 4362346513) (lf 954857684640038952) (lf 4362346513) (lf 4362346513)) (node (lf 48933166948361) (lf 8412724209487914467392) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664621465828) (lf 15972868206) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490121) (lf 1071939182068891670) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1044928583044513828) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1008900880973905964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990909030104334484) (lf 8634085150467459645526) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731837104) (lf 7969786148149640167432) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302667) (lf 125351036928011) (lf 108863462883376) (lf 1302667)) (node (lf 1466531) (lf 9150449851752004452406) (lf 1466531) (lf 1466531)) (node (lf 121510733373595) (lf 1130485979237498892) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 999876089398689804) (lf 2105595) (lf 2105595))) (node (node (lf 14563844233) (lf 1026938371845161046) (lf 122058542137424) (lf 14563844233)) (node (lf 13356277955) (lf 1008926169741606970) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 792723702222815268) (lf 15772442787) (lf 15772442787)) (node (lf 3162407) (lf 7969786154746709934100) (lf 3162407) (lf 3162407))) (node (node (lf 12013887651) (lf 4832313384) (lf 12013887651) (lf 12013887651)) (node (lf 7315529803) (lf 1035944469373550664) (lf 7315529803) (lf 7315529803)) (node (lf 131407411962027) (lf 108859503542342) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473749) (lf 122056126218266) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 116553870016523) (lf 7969885242734605287460) (lf 10000375941)) (node (lf 3288719399) (lf 954857684640268332) (lf 3288719399) (lf 3288719399)) (node (lf 119311441649815) (lf 9150593986731289870426) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 7305793433487435923464) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 1008911876090232843) (lf 972874282441506864) (lf 5435957257)) (node (lf 1396180759362191382) (lf 8265105215404137693238) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510338139) (lf 1130525561656688652) (lf 6510338139) (lf 6510338139)) (node (lf 17248952545) (lf 8781442889593360089100) (lf 17248952545) (lf 17248952545))) (node (node (lf 119857371897994) (lf 1026943867054456839) (lf 1044953873959813188) (lf 119857371897994)) (node (lf 6778691653) (lf 1117019159478976570) (lf 6778691653) (lf 6778691653)) (node (lf 1044961022799544484) (lf 137999850012710) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522861) (lf 693636811356061718) (lf 3522861) (lf 3522861))) (node (node (lf 1368103) (lf 123151745351720) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 1117012562409111624) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 5460866824533992112136) (lf 7315693613) (lf 7315693613)) (node (lf 3342687) (lf 891803990382395424) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740061023700435124228) (lf 94567060275244) (lf 118758396592166) (lf 9740061023700435124228)) (node (lf 35737416622125) (lf 8043744281021662281772) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106603593) (lf 9150621011627589025888) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 1071931485487497224) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 123151745351687) (lf 118760409858116) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 8855491097756464660534) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008928926708973726) (lf 1130511268676403222) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211529) (lf 891789697402585100) (lf 3211529) (lf 3211529))) (node (node (lf 1279055281669701644) (lf 1117018059967332363) (lf 1044957172897398858) (lf 1279055281669701644)) (node (lf 98531217821735768226848774) (lf 8412670166292385923136) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 1130512369932877872) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375425) (lf 10066984982) (lf 3375425) (lf 3375425))) (node (node (lf 1035927981531652230) (lf 1080981565829988392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7584096337) (lf 8043744303011894837332) (lf 7584096337) (lf 7584096337)) (node (lf 7449927759) (lf 7231799291609604079624) (lf 7449927759) (lf 7449927759)) (node (lf 3391851) (lf 13288128544) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 999907975236206624) (lf 286739)) (node (lf 1053936882281627786) (lf 7084369473998944649260) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12544308436063486623764) (lf 9150621005030519259220) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1657386792661942320) (lf 7453232278088559411208) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 94567664820362) (lf 1026920779927552054) (lf 122057199960106) (lf 94567664820362)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950553) (lf 1130494775062216712) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185305) (lf 7231817308207136849932) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256777044239291965446) (lf 1008922873824018516) (lf 15571075166) (lf 10256777044239291965446)) (node (lf 12953567408) (lf 131948912115770) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 96764875374624) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 9932374036) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 1026915279751708712) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8634103152771341254720) (lf 1663051) (lf 1663051)) (node (lf 136355549880548) (lf 138001998397510) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391821) (lf 104463939665946) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 3539325) (lf 7969786163542802956324) (lf 1597587)) (node (lf 95119232770189) (lf 1080958476085575724) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 8634103164865969160278) (lf 52232775720983) (lf 52232775720983)) (node (lf 958563) (lf 108860778528776) (lf 958563) (lf 958563))) (node (node (lf 1433735) (lf 131948912001035) (lf 15570698288) (lf 1433735)) (node (lf 12013838485) (lf 1008906378532159542) (lf 12013838485) (lf 12013838485)) (node (lf 120410684874907) (lf 1130493675819008012) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105565) (lf 1044925282898968588) (lf 2105565) (lf 2105565))) (node (node (lf 118757323341960) (lf 1080981567373705302) (lf 7453376426261984362564) (lf 118757323341960)) (node (lf 13624729795) (lf 1117012562409111610) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 1130511269615927332) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309863) (lf 15570468884) (lf 3309863) (lf 3309863))) (node (node (lf 24741763391493) (lf 128649974464552) (lf 24741763391493) (lf 24741763391493)) (node (lf 7315529741) (lf 981902372551442504) (lf 7315529741) (lf 7315529741)) (node (lf 9224444023324234301610) (lf 1130534361642156102) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 104463940059162) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 125351036780555) (lf 972867685371740196) (lf 13221666949)) (node (lf 7449468967) (lf 1026915279751938092) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 9150612001129799385178) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056371) (lf 8191237149027105013768) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 1053947875249963072) (lf 1071984266475061296) (lf 9731940489)) (node (lf 135802505322663) (lf 9150548930943806783542) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087639) (lf 1130500273425743892) (lf 6376087639) (lf 6376087639)) (node (lf 3187075) (lf 111060070252556) (lf 3187075) (lf 3187075))) (node (node (lf 2214813709) (lf 1035951066443415563) (lf 8781560015069509140550) (lf 2214813709)) (node (lf 125358554259650) (lf 954868679756546112) (lf 125358554259650) (lf 125358554259650)) (node (lf 61029808136231) (lf 16845717546) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326257) (lf 891795194289324054) (lf 3326257) (lf 3326257))) (node (node (lf 56628003282983) (lf 131948912115752) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989319) (lf 1080987063388209224) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 6124949611188743929864) (lf 15906726061) (lf 15906726061)) (node (lf 3490145) (lf 1071947978161569824) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9731907717) (lf 981879286095626284) (lf 127556100866086) (lf 9731907717)) (node (lf 62125695672361) (lf 9150548925446248644652) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882121) (lf 8855473108646722584676) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798679) (lf 81373255860236) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 125353386082376) (lf 13288210502) (lf 14161240211)) (node (lf 4362575917) (lf 954868679756480570) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1130525562327777302) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 8781559983183671934988) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 1080990361923141643) (lf 1071978764487606352) (lf 6375612447)) (node (lf 963883583311200390) (lf 9150539929242110165056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143297191) (lf 1130522265537675312) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506497) (lf 130851950936086) (lf 3506497) (lf 3506497))) (node (node (lf 26940786663433) (lf 1035947767908483112) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 8634040113371674230868) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 6125012661583527231496) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539307) (lf 14898937888) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 130849266335776) (lf 1106053)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 8265123247394833252438) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363561) (lf 1044926382142177288) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 647199) (lf 9060286522) (lf 7453376411968333201450) (lf 647199)) (node (lf 1080961229026328720) (lf 1008906378532044854) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909840411) (lf 1130512367248523272) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905708339416) (lf 738667307118886924) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12282224791) (lf 1053958868151468043) (lf 107764890861636) (lf 12282224791)) (node (lf 17181450416) (lf 1080980466318344250) (lf 17181450416) (lf 17181450416)) (node (lf 15504023779) (lf 138001863180320) (lf 15504023779) (lf 15504023779)) (node (lf 3490077) (lf 81369229426708) (lf 3490077) (lf 3490077))) (node (node (lf 3422904355) (lf 100060390408232) (lf 3422904355) (lf 3422904355)) (node (lf 129207314768067) (lf 9150620994035402981440) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 118760007442520) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539277) (lf 91269800181786) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 108862657576996) (lf 1409359877)) (node (lf 130304007577765) (lf 7896071249239915102252) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 8855473100950141190230) (lf 52232641372183) (lf 52232641372183)) (node (lf 974931) (lf 122054918258696) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 105562444988480) (lf 7305793455477668479024) (lf 1695919)) (node (lf 11946721428) (lf 1080963973643829302) (lf 11946721428) (lf 11946721428)) (node (lf 9224362949183415074970) (lf 16845471756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 210014640652382) (lf 6494019602851450667020) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6107160603) (lf 1008926172627337306) (lf 1044943978355015748) (lf 6107160603)) (node (lf 15235375299) (lf 1080987063388209210) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 1130534359360454692) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522857) (lf 882786896194338836) (lf 3522857) (lf 3522857))) (node (node (lf 11611185315) (lf 954868679756480552) (lf 11611185315) (lf 11611185315)) (node (lf 12249124497688330010636) (lf 1053959967663112264) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7584194667) (lf 1130534361910591562) (lf 7584194667) (lf 7584194667)) (node (lf 3440987) (lf 1044942876024799258) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 131948911853579) (lf 7305703377987562766374) (lf 188423)) (node (lf 16040468655) (lf 1116987273641525292) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571270) (lf 8855491117547673960538) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1126035161941164210) (lf 7969885227341442498568) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1204243) (lf 116557292929096) (lf 1556560) (lf 1204243)) (node (lf 1107989974220161174) (lf 9150566945342316298294) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105784551419033653416149022) (lf 1130488178931875862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3318163) (lf 15570403340) (lf 3318163) (lf 3318163))) (node (node (lf 4093861901) (lf 1117015861950873696) (lf 1071965570347958342) (lf 4093861901)) (node (lf 1026937276495052932) (lf 1026926274868215872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777123) (lf 1130514568553513002) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522871) (lf 6494019608349008805910) (lf 3522871) (lf 3522871))) (node (node (lf 88859811084653856798556166) (lf 1008922871206674472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 1080989262411497544) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999)) (node (lf 3424613) (lf 104465416192032) (lf 3424613) (lf 3424613)))) (node (node (node (lf 221195) (lf 1035922479140667403) (lf 891803991053746214) (lf 221195)) (node (lf 62126769446953) (lf 9150566939844758159404) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769417) (lf 9150666049822886068324) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 6493929530858903093260) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243039678052057092) (lf 126450682888203) (lf 130855172161606) (lf 1243039678052057092)) (node (lf 106115691372703) (lf 1026926274868150330) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 1130494776270176282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 1071933684510752780) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1117021358502264839) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 8486466149786613104704) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 2056382) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 7453367393773962166294) (lf 3162439) (lf 3162439))) (node (node (lf 1333091880732491784) (lf 1026943867054456872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698586323) (lf 8486484175180238897236) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317913796814) (lf 891787497707929608) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3375473) (lf 108864402407456) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7305658340891777351716) (lf 1597573)) (node (lf 90671650296583557193433100) (lf 94562832302124) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510330671253) (lf 8855419057754612645974) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314353) (lf 96766150443016) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1187975) (lf 119852807700491) (lf 8781623050071129653290) (lf 1187975)) (node (lf 3959873587) (lf 7822284278442500816950) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 1130525561388253192) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 958573) (lf 104463000141836) (lf 958573) (lf 958573))) (node (node (lf 7896026205551422750854) (lf 1117009263874179083) (lf 108864402489414) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 1026938369496236090) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 138003608223776) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 6494019607249497178132) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 1053942375476805672) (lf 15235063971) (lf 15235063971)) (node (lf 1053962173398212746) (lf 963886874261880904) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13355929156955920744490) (lf 138004682752110) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3342673) (lf 7305703371390492999706) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 9060286475) (lf 15570599972) (lf 9463472261)) (node (lf 1062944631225090188) (lf 8486367059599694495788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748167) (lf 9150666042126304673878) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 891817188951375880) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 963875882702389312) (lf 891809488611885104) (lf 2214731789)) (node (lf 1396146124410372118) (lf 8412670160794827784246) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15101305045) (lf 76973666336780) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652382) (lf 855780695619272716) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738740763) (lf 1053962168901124186) (lf 999906875724660804) (lf 50031738740763)) (node (lf 5704851525) (lf 1080989262411497530) (lf 5704851525) (lf 5704851525)) (node (lf 130307766132901) (lf 16845684774) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326251) (lf 1071938082557263892) (lf 3326251) (lf 3326251))) (node (node (lf 15369347237) (lf 1080969471201902632) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 1026940568519524424) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 130849736343632) (lf 7584194661) (lf 7584194661)) (node (lf 3162463) (lf 1071984264998666266) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 819749693805658123) (lf 107763280150566) (lf 1237127)) (node (lf 12819226791) (lf 8486457131592242069548) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061472918) (lf 8855464099248444571744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 909801896888844296) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 117656804573256) (lf 15973466222) (lf 10134659219)) (node (lf 32439015923739) (lf 8634103147273783115830) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245099727) (lf 1130496975025029142) (lf 122610245099727) (lf 122610245099727)) (node (lf 3514795) (lf 127556100653068) (lf 3514795) (lf 3514795))) (node (node (lf 4093812749) (lf 1035953265466703883) (lf 999910174259544138) (lf 4093812749)) (node (lf 56630687883331) (lf 1116998268757803072) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 11812118576) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 7231916392896497319958) (lf 3473723) (lf 3473723))) (node (node (lf 127005875364007) (lf 1117009263874179112) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845519) (lf 1117019159478976584) (lf 16040845519) (lf 16040845519)) (node (lf 7584211023) (lf 855765302187819016) (lf 7584211023) (lf 7584211023)) (node (lf 3359079) (lf 972874282441244704) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1269899) (lf 1116987273641295879) (lf 127554489548838) (lf 1269899)) (node (lf 91882494649641645491191824) (lf 8855446056262632734764) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136903762043093) (lf 9150666053121420951658) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577650871) (lf 7453160222693544607756) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220741) (lf 131950455947336) (lf 15570911306) (lf 1220741)) (node (lf 105565935485086) (lf 1116998268757737530) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401054597152) (lf 138001461231642) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277077) (lf 6125012668180596998164) (lf 3277077) (lf 3277077))) (node (node (lf 14966579351) (lf 819749693805658152) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 8412697187890150195264) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404901) (lf 2056272) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293511) (lf 891795194960723990) (lf 3293511) (lf 3293511))) (node (node (lf 90067113590792198824411146) (lf 1080989262411497512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 8486511196778003169364) (lf 14430134467) (lf 14430134467)) (node (lf 1080995317645164718) (lf 7305649318299359805448) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3482023) (lf 891820483057057824) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 1071964470836232224) (lf 548869)) (node (lf 783720904639398026) (lf 1080992560946429992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 8855464092651374805076) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 91268592222216) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 774698310208405636) (lf 100064618414134) (lf 1044931881982099498) (lf 774698310208405636)) (node (lf 132504104607919) (lf 9150620983040286703660) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930389) (lf 1130488177992351752) (lf 136904298930389) (lf 136904298930389)) (node (lf 1693419988264583256) (lf 6272586616372495335436) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47832446984211) (lf 136348770959432) (lf 122060286967896) (lf 47832446984211)) (node (lf 175926223011872) (lf 125351037042746) (lf 175926223011872) (lf 175926223011872)) (node (lf 140752589668572) (lf 137999715434528) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293463) (lf 693635711844433940) (lf 3293463) (lf 3293463))) (node (node (lf 6509830161) (lf 963864884028997672) (lf 6509830161) (lf 6509830161)) (node (lf 48933703852041) (lf 8634085138372831739968) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957033582820) (lf 16846274670) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195211) (lf 738675003700281370) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 3441021) (lf 8781415881189735350308) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 1026915279751823404) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573102740) (lf 8855446079352376918102) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153054011731804336) (lf 1044931879700398088) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1433739) (lf 126450682773515) (lf 11811815472) (lf 1433739)) (node (lf 1466515) (lf 954863182198407222) (lf 1466515) (lf 1466515)) (node (lf 122610245066955) (lf 1130488178260787212) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056429) (lf 1071933684510359564) (lf 2056429) (lf 2056429))) (node (node (lf 10067542152) (lf 1035945568885194763) (lf 15570813008) (lf 10067542152)) (node (lf 13624713411) (lf 1026940568519524410) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130500274499485732) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8781442893991406600212) (lf 3211559) (lf 3211559))) (node (node (lf 15235113123) (lf 119852807700520) (lf 15235113123) (lf 15235113123)) (node (lf 5436432397) (lf 1053958868151468104) (lf 5436432397) (lf 5436432397)) (node (lf 131407411765419) (lf 138001997496390) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490133) (lf 15570518042) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 119852807553035) (lf 8191246171619522560036) (lf 11074117765)) (node (lf 7449485359) (lf 963864884029227052) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631495) (lf 8486529214475047567450) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1026926274868150283) (lf 127555160637488) (lf 3288604689)) (node (lf 105015642841255) (lf 8412679167994082541622) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338135) (lf 1130534357749841932) (lf 6510338135) (lf 6510338135)) (node (lf 17248952513) (lf 12751831052) (lf 17248952513) (lf 17248952513))) (node (node (lf 119857170497674) (lf 1026943869403299936) (lf 1044957172494745668) (lf 119857170497674)) (node (lf 97926681115941660810297348) (lf 1080992560946430010) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1062975421309026468) (lf 1130525563401519142) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178801) (lf 747680004065984534) (lf 3178801) (lf 3178801))) (node (node (lf 30239321546787) (lf 125351037042728) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302214727) (lf 1026943867054456904) (lf 5302214727) (lf 5302214727)) (node (lf 892973) (lf 5534653800828964536328) (lf 892973) (lf 892973)) (node (lf 3408225) (lf 909818389160312864) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205138888510980100) (lf 94567328710700) (lf 122056931524646) (lf 9740205138888510980100)) (node (lf 35737416622121) (lf 8486466138791496826924) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426882133) (lf 8855491120846208843872) (lf 66526426882133) (lf 66526426882133)) (node (lf 974951) (lf 1044953869933281288) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 123154362794056) (lf 15570862148) (lf 12013723795)) (node (lf 4362575931) (lf 9150639002936354357302) (lf 4362575931) (lf 4362575931)) (node (lf 1008928926708908190) (lf 1130512368188047382) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227913) (lf 8781541968785162420236) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 999917870841004112) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 8486457142587358347328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 1130514568956166192) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408193) (lf 118757322850326) (lf 3408193) (lf 3408193))) (node (node (lf 8486322024707295297670) (lf 1117010363385823272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192777) (lf 8265105231896812109908) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 7305586267904576503816) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3441003) (lf 13556596768) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 1071965570347876384) (lf 548883)) (node (lf 1053937981793255562) (lf 819749695013699628) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102762974708232082422267924) (lf 8855491114249139077204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792527724592) (lf 747672310303211528) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 94567463469188) (lf 1080963975187660854) (lf 15570649130) (lf 94567463469188)) (node (lf 132504104607889) (lf 864791188308705334) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867454570708) (lf 1130496974085505032) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1153058410315186392) (lf 7305604284502109274124) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 84023517546408279781031942) (lf 1026937272333533268) (lf 130856782774366) (lf 84023517546408279781031942)) (node (lf 140750441922736) (lf 136347495497786) (lf 140750441922736) (lf 140750441922736)) (node (lf 6913040483) (lf 138000520839200) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 104463537012756) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 1080958476085461032) (lf 2617548835) (lf 2617548835)) (node (lf 6107521091) (lf 8855464081656258527296) (lf 6107521091) (lf 6107521091)) (node (lf 1925227) (lf 138002266832970) (lf 1925227) (lf 1925227)) (node (lf 3440973) (lf 882790193923620890) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597603) (lf 3359103) (lf 1044931881579446308) (lf 1597603)) (node (lf 130303739125925) (lf 1116987273641410604) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106488855) (lf 8855464093750886432854) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 111059801817096) (lf 958547) (lf 958547))) (node (node (lf 1695879) (lf 136347495383051) (lf 130853695766576) (lf 1695879)) (node (lf 1458340) (lf 1026920777310076982) (lf 1458340) (lf 1458340)) (node (lf 9224371956933029675210) (lf 1130494775330652172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1941725) (lf 91268860657676) (lf 1941725) (lf 1941725))) (node (node (lf 14496743560) (lf 1117010363385823243) (lf 891820483728162884) (lf 14496743560)) (node (lf 14161600707) (lf 1026943867054456890) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 1130512369127571492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408169) (lf 882809990501924884) (lf 3408169) (lf 3408169))) (node (node (lf 55528357437477) (lf 131948912001064) (lf 55528357437477) (lf 55528357437477)) (node (lf 7315431437) (lf 1008923970718318664) (lf 7315431437) (lf 7315431437)) (node (lf 9224435015574619766954) (lf 111058526797898) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3277145) (lf 127556100767770) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 126450682626059) (lf 93469628776486) (lf 13221798021)) (node (lf 11879702699) (lf 1035922479140896812) (lf 11879702699) (lf 11879702699)) (node (lf 122609976533143) (lf 8634112174264247173210) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 1044942874816839688) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1080969471201902603) (lf 13154893892) (lf 11879456909)) (node (lf 135802505322647) (lf 8412697182392592056374) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087631) (lf 138001461182484) (lf 6376087631) (lf 6376087631)) (node (lf 3195139) (lf 9395896332) (lf 3195139) (lf 3195139))) (node (node (lf 4093911067) (lf 1053965465221333003) (lf 972886377069412422) (lf 4093911067)) (node (lf 116561454579844) (lf 963875879145504832) (lf 116561454579844) (lf 116561454579844)) (node (lf 13208400242012121219142) (lf 138001461362730) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359031) (lf 82468741054486) (lf 3359031) (lf 3359031))) (node (node (lf 56628540153895) (lf 136347495497768) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 1117015860944044104) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 76974940848136) (lf 16175177957) (lf 16175177957)) (node (lf 3514795) (lf 792726996127137824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 1008900880973791243) (lf 7305793449980110340134) (lf 79174032212100)) (node (lf 35737416605713) (lf 8265123224305089069100) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332425) (lf 9150621013826612281444) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798647) (lf 855765302456254476) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 125351037042699) (lf 118760544075846) (lf 7748434236364146507923)) (node (lf 532541) (lf 963875879145439290) (lf 532541) (lf 532541)) (node (lf 53332690018385) (lf 138004279771158) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 972854491232206860) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 1117019159478976523) (lf 1044957173836922968) (lf 2080595991)) (node (lf 1035941177349128326) (lf 8043744292016778559552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 1130525564072607792) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522881) (lf 882809990636142614) (lf 3522881) (lf 3522881))) (node (node (lf 26940786647049) (lf 1053962166686400552) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 8855401042256591503444) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058063) (lf 84671522357256) (lf 132507192058063) (lf 132507192058063)) (node (lf 3285391) (lf 1900576) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 127557845057568) (lf 1138821)) (node (lf 59926672416811) (lf 8855256905078282829868) (lf 59926672416811) (lf 59926672416811)) (node (lf 117112149942421) (lf 8412697199984778100822) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 8781397851398063046664) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647215) (lf 9328721978) (lf 8781541985277836836906) (lf 647215)) (node (lf 1080969475564880016) (lf 1026920777309962294) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558297154224275530) (lf 1130514566271811592) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140754200363224) (lf 747674506507845644) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 14429708439) (lf 1080980467862077524) (lf 972885284402954308) (lf 14429708439)) (node (lf 1597507) (lf 1117009263874179130) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 138001997414432) (lf 15772459235) (lf 15772459235)) (node (lf 3522845) (lf 855774099086278676) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 954863182198259752) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173398212802) (lf 8855491103254022799424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13355938164705535475786) (lf 138003206357080) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3178833) (lf 7231871359099246788634) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 111061680865316) (lf 2483101701)) (node (lf 792728653582860428) (lf 8043645201829859950636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 9150621006130030886998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 15570370568) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 954868679756480523) (lf 882802289357127728) (lf 7600842271574581133446)) (node (lf 1343636) (lf 1116992771199664182) (lf 1343636) (lf 1343636)) (node (lf 9224371956382669815962) (lf 104463000838156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 25636552814) (lf 7453250294686092181516) (lf 25636552814) (lf 25636552814))) (node (node (lf 3959644179) (lf 1026940568519524363) (lf 8781541999571487998020) (lf 3959644179)) (node (lf 8338874188302428700867) (lf 1117015860944044090) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425509) (lf 1130496976098770982) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195179) (lf 891794095449096212) (lf 3195179) (lf 3195179))) (node (node (lf 125905692565667) (lf 963875879145439272) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495254455284219916) (lf 1080981565829988424) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 7315742821) (lf 122053643190352) (lf 7315742821) (lf 7315742821)) (node (lf 3473755) (lf 8781532969282489057306) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 136347495235591) (lf 7969786164642314584102) (lf 319495)) (node (lf 11745452199) (lf 7896161321232462676012) (lf 11745452199) (lf 11745452199)) (node (lf 8191327264458147414166) (lf 9150639022727563657306) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991349) (lf 8191246156226359771144) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 116553870278667) (lf 14497071192) (lf 1543675923)) (node (lf 1107986125593821334) (lf 8412724203990356328502) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025195735) (lf 137998775877654) (lf 123710025195735) (lf 123710025195735)) (node (lf 3350935) (lf 130851279847436) (lf 3350935) (lf 3350935))) (node (node (lf 2214764557) (lf 1117015860944044043) (lf 1044953874094030918) (lf 2214764557)) (node (lf 125358554259588) (lf 1035933474257174592) (lf 125358554259588) (lf 125358554259588)) (node (lf 128108608643271) (lf 138000118448170) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359035) (lf 8781415873493153955862) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952419553286) (lf 1026937269984591912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040714443) (lf 1117018059967332424) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929895) (lf 630578719991365640) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457381) (lf 882802288551657504) (lf 3457381) (lf 3457381)))) (node (node (node (lf 352267) (lf 1053936877918584839) (lf 8191246172719034187814) (lf 352267)) (node (lf 62126769446929) (lf 8412724198492798189612) (lf 62126769446929) (lf 62126769446929)) (node (lf 12691792317210438565960) (lf 8855491124144743727206) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16712130743) (lf 82472767504396) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220755) (lf 128651921014856) (lf 13556645962) (lf 1220755)) (node (lf 864796144030826654) (lf 1035933474257109050) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315920) (lf 1130496975293464602) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 8191327223218675843084) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 1117021359777448042) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 8634040102376557953088) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 16845946950) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 882787995705966614) (lf 3211591) (lf 3211591))) (node (node (lf 1400875) (lf 1053965465221333032) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 8855419056655101018196) (lf 14295916739) (lf 14295916739)) (node (lf 1080995317913796782) (lf 74772159660040) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3408241) (lf 12751339552) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 7969741127546529169444) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 954857684640153644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990910679573217476) (lf 9150566962934502342742) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153054011731837160) (lf 7231916385199915925512) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1302673) (lf 123151745236999) (lf 1044957170749915178) (lf 1302673)) (node (lf 3691405347) (lf 7896071254737473241142) (lf 3691405347) (lf 3691405347)) (node (lf 12765570287405265141786) (lf 138004279656456) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 958525) (lf 882782497342226444) (lf 958525) (lf 958525))) (node (node (lf 10134659209) (lf 981902375571374166) (lf 972886383914582086) (lf 10134659209)) (node (lf 5570617411) (lf 1035945568885194810) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 16846225440) (lf 15504007363) (lf 15504007363)) (node (lf 3326241) (lf 8781415872393642328084) (lf 3326241) (lf 3326241))) (node (node (lf 11476983971) (lf 1080963973643681832) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173196812426) (lf 981901273039798344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13355938164155175485482) (lf 138001863278660) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375445) (lf 12751945754) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 3892641803) (lf 130852890460196) (lf 10000343173)) (node (lf 1062946280693858444) (lf 8633941012189639344172) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881991) (lf 8412724223781565628506) (lf 122610110881991) (lf 122610110881991)) (node (lf 13651122103079349665842) (lf 104462732099592) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957261) (lf 981890277923356683) (lf 7969885249331675054128) (lf 5435957261)) (node (lf 1396180759362289702) (lf 8634031089679745056822) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123160135155924) (lf 137998105182220) (lf 123160135155924) (lf 123160135155924)) (node (lf 17249018097) (lf 7305703363693911605260) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590957989897410068490) (lf 1080983764853276683) (lf 127556502814788) (lf 85232590957989897410068490)) (node (lf 6778593349) (lf 1117018059967332410) (lf 6778593349) (lf 6778593349)) (node (lf 128108474179749) (lf 138001461329958) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 1071984264596013076) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565637) (lf 1116998268757737512) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1035947767908483144) (lf 5436465227) (lf 5436465227)) (node (lf 925805) (lf 138004682096720) (lf 925805) (lf 925805)) (node (lf 3244383) (lf 765703198936973344) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1368199) (lf 94561892663307) (lf 108862791794726) (lf 1368199)) (node (lf 16040452263) (lf 8634031084182186917932) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 9150612004428334268512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 972852292208951304) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 117657073008712) (lf 108864805060676) (lf 10403094675)) (node (lf 1414163272303001642) (lf 8855464076158700388406) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610245099679) (lf 1130500273559961622) (lf 122610245099679) (lf 122610245099679)) (node (lf 3547567) (lf 7305793435686459179020) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888104259596) (lf 1053967664244621323) (lf 1071967769371213898) (lf 1279039888104259596)) (node (lf 98530627489893313900199942) (lf 7896161332227578953792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 16845766704) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506491) (lf 7305703369191469744150) (lf 3506491) (lf 3506491))) (node (node (lf 819750800901554310) (lf 981902372551442472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998051014) (lf 1080992560946430024) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210991) (lf 5682272789415183171592) (lf 7584210991) (lf 7584210991)) (node (lf 3424615) (lf 1071953475719790624) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1400971) (lf 1116987273641295883) (lf 96768432144426) (lf 1400971)) (node (lf 91882494649641645491159056) (lf 9150593961442522431532) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14564384981) (lf 137998776573974) (lf 14564384981) (lf 14564384981)) (node (lf 1117028512710705334) (lf 675616915288408076) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295408773) (lf 131950724382792) (lf 14496235600) (lf 14295408773)) (node (lf 864796144030826654) (lf 116553870278714) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212121) (lf 1130512368456482842) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162391) (lf 84672327663636) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 94561892663336) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 8634058116775067467840) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835916005) (lf 16846094424) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342663) (lf 8781541974282720559126) (lf 3342663) (lf 3342663))) (node (node (lf 90068884478223274941366282) (lf 1117018059967332392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 8634085149367948017748) (lf 14430134419) (lf 14430134419)) (node (lf 1076488969238724782) (lf 738665111048454152) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3506545) (lf 107757508788256) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p37944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59c685816902d633dc0a48cdca5a307fc04c926d0e6d4b3e34d86991aaa47bc6a9527580fe096434c820b041e08440c69274a59b064c2a681d8a5974a1492852c9901a1ca2963c71b258b203437352b580ae07b495a52c380aa0264943810ea58320c43ab52bf81660c0295ec69b25771a6495cc08107394ade0b5816f19e54ad601a8064a49b350c2a68da2a347493413d48038c7e1a8c8d18802a5671ae4958c6a3234620ba957d1890fa14ab66d3929b1b714a7602380868e4f01dc02b8193253a07fc39392ab903e1cda942d2850e514a6e1ec929aa3d3350c64b929d018647a2954c04901154a0603d803d010d2d0634c85d916811b5e1e583cf1b451b563bf80990dae1be2366c7250e5a1b3436a86e30efa4a02953c6f30131323e64c82470d3649fc67b8d531aae323c1e7860518a22d0c09e86d181321bbc37986cd0da21b8c3bc9281a50201a2952c09906c21bcc951c80d0ef14a86116820aa53f01dc123869b0d324a7c1e2860518ee31445a181f904f61d1c36686ef0e4a026494e813d19e94a7e34d8d451b4e4a741e7872d0daa1df41b08365063a10a46d883d509d54a760c981d4a5371a6c94b529980ae1a640e99251031a352c12c820ea52f113c27552958d361a641e583cf1ace47bc6b252738b2a0c7424a8392829301f40a45235a3de36a2696d23524e649546968d4ca527035406d926319ed34b66c3825d0d4a01dc6af831505f20bf415c82cb02ce05fc0bb8d2ca523036c369528f80ca000c0845277808246e213ec27d013148d612e8d870d4a48d40b3817f02f605dc18a82f9057249da946d28701311b4e3698098a5172034381527780f649dc93f8d2d1abd4a2621a8ce09a5b091c6708d1119f6015406d80c7021234b4943c703250b203437946d38da61bd291ac25d0e971a9491a427d8dee09f436a874aa50705bc0b88ceca503001c1b0527f80ea01dc67b4c998196030c64c4cf999f205bc66f527d903a1bfa93dc0652497026492586e2a4f310d40874d2d99c2360402a83d10131322e6968c8b06f234ba93bc699033e083a369c6d30e0a042293ac24500ae026492786f306061b4417c87290572074a13cc27923ce074a939c6a70d3208ec11f807f04b249c60cc820ea4df20743ba526d903e1bc291bc6a5246d49ae9258718828b01f40a252698d4a0be418082530629499e326864100ba017c16b9242a4cb027c148526382ee48ca930c10900ca497e37f881d0dc51bee40f86faa4ab1a6403f9254a4bb1b54396525b9066496641287e4a4af1cb404c86d50ded052634d8148a4ab0964105525380fa0522928c19303a505260728148a49f09e4926c0990e8e492e40e86eea493011404352478d361a641e683c9248b36b48f78db4a48702ac0568300a483027c0508300a47f017c12e923d832e077a91dc05f04ba065c0f05239906e1fee30486db8db61fea91bc0a101a248d618a82fca317197c35b918b0d0548ce34d918d80fa052217dc65f23190be617d80b105f148c634c82610bfe47f605982fc8eab11d41f391fc8dbf1b7c3aa522f88fa1a4a916c1a10346195236ec6dd103148ae3b28306a453046416b52278cc21a0a912c65f0d711b6640986d90ed20c12336c66d06b610da911c2a30561488633b8692a43f19dc907521d8f9a1b743b68306a4171afc905521b833600c2370c6e10ec9486633586b8a42f1d943a7c8310e9d48563d088250f8d484e08082b0a42319d4242920f8d861a4a403c8070c7d1e8e40a87a2a41b1ee43e7875e8f6320c43d8520b8b021a3a904c79f0f5320c43d45207851e0a1c05b46118c221ac2902c259040d480e24386c10d1d480635a860723ff20bc41887f4a3fb1a0c27b91fb902620543e451f98cd60afa8fbc65b08ca0fb420551f5803200b41a751f3809a0d5a8f8c07f0332096410451af865a46ba8f7c08107a60cb41d051ed8d821a5a8f5c6c10d8a16328f4c27b23cf1c9440e8746a3cb027c05184e6a3c70dec72c51e180c20dbc33c836ca3bf1dec8eec7ef0e09476e03083d323b30dbc8ebc5570ac219528eac0a9015e00c28e9c6590a62474635187d5102a209a0cdc19b033a195222bc67908ae01841e9836ea39f01841e9836ca39b187c314825523970f7405b51c981c610128e3c6430c9e11628e2c6c30d2d470e3398694a3830ca419591bf855a19523dec81d0f7946f62c685870ce61a4c3528654a377016c068806ea373016c03751b78eea46d640e8796a36703dc0da8030a36309542fe51af81020f4c1cc445d88ba191422b51ad8d4a1aa428551ab992e125464e44e580c20c941b744e189ca02cc27051a987fa0ffc32991a5055d469e3518305104620943b351a5838206e401851a3906220828d0c25b0415467e0cf8206a33b195c342852d233720443e9c8250fa5466610f91978d461d043fe8828a32b194c322817502ee0b528c9c4cf093e0f2c35a5191872212728c7c6570cbe15ec2ea918d8d0a1adc8c5c80f231320c441751878d821234349414381da050a343c6570cca1a1a8c2c2ef05d62bea8c1c3f707f200c28c0c5c104e2183a8bfc29d22fb0b9c16f517b833e095c0f3517989860fc424b5177a2ee11ac2368b52a2ef2d3c23a8b70958b45dc5548475158945de235846d155945d65bd8b8908d22d728b9c2710b82087a341c6570d05) (ReplayFast.packedGroup 6 0x5ec13d91b5264e4c5493f816700a60264379880d0e06338498d84351b01333e8da8cef19b24c9c13d931524fe059c0298d4f1b3a344c125814b029a02646678cb90de24be4653881f1a56084436787371a0d322e993827b262a49fc0fe8201032234d4699859519154c6e029810aa5c7006c0f052df886a33a296ec59507254a5604f80a501114a3e379880d0ef20c5c017805306f24a3c1b051b599de0f3c6c34cef8166029434d869919de0f1c1e0839d1b61370627991b499df4c9c67d80b30d3202c42ff854b04f649840b38d9b1b7605ec0bf837d19de370406d9294a5ab4b143cc529580a610d408591df06c9495e34c9328a46b4af46d146d180a61b428f3d1ef1b6535c621a92c29a0f09ec98a8d4f264e49fc05980a500a61a6c34c80370322004c0ff83170b2a4b7a66cc27b01661a640588cd90bf6201266cc6a50d4e336431246d78dae36b41e38db499e34a546cc4ce5a62a353a66dc6ef0131336613d92611b0520166968d7484f720140bd827b1a7d1bfe6b8855d1ac909ee66c80b301621a6413d85ff0a9620140bd931b0dfe059c02992e31a264b746cc80750182339463f81ed19b5339634d869907920f346c791ef1b19336613d880502f633641228cdb9ac6479c6cd4cd9900a05ec69f427b900a05ec13d8cd79b3a093469f427b900a05ec6ce880502f64c6c13d8d9899ab48d46d9427b99aa20140bd8cd919ae336c69f80b119ca09ec0f681eb1a4d33960bd92dc84f70f440b3805300ea0264377881d0e8e05ec63f80b1014a1a646a78d63041608442ed827a99b720140bd932719f9335e402817b264e335c67e4cd999920f4466a816700a601d404c86ef103a1b8c66b8cd91a124cd46834cd999ae20140bd80b11a9e4c740a68cb899af0f4466a816700a601d404c86f1103e1e1c39b880502f602cc052869b0d320e7403a83d10d361a6469f92dd1902363c24a8595165207fc1c982db05ba1acc99b4cd5900a05ec0608d12900b1bfc9938cd5263633b405280b30d361a64058880519ba083c01783a119d2125466d819919b207ac35486a519ae33ac28384f313d131fe92b81d4900b1bfc98d8ced25aa336c402932719aa01d40b380b30162014c34c824918fe33c42ff854b19ca075439687c30dee4cca672c1ed19be479c6774c7f8dfe336c124931b19da4b54402932719aa01d463f816700a61a6c34c8ce519d212542ca8b290d660b6c16e8cd701820264378881f0e6e1e1c0ff8393266f171c1908323100533969938cd500ea059c05980a500a61a6c34c91ef0742339c18b83270a9a33941bc83610ef2203437993338132030466b531b8dfe05fc94ac17d19c5479e05980b10d324c6a402c0b1014a1a640c68193041e33720ebc1d723ce09fa37fc6ff1a211cae0bf8d128e0f2094402863e8dff4cc469e86a50e0e0ae417c831502fe03049938167016602ac0298cfb1b0201d406d872b1a5200dc0c793350dc6207436586ff0026042c18b8429086a0db46bb472ba64e4c4c67d4707a64e33ec0b387070182014c03a930f0dfe1c140a6881d0fde1b8c37a872b266a4ccc94a533580a607ac01b8064a66732d497c8d28a497492c03552dd8162029434c818d03264b72998d32719fa027c052932f829605346678cb9008a0222383c0c103da0914383532d8a9617fa94ac167016602c434c8d270326092404c81d9252a152c2ff8d72a657090c6b14dc3816602c434c83c7079636a46e193298ada17fa645c0b3014a014c031869b0d3234c48f783a11a5e0c5c193843519160d7a947c54b03c14a1627983e8a4c302cc05886990abe17fa383c0530e0e1f0c39681d3001a0014930470780a61bac383928ea48f0f449234d21a50a075a68fcd1f0c2e3482683cd0b2622341a993c13319914c96279926b813249ac0c55323873a363a96ac69b0d320f241e68ce923de339a938c25325a949b6009809924da1b3a39dc7c30e75349e34c8d271a9601fc938532184aa17fa988c19926214c7e3b1877ea63b01ec34c822b04154c6e30b85faa6331bc404c51b581320fa48da86eea62f095430f531580fe4bca989c14d25f232d2988c69900fe08a4106530f81b60422986c3f10986126291ec05f24794c2e12982fca6134bac983c1f10e66205a975c65725d54c162f786a50d4e187a981c2ed04d60c22980c2e706094bfe127820ea5e71a6497952fd90661d664128758a5f7097417e52f980f6033c119929ca5ef204c3b452f583560ad2979c19f04ae083a978c25103bd4bbe34292ed8d46204441288228e671ff439946dd8dba1e9a91ec251247947ee8fd84f8a5d7197c34252e990661ece41287b2999319346648d74a5cf09d4182522ba5161ce23abd2810eae20c49154813902a204a972c6f701314b8e67e814919c54b8607882b08f4320943d04cc98562332467d52df8742363a96ec20f1a9d1b8618286e10ead4b6e30085f6a5b319a426386b8a5af4af46c752d582ee0c02949c18d041905260ba8148a5030a74170482f906220bc9125237813e48da8d5d1ab190d49e606d92c2a493090c1228d3699e701546ac8d53252605cc93c4ccb819a4a02664c0df24c5329e04f80a52491328e6658cc91946052c6534cc982ae05346644ccb999633cc0a88caa84fb1a642fb85ff0c020ef413e52b7a56e33540b48cd6a5a7)) (q (ReplayFast.packedGroup 6 0xf3c5a091b786ca46dc1f44397879e0d6434d86990de620343bc835f06ca0c5c1cb924c96870df41ac81391a62361c1e786410c9215ec34d85e30402139c27684eb085201d4029831d06be1dd43bc881d101a1e5c37983e916864a7e09e8099049a34f25a1c6010bb62d0a6ceca030bc2281a09cc5e307b235dc09c8d7c99b308040298d671a8649340f6929e99631bcc40687790dde20743cb837d00a61a6c18e91b506be15342148d3909c218146ce41398bc60f546bc813b0bc60f746c3813906fa1a642ca8b0a8273178c1ee813919624c546968d4e9963178c1ee86a50d4e04e4312837d1b0e0f541ec83bd016a02a409986490c821a642bd8c8f041608441c7813d168632be2a68cbf1a712d0e5a08b42871f32ac03a8053071e359c6a181ed0c0a468a655c247049a34e2647c05300c6352c69b81ed0a9a323a09cccd10bc60f746c383d507b20ef405a80a900ea080402986490c8215ec6578cb1074e04e43688d37049a336496986d4827304e40b48caa99631a646aa924d1b1e082c5a082fd05162d0a657c13d26220e9c09c86d11a9904e62f183dd1b0e0f541de8cb1027232ba988c5e307ba361c1ea83bd1aaa350c09cc24d02714b3e02f8251016d34c632486410d3234c2963c6a50d4e1a641e28d071a6b097c69a85faa4af097c92b52a9a58e062a6d5c69904be495c2ff855f1b554a86128869924ae17ec30b8daaa4e7014c2a58c7f03da1bfa6ddc6990bf6185c6dd526186fa36c26cec4ed07d134d62ff855f0c511f963f288251a6720cc35a4d3184aa17ec2ff86170aed0e76040839c8e43020434d8699073b0f541ce438f80ea014c04c86f3101a1de4100869b063a0e3c69c8721016a13ac214835f06fa3512390c07f0dde207439086990416083c108818d0332348c01b81ef03610e3e18e807f00a60264379880d0ef2080434d86990a9a46d41b3842909d602d41078d6b031a367209cc07f00ea014c04c85e304021a6412793110da2083c0c681391a5e0e3c6d14d2f8d521a6c35283d909d6139c656c43f0a150e3e378881f0d9e01d40298d2f006e0e3a09cc07500a60264378881f0d9e32b401b8cef1a860c7409c4cef80a615340f58c7e995b1bc440f86cf00ea014c6988cad063a00cc09c4cd98a9a46d46ab4cc7863a331c1be8dbe998f01fc10080530d361a641af8069085200cc01b84eb198e34d405a92a0999f1a94353869904b617ec2ff855d0c5132fe35286a70d32181431285e1168d1b46127931c8bc7178c6c0438f871e04e609c80128bc709ec66c924700ea05c42f18d331b0e092c02980990de620343bc86d11af92c8605182968da31a6434d91ef1aee014c1be80810d361a64266835f062e0e7a2f1c6990d3634cc8f78cd9248e05c403a82010c82192c6c386d1262a333c6a7825d060232fc15c82cb19ba117c06d8435258604ec2f18b208da333646c38d330102491c0b880750d361a646a69261016a090412c824f074233bc69f8d63064e153406181ed0da23622930cd4d1a661a6c34c808124c1499e29381c2997f030c05d80c51aae35ac98e8cbea4c3083c017839ea48b05a468e51b5877e014c18e91b4a3cf014c8dac37d06c1370e92887250d9a334e40e854b0e8e334c2fb4cd999b236026d9c21125511cae39580988da30de43684d9d83da31fa66cc69b0d32336495c8d33892a35e2678d267240d336624a83d71af1334e300827e997701fc34c825b041e00bc34d83d707411cae37992c500d11c1692b8da68403080413dc0c11a210806664872b04f64c541008cf11b0e092c6a6420199e209ec3828cd3197605ec6c3932704f64c5493f816700a60264378881f0f0e080434d869919b234cc8f78d9d001e036c96e8ce89b3b34cc66c86990d3647bc993827b262a49fc0b3805301321bcc40687030de2207c3c3820119c24c6c2148d9d25ba35e26cec0b301560c5c1b64d338e0a35da66cc27b19a34c546a64cbb813e02949978d12994f1be404c4c8b99ca092c6c692571b390806100872b8e5605fc9984201a64e09ec98a927f0e0a334c0b38053199e33c46c3824b01321bc440f87370d361a6409d8c8b040236a2645c13b264e09ec98a927f19b21c14669816700a6333c6998cf11b0e092c04c86f3101a1c0c3bc86f1103e1cdc34d8699092a36cc8f78d1919d2052c0a68cd119764be46538211191536ce09c816719ce133498d4d338e0a05ec6774cd3816602c434d869919a6491c6d48dc323cd334e92b8da90786369a100cd1d23de052c0a68db319a633142ca8ca704220802683c69b0d324912678c70504f602cc058926124ae36aa677c69b0d3236346cc91ef092a363a667d2cf092a3562382ccc90d364ca43828cf11a66036c581837d19d51c1667891b519de04e4667817f0e0a341a6a8cd4f04963672382c27b262a059c05980a500a61a6c34c8d87049633746ac8435092a4c6c6aa870507421fbc18b83270ef60d7c1bc8d5099e346d4677932704f64c5493f816700a604140bd8cf11a9e367412580990de2207c3c3933324e6363a999d32704f64c5493f91b502ce014c6778d9d1a9e092c04c80b3016202ac052869b0d324a3e1d0928f064e3622994c13b026e34ce667817f19de333c6c3817b06b209ec98a869b0c821a64325845f1a0e092c66e8d59086a178c60d4d07999e) (q (ReplayFast.packedGroup 6 0x34f41ee8d81027a0f5c03a86d7049235e41d38d4d0da232d236bc37d0402094c18082b900a6026437786f3103a20343cb87790e521b5c8f3801103b11b5e2ea82530d32152c2fb8d1f0c024a1209ec13d1b250e5e34d83bd0d324ae436b431b877a1a6c34c8d3123de36e41e48db0827b0c6c1cb83bd07820f141df813d1a0d0e5e69f831b026a01d410080530d361d3427584e7027a10a42768cd71b0e1dfc34d86490c821a641ac837d072e15342bd8775189e20743bbc5d90f2e0fa23a6c13500ea0f641ee83d51b1a361c6c7854d063a46d465685e38eee207c3c3439780a60df43a6431b826a01d4029869b0d320e5c4d58cd51b3234fc6c6817100c247bc6c785e319ae361c04c86ef0de21bcc40e881f101a1b8c3c38703195a0c5c007831b070e0db46cb8429088a042c67145e38d3209542f185fa99ab1a6c34c83c3077e3352687c05301321bbc40e86e300d2001463f4cb1851a02da4d5c397026a01d4029869b0d320ef46cc8c811b1a05c48f783db1b1e335c6c380990de2207c38587370f0e32b4007801106420c8c09f82eb1356353c16e859503fe1acc2e38802995b4b746a789ab874e1b4465c431b8d321a6c8f78d8f00a60c5c003831b00d236240f58d9b1a5614fc0278350872f04d403a80530d361924320869906b20f041be83971a62335c2bd8d991a7e361c0b8854d0132313c37786f30bb2207440687970ef20fa4263874d86b20d7c1b28317063a4c449268db4872f0df41e08359026a01d4029869b0c92190434c8d991a7e05c41cb8d8719ae15ec2a68099189e1bbc37985d9103a20343cb877907d2131c1b24397816a0f0403a80530d320f5c6c78397236a152c2fb85e38c2e366a1cbc779101a1bcc04c83a7049232e43688d4e8273014c3a6413584f60e5c09a869b0bc6080409c84e709d61aa43528cad1b4d1d2e13082010e950e5e09a8139072e36ac6c383c5196234b46b18247135532c609c85e30d36080427584e7026a0e5c6d58d87078a4c5421480750d521a941288cb106020ae416592b719cf142c21f8d5319ce092c93c4cb1827204d41cb8dab1b0e0f1464589aa872f04d434d85e3040204e427384eb0d521a941cb8d87078a32c46578cad197f1a9435386250c92190434c8d411aca15ec0f686051b3932c666b89aa995f1a6c27384eb0d52193432086a504a60c04285844105ad26ae09a85e30d36080409c84eb085201d4029877f9b1a4a6c67180db02de1bfe04c928702150e5e09a81390bc61a943538699027a0e5c12085fb0bfe18a42ae86ff048a35021cbc5e3027204f409a869b0d32075c6c6839723de0efc6c741d78402014c35286a70d32098417e83010bf617fc18182b90c0218a42a5855d0dfe35040f681d6872f04d42f1869b040204e4275807500a634fc6c68d6303da4a6c21f8ce31b2e05bc1c3924a827b1a6c10084e709d61aa43528cad1a6104d609c8135072e04f437c8d2d1b251d36033800706bd1be635286a70d3234d209ec397026a0d6409c85e300ea014c32486410df2361c2bd83cf253e32ac3bc880d0de602640b4813d1a1e34242a681ed13551be61cb8135027232bc3bf83c70df24af493046f9827204d41cb8caf0efe0f1c2f1869b040213ac21486990df2029c13093228df332bc10080530d3217ec2ff86010a96364c6a28d6b0df20bf40f6836306061d32657cd45048a35aa3bfc397026a178c34d8201027213ac21480530d32364c13082fd0bf617fc18186010a961be46a28d6b06ce07b43a6c77f04fe1d8c3a646f9862e0c749888db0872f04d434d85e3040204e427384ed09d610a403a805307820df41cb93151682361c6968d4f1ac6092c30283e90f321e7440687630ef21be41b28099027a32fa5a0c25f236d0e5e1be83c1026a1a6c2f182010272139c27684eb085201d40298d9f1b0e32ac5a0813d013232c41cb4b418c820d64324857b195e2d026cfc37d0782014c8db824104c2096c6a78d3f1ac6064c0f68d9f06be0c5c18e93111b1d367e34c87750efa20743e187970e5a0fa40ea86010a9617d209ac3590d36178c100813909ce13ac03a8053026a4af412892d31b76361c36b931d04964adc04c8d9f1b614ade0998169256e344c994c2cb0601367e18e825100be10a402986a90d4a1bcc406877906be0d9c1bc854b03c2006c017850b1b3e11ec1a7531da62a355a6ddc2511b754b4e09a825104021a6c2f1813909ce4af498a84ed09d610a403a805307820df48db8d8725a6363c6aa83010496346415c82cb02d249e467452d380a604e42f1869b040213ac21484e709da04d4128837d236e361c1e080750d320c741af87750ef2207440687970de60fa41c885df013204f458551b787821a642fd85ff0c022d0e2a591b6826b0d6409c8d311b0e0f3c03a8b4325a6014c2f1929f0ef22034379813501314a7e1e783590d360804275842900a64a7c18b831d262249349308364a6231a6c34c83a181020e82969c24d1a894a7e1e7869b040213ac214805306ce15346a24b4386b204e46988d87079e1a6c2f1820109d610a403a805306fa2d0c1cb929f0a9a4b4c125809902d2342294fc0530272178c34d820109d610a427384ed06b234c46c3837d16860e5c1e786410c9215ec03a929f16814b4e1ac869b0d3249342a68081074234dc01792fe9683) (ReplayFast.packedGroup 6 0xc86672828186fa0d6409e813502661a6c32486410d4a1a9c34c82810c4a15ec1c7832102e2361c38286051ac634e46b786cb0a9a0f54627859519b11c1634d869918aa178462846cb816a014c69c8d270e5615340f586cc864304f4140838f016a01d4100805301320c84379880d0e521b2c1808d8705724b3469e46cb827a0a041c7837d1ac634fc03a81ed1a1e15346c3438f9956361a190c13d0d3202d4054813306fa0a04365820b041e0844017835900ea014c04c86ef0de6207440686e30ef20c8438283df071e35246da81ed198d1c1634d8699073d1b2e1ac86410c9215ec35286a70c4a323c6ad43219a72349c6b9818f19dd0a0605a837d027a0804029869907ba0a040498171195e351c6b782fd060207b418182b90642370c6ac4321816a02a434c820f04160634108827885030f7405a813d00ea0804029832106020ae41408d471ade07b4122809925961dda140c13d050207dc36592490dcf092469c46cb8502080405a832105fa0c0c1eb813d1abe35e413ec07500a60264379880d0ef21bc440f87870dde20743cb837d026a1a6418e91b507260d7c2a584290bee09f430081f907d213b43594281816a080419082fd06060f5c054837d027a01d402986990e0a083c105818d033208443bb86cb048a350c691803703de01a437186e7103a20343ba8749236a0a042a592da8d9702d409e807500a634e46b38d27063a00dc0f580690dc620743ba86cb06be004c21a842b01b2337c6b6812119991dde34c80b501520df410082fd06061c14105821107ae014c04c86f3101a1de4394872b04fa493c2a581ed236a350a395c201016a0c0415c80a91a72349c0f592988e0b014c34c8d4b1a6e09140f680991a1e334c3774321816a02a41be813d00ea014c34c83211a9e083c0cc8d3f1ac634ac12281ed006e1caa190c3d7014602d4054813d00ea014c34c932b01320c6c2a585f70c0234fc6c78d63074e0e8c0f691a3197236cc6c4413d827a094419083bd0eee24d43828d87079621b249ac777077a0f1c436d2bd1b611dde1de83c1078a0efc683925724691b5e1ed8da686430c846be432387ba36e2190c13d04a2080495b8323027a094498a807504021aa434d86a506420c0415c82cb0eee21b46d58d870dae13ac273842919cd1b5e03a80531ab21b5c125928c90db1ddc190813d0402094418082cb05720bf41919315026a1aa434d86a50d32130466885071b0e495c2fd8d1719e213cc49a4777827a0804191813500ea014c34d869906fa32b4436893d1b0e360412584e7013213b4377881d0eee2f0249ecb411b0121b61908cad06b204f4100825106020b2c15c82fd06464c5409a86a90d36190435286990c961304668850708be361c35985fb19e20a2c49e81f910d90c8610089ab064236646978d8c864301d40298323027a09444d58c8b01321bc440f8787262a04d434d8699196a32046a78d871b1a47bc1908d8e996b0c8c950813c93570c8c09e9315026a01d402989ab19c2354404c86f1103e1e1c6a78d87196a4b5a670c13d1b322d061be820100a61a6c27584e7085213b45a049ab864604f4128931500be04d403a80530d361a644d58d5101321bc440f87871a9e361c65a8d8f01024a3a4d5c37d064604f41289315026a01d402986990bf6180468984c113563702191c13d04a24c541008d7506024adc15c82cb06460e946688d868daf014c36b4cd180ea014c6a6824b01321bcc4068703261e33821d2c3db1aed0c8e6ba813d0402094418082cb05720bf418192b7262a04d403a80530d360df41d28d87064636041ea8cad0496026437786f10de6207440f880d0e321e1c3bc8703021e10a427084ed196a062c68c4cb5863a4b72087c35f001e0c740878ce8995b334409e432386fa0d6409a807500a6190432584c10646117c12580990de620343bc92890d361a6465a43a587ba36043258d75027a08041288301059619041ac83dd08be1a943548507256e4c5409a807500a61a6c34c8323074a026435981fb194b31042638c1a8d671a6c59284c716310e961eb8d75027a0804128830105964adc02986f3101a1c0c1d28ce901b610d408543a58de620343bc837d1aea04f4100825106020b2c17e80a30152017c0298699063a46d41af854b086a0e9c2fb92e3194a022e145808a8647192c320835908be1a9435485070d36342c66e84f3086a3052190c595195a2ca4190832305ba0b6c35983a5100532d660d85e106c932be0b88d9893571aa435284f30a0e1a6c34c8b25188207ec6a746d7a61e33b218dc6f3101a1de48da8d8e827b08043268641027a094c18082d70dae0ef44d58caf1a624a6c18d4caf9b0e491c1e792ac93570ef41e08caf19a91d362ca8d4c8daf35f436b813d04a6080417e81350d521a6c3528699195e141c3a68d091a8e13cc620893519e217ec62185d91b0d1d363a6825304020bf409a869b0c821a9434c89ab1b0e17ec30b8cf10d22250c3bfc65705f51b5e6be82010efe1b5c0b4874d1a5e345a36bc77f027a1b5c6c38d3d040226ac6978d7693573444100825305fa0c0c6c0807500a60934992477f8efe05a4688477f8dae361c69e8201027a094c18082b900ea014c126854d0efe07ac68893131a511b5e36b8d7c8eff348404c46d787ba1d341ed86d71aed1d360b892448daf)))) (q (q (ReplayFast.packedGroup 6 0x1a642d845a98d3216a20a1c07d0285050603e8140828f01f40a344b78d3612da1b8c06106e10dce030837286db01841b646cb8ce6482a359c32d239d164e02091ba874b017c8bd4397801a32821c7c00d19390c8e0068c9a8643003464b431f801a325218dc00d19210bee0068c8c85bb003464242db801a321a13ec523006109e63fe8740831b030c95a41498cea1a3a01ec03d019a46e209ec5cd0475022e356830e80df35d4326864100de052409e406f9aea0b6c920924304a60c0404580a504f2006c368806f04f9022e16d808b1aea080401e9243248201ba045c08b199235d412982db060205fc0bd86a90d36190435286990c9609ec0c68ca30636049422c8505194906360c68d7481170b6c10082dd05f600f46ba8253060202cc05282f924821a6404585fa85f71d346c342dd99f60b6c3548d7505ba094c180817b040205fc05982f90d4a1a646a685951b0e17ec283828b0c82192c651831b05f6049422c431b9a3a053466242fb8d361acc0fc8a6f098e299216ecd7504a60636180817f03190b6e10086410c9a0b5c3268281823e0ac213fc7630f1109ee0068c8904f6332213ec00d190e322413dc14d190509e634c92fe8403003464941fd832e070a0fdc00d193d075e03f91a081331bd404c41d38042006c037418d892a360209fc7ef0df904f616b9270801b00346644135a4de1b8a087c05300f21b548da400d84f6003409e874b027d0036087800d0d361a646df83cb072e47bc6d8410f827a04d4087813f03ae361c696838f031a074c02980630d3619243208699134e27bc2f081f90b2a17644f691e923de15ea0c6c13f021e00346ab82590319075e09f810f001a04f410082610602075c12181fb057201d46a282cb0df233ac36b832301b605bc6b841fb821e075c1218201027e098418082b905fa0c0c006807500a61a640f692510e5a1c943e1881d0dee1d1c04c827f02e2180419185fa83af04fc130810f001a0636100830105720bf418180530d32355c03f92f324aa083c6a28211031a07b41228278827f00346c9410f827a357a006c13d0d361a6400683bd012e0f041e283bf1a0e4b1c0eb810f23de363a087c3c1077e33543908da2801b04f409a869b0d4a1a9c0878625027e34b46c3800d0c0a27c40e9c1ed1a790036006813d021e04fc6968d87197e0e3c35286a70c4a01d4099820100a634e40e9809902e233e494d8d6e83a7080402986990de6203439481fb1a9601fc12c820f0602349c0c682b903d6074a0fdc6990d3647bc6b381350b2a31541f18bc0827f04f435286a7021e18940068135027e0b7416d813f027a1a94353810f0c4a003409a82010d3607f40fd816f050232ba0fdc10f19ae04fc09e86a50d4e1894006813500ea014c34c8d871a7e07ec302827d03da01fc2a591a318fe084494942db827e04f435286a7021e1894006813505b60b7698a81fb8d361a646c38d8d1a9e18148f781fa85b704fc09e86a50d4e043c312800d026a07f41ec8caf0d321a6c09a800d021e04f435286a70c4a04fc0fe91ef19ae02d4054807500a6361c69f8d8f0c0a07b462a91a30b2a08441058d4e83fb19243208dad0af609f2087c00d027a043c0fe83a50df107f609e81fd05b6075c9248245199e350216dc20104c20c0415c807500a60f741ed8d411b5207b4122817124ea02649658d5283fb35941ed8ccf24ae075c3738d4a821f003409e81fd021e1be20fec00d04021a6c08781fd02de32bc6c68281a52e338a0fec00d027e043c09e807500a61a646c68d3f199e07b41228d4f032649cc2ff85f5014e028430091a3042208541098cb9253a34aa087c3db1b19003609e81350d36192432086a50d4e1a641ac81fd0c4a00346968d870af609f43828d390a9a1764627400d827a1a9435381fd0c4a043c1be81350402014c34d8d63001a32bc6c384eb09ce181413e842909da2d0a006c1fd05024c546a88135027a1a943538625001a358a140c13d0d4a1a9c0fe862506b204d432486410af6361c6b1827d8c0a1c120fec10f06fa04f409a869b0d4a1a9c34c85d503fa09842fd85ff0c5215f42c08bbd178a196417d41fd827a043c37c82010d3607f465784eb09ce10a42768d9e83fb0df409e807500a607f499580990dde2074371813f1a7e07b403541fd827e07f41228d3e83fb043c03a80530d3202646a78cbb04b64cb418d413f827a358a087c13d026a1a6c35286a70d320a0498a810f1a5a18946b1813f195e361c6a783d50c0a07ee6c7859518a904fe09a813d05024c540878d2d0d4a1a9c3128d631aa200361be807500a61a6c34c80990dde1bc4379881d103e2034371870b0e6e1de46a7800d05ba0b6c6c38c810c0a31542c985910bc2479c1b28669063e200a006c13500ea014c34d813f1656000c006806904da07f2087c281016a08041ee810f195e4ca4941410f87ae0f741409315016a0df41ac813d026a0804029869b0c821a64325832105fa0c0418182b90596117c365810f04861cac60d81fb1631043e1be813d00ea014c04c86f3101a1de4381810f0e56360413e92de8e5735bc21a8cde8d970d646ac8d5519ba0c7467984350e124c7c1af432187ae0f7405a837d027a01d4029869906424cac04c86ef063620742a587970bee18041f48d990de620343bc837d00a6363c18e84c706bd) (q (ReplayFast.packedGroup 6 0x109466e4d49a5d620443d9878302be352c4898d49067a23d26a4d2eb10221e0c03c80731a91352e03a807900e6343c69189390976109419c8d4991ea0f841d94d478f061f1a6a2c1190cfa117a6a1c67d05a9350603c80770b66173c2e5896d12d2333c694859a9a7f0fcc2114d2d8b7216fc4b4896d0d3234b269bc6f10e921672697c64f0a8615040278329069d34861f98420914f0a8c159415f81e201d403988a70d42057c0b14d078cfa046416a415f8e1a4b0445386a100ea01dc0af893900f21ec4683849c914f3484078865700ea01cc37b871502c5057e32b8d2f02be34dc4b68cc50ba21d2443a82f10de1057e697815f129a12e434d88a719f71ac436482ef1191229e32b86f3258233ec4534d379a5e197c32b8d3725dd34e640986849a6f1aac697815f129a12e432f807900ee34dc4b485d90b361f9c3a48813106e1ad4260868308c2140269bc5cd05e221d269ac9690b3717642cd4d2f8b66057c4a684b90d3616fc4b68d2d8d8a1ac2695c5170b5133ee03a807705c533e6364831082bf03c40af8101122611c403c807319f220443ac87830f42103431e8cfb0d420eda67dc07500ee33ea67cc10119f2244a694c72b0f15346668c893907d60fec20689270f42131c693c7c709ed057e0af81011225348e262849a9a1f01d403c83eb07ea127449c415f9a1e057a690c2eb114d347e3b18d1d90321a0a68cc07500f232d41f787b51a271e8c2064d0f89e611c4685c65f0d06342640791890d71341e31e8cfb85ca229a67cc4710d1133ce12c82fc82bf11c432f815f19e32044341415f81e201d4039870f02bd33be36386b08f931f1c3e487a11026103431a868299db0f94675c5bf076d33a628d85190061339e1fa84ae99630a146584ce5a5ee0c1a662c5b31989338e138822299c316cc3584cdf80ea01e425c84bd19bb24e465a891299b701e403983b707c223d266cc5170a85335e976868299ab06641044ccf80f201cc6674cbf80f201dc65f4cd3844a33460d7884e999f0f941db4ccd80ea01cc177818902c1331e98687b510261a0a662c07900ee173c2e4895d12d232fe288859c99731b243584cb587de1272657c07907961dc2656c32506d932ae0248088826b0d8409a80689947091c75e4ca18a3a16a264fc03906f20d8464ec13500cd326e26e83fb095d14260ba80e50281140e28486ad0a05325e0758140992b0344649c043237132461fd84b909ae12ba647c1c3054a0ac2412c5cb104932360bf84e884fb149413e4c8b99160f0c1e69148991745741e0914a8acb15942b5865499130cc41978654990f1f741a742f7813e0bda642c2a3055d320e14a8c818d8e0c4263fc80d0385313e1e28eec98370f0c3b84b4380ba05ec05b4b418dda1c841f44b2ba42e0c1258cc5170a81299612a82909357095430b8294934f0114044493d846a16bc32882b0904f05fc41349358bfa17ec436c51d0b5d20c618c835e905b17ac05b482b81ba0472414c7dd06a5202e1ee880a904f09848e548258a2e16ba411c51d0aed20862e485ae903f028404f82fc903b4b043794815864a0d3a406c02f06a1202e13085fc90130ae4961480788961f12401c3db09c91ff618c83608fe7033493b47f18b7a1bd23f7c26105f91fa68e8852e8fc71ec424b47e18d461f7e3b783068fbb0cac19486548faf05c43b847d584c20bfa3e7c6bf0d2d0b6637b877909ed0b46168864705b11f3602b8c7e8f8b01848ec410f878e043a366c0590d99115e22b84588f870cb48ed47c181fa46ca3dcc3c325091ebe02c92cc8f5b45dc8ba47ab82d64c6a3d3c3c123cd1c9e12487268f3b00348d54793870e478a034c05300d10196029806480cf014c033406b80a601aa297c6590a5d07fe03b81fe86c701641b1436180b20d821afc05906bd0d9e02c836686cb01641b241d980ae07620eac05703a9042e02a810a821b0154086410980aa0422207c65b081d104e32d84128823196c208440d8cb610321c9c07907251a1632b86848d13195c344440b8cb6102a3c8c2ed22e514c632c85308a571964295452d8cb214b23c6c815100d1e2640a87de8f0f20543d54753902a1d4a398c8150e611e1640a87d48deb209437a4783904a1e3239fc8250e7d1c3e412870e8ee3207466d476f8ee21dba3b0c7710ec11d163b887448e6b1dc439a47178ee21c5a3bcc7cf0f991dde3e787b88eeb1f3c3d647638f9e1e9a3a6c7cf0f251d2e3e787848e2b1f3c38a47498ffa1fa23a3c7fd0fc11d063fe87908e6f1ff43c1472d8ffa1f5a395c8310fc51ca641887dc8e4b1d8c3f947238ec61f12390c7630f391c763e187f08e171f0c39147058fde1f02381c7ef0f5d1bf63f7871c8027207c00946a3905a1a8a37bc82b0d451bd641186a28de7208435146f190521a8a377c8270d4518fe405863e8d9f202431f40138d9e004a373c05f25e11b5e33a922e8dab01fc902439981020e62047c07b011d077e02f81de873702041cd439f81020e7a2d5c6990b55079e02f81e683c7017c0f141e180be07820f2c05f03c9083e03f820e840f01fc103420980fe0822105c07f04151b4603f919e841b01fc10644b18d3612c22d7c6990b5d12ce34d84b2896b1a6c25a44af8d3612ba1b7c06106dd047602e811c811301ec044408780f6021a046c07b011916b634c85ac8b63) (ReplayFast.packedGroup 6 0x147c6c3c67b0ca9360605180a10bf535f62a385d3011d06461218191042607fa0e9c0b50146074c0f04d79887e35de1ec8372909f0f4c4274d7382d64a3408642998eee20e43db87490bb2165c31986b485270a6405082929a1334243434d5984a60c026aad1890d69354e24691ec9a9f12f42854d4da4721ada6a4c1cf20b535061778aec9a5b1cb468cc50f0a59343e1f68463081933ee8c492d899a30fb46684cdf8ef220e2668c46325b210343d1883499831b0c358496f897a1ac24b6c4bd197125a625e841e929b19dc493c58312271afc34848c987f612c243ac0df028108c62ec86b682bf21d411887790eea1d8c0af896f08c2249c4a6848b090a2324489492782be12344b74875907221d411848f58c8e0ac243ac15f12de21d40af896f090a4b6449348c991ea249c26383ed23ee232427b495d8d82353249cc5c31a9123262308669086e0dd447a4875891a25323c7c3f5083d168617382e286af1724358423182be25bc03c807711ea08c407883570b421aac35286c10d7e25344b683e70f1e244c2378d1910ea1f1c3d09259081a104c2cd83ed068225a4493895d0a2e19d48df854690eb057c4b785a10d8225343c7891311ea11bc35f896d07ce1b0c464818909f9213e196836e8f1f23d40af896f0b421b044a686bf12da0f9c3568357083e0fd41f98d0f1272249c3d984c508d2349a2d0c23101e223d403a807900e633444a685a119be244c25d893907c2348c3db87bb0e821c5c1db86a102c516861ab815f12de168443a878f1226107c322864b0d1e1ac42e985d10b0d1e3e668894d0b4221d41ab88f5198211bc49c869b0d62174c2e8895d12da0cfc1f1913a8b430bc4668894d06ae1684489841f0f1e192c4ae8d410d6116861788cd1129a08c407888f50cb633042d08939109e1bc434d83410e921ac467d895c99a323d4668850a8f1f107c68787b704f21e3a669c65b0de1334625e8cdf1225330603a80791aaa32d22d0ccdf02be25bc2d985bb0b82168265fc6bf0d61213e32d846f0f2b359c209478f8b8a01cc03b8cd28767173c314435784620ecc3c7841d067201e403983b90f161e54395871706ae0d244ae8cbf12d21a6466088750b9a213c3584cc181e201d40398cd086af0ce4039807904620ecc3c783b90f2a1c5c3c5872b083a01341a883571981334617881629983057c4b7807900ee213c35886990c8225a4347859b1a9d213e0af896f0d821b0c4a68ccd11911e3e20e815f12de16cc2df85b90b4325b44b486bf1a990ece118804d067203c447a807900e6244c8f9834f19be0c9c1ab85a107660ee41f08d2d1299168603a80790f1e1e2c3d187b123ee104c65a892708de24e4648894c86af01e403985b319f634a41dc423191ea354c6ac894d046216846a0834d869a00741ab45a1846223d46a989131ab225342378cdf02be25bc03985a11ade330435886bf12da0f9c77745a191ea354c4898d59129a11bc03c83e122b508c647a8d5312260cf447a8d53122635644a685a108de337c0af896f00e601dc6d08ee1212608c435886bf12da0f9c89d45a191ea354c4898d59129a11bc66f865b02be25bc03c807710ea213c4ae83410b8a33446d091392126168435886c30d7e23244b682ed04e20f9c6b8c6f11acb1b6c30745a180f201cc2d0896907c20ecc6948cbe99a335cc427895d11ea354c4898d59129a21d42378cd100e63aac0248356909f23d46a989131ab2253443a846f19be35046b28d77109e35c46b98540909f057c4b7807300ee160c4b6884f07ce1704136860f04421cfc3fb4d7782be25bc03c80770a1a192428b86b112d21b0c35f85bb0b3a23244b687ed0e8a1e426b9c04f11ea354c4898d59129a11bc03c834f07c20c9c8ad4d7180f201cc755904b0a9235be0248d6d864e0d3a6b2c1ab056d33662c18cd89ab323d46a9891319be057c4b7807500f21b046ac8cb512721a6c6b286b09ad719442a34d678ec61bda6b2c8f51aa6244c66f807900ea356465a893902be25bc36080730b660cf41dc878f0f4647dc4938d6389ae14126adc6c10d6135660af896f0d82354c4898d558f6e1d2466f815f12de356419c834112ba33ec6aa87b70e9201e403b859b1a9a25a26acc7b50f46057c6ac896e99bf057c4b786ad1ab6253466f87b50f460cf46ac4d5b8d5a057c4b7807900e60f8419e83b30f1e1e8c6acd1f7124e355e33a86929aab25b42c185410c861a3a6a9c15f12de01d403c807319ba24e46a986af097a25341f08d230f6e1d041db83b30b72170c2df833912d225744b685170b0615026a9ccdd127210841f98d0f124e1ddc33484cd1aa320e435c4d4f8b0625b266ec4bb07ea10820afc15f19b72044975415f99ba257492c815f12d233162db8cbe82bf33744ae85c302be336c4a686c50f66337c92c8cc51a9b1a643584cdb8f06336a0afc7b30f0633744ae896d0b7a057c66f8cdb12990ed63d087d30a5618e4205415f99ba25744b685bd0f06057c03c8073076a244c6a4c34507710ed63d9878300f201cc687842506720ed41f188f4893f133424f459b8b6a166a69ac3f508493376975881124b2337467dc07900ee16cc2e785cb1a6a25b266ed2eb10221ecc6a4894d19be1e0c409815f0cae01e40398d2d0dde0ee419c8cdd19f5352e0de82b499bb01d403c864b0d36))) (q (ReplayFast.packedGroup 6 0x314083863f00720a7c6c78066826b4d74487894720aa221c421848511ba19c424588d507da196c47388b3125a1a2c7b480ad01560274030805f00ba0a5c47e827520a63d6444482bb0c7e161c850850d0faa15ea008d2150825001600880050269251e487935d015e02b4055936d05fe121427490d8925b017402d87631a1e03c4093490fa6ba122c361890f0d2243c488649178b9e1502487d37d01e24d74487938111cd243e48785830afe4df4078935d1ed212144a3892d121a0f9c48b492da6ba11847b4892d07ce48224a3cf6907064dea487d37d01e23da48d58947121e16041f088fc921f4d74242937d01e246ac4a384611a5a23b44ad892526fe243a696d37d26ba121407886c3235611849c288d511fa2374479938307da103442188650f4a17140d78d2ca70b4df407891ab128e0f847b4466d87da19b29c1c28b0629251e9ae846111ce24344a38951090a0d042c092099242252c1f6866d2412103a8d5c023002a3da49ae937d06a603c4230805b2706239c4868947090a0d042de892107da103c3d2879f0e5a1ea429591ab06fa38aa9c1c0f107ce4e0646a848519a22372496c95112d624b49bfc3ed0cda4824687537d80b60174093537b9ed2018402d83751c594de61be838321bd2226444937310914dde33b92dca6eb174c35853738b06210c1f38852a6e30fb4205535d80ba016c09750558cee4d5a444c57f0b064d7444483e7111e073c4b54c9f8632327a80ed01d03de41529aec57f26b944060f481eb1c49222644481cf129543c605780ab0cea13a27b4d10100b64dc471a910126e20174030845d220e43c47b4837f085e23729b8c0af0156018402e84e909ce19d41fd845aa20302bc055848509d244029b7c6c306214db605680ab00be0174168867725ba0bf29b5d21926d30c149b3c76f1075389e0f48e26a6cb08a41485363837a0a429b0cdf903d238729afc1ed03d640a29aec887039e23ca9adc5d3037a4d666b582aea6af017c02e82a305ad4d5628a8576a6a7018402d8e2d03da4292366d3251a4d04e6374877b06fa04e20eac6cd03a94d4618c837706bd4d3e8ea836ea69b0f6c1b7534b8a3a16c29a4c56322e54d1e05180a10bfd4d161938398a68712a48c65341a45a077a99fc05502e64b92313c3350ca9188e31186ab0c4d4cf66728688a67719542d1c3d70b460cd41cd53398e921eda99bc8110fa614aa999c3f3266319f432a532b8b864caa997c341265b1444295532b867e14aa994c5b5098a4ca431c86350fcb1f942cb5329898a16d414c930ea64b16f4237834107694c76178931ca6471d343ec4d6d8a8615040278d6c8407145c10185aaa63b171c042931b8de21d041dd5313854e03ec15a530f898a125a986c5c505da06bc1358226a5ff122466e52f38092023a436c08100fe21b2978d0e91c720de487a52ef8bc21542974d04f20c2165483547f98f0a1fe2971c1cf20d14b7e33992dd8d861a4296dc3e50c1d4b5e361848b0d254b4e19c8422a59b092c37f4cd78cae11d466b519f8cb6467a965c5430ca20aba963c0f108194b0e1f18606a57b4af473f83a31cf14af61d383a91eed4ade6cd84f8a56b12046ab52ad90221a12950d1890d6d4a7e31c82b701e2104294ec63f25371d8c20552998b9e1ac28cfc29d233d4a5e2ea86b6a52717a4310528f8dea3c3640886889dff3c3477f814d1cd94a362e485ac90e7020403f85c30b7221cc412887aa49301ec03f85d324914a26357823aa50f12f423d8d209cd33c240a68e68a41702a4052808100fa482c27484b2a50b195c97752838a2214b293cc391092d49d61f7840ca4e7020403e84bb07ea12d2938c75324c3041416052578b061a3a2aac5550ca9494637886db0c0d1fee3fd86f0a49f1bc4396852aa49b08ec925c0a701360a5a924c1bd0479491e95886b6a33f0ba48cf51cb8ca20ad2787c6ad06213c068e58f9e9cdf39bc7804e9d8cca491a737ce6f1e1e054474e4f8d8eb21d42780cf011f19491e1608683248b1b7c40d52438b260c528dfc0a5014e0c048df523582762074170522f898a1262905c08100fa48161fd84b4a3e71b742064e9182ae052c74851e98f1a20d28f3c0a701360a528f1c6db0de1344e68986ee9acf359c20551db8cae335a8ecc0851d9d473e40d86849e033c040ab8e8a9cdf052c0a68e6ea37f01ec8df91cb9d8e05347f051bf80fa3e7a8dbc257033e07828d9c25122e5275e4eb833f138146ae3198639086d46862dd85e10dea20cc825519f8b7607e437992c105bd45ee0d281a70ca945d603b824325c945ce0cb81e08bc70f1c18e83670bc60e4a8adc32907e60d3a89cc0db0dfd06c60f5818f0361424e07e82b69db30e8c1d58ed8a003400427784f5200540068a184f32001412e33386b69ddf43941c190fe9ddb0f6c1b94ee9849e08a4770c199040d3aae2de8d18905f20bc4074dc38a2246726dfc5311b77466c3424db985da0c1a297c5110a5d36d602788289b670d1419e88ec9b630bb413891a69b5b18246d5c6db102d36a63d187e6993b32741af4da3a5d21262162c3990b610af615e86370589313e6278ef507963ba2627c3bf189d3686392873c9b3f094c1484d9d84a60bfa6cdc7790ded366603f8259016d365e12e81de9b2703ac8c64d8f80261b9237fc0550dfd363602780309b13) (q (ReplayFast.packedGroup 6 0x193c3218454a827176c8c5525382ea494aa05c57f0a2a502a0b2c18902c94e362bf938ca8231fdc303540f8cce176c35a540d9d5618240f48550a81719cc2b85409972e176c5c954078bb217845ed4c638bb217846314b9d88d611d45ce530f87de4c3aa02c40b086e0dd427b540387fe1952a00cc69098a315a777ceef1c654ffe3628506a7fb11c420953fb905604ba6e1c5b71b85153e1ad854e8b3f144c2f0859ea7f30d048fb53f786da15ea9fad3c317bd4fce0568030a7e311bc2318bb4a7df06249f6cce50d0d4ec614593b099b71bd466d4d7380aa35ca9f5c1891b354fa62de86a2a7c711bc2388bd6a79b197c94253bb88de11c45f0539f84ea35c29c3c90f11a9341632c8d04a6a711a45f6532f833e095c107532983122e6a93fc46f08e2118c5dc52338cce073c9d552158b6a16dc62e502b8bb21dfa684d2fd0d6d34162db85111a6d340663e85bd18e533fe12d85fa99ef19ac6844cf5818a4eea66cc3d72055333e33393868273031409c410f818a043a65dc5b7279910e633184388027015c0094c99a42a4d4a404c5d926511ee62db932e853316d414c41b1806e06c224fc3f1093d1ebe2df8cce8f3b03243dc463f84961eba297c1790c7d0e3e0bc93a286434a1c9cf431f8d8e4e0a101c5cd04050c6e2db852e85bb12146ab42db8b9e3362010c0750d321a6c03c8d0123de33fc03b8cf7262a33d465d8d050c9219049f1401f80421a64056820f003e02ac919927f00ba016c16e82db01b6018418f80230d3602bc1d08321078e0c6c02f82fb048a1e741c784eb085205bc6ba8c9910120c02695c5cb1a554d0e0bc9342a66f156499b52b58d824ad2439c5c710e51b4612b86d0a7cf0d4420f40058a9a00129f2c63909394f8e2a6857b02bd4f861ec843f19594f7e0cb81dea7bb121c477834511ad4f6e0d785c51a314f6612881e4a7af065c0f153d58b7a14aa9e9c5170b96150a9e8c65305ad0d8e18c8362905720ac09841d587ae096c2d385f8800b00140ea4d4185d635029e7d0fd2222165484753cd868a14ba638c5bf0b72170c63853cb94be1704607443988ce0fb421c53c9897a10829e3c67d0cf60dc29e2c37d27254f0e2ed85d917b1482633d85150ae1371606882968f27371473187931ccd37169048dc4a78319f422782d6a77f0d1460653bd8ff218229a1c0ed26854eee1c384f507d14ee60cc81c2a76f0fd425853b582f221d29d9c5210061355632f8d54a7631b1c31253af8aba4d32815c5a70735407680e81ed205518fe1ea863ea75b0a442e882968bef1b1489c45f58bea02d42fb53ab8bb61adc41a87530f120afc31d8550a66f190c324864f245a09440f049218b8614aa486c6610a1e4cdc3424909924224342358908924311c42338920a753170c8ce491f80ba247c1bc837d1eed1c061ba8e608df7042c38086fb01e94e9e1f7840aa74b1b643444d9b9b3613f29d1c4ab23194e860b580c70dfd4e7e02e806108ba02bc0558cdd09cd4e76360850aa73713044175399860e443e3b490fb90264baa846d10f21f61654846539782e610d4085539599ba0d3a9c9d1350706454a68ec4370eea34729c8c0f126f94e3e1268249212d40ae0f5902a802701dc0c98012a277008c00a84bd069d38567228de98756374a6f2c06100b6396472783751cc5243e487913b00c2016c70a8e2c923f017402d8de506ea37a23cec4c1015e02ac030805d00b6008c00f864b0c821a6c16e93112466117c21a879d123d43c67058e0906ea383a487d0f1121e44ec03090dea71b14542a0490f86fa44ec487538b8db61dbc30486a106094e260fc917ea70f176c2a753858bb6412a3a5c74b071144ee0118015069e44ec20d937ca703008c00a8419069d4dfe716838521bd4dee1bf83771c554db63318682a277018489d936d06fe4dce1be90fea6db43bc9b0c38721d94d4e89a838522ad48561bc837f228948261bf837d22d11f360c987cca35707dc8bf482f905e4baa89dc06100b638b4719837b1c6144e62e886b08637016c18d80af00be016c011931100df01bc1904e5d9cba0ea46eb50f187060ce448750d99fd20df47f24f699ffa0df47ff4e8f8af6389e2ea918a9c2b38ac1ba8e309bb707ac81c490f80c2243a6aac6831aaa203a6ecc37d227537168a9838722ad1dee3bd92a323ba4a9c004810a9b1f14442db852c9a5b14542a1495b8c9e190c22d49519c4e38523a5c74b1031252e2c6858b0a2a151a2bcc50f0a5515d62bc86430ae9251e0b58f88925b00cc93d490fa1da230e1bc90e29113002c1b3484990923e440a88ea09093055c0a58e8e8fab197c35a463f8956139a1aec16f22710a7e25d86b0826b04d46ed8dc5029a376209ac1351b9605446f5413582ae052c6e440519ed24d74487894700a204d424580ad013a018402f805b0046005414f8e2d20be4de41a9858326e60a5c9a9429f815a027402f805b004600541be83751c0e38ac1a9858326e614fc14b9360826b018402d8023002a122c2428921053e16042c18134853f212446180ad013a018402d8951052e09d470e837d214904d64a5835306b6041e9bc8e2c80a34d7482a8887128e121446e8671091623541f6865b11ce24b441e8f6900c2017c02e805b00a2008c00a8843026a16042c188f311da0d4c0e7850f20be381c7a9905d06ba) (ReplayFast.packedGroup 6 0x11cc2388b52aadf199c571556d9802309c2328bccaad7414c9af8e1caad32e0c2628b88aacf1d4c41a40e181c2038c32a55438cbe550aab2c57f0ce615daab1c9cf13ba11944f35561853a47e60e791f8aab30f8caac555f93f6073c6324d699ad235c2aaec2751085556e1f18ceaaab316fc6b855578b7e476aaaac5bf25095066a0c87d4aaa7554c2398467148d554e52b846d14895546aa8847308ce2ed2aa8cba708da2fb2aa7cb4d08da2d7a5f2cbe508e6119c5d64be597ca11b45cf554d8cf215caaa5c511265540de3338c3685ef028417b5023a04640fc2ca9036aa930c941b855478cf615ca5b7c3ef07da2dbaa08c7d3282155162608502878f03041e38c9ea9d753ac37952c78f424b1aaa1c6690cd62b32aa0d3670d6d368e33484cd07e2368c35a553f814613aaa9ed2b1270954ee1f783f117e1520e1769482a6734ce48c85539898a19ac90c883325661ecc3178498aa6f1b1c9038314aa6b19e432a93b38a3e4ecaa99d497006131fe0278c7eaa6300bc0e1552f8c7a12628cdc5b7035e466aa3cc5110b6e51e2a33c7a128cd537e17694deaa5b16dc8cd4cc788d6331aa95c73f0ecd54a61fe851f290d549e1fe8d88aa4b17142db8a8aa8bb47cc34452838cb251728cdc68323364a0a3f1c7e30fa14a8695087f4a8db1764a36552381321c1426a55218b6e09d49de9282aa3f19a41f884cd1b461ae2a8ec26b13a91b3623786cca8d31afc33b9468aa37012c0fe551984ea182260ec4c5098e30722ccc5110b3147468e8932caa2f08943a287daa9ef53dc307518184e24604a8ad4f70609544e3fc860e8d9b0f9c366507d839e41f2a88c5130cde175c0e78550aa1f0f54271550d996a542e99c8596aa1300bc20255078822506c996550588fa1b2aa2ed45d0ddd2a062dc8a80a8771964a1d5503868a4e9ca80d41b0a6153fe0788461081953f61f183b0a9f7097c9a054f9814613a2a7bc6db0ed5331e3318cc6a9eb0ff48d247ff8ffe13daa79c2751461519e4199466937309c413689b8a9e309b430454ef8672252aa76c3fd0ca953ae3d88498a9d3070415a54b587ca52d2a33c669098e519aa73c6c308c611bc16e8bb68fff1de43ff498984ea2622a72c3e50c15538e2ec9424a9c3199c5d9426f84e21822132c26f04ca0262a6fc26b26d5537635583149a671bd469954db87aa0e6aa53c33d23ed489ea538dab244d536612f81dea9af066410454d58a2a1512a69c5cf289153462e78548a99f11bc19e83e108160ec43a087a4a99b0cf49d354cb87de4642a64c5d90c0d531e00d802f069d361e28a8d86a45f0fbc9174a7b8b72171c53d53cba79616d42dd8a60a98b09b46b853ab8cd64eaaa61cadb08de2ada93fd27f16c553061358304a4ff11d45a64be7957611cc5564b9d97ce49fc5ce94c097cf2f9ca6294c297cf2f9c601846d174153162338473175d530e5e78465185153065f88469175552fe1c894aea97b093c0678294a25317646aa5125a252449427a8ffaa25313c42778ff69ff33fe489184f3225152ee05a80a305290826127820890130e444044a898b722a22948c055252152e61f283e1178552de1f283e117bd52d61f08a52a27b44f42dd85b5151952ce2dc85c7151552c62bf8694a95f0f848ae54ad8b9e32fa9b4d3690d6d52ae28d8515269d52a66d692eaa94f176c30354a58aee15cc1edc3db06d9528e263846b1aa9528633486b6a93f17642cb86330d6d52761f28085076d44f663e85c115152a262df85c715111ed6193839e8f0f10dc3c387b49cc344f48a883791cc1526e2ea8620a93309ac984542d898a50b2a4bc67b0a421952a4ac4cd098a30a2a48c64f0c8a5242a49c3e109ed52460ed857aa91f1334610548da3361a0aa45c04d06a152262e785150afa1502a43c6790ca951de2db9476a90b0c1c9b392188fcf1f9c3c48550a90709ac8d3525b8bc2517c92d904aa8c3173ca3053b18ba24ec236cc6d90d094eb69d686229b7716dc6dd932ca903171437a547f87da4a6e1a087b90fb34a6c3ec547d87da307aa33d4670d6951ee1a283b4a8f306bc8ce54778b7628eaa3ac3d70c3d51ce3c28d18a897512c3ec547180361b9aa37c50f0cc246722a7c5130bc2153a98bd3170c5151b69b49424a6434c8431454058ef21dd43b1866907da131ca02546b8cf60b5a0a4c4850291495e33a86bf24ad359e32d8d66a8d3160434854678baa187aa32c6610d09518e023808e8c4f0ccc31354618d7e160c30f545f8a2617842cb545d8f0a32ea540c5c30b8e2a02a2dd1970449516604286f728af1d341dc5455869e151aa29c90f110d51460238088a89f06243f0544d84c608e2a25c76308253c361da8f0ca89314542be8542a88f0f5c3125445810608fa486c5c31219510e1a29370a88319e42b852b7898e4adaa1fc32d07a60e6a3efc7df107550f648788e6a87714442db9439a3a214b2a1bc2610c4950d609d8c56a86719cc2bd54318cd21334959542f81660bfaa16c4c7182d240e48789029167243c459542ba41a0b92a14c24f041d509e2de928ea84b19ac35b54238cf21152a10c5130cc21c1c956541fa41a32d2a0dc7630fb14f961eb825b283534de69b862d0c5e167499c849c9a6f1bcc69b87b127c9507619a83270a81506e107802f0741506687d8834a82f11c42398bcca82b))))) (q (q (q (ReplayFast.packedGroup 6 0x55c7c74e719e0a39c2735cefd1cd5208e2fd88230bf93c0e781814d1e213c16789814d1e093bf677e814d1e153a2674d814b1d113e2e0a88f8a9b5736ac3075691806e5a42b50c03700cd5a7e13085faad3b036c085569ba2f6081ab4cc3d509564d12195c32b06a15a5e8bd86d4ad2b1a042c6569389121412b48c1ef00c900ce0198066ad1f17042de8a4cad1b19943318aa881d303a408e568580325a12b45c2cb06195a2603b80751d0d5a1e1e283cf1dc95a160168350ad071b24892c4bd0912142a7fcd1251ff1095e28a857f0a85067e0cf825703bd5a060fe967f8546012c158538b8bb64e1413a8837271620eab3ec255164246c299bd3372366151ab2dc5cb2cb50b0e02a8057058559ee3558238acf3174411c567784be0792b3ac119025d58c63609630ace7563401880f7056151761f6846728b9581615196051a850cd632784b1096a0cd4a6d51e9a3d21ae2b38c3d5073159be1778306acdb194c3238458acd70f8c19f87f98c0e1fe449056698a3a15caa23d4470bd616a2b33c747106d1d2e3a58682accb0e5425743ff87fe116a755d385255e3aaab31c2eb0de9336e32b82eb19b51666288872d0e921664296431385161b1c189528f8cae0bbc9475661809e575a24cd20d093158fe233963f0d11597e2d985b90b5259762e18c72ab9748b40f1535182e610b4ae5420b879a4d420d3c20b040e069c2d44cff8b4e33fab2dc5170b554ede25d93b68f031e843c0525da4ba0762b2cd3672b69595e1c685a8acab243c46e56538a1e4ea2b28c379227d593e487964d898e2372b25c75905bd36ae6d58684ac93017c02e86510c860b5ab23c3ed23e747cc3415645886a04e2b21c29d057d16662cc81ab03ee08e2b20c5d10d8e0a2c310563f902258f63d09370a6af19ec9ab55658a2a018402f9564a81b176c9c287898a1e16f44198835106e1f4c3c486db281952a613685c1295125563308685101e246e8c49384921310a4484891b08c62552b1dd17b041d58c633a9630879313041e455f98b9257e22ccc5b70b314f962d393e4a65b16dc99655fd897257f2b06c5d32c191e3e25d878eac7319dc8c346d380aa1b4a49ec22912791dee02a877aac6f05acae54c9d870600e4033413982720df48ee87ab001e000c64e435d80ea0d72a40c659290113de27b8cdf99be1ae2b1ac6590de958ce1448283016d58c6240868eac5f09d48d3562d820258a2b15c04d069d58a624493c899cb33943425627831213e2990d3210c3d58962dc85bf18f9588e11f823d0506083ab10c4c52431587e05880b30bf558762d586d10af5326664c8e66ab270aacac9544186d617bca20561b8c8a191c07756198a320d242a05617864a1502b0ac5490a8614641a7561396ae17845ac53f3814e4fca81bc65f206d58461f78410ac1f130428255f18b9e145caf854c382fe0bf25f3cbe72985583628d81b70a85560ea4a95831889582e28d95ceac130ff419b54ed8cfa53b2142c23d047e0a141075607898e0b62b02c1972451580e1518d8891cf4e1c487847111cd58062f695ed0c4957fe0fc821eaa9f553c2338473169d57f626b88c8a11f40f476a8219211d57ee1a483f7084957e62f485aaabef18dc35c54038cf2500aafac2f921ad349e37a84c11a4d573e2e795ceabe7171c1f08d9aaba3173c2a3804d2ba1575e04095d6abe3150c6b68198aba3173cae89454abdf026c0538290aa9b15d4aa686b2849f093c105533187f64cc2aeec0b52bb957b612782550b55512628b85cf289217a477485aaabd735b469555e9849e081a6dcd3671b71579e32f86b6abcb4284763821b2061578e0278540a527173c2be9292a4cb02c49324d9f903e367aaf0d34714c9577e1769368abbb028c14855db82ee4632aeccc1f072230eaaebc327006157562ea877eab2b56545828473162156562389594aba70e7c28c95d1864e151aae7c01b005e5152ae6c9d5039e2ff2ae5c0d702150f261e48c8aab93096410755a586660e625f3cbe708ea5692a7ad4f52b6156661769598a9eb564ca7a55c785da5302ae2c3e1067a0eeaae1ce33215207b483255c182fa04a2a9fc09f2a7d124e3ac870709260b8281bc669206d038e20280e30561350e08c92291a8656fe12e81e0ab7b09842ff55bb87b20dbaadcc43506b956de230845d173956d617383068333145c2e78d2b0b5e0664ac855b385ce4a02ad8c2a3266156be1749280a1b343646f955ada69a188aa9dd4db096951f6a9d947d17f156ae2a68c9eab53511c95c55a7938233444e255a5954e2ab42388ab6ab47273c1f089faab4319ec1558654ab3f2cdc2638b22ab3b171c11351a18cb64682acdc3252b1955ae2e7820d2b2234aa9afd56b1bf24d7c80d559984d60872acbc26b03e1565623a8afeab2719f4a0155918b5e17b4103558f88e22912ac6c2a5054e00c2ac5c657251d0aae15482aaaaff295453f846f14c5508632b9420aad755fcab542ab855600c2ac4c90f1085561e12f81e0a46348c46ba558587c213f2ac1c4c7183d4bf617386b925fa0b8aac0d313056a0a94018556fa43255bc35c557f83de07a4703557d85ce4fb2abdc4c7105d55e671b90ad03da41a2abbc1bd05b555d60de823ea45319f491455738ca60b4aab8c2e71a120b8aa61d4c3158149fe93f8b5d16da11bc5c4527fa4fe) (ReplayFast.packedGroup 6 0x5162a2dc2f10b8e0214a2d57158ba6151ab89c5d52cb55c462ec85b52585530617694c11a7334e43b4442d858210b490c56fb83f20a7417482dea10f06ec08182b4a05f194432182d2a04b037c8c64f43818e5bea73bcf43029a39da10dc21b210e0864817421b843608548124c1b8192306ab87d22324795c3602495d6ae1717d42fe83d70b5d5916060964483bf02840ef470b832e36320d9d1b3247a15f4b40406986fa01a20c7c1eb031e00dc03481b30dd71c2c3755365a45a07820e9d1b903a64d92b7dc247254d1bfe1e0816b06f610bcb7d800b0dfd5bee1bd816b085e5bea3fec3c106ea1ff2b84c5170a8d5c1e19293aeae0b12ac275570387aa12ac1cc569184b65a42adcc3cd2b71525ea4b85b0ae0315a42b78654a92f17341035491892246ba6e0c16d1b810aa61549491292d0d861e7854d06c15bfe2ed879cadfb03040335343a686410ab7dc77b06bd5bbe1ba8830a4bf497c03546e185ce1b82b48c5a7041d59a60619690ab9f1c2498f8364a9c3477c0865471886a0d92a33c17b023937061e18dc0a7d705fc2d396ef09d54e4e2b181d306dd36363ee8d8ca3df028405185fc9dff028c8dc4069818a01a272fd4712371368612581ff1b42179a253c3d5094d1f3603b87cc9c9712ac8f745558ab615526ecce5f1bb2392a72fc37506f2397a744ce891dfd0d56221843d0ca9068e01781a32b9e0d529c0c16b085e04329b2c01d06dd4b56062838707d24b54033531785de4faa8a3c673207b17a4b3446ff8dfe1dec721c00f06bd36ce81e906903d638da65fd3d9033e3e2a250c1790942051246ac51d28651a5e2e38224802b1afc00a869689c704ec6d140158b921a6465f85c911aa2c6400a86bf0c3e17a42f585d50982121427484e102fe0a7c27149258cd2538248fc5c32c69138e23085c90d7e138c33386b510661e844928ba1175e247c9b849258cce1ad441987a1124a4dbc5a78b5528862d32492c6670d6a20e43bc962689c72e94271834517a1247e1a28bc691ab172435f861f0bd64c5c314848d09161214274809f02fe23549b7834d27a64d9441244e397922ecc5d283ed28ce102a00ac6bf0b9218a46d98c95002a172435f861f0c5217a448f90f3124a36cc271910306fa390c413828f05ee44ee33b8690997f13fc65f4de586fa0dd47274db38d7e172430f85e9123e43cc881837521cd24963c980d12372010c492913f06ee45a2492c37506f6451248fcd791aee113434744e3802e00a4b6e84e306a52386246848509c123562d180239ada0d3200ac90f0b92008c00a9631015e02ac34c8d5b227612e425e8b1909d623546d9914680470054b188023121e237426688e0804700542e48699097232fa00ac06100b6008c00a85c90d7e50f402896fb0cea59343c9938106a237949c98925086a247a492c3e1124a0cfc89f53818d322c649c086b0adf70144260943d00c20174487964d098a117c1fd88e091270fcca4348639126218a4b0c5c30b722582466c3e509f923061f684670819224e46688c1112622ae0fc88aa9d0f173ca8548ab810201ec03f807d010a3adc7438391027622aaa85c6c512dd04f603d807f0279125e1c885b92a16125ab7cc65b1a655bde34d94a189721ac29a5c5cd10d949ce8c494a0a41b483424e4f87810201fc9a54f098c8e19442b84db18b8236c277dc085077539a67348efa9d2b3a547c381511e11138e05480a524e6121c23e84e2916307e445856f5814e029417e56f38cee244ab78c1511d2d39c692495ee9093212473856ef89d212e425a56ed9c0a165470b56eb8052005c1a856e987f612dab73c5d929515ade28a96b6adcb174465f56e38b721bd2b70c6632dbf523499656dd80fe020441256db847a5b660678088adaf16d48ed5541aa8256d2b6ac28b14b55b4e17886f4ada31abc30f56cf868a4cb2b66c5bd23b55b2e06b8173021536fe2de8dbea647170c1dd93230a615b26287924e993b031464e51d18b6e4742b63c66519c95b165e393e317455b0e2e1931aad8319ac1759246a55f08c49578d8ead7f1734b5ec51d0b555aeeb3b93d90c415136173917f060a07dca2656b985ce469a2ccc2630b3106860ef81a1055d5ade0cf857aad6b06bc6c756b3887e1acab58c25d2681129e19984a7074157fe0708030a76b4ed42574cf185d257fa1dac3b519e1410e32a857b245a5ac26ffcdff06fe410a406c01b10195ac612e82c703bd5abe022808ead5b0a9415756ab852656962e981bd1a59564e2e98542aa270f8c30750b9870642e2922d59300614166a8985309c071994701924525d53c3619e85c31e1940861fd95a49c07073cb214951a04225447015021a04207b40f5902ea04340840f790589ea305bc0b481711ea1379e0298de6930b261413a8a609bcf015402c8de6ad5305bc0b48de09fb703140608fda8133014c061824301310a7e34d829ead4f12e48c647e387de14441a2892107221f8ab52d287097a11ecb51c04d083d57e614e82dea4f30fc493c52b187ba5a7a7c5c51d2bf13a269588f8b1d1155ce2f48ca0a563055c7444e8582ae052c7424f8f8c8a55ca785c1970596365a002c3cf00093c1612d820e9dfb16d477e87490b2e527c31692b09dfb20dc378862b0d6d1b86370917e9b7336e4a124e9f8cb61bd2746ce8d02a2052c74f4e8d9d1a)) (q (ReplayFast.packedGroup 6 0x131c27b576f8cea11f4347576d8ea60afabadc4c729695d5e338835b0a1e073c2a9572983c246cc28d8542ae13131c95951fba3f64db2b17c67328164d54696825f27bd52d60c494b482931afc0a4540f88ea342a6b2d21904ea359441b47898cce176c3c4940e9a27196c68955f58cd24c049b386b8a9d7121c21051ff827653aa6d6cdad0d09182e35b91ff0c15563e2e093cc8c07180c18254cd88e65332abfc6730d2548d614e9234aa730bbcb1754f58906117297bd2f72b6941e60e79078a96b48649b3966e9e1b11cc7864e559caa453a848c57f26ed08568488ed7042a42baa43d48718f6178463e54878bb2176c63c492d80e6014c05d892ca82316dc2e28a3ea6735c8cb3952ef8a264bba8cbc2f1010a465c11352e18cb2196c5d152d18b8e5b4a667c50f281e599c66752978b7a1764a08932c9d6716bc2d4825b0bf9181e95086068ff3176c3fc4d0380ee4b4267dc47b19c3135c28147e38a2a521a3e5c5830d3d0ace64282b28d9f0b5416b825d26c91a7e2e7854285671a7c1598a470d7e0b72159ca0f143a0a7434f86bf0202291415983ed0ce20abc32386910b0616045268a4f0a1e1b3c39697248d3f0404529869f0cea484424292b50d2a292c3068c852be91ad61298295013e356234fca530d3e28c45238101148a03c415982ef0d6a334452586c123da1a4c3398a4f2a7a16f467d46b594a6291c1f680f1056611842df8d128d3f04045228a4707da03c415986c30b2e0abc2308a1d0c9a1f2c1758ce11a25165e15786470d250ace35a8659149a165c2e5865b148a219c432869f2e120d241a5958d05651a7e32d8a450cb229340e0886710ca06e48c187e302661a7434f9223141e340c66e93c9149254e45254d038cb6291432b848b14a933eebb689828fc71ad415b82b10cb229342cb85cb10ca219c32b8a550cb629141538a1d234a5864afd8583097612f45248a4b027652d468146b58cb6040452245978d3a18bc3168a5119f61ad42cb8a488d6b294467d865b148a12ec3f181331d660e346738a1d098233ec318862b0d3e0b843b0883b0d693ace32d8a4509761a6c32c8a4d0cae295475994ad14a53ace5288cfb0d3e3bf267dc5d50cb2293432b8a550bc217645278a530afa534c28a86730ae6173c35f894d247a18823f1c7e319f629223f1c659149a196c3f18a4499f7294434e862f0c5a165e1c88cfb2672165a67dc13b14391f8e1fa93b7096a536c08095fa8f971b0c35787cb149612f425c8a45149233ec32186730cea293c52384cd091a0c4418a91ed04c64a5c7598a530b06185c52685030fc605fc52884eb07aa16a2759c5db2ead33ee3e5918714951f2e3e58a4525ae191c3e5921314891f2ea7a9211148e0fb43e5864719f64b8420647cba422291c1f694f525ba33ecbad840d149a5dbc0788583149e52d44c182b7244607049eb8a0f011e073c3e581571d6553d623194f50cea291aa7ac461241d1f2e94b858314a652d427e87cb0db6176cb944cfba422291c67d879ea52f170c2df8a4d0b06294a52ec2a329e9183630692972afe29742318a471306563c908976d1461485e90b82beaedf15fc526576d949a15fc9c58a4eab1f563c29384610c02355c36182932ed6546e64292232a363ae2bb5c2f92141563e2318a46aaff1834ac7957eaed3172cb84529794ba11c430692972aff13b4abf5767853a1c1a94bc463252e291abb2c1ab055d4a5e94b827513055d8e0d58c84a52f48445184a5d8c1a29124c2c63b057d2006b028c848c1b1804276846f08ea11a4abf8a57242228cc4c2846f09da11d4abf846914ae484451983e70c1a29742bf8a5b0b7a183c400876f252d5d86a8d8c84a52f4c0450f460d8cce176c950860c8a1b143431992970b555d7e61d847f182140be8178572aebb11ac9b6575b88c6510abacc345067e2ea2babd2390d7547ce1f6866323e504e61e08138aeab186430986b085b311a426182d8acef157cb3b5753a44a5d46419952f8eb21ecca9782e094730bc41778a38ae9f0bc41758a2eab370184acd47958cb61e52724c141028e05e42574e479c920e9c7234f75a57a3dd2ba5cc8906d9275e4eb974b067a271aba6c04d10515d2e1a289d6a2430eac1d49120ae930f3421a8366ae8f136428153838d8a4e0aa99c2a32c0654caba2c6bf0dad5d0e2e8829ea76b4ed4902574199d206f4b8a573f837a5602b9ecc8906e15cee0de97178d5e5c5c6b5cd6b05695ce6201840123495cde3628356ae6b56346ba8654ae6715ec2ea8d5494e3171c2e18a70ae63171c53a548da91a14c2b97c47123b55cb6015801903855cae17591daae530f9430357278b06172416d804f16310d5e34c8356a60f1a1413a9306905b1b1c2e8828b0c5117b62f6882cae4b0d1449054e98ca653a2b91d67f19095c8615180fd0565341e1518d06aa2b18d468952298232120c75c81db190a48a41fe836908b548a6914804b008204b2914c03101ee488a761c5bf0ddd3ae615192289d5b0a8c28a94f529a5086ea8a86088427086c7618ead04263ae2b8fcc1d1885543e0bc950eae3b191432982d4ae37561c2d547e7a8be144c3f34e559bb20e0c72a429987220a6424d47f98b7a143c3fc432b8b9234ac19585a88e17017c38547cd84921f32b8cc47f1a415c5e1a4834b083a5602a2cc2f10b8e) (q (ReplayFast.packedGroup 6 0x55c7915279a4f20422bc0c67b032e15c428f9338aeff0bbc3f0577d87820f141df914cab9f0f3cae7810caef73dc4217911caef3282c4c88271137d5dde1ee84eaaeeb0f1430283e8a4f310bcae74d6389721b046b14eb38a2e49e475956a9882e47229c9c0a30142142c36285fc83ff064c12481fe9e8305a40b78f4c928f251c0b4816f1e8d251e4a38f409bbf5aa46f5816b1bbd4bde2e68525040a16aa92fd25f0215074e9c98563005e074c05081e08faf01d43eb4c9b82ee325a0c6c18d06de213c2d686af1935471e97b91c683bf077c8dc55ff80b600fcaff4f6593ae439a641c3fb08b11fce2c291088dcb191432184b104671abc2d5418d8a460e542d840d98d6615ea009cf2b0fe614247d182b70026429c97c9774807702c404f817b19064992009c2b1056e1fcc91191bf0a123e8c02e8f2b21aa3d940dd923f2b1a418c18b80131e5600ec767823328a1004e06c81511d9e08b484580130dca063401e8e309ecb1fcc15b8f2b0a123e8c7b2977582a23b3a7b2c0470466021a3f9cf2b1fd20adc0ab8ecf0fe6049a119c0a1013e488c18090d480cb3cacbbb8e31006a019407a80d701b23d942848fa280cb3fa409f86e92eee38c401a80c102ae019476782332eea429abbbc03d1d9e055c7f4577583da418c91f90d4aebf0a8c9118655082e20a2ba9c04f032e017c03f819f0546488c6c680fb10515d2603b8243254d512e06080bb1d41333e1a2944b2e491f7e3ef93848ff311843fc837b0a06130466757438b86171c5425525aa4a2a142dd8c72ae1f185cb2d478188ca47dc3c08388addf16fc379532b8a1e4caa0d4c20503515b86ba5857aa42f485c183529d86824a72b6fc6592bef16f4b314b2b965655827c6d2811f1a55828e8c65923a145968b28810a97f170c55054b98b72303aa57c3e7262d50de262919aa2c31eec3bb876110724582a16c2fd04a650daa07c5c316794ca60fb8f8aa5ef56ec4ad52798be6328224cc13b07de1264940519b82765d4a4b4c3f312d145963d09274a2c357dca555129831259ba3cace9f0f8e196c19e83e108de1e5427e81572635427e0c495b49c9346248254d51a1aa428430290dc88af0fec22b4ca58b2207fa62ac1892a81310697b868888af115c2574c298982342a610d32918d5115e1fd88c90a12115a60ac6470c9a194cb1d480981ce519a3c3d16122ce0e9c77b47759c9212d23aac0eb028d10de15284368e97131ca49443788fe1acc1b680b507b61944323864d0ca65d0c3a5848908fe122c030836d015203fc60a843718aa11843ba837107b61e1c5d7865f101230843aa9775184d202619f96de8f0f197c1b683d906e20f6c3598461098a52fc3c38809176d1e1e3aa93b11762291c8cd89c28eeb31046128bb5098a503a21bc461080e0d643ba975f086e31a23bac6b306da0f64673846106b21e1c673877518513056359836d07b2339c2308359182a329423084c51a15347633183f109863472652c4370eeb57645dc9583295d10de26183f10cd210dc3ba8d50982b1acc1b683d919ce11841ac8c1518d230a43c3d5830cd21e1a60ac46106b2329460a8c24994b118462a8b710b722c6c173958a98ab1184620c359182b198c1f884cd1a391e1e1f8878724f11d2e652847f06da1acc1ec8ce7091611843a58d0b17891d56328864729a615f42b9970f0c451d2e652847f06da1acc1ec8ce7016a0dc41ed848b091211841ac8755182a311432f8c412ae634ac62196ef07c61d2a620cce71882427c62a912918853156620857d18aa355284fcc3f2dde5b8262ad1650b2a083c84f475588fe1acc1b683d909160f6c65283710eaa55cc62a84610d12206484dc7792925315667380b518ae426c1f08c5522b9426e1f0916c8eab1acc1b683d919ce02d41ed97490eaa315c62c83e70bb245b23aac6b306da0f6405a83db0cbe339ca5c915d22da1d5462ac595041e426a3aac75518a9329623f836d0d660f6467380b506e20f6c245848906b25d24ac18bad08c250b465295830cae2eb4344881107c216e4b318b24a85b329432f97752e3e118434488170e6e0e2419c948928595dd61f185b508c21a0c40b86db29915d2632886470c9a194cba1c5a90b9a5a6c2d8542dadde0cfca1656ef867e30fa07fc0f901fe00c2137c5c104dd51ee2e1947aa5df199c977540588ca5012a38c3cd28e11bfe06486fead4b05ac0864cf18b7633c204cc0770131511e2e49446a9d712f4a75557f8d8655fab4ec6c72e8553a61e096eea97b040ca74422b845652f272fc0d11cbd5a2602081fca28f16048a34fdb81863f6a019c0bb006559e6145967899ff0f5c67f420b8856082a673c4bb19cd2c662e58b18aae71724ab9560180e65a22ac8c3f32d49555e3309556a53b196c94e556fa44a55baa87c5c92b210a162e88284a3030bb48c055078b6e541a941c5c32505527e2da949ea8ab173ca2a55038b86540aa55c2e705c14cc634d9330a7a31724b00537f8a3252aa9bdc325065e10925d6cbad098e2eea90dc4ab2a1d44c6025921a8ef705bcb4e41d1886a015c3bd9749039e074493d477ba63e1dec37681cb00c90c2e18586b09cab19149e84dd99caa4dec6ec4e55a6fe39548984107820e43b2b9ec6430ca21924b9e57738d86165a97ad2f50a610ed61a2847107695dc6080971889ef) (ReplayFast.packedGroup 6 0xeac74c40d58cf6152c15c80b901aa3d3c7ff8ea3202a346c217831906ee01cc1e79471254a0d748088ff726863e4a06ac09b08c2256c33d854b057202e4051809f0212035427491ad06ce10bc9c08709263e0d8c1e788891ae50d8e8a0837706c50d9e2a58f851cfe3ddc03983771fba05a47b893431e890356230850301aa10ac1e68baf12460ddc6b98f7682130ae427684f109d203567c1916d1de210bc1e780731ae501f602091b9021245546d3805b014245cc04d819703be5e0408684610ab201f41e591490742447203ec05b008246e405091730136065c0ef9781021a420c0848f7d201605ac01e8ee500e6025c2ac867b057202e46b986d32522035406b8fb91e6e5dec163807c8213016c02091b9014245cc04d819703be5e040869083007a164c33d8559092a025c15c80b906ce39ec7508ee71d7e3b7c02a816b09ea5a1c1c097750f321e5c9458771001204221b3c041007a065c0ef8593237202848b9867b00b6026cbc08559092a0eac86f410d86ce043409290ee821b0d9c01e8ecb08760d9c0868097008246e4050917300b6026c0cb81df2f02156433d82b9017201cc36a8f13201e345c06b83c50da605cc7fa8ca320191b5621d8367021a010401e819703be164c8dc80a122e619ec02d809b2f02156424a8097057202e436a83ab1e651b560b5807301ae1b4c1e2900688770d9c01e8ee5229e402c09281571e6d0d9e02091b9014245cc02d809b032e077cbc0803d0b2619ec2ac8097092a043421d86d51d9e0d9c68d8041237202848b9805b0136065c0ef9781007a164c05c82b90cf6156404b8495021a10ec36a807306ce3c5480a80d7079e1b4c0b98ff72022328e16392bd1e4a54fa1b3c073032e01040ef82b9237202e401e8ca3079e0d9a651c16b0da6035c79546d5824a43fa24ac53f03fa3dd4baf443b8082065c0ef803d0876488c0928ed08877065c02081df237202e40509173012e04341e0805b01365e042ac867b057201cc1d590e5024a125468a8f1101ae1b4c0b98ff320060b1c821843b257a54fa24ac3c102d61b4c06b8f28821b3c748418f66812f164c01e810d012e12541238ee722b2403c0ab81251e71125685f8fd91d7e049479140978b2604347db8041237202848b9805b0136065c0ef86d10146027c01e86d5037a065c230810512b63edc98a809701265e042ac867b0a960ae4ba982a32f124af432a814309d612548aa913707023a4a24ac4610a06091c7d28f9d217642d48608381092a2eb236ac10d0082065c0ef85932446047c7bf82471ebd0e860cb804103be46e405091730cf63c2c1639195025508be8c1979b1739043602091b9014245cc02d809b032e077cbc0810d2d1208bc368965b07423aea117c05b0082065c8dc80a122e6026c0ef9781021a5a242c981052f2608bcb2d83a1007a3ad2117c1970da9043602d8041237202848b9809b032e077c2a58e7d045e0434020819703be488c092910a86cf45ac80a8ef5024a055c79e410d812e024c15c842f021a1c2498f8367062e4ce2117ce7d00b601048dc80a122e6026c0cb81df2f023b1498a80930cf6152c15c8593048e08bc21795cf06f60ddc85b853f2ea508be123805b008246e405091730136065c0ef97811d8a08bc98a85590cf6164c01e8ca3058e3c748978ec09e3b01040cb8f1f03bd328e1238ca31faa42c40ab81251e4139f62c98e7d048e3c747938f0b024642c2793c041032e077c2c98f611e3f04949114f1d9cfa091c02d8041237202848b9809b032e077cbc08ec5045e4c542ac867b0b2600f42308f1d1eb60b1c897812a9e3b091c2c9803d1e16047c6518fd502ae3c8273ec05b008246e405091730136065c0ef97811d8a4c5478e8e7d1e16437273ec041237202848b9805b0136065c0ef97810ab219ec01e8f73058e410c09595ff232a0ca473e4f1d82463db2762c041237202848b98593007a5afc1d08eb49d773d547ab812322153ad675d824b048e3f3c75a908502ae049478e4ebb9d8a090c84e8ebb1fa204940ab8f1e9d8b432c7628fdf024a055c7934f578b263d547ab43a1808246e405091730ab2065c0ef867b0a96028c04d859300b60e847aa90831eaf3d5c1218f62a10701040cb978f03bd3d562c9824b048e3d5478590808743025c04982b9085e0434384931f06ce0d9418b831d06f60aac95e83a122be092c84c4fb79f6e430c12590829f6f090c12390969d273a4c06d9279200d3a4e7db83ab1d2501f6931807d208551c60b9843529c251c2897d195225d3fde0b58ff6a52301d494851958102195419995fea00f44dc1d58ee69d4f401c1d58ea6a25f16a4bc3407d80fa465495e90249f4b5e648974ed39fda3b4c0a68fa4aae304ecab8579d8276547a77ec5d91df95e6ea9f8502af333b941d49148af2f0f3c1b24363a2aa0d8c8a0495b8cfa116c4ad864b0ca63c92bcac26b04ea2a32b61c6590cb6302275bc07700e601e475b54eda3061092922c3452d853f7618c92a49e4b53b49224ec19d823f740ab8f24ab7301d4adc52a580b20f3c95257938cf65e4615182d4af1f047c911578d87e22d82bc5c2ef28755e260408f8126715e1e997823aaf0b08ecbc1c6ab0a154af634d86550807100c20080309f030cccb014f758d4e4c5411d4e7da57a3dd473e83ab1f0104260b581089e47)))) (q (q (ReplayFast.packedGroup 6 0x22cc057809d0b06559414b82770bfa243c002427780be223c4b58d4910a50016030805f00b6428486e90d11c52416c13a826904ee001237cc0ad01560bfc86d44c38cc2594a21bc46726e107be0f78e108833040497f432182020c8220bd1b10b550c4e2d984951501019618984c324260a9c329841702020adc0328425009e00c4afd8c8e80cb10dc189843b08fe118408092130ca658a4032864725ae19443269223082e0adc35784bb083215040e1801d09c21be4540954305d6476cac1910c8df312541cc83d7016a081c2d5456d8ada398cb289152886f0c4c909865302020adc37c843708491be6027853f191d10de08082b7087610dc911921308fe202436a85678d5a0c5221bc1012426194c1538417056e10dcb308f0f084910de20b810124460adc90986530c8e4b5c2b386e709860a9c32884370df216342c486170af51be629f83372349159e045830f084a1b1c29f858c886f10ec0809213086e3c3c9bd4313898610ec23f92130c8e4b5c153841702020adc0dd81bd0062159c9bd86f90626163486d46f98d5a488c15b8809062a1b562c981268acf040415b86f9037a484c323865125ae10ec2b386d52c8208d477485ab18e2164c91186d308c2019409385090ffa521c79f8fbd029640623fec6570d12598c40846f98daa040415b81bb098610ec23f9213054e19449118417062a0c3435586ad101253b40939661007a16a412c823a8dab040491182b72426191c96b84c3037a159c36993d70daa1be404f80a32a6e208a37cc6d50202488c15b92130c8e4b5c21d81bd0ace11fc93b86f91012049a37cc6d327ae191c18988230bea0f5c49e830c8dab0a0c130830c8da71944323864d0ca615dca7d8f088acf0c7c2c644c38202488c8df443b82020adc90986530876108224ac5a90b5e096cb4d443b8d5a0c542c9813084b3096460a42d9816a0c02032d6832426194c0808065084a12ec211847f08c210ec91191bf0c8e4b5c1538417056e12540e0935b011e159c16c84c314460bc42b7c5c72b15130e32b84c31526288434392d11021130e331868310221ecc32886531a3a45e41ac838d066d0b665878b23165a28bcba783e1010a171c65e82d8892b484c329810100ca0a9c21284bb028e108c23f84610876191c96b82b70356488c2b7849515222c1c5808b030cca170c2618cc723b6053c8fd4495820212522b7cb3f161e0f8419f93231f66054479a456da78a379472c456987c20f94586406588760404909864725ae0194587849587c2004a032c101056e105c9119213054e46fc02784950ace0c9c0de8339035601945488b070cca36fc6dd890d161a2c2cab98b0880cb10ec08082b72446125420383e100c9125608082b7009e10ec91191bf24260a9c20b84950ad2159e018890f0acd15a619c92130c8e4b5c1a48a27160e2cfc1f086572639159e44a8030892b040415b8417009e499a21dc41708760ce408082b70356484c153943d244646fc027803106922cbc2e1864725ae2cdc298872d102e4baa21dd2130ca6040491182b7152a191c96b8b37160a19940d5842308c210ec9ad8b2f067e170ca46443b8202484c3299223152a191c96b8b37084611843328a250b8e0bc48ed4417854a484a202c6b31a550f3e2df92c28797038420b9130874b146c0cb85428743443487983cd21e63fbc8818f6b2c8a38da1b5c03f23710d9e241850286c70d8c734436586ca05440a68f1486cb39b40a58ea286c73a540ab814b1d050d762d49622858f04640954237897212f4202422fae4246e2109c48f03cf2e7488441df9daa055c7f741d3835e048e3a28cf0821b31342628c5e8213559c90c40e9878a0f441e5915c812f0c94021805b012e043407481db2372026c088803081d3010c1928097021a0d3c084836d023e048c059811d01ce03a421086a92e01042672f8097021a010c0e9807d00b60dac084410d864a55241b78453089602d408f811903ce531c91686a92e31025e19281d300fa025c72f810d074a5524add836f2b5a02d405981e7298e0fcc23f8459060219d4ba3880d007a58347fc908f14f229fc4aa8a7c821b025c72f804303a601f402d8eff02130c941a7856f0ada0db41f9847f021203e4402922d0062575c03f807b1f0e08dc10993cf10f504261a78d210d5e34b41a84097808646e419293c70086016c04d80a305560dbc1b682d503b615a491b8f2480fb01040cb91b903be02848b9807d0cf6026c02d92230546047cbc99339246e322203ec1970082077c8dc80a122e6420c08480412372016c0cb8593014601f437c809b03be02848b9856705463c9433d92bd2a7e19548c180970abe06ac91181252bfe470418a85030d56150406a916f175a1314a4795031741042602091b9103e5e4a06ad14522ae0dd48b440978b2601048dc80a300fa1be405091730ace157c0cb81df08c219ec04d805b05464af47928655238608ba03ec1970082077c8dc80a122e619ec2a580b90146027c04d8593007a016cbc08559012e125408684612106256c03e805901aa0dec084835d06c63d747a58e790c0a01cc6e08f7909d63dbc16392bc86c70dec3fe83ab254639d4739879909ea5dd21aece8107563dea084c3c106f60ae437f842f28e20d94951879906ba0424753435d88c213b42748ea507564002084d7751fae) (q (ReplayFast.packedGroup 6 0xe3452286ab0d5e52742828ba0927b08cc2cc8b030cbe1184233893d1e22505c6708bb6927b11842cc823317aa24f477a8bb1097220cc26b8c9108ae08c41ca8bd29dff118457f959508ce12e458095fd09ae324422b8509065a1172581d2e116061a244088ef5013a57dc5d44ef5974623b474f4b03960e2c343e6c5bd2b151a1e14e865f23161a1c9f68811101e206c67b816d0eb21d3c3b783d12bf20afc98080c70f991f6687d875a8b3316641758b0e8b330bac7568b0715fe2c3478e87d8892717642cc423384662c3c1758f0884672c0c77a92e109263c7c7908f2304662ea477f8b9e8467197c230847104662f0ca0b9545233508ce23085bd0de64acc8c492c109824e1411886b7250257e42ea81f702762f045dd8bbf0d92147411985049e474b8478592810ec223b43514f219606124c78f846125c22a9c5f38ab5155e2aac2de83ef2a8a47fa78fcb07161a3c462de93cc89274b8478886651e3e0a748ed868910221d649408f0b0b7a2ea42498bc29e3f2c1cb668b0c96073bd458182eb1e3b118457f959508ce1b245808cf9062a356426d850296070bac78a86650d0620443d08aff160649d4078815305621d542c68fa69e2b0bac5484f13a58e20ca249cd0b0d0620443d093a7092614a49e64f11a5c22ad4a138aae813b02749754f0b82762ef277acead1e123ab477a4f09a5c22f5c5f18ab7161e2f1477fc5bd24693bd6975881125c223b437a4edd9e62055c0a58edd1f5e00f428481289de32aaca188aa8991f323cb478bd48be717c42f980b681b303646504ecd83f23b32773c659249d3b361c883f1027650ac24e4ec5820234fa760c39317753afe08088a69d7704049114eb59d5a2d545e381891d45109621285fd07f20fdc0dd81b500613ab617782eb15d53a9eb318aea9bf3373c70c82191bf139767538dd59baa0e9c1d18ec89bab43841d58ecc80b7016c72e83a307563752753cecf075343dc1d490e29d4b033c14b4ea397ae2d54b638aae9d43193c32996e09d33198c94243cb819e0232002c00507953a5600292bc880700142014e93800a3c92741c0052f11019600280649d03001489840ff800a03fa73fc005267139f6002973e9cf70014b9d4e79800a48a273ac0051d5939ce00297389cd30014ba04e5f800a4eca72cc0052a69391e00297169be70014b9a4de5800a54ca2f6c0050bd93746002970c9b1b00146c64dbf800a59826d3c0052b4133a60028ce89b330014b194d73800a59ca6a4c0052bad29760028a5c9a8b0014ac64d35800a5602155c005055534760028d98996300146584827800a209a68dc005240d345e00291cc8f8300143e04d15800a4692667c005235102de00280b6806300140184cc7800a460a65ec5b70b7a2f7a651c2ef05e228c2647c5c50b7a294a614c38d096d2cb6b2588109527198c1f691db0d0620443d097670a524dc23ecc345015a18cc31a87d927a9288e6b3863523b52886151974a92430d1400f86330c6a1f64490496bab2a2c3a4adc38d2ae524f69f18bc6921f17142db8a50921b1474b0e490983ee16aa091c1231b1d240e91094ff2445166636d85bd0b3218223edc275138d048e09187da91fb06acb3c48f7819649b2479c02b2a1102be5838b0f152202bc58248ed8b7e239e2e18bd491bb023c97980450849011e04792f3008e5da246ac101084922ce2c58d6c912b2eac1a28bd6911f00142019665006109f6002827c911311fc66e488784e2260a411c1f72e250e4e0808cdc84ff09fc1c94805a43a13f2190c1db2a8d016e7238dd080a30de4838400580b6208c002921100b60144b27943c8157143c667406187da344a02fc1bd0ba64b2a02dc05b2b110176364831480b7240c02d832101564e1a02dc32100ba016ca1e805f08522424247975d270e20441f687a1081a03c4096405facaa0c84030805f00ba243c4738805110e39546148d44900b239c343880f0e9e20443d09387272210341f5863d18521994487806100ba117c33c88f308d7073c15f432188d6595423f832088d72014214943d08d6243cb268d0a8bfb17f415a487b83d2388a432c2eb23fd1266175849890a717342d541cb853a072c15f48438ffa0ad241ec379201520de1a0850f27f2506c9ea4227810a089a411c48d26b92016244935c8ffb194c9e447c989725cda37cc4bb1a691b6624883988bfb194c212440f8b9a1ac21dac5b925090bfe33286d884ef199494241d185de4f32057c665003d02b6341809da8f6204200fc5c30769001600288b3003e4df4080937d01e2240c487883d00c2017c02e805b270e02b4a1e88e70f920624b138f491fca3f046f9809d09fa0f340b983190072221c06281d0815b4e1c48180aba6fa03c4487805d00b604bc230848323e6237204ec90f267a1a84176886526ae32140de88f3035651bc476401f9166001404e890300ba016c9be812f003e4e1c244841b287a06247f1401fac92017402f8e55121e007cad8963f11b9027602e805b025e4df404e8101270d02769be80f1000a240c48788870cca118434188110f42103c9fe83ed287a120c46e4005a0aa02b405586f905fe514c0028581121e017c4798d491085001600294531166243c47e88ed0b7a0274a1288370db65574304409d80c2017c2ea85db0bb223cc46a88f6800b02b405582ff0df2) (ReplayFast.packedGroup 6 0x16d42e08a509e7f0bc417789809d9b0a74766477589721dd279ec46d08e62fa279cce5f0ae53cde36983691a893c7e8db8f1e9e6b076c1694f338b7e52e2798c51526aa0c94a524f2b87e61454ad84f29823253d2793ccc7083d3c962e38a409e2b331c78a4f238d5e5e0a790c5d32ae93c7e0f0825104713c7667882790f4939f607f8e7c9e2b03fcb144f118a92150cb0a8651009a352a785c5c714653c268db971a9dff17ac9a24ef583125612778d45104753b760dc8e7e9d8314648e34eb5867a171c6b34a3b94760ba457a4a1b85de0bac1788a1a9d4f00bc00e81c29d475c749b241a7834e16b274ec77501be12d2685c09f29f133de34d83f50ca9338617796e298830ce49b84c29aec20ac25ddcc9302512e7e5d8846717452c0e36296d095575a8c2104aa781be051a549c5c7232d25ae078922292d309ac980495b8cf6094c12a902e920b100c6f2490184622e3247ec5c104e25ae23bdc2a324461f04157473d85de3a7a1fec3fd1cb112ce1788a4e846708cc0578bd7156e2c3c32c84b305d61cf45e7877b0f1a2f14b4e893d14aa1714379478d85d65884262813b2ea11dee11980af17ae2adc58784b30e7a2f3c5d5829d0ef62f1417586590cd61e3452a85c32e121bcc9598bb9258213041fd9281068a04cc61494588f1b0bac32c83450b861bcc96095f903ee23f48e9473d97ae2c3cb418bab0e7a2f1425c869b05d61b1c89c973714aa2f840fc85112bf21d6c3c297248e7b0bac14e86590cd604ec1f792810eb61d7c3c687770a1e144439e8cb48ef719643359621098a0fbc41991e90f66143c288930f0e7b2f744ad8be0896702bc5878bd716ba12cc5e782e70cb23102259c0af17ae08cc36285c316ba2c3c1738659156e19ac2598461246a2f1425c8505ac1e4aca259c0af17ae170c5ae8b0f05ce196455b8901120a48d42598bc5154e2eaa259c4ed05ce196433592352efe469cb6086ef256606040c2824707a21e8ca219522842f130409b40af842e01940574137897a04da0c6c47b12d104de23d8504815f1dec1198217015e04dc0c68ea288630baca1b418d826e329417586571746119c5d88b0325021d8435185c72706293209bcb0712d6170c9e682f127062872057c77b0cca085c11986010d122044407875923121d3c057829d19ee0bac8c58e9d057e130494095f9020a04dc259818d03260f440b986650cae5cac55585b703fe368439c850f25165d9c218810a831b1d6417595f903ee4a0409985d517462f1c7858e9f25b216445d88bd307f63e2c372818d08bd12ce34488110eb20bacafc81f7250204ec099829d101e1d3c33282bf038a33dc8c583d11d3a05cc26091890cae13b45dd873d0972232425984b10d660fac322864f2ece463c287851117b21724286473d85d6199432b8b9f2e562aac54985b703fe1354391873c97770bac5d18f0b1d3e1a6c25c85b3197102be11982170d1220445838aff177628749c180ae97770bc4a4047d989ae320a3bdcaaf1e2a0b0a10bc2331d5a085c3bd8d0b19c23a9c3ec82c316a91f66230939903121f64260919b1d811f669cc81890fb204cc09d93b717753a9e7568657160e2bac6208b0499c33ab43448ce11022203c40d8759127a1dbc940813b16a2427c5dd4d0b9a1612f4362846127361412685cd0b0e77130439d4aad897a5a4a3bdcead0cae2abc5488a9b0ef62ab4620c5c3289d1dee3bd84610cbe195c36284bd0a0a13042e192b28ef7342c62084c103122ab439dc4890d8a12f42824217842e1cec3bd95951d475b14652c5c319b51dee756877b05862e8c2338bb116061f663ec9280960704ccafe8f0a8ef73ab41618b068e773ab455782c38b864f3210bcead1606199439d86831022203c40d87590f421d3c3b78d0b23160f44670829d250257e474e82c3057e01d40b780db0326092410b877b27da0c1484f814b274223045d0477b8cca1a0c4088657169a5caca408a93194a48ac3bd4ce19d5a2bac9f78b048e772c0c3328ead0d12342c8c58811101e206c1e887590e9e1dbc670829d250257e474e82c3057e05bc0c98249042e3a8c9f68305030a45d4b9594810e763292751c1330cae2d3409d8b51152657f45a742178d12206c3b78d0b23160f444088ba316aa3a7c9f683050b22085c0c28d0299c33ab45838aff0b863a7a581caaf1522197c2e1972a95570ba4a404687975a13142668bae846708cc3438bd717c62adc58786590b7a0bac91a8bc5154f1bcc49ed1892582486426087cd25012076a42875709821f3609993b68d0f08cc03287cd103a08cc17c868708c22a9c7888b5b127a5b1a553c2f904663a8c49ec1010b1a3b72343c7cd0cca24f440e82330d06204440d87590ede4a040998aa71a1613049db868702762f0a343c6570b7a504c75392e70d0d2a9e75a84191e151f3649e881d04662abc55a85bd0f9a1184080865719ba2aac8cd84c51de24a1c55647cd8f9a2ad249ec81d160e2c342de82771521207611980651d5916c60cf954c8b3307dc2864233a5c216641198bab17ae2f8c55b8b0f0b7a1a8c3b095f903ee5b042ea85db0bb22f745f0851d0b625afc1a2838d28b22952119c59904664b8458184610cbe3bfc49e8ba3154e2ea42de881d2bf207dc5d492b32d821bc426085d50bb617643a08ba5174e14742d896bf0b56))) (q (ReplayFast.packedGroup 6 0x204440b87a10db65c445af4af796de06f421386650bee1a14a6986a1102249641758af115ee0e44a2f44d78972135c7bb4b6f9476199495687d31a825b3c7de4b5f96d62d6ca668b809477109c7ae8152884f109c51d8a1b16be11d453d827696bf3d5413b4a3ba1f6109c0a982ef0d02199493f8461020234fc19c8ac51b763ef2466ca1b21f5109e3328b5f05de19945b7866516be28ec3328683102220643bc88170db61e843c18c41084e1a8480a916f1d5a233419e81590825109e562842698832b140de960b0d42310480a82851d5a020cae24c41958a35025cfc6570de92dbe50d8b5e947719945af81531f7a199434188112a5a06ac801847f14752d7e2dc91da92031a14480881095df1a045ce4ac582022e1251dc65702023dec8d649018cae3382431c13b2b651c1e0de87068e970bbc13b47078e0e4dc22fed5fb0bfa0d2c69a415382a60bbc87d443797de11b45d443f99c5e38e42ca8e18857700f464a823e82ab3cf45cf41538cca1d2c0a9815505761a1440887a107f244c480c84371d3e529c651443796d628ccb7389b487f3553c3328685037a174c1fc85150a8e0ce421b963f16f24154b6b44378d0a205c36d842796d65c445a643f9902e1d1c21b8b79234a26da15dc489083212f40808b85279257ec1fc94bd10c6345469a41558cca05543a581532a9e1a0c408875905765224a698339037a3db4b1e8aef14690aee332954f0d06204421382bb146a16ec80c42bb8cca1a0c40787a9102e1d1c66b890123b6328c15d8f78920316ec7af82bb1461109e332954f0d0620443d085f7084e10dc5af8b75081a5084078829b1a9510de0de88170e8e20443d0866519ae10dc383c8c1067203c473d971482ab054c2e7874b091204049e4864b2a15054e3838b7302aa2d9433284670d0620443d088c1101e46243a586571476054c5c786651201054e2fb8b7d0f665b8c0a994ca8e0f199428885b7233a06ac342881102aa195c56282b505361c1c5b78c40958b19942db8685102205545628c41a0223f7a562c66502aa03c434288110f4223045624b6f87da2b162db8d412509109e5b78fd682ab1d2c2448101097a108421384190cca0ce41f586570d0a36ec4088b7d0f661e0cb7185b9072205548c8474ba2ee199432b86831022205c40788190e8e1ea43a58ac51882438480692850b7644c45198a312c7e0aec19c94891ebd40368068a39280a328a620c66522ee1a0c3a588170e8e310482a915f2dae2de28afc1bd29a62dd48b689b69cd30ce47344c418e96199456283b5037a45dc34188110f42457c6a586511a823104b8a515fa2ee1a0c40887a101e223046a04e7b8ca2352a66bcb4d16ce457c4da4ac5820216e45628a1b170b39ec92481bd1f1a352cafd834b1a891d2e332874b22ee2dc45a78b730b6e470c66b474ba2ee1d2c2dc8ac48e971a0c40c877923862e143a58b54a3871a0c40887d32a963ab28d6c5110fa61c1c99683eb25a52bbeb7d8aeea3530fd4a9d93b69ef70a6c7bd51a5aa222dd22fbc69b097217da8cdc5c31809465e6a282aea32b14544495185999a254a8c1c26b14d545e61368a34a2eb08f4a14823ea2df4614ac5516d839e4bba8b5c3491a89457e28981cf06b6154a8aec1ed21410a362e880a1051a305660a8238a29f0c141318f20a283401c94251318b7616d45204f678bea442a51dca3b1ece3a7a897c33d14450aee1f68665057543ee2dc8276a03340647ef42bb8a2650841ad8553057610e2870ca3521bf16ecb694f8da62639a4b8a8651210d39f692485d32c3258342a4834b1cf93b0628a8ec092b709444ad4d6385ce3e32490c4711241148636286248197032cbba44818902358a0d1c197034506ce14581b28273030409c43218a420c82865c4db06cd0ca619496a8a187195cb61480985922022216c669085939e633c8e78a183014c93d47e78bc21f9a85fc62b2a2942c61ee93eaa13b15fcb17509984a25ca284bc3fb2769306e0b68c1a8347006c0d1508f8b8659aa842d2552d2d350e1518d429cf7492473d4e69a49239a2841c2f114bd28ae17882eb145541561779010943f403417682e7143d40be1788a0ca0330bc451a4a8f85d62a3a80ac2eb15e540461758aeea01b0bc4519500785de0bc451f5003815a3502800c2ef05d62be27ffc6451d413fe633c86511ff23512562d1db04ee2b127fcc3690af53fde81595509fe720cc1184fdf9d3e2d7a7ebd78d16bd3f5617582f112fd3f46ab382309f9f0bac1788a269f7b0bac1778af49f6f25cc66289629f670fc426691fe9f5f04bc7c1946682ab05541dc4fa58d92142a7cec2eb246930be6038467185d3e1e3318665158d3e162dc8c389f0704c406e812e9efb3fa474d83ab1fc53dee08082b49d8f435486983a71d8d3a163ac876f289939ae7358e852de23e2251dc2ef147528a617882eb14513de617782f114793dde1fd88c9095e1424a1f845c9eeb326c0bb8f7390ea0ac27b8c03b062205fc22f4f6f82fe05ec22e4f6d94662bb4b7d8b689ecf5044a3b8b8c9ec700b46b94f6182263b02778cef104713d7e5c985bb14793d7625e97709eb70d2c1a480309eaf0bc45294f558b8e16e452840af8d0202ba7a7c90f149a16ec5e94f4b9e960b9c1768a2c9e9729041748afa9e93587c1804f459e8a2f7c2dd8a529e8b) (q (ReplayFast.packedGroup 6 0x73c605487790ee10ce032843308c228ec4bb8c7d17c2304432d93bb08ca31a461d805d19f2094c50a80f101ee03f43fc8ccf14f6258402f8a8b151f0f8c19e931c94f732142c9967492c325dc53d869b12c11fe65f0846518764eec6348c7d12ee11846398d0106821fe42088c79106639e45739545243128ee23080650d86484490f97732486281c21dc43b176a2e9c2318bca940f3ebc67c443b88764fc42328c2488774d4c5ff4433940e44245038d7f028610cc4bb843b199e28ec02e8cf904a6285407b80fd19d256c453dc58b0cf239649a08f491ff110ee50381432c4a30445f08c3b07da28ec02e8cf9142a03c420687a50db610ea51dcbe118fa31a41f390fe940f050c219962517c231f45038a3b090631a41f3801317c231f463483e700be2a2c07e808f23b128ee02f8a8b18222f8461d848f07da017467c8a1501e210343d2874107c60cf477d4a07828610cc608865b140e2f8463e848318d20f9c4bb8ccf2c4a28242c5851514760adc5a481bd05d653145454a3b8cf2120c634897701fa049409082010caa35145a4836905d6349c22f4a07828630445f08c3b091e017467c8a07142b0adc7ba92f91d11281e02e83ed01e210343d286db2c4a10ee131951318f910ce0a18be1182231cc1a0858d069a439a0a1c143091610ea0a1d2110d86050c96f91c525ba123432382b101e204940908311062a094c4d686cd0866017c14a80a31a1627de1b983a08d9b2ed45d38cd1179510ce3618143238a0c54131848d0d99050e36181432afe5dcc2fa910b0b0e14fc9218eef27e9050e908848d028610cc5e58bb517be4b845e985bd0cd22c2c1759708906f1e046128bff18c220dc62d44338286123490889f7056e06ac009843307ce30945ff8c5b0b7a28061a0950127f127de24692110d8603c418a82630d9a26b66338c3919a2303a366c6cd10f3484463887808d9b2ffc3668c5a8f030f9c30787f70fea462496c8bed264a30b20a1c68b0d8615fc299814317be2acc5ec9233139514ce6429223054606e409083112b7e0b5a0a1c48d0286004c1f18433a96e319a0a1c57f091a484436180fd024a0484188831504a6050c2d9853d0a7614cc2e982af1afa0a548df8653193635140518373066e4364083838d1cee10cc4f18879187110ce1ad843318c2533c60541438afe1b0c18a93d9024a48440a18ae5187231dc50381cf06b626b4703905f0706552482e41438d860c4418a8253024a03f42bf848d242228544fb89d91402278c1f3835b02861e0419c9358942b0f8c4d6c6c306220c54129857f27b2049407e9211028640e471881eb20c5050e100857f0d160ab429f8537037206f497c8655052a3b3c04d809f0146438c7188fe9029a3a540a1837306f23ee24b0cb49286a3322480c2eb135923362958c5a8d9b0d041a683e321c518e61758b3316521314366452b8cb61bc439683410a5618e46b346b5862a1ad41884879959648cc6194877973221dc5cb8b5910f22e1c1f3846f16d2040400948798d824ad45bb8465224a2da243bc8770d821234349867328123d9a43bcb59172e2e1c1f38877002643fc8818101090a15fc5b48b7717260cf41ad878090ef2d645c383e7171a0cfc00990e302020d323ecc67d090604643ec43f78b6a0fda431d08921a6436c2ca855f21b9210e5b2846716e51c1e5838b1d0a9e2ce225ac3f523520c9c25a44d79b12397c6d34425898e2fa21fbd0bf23b5054e21281530e0e0fdc55182ef0cbe4bac94288110b66171c2df87a1142a2b9456281bd0bee2afc56884d715651c1e0a983f715462b6438384248e97171c947470783121c1c50a82ef0cae2acc23a95f28e0f2b1455f84710d1220643bc9585156510960a983f715462b742e181d087ef054c2dc865f250a0a161778a8e84ef0bbc817415382a6171c1fb4153884a09dc0a982850e0e401c42186650d0a206c3b7880f231220443d084ed10f221dc52f874b0852509490c966f060a0f44123818514a211cc19e93a70302548a421c6650d0a204c32b884315121bba421c1012c52192c743474b94be29a4a538a5084ef0a140a990070cca1c1c342881b0ede09dc53d8189060d1c1e1428153200e199451f86dd8b8e4a12212c28515020fde0a982850cca4502146c07f00f64932142c1530cca0a1434288110f420a341fb87590ba6206c3b781bd289a1d2c2df842516262d1c2fb8b0b1652135e23988cc884b1a1440c877916262ccc0c484712b0a2c2a1fbc153050a0a341fb919b18e2199434288110eb2170c2128c5b0bee31244318b3a884b170c0c484712afa2cea1fbc1d105090a3633286851026195c56282ef051a0fdc4b086ee851b2b143a586650d0a206c3b785c32252316a142c1530cca10942e98285037a2b145b4828d16ee120c26b8b7f0e0e16fc5cb94d316b22e4c23994650dba2332383d00125090a3633284671a3e1c1a142c42502a619945c381bd158a2da4238868310221e844808d4b200219441528b9f2e2a16fc5cb828d19560a12212c153171a170c332865714761a12208c7d30f4214ac31c841087ef122425e8101084a58a442183f703760d4251dc8112cc62be2480c0f101fa03dc7348412919b49d49d380f1067235aa213cc971ee5054e4668665120243ec51d8153084e120c3328af709ae350475684730d06) (ReplayFast.packedGroup 6 0x53c340848f046e1cbe36486b4846f05540de814f0d02123c67c8a8f01ee01741298295013608dc0e08d15014647c40dc895b0bea0dcc3978327279d1cbe2fa856d280e444211bc155029e1a042478cf9037a01741298295013e08dc6ac44378cca2a247ea91da846f05540de814f0d02123c67c8a890b162a3c09082ad08c206ac33d82d7038a08dc7ea958a846f0174131930882ab053cb4a81fb174204bc0988f8301e20ab40258bef19f2281c16582cf0e5e20a40aa81c3005e066c11b8fa482ab281c02e969503f606d411a8af9197215d425c8b9702aa3fdc5f284372eb20fbca834b9799322e5a5f7cba1029e5a545f4c68103cd2eb65ce8ef9228a0eac8b44ba1829e1a04247805d25f25a541a68b9fa1ce3b541d59102972f501c8c5495b813635cc674867b12b636042b886a72c2d256e02f867b12b62be414a8d8124112e4e91182a30cf6047c16b40ab97562f740558bd6971b08a4a6b4b87990a2dfe15b803f16df46e45afc0a1013e0344180830c968f488c1518d87023e3952044c2b701fa0abc1528c8527f62b9404f80892c452cee2b08b2999124754ba54af98546288464491d495cb04bc01d93fa861706f4151867b1b0e0b4c129830b052a12fc04d8e7295b336fc19381b906a5240e361924312052b461308f48957f23644748cd111bd2a3e15888099012049a299c6c30a6648847d745338b0e06e40e081bd04a60a5404d8d73005a027c306853d0d861a2c2999269023a330409382ad15ca12fa028c05107060df4837405180a241d250acdcd1c1e02fc50a4a7bab4e270a50acde31bda382cadc8e1293ef5bb4706497b8182062a498c04d009e0ada481d7731187049415b47b9a20638dc1c190e68c0f17643034107820e2be44618e308b2b441487b859521151e7e3cf8e3106f638b23cfc37f26c1183e8b890c90c0a45a22a7ce3722060df4879442581fe0ac218dc39113e5053e0a7860d0a9e0c6c5dc8be3175619a42da865b046220ccb318b0e863733e402e872f0c1a098c18d84250c1e27dc23289310bb2285407b80fd2db233a476b835d010a29b2307ccf906361cbc30744258b6a098c481897b08ca30c43dc85d927790c6e67c805d0e5e183461e8c13142a0fb4232866901e203dc07e8abf081a1e943cf872d04f24b0418d842518e91cbe95885028a9f053c3068cf900ba11842a7872f17722eac2ec866907da285478986b68e5f053c2a784610c1a33e402e872f12f61454230860d19f201741318a1501e203f44fb865b06ba29ec5478a6c86bb5b649ad85d3037a0d74a638f05047929ee1f685b52e9e344a4fbc5b517e2176433483e30c1525ee1318903142a03c44bd929b081a30c43cf85d924e525ee2da863507da30c41a084111fe5240e2da8bf10bb219a46a6472fa90e17d42c591108d7b07e4531454f88c2183467c805d0d922f8c61e8c13142a0fb407880f701fa10343d2879f0e5a09e43a39189258219a42a7831b18ea10942ea92b10d7a141c26684b918b110964bd8e5f00ba098c1ae8a8d084a32140d58cf1169510965468ae92df62d2a1aed35b0ba606f4144834f064e32aca63835c86370d04212831b05365d922a7cc3d0cd22f8c2a78c7a8c1b01743649639091a165c2c98a06829f053c5ce848f0c1a1cbc5dc8bcf0bb2131c88591070fff587c1ee84e88e5f18342478b9d07c643fa307c5d9221518362478b9d17c631ac1f090fe884b144494e414f8d86053c90797732afe19740d585f524861094631910b1b0a38e4ab685b50c1a2f247558ff3178e1bd40de82f1149518361c2837f21d2552487a44258d86053cbb9957f0bea471421285b50c1e4f0c8858d850b0e06f4306831504c6182486f87f68c1f0f9c87f846f08d22fac2eb9104884b1b0cbb992432afe47142128ba9280e539c8854425884a3bbc29f8586884b11bc2348bee829f1b0c230814f190a488cb9182a30cee44ec0d580f1024a0484188831504020b5c1798263038a46cc2ac855f2692424432a882907d6109490a860f0e5e2e8453d8b048e5f1764978460f979a300494d8c5c884b1cbc1f285b50ffe183c3fb87d30f42363c48184248e5f2ca456881f10e5e1f4c3d08d8f1206301a0a7d36f13ee053c96f86730d863dd416c8af72d3e2b6407b80fd024a0c541008d59014a397c59c86b30ac65d2c6568ea104b212dc8468b3b0d0e176471c90e90706441259dcc27099a5c7a0a7d36f25be15fc33986c31eea0b6457b969f16762d1c15782b101e204945948315040216d413192f92e9a053c76984f31ef92d1e329864d0ca2096482186b3096e42342628bac96772bdcb4f82d91eea19cc3618ad901ee03f409283150402098c1298d59014a397c59c86b306da0cbc25b963b211a30742da83e7029d2ce62bd9043247a194c1574b29976e33445d44ae58d16161c0dc85371d2927de57286c31652191c34582b1024a04841888af713ed2ca62fa86c30d22161c36183150d6a2b649ad85d3037a0a2407e89a70a6a0d3ca63832706b92be69bc83751c552bde05a92be95cb4dbc16cc17f05b232323ffc7ff0c1d053e0a78fe895bb4ac4821414f9af63e8c0a78d7095b31b0c9b78a1506292b464ed89fd28fe2792565c12521b117e612a85f8957f521c7b34aa381e201946898c108ce319c4b844a7b85d6344a4b0cabf13b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270c4e0945d139d1586060897b0e361c7c96287210066019c627803907d2438a251c0c112f61c6c962803300ce00e4758443391f6225c43388ab11c508663638311025e0864247440da8ce3c3a1fbc0890516012c1e383f70d664be41d4c3a900b50fe607480bc87530fe46ea83a887f33b241c18ece817f015c6ef812307f202f46f08deb1bee02fc94843f99bbe372c6e48dc71bae032494843f781120a2c0258107078f14fc1a94219a64e05dcb538cee817b02f493541238492093470d405181121b1c30685810b06014464282af056e5dcc329864d0c8e0a9c15291bf01e203f418881212b9600c418f831504b2326c1478617010e089c09186cd069a041a091c22701e2048c1598a7b069a08646fc81eb20663aa41d590388433406c7578219209d089e57b83728247379c083832725d2408c86c859501920fe499a837d0dc643d47d090eb271e3d04657405181121b1c18a80890b060a2cb9680512446265c9b7405181120a2c30681231476160c2c080f10096070c1a9802f06e21b342c1828b0096070c01780272e5a16048d9861b0d8e3764028868b0622267c4b08227078e2bdc98843c799de3a0425191c8844f196c145804b038600bc01380f12e5a01bc7408a8107d610343b18a2b0ded048e04486c70246089c18a430f8756418a16cc2d91c1e0dec70542d986fe0e1c83a422788c21b1c910828b15c9048e04486c70246488418f895a8247022436381230629050e85290a306f23872091c0890b06050c091868b133e5cb44cb8c80833b0eac757412381121b1c34585830b02050c4cf830f035603c402582ad0622070c1a98315005e06741b8826315ee0e6c037865507d6041c1138ba315fe048c5224227881a24943d2872d04f21d1c6c7870719e229320a1c31f0113050c044805d0b2603440fdc36b056d02260a18903011210ec24781fb170e240c2c9927707ee02840518c7d0bf6183a0fdc143170e050c481858b00fa49dc5c98b5e82ab554461d8c1108ca2f82028c05121e1050e0a1815503f61b2402e8cf9140e094c17a82950146140c28584b909d507ee04481fb028610ec88441fb828607ec0aa858d0b16256c044843b06460a8c6c383eb1456488c07889ad044e30449e58ad0844f103468987630b8244f440c936d14d107ee04483030d0221da0aac143044e07ec6428a0702aa16341094155855e0a94323864d02aa4d6a0fdc1fb0286089c04481bd0b1a04c4078834d05b255443fc8c1085b317d48b8843727e907ee0a18227037a16340dd81b503f6281c1ae92f9069a2eb20fdc54b028602242c68131055a3e0c0fd83030cf63a0c57c974d05b2554443b42d99cce405c8ab9163078e4512113d773238a55fc0de8586828711840448227190a0abc15b82a501e203f416c91bf2b36050c32392dd0da6078c6d98a0913b226744f186652c8d050e11382af056e03f464291bf05b2566c323864d0286123c2c586c90ac10b6611382d9190a050c397848e85b3089c15b80f1055e194464280892e2a10cc2c682d9091a1b32219c227055e0a943238c8508c2022496e835d18e21b9c6d98a0913b224044eb8a2285b3191c32686530b0e16349b78c9b0d860c54131936f0112123407e80f108c226b416c85610d6612dc21985bd10f2316a219c78117fe316c31c88cc844f118404481ab08660ce4544883717be2ed45d389cb14a23d149b8826d05e21e9413c8226906f10cc54488370286123c02e8cf904a60a540518cad0a9d0d4ea988352951310cc0de834c828711840448142906f10cc04483030a7e5a5443b443388c2022421988370d02123c67c8a8f01e21ee45da91f3174d28061758fb2906f11840448837140230ec608848f227a2a2c1f68cf905e22a8c5474a0188660224361848d25be4b7432382b101e20c4418a8253052a1b3405183730ad920de0d58089037a20dc5f08c3b182231cc6808a00906f06f421980890d86123496f92dd0c8e0ac4078831504c61b344d68c71106d10ce230808908665a549ad8a8915a328acac5499fa4460a8cb40812105ad265ea3386d4861f48f491f830e811748f491f808a8ac303dc188831504a60c045688b39014a397a219c089086510de8a28e67070645a20aac5d32c46012465596d9190e028460a414f8ac25d2a044c14f011205545c383f78d0208de2c9805d042505560448b87029e5a5404486810b2601f493b92430b16028404f830d0d4a2d1c18040898112055415b80f1055e0a94642814f0d020d743738db30426281c23083f700be08da1fbc14f02aa022415b80fd055e0a94642868106ba1b9c6d98213069a5b644eb8cf9200a3b8c64d814d1f690d7602e830d091e3eba185c3f90b2a408c86c80c92efa0df401b90c1271e417a044c155055e0adc07e8c85029e5a54044805d0d9219441ae86b4846f3f5421b899f07ee265a044cc850d02123c7d7830d06221aac0444155829e055411b830b037a2e5c5f44b3b9676140a185c23702aa06f44ad830b172f017467c82531f4a140c14a8b3b897254fa4adcfaf15ca0c32185c1550372053c340858b046e3e0c0e08131055a2e741918b3b025e14dc33d830b2d163a3a185c58b0cf607040dc853702620ab45ce83231f062cec29e853f037a4be41858dd904a20a5404d8d0b1d2a1a1c8b38ef70756450a11bc155037a) (ReplayFast.packedGroup 6 0x5da46608d491a5612fc40584b6836302ac3618311049e094c157864725ba0a94328800d03621acc2ae94970b5106c605582b72ee61b0c188824f055e0a946428d971eea183432380fd01e21944329800d0af617c464686b50422173417985af096e08ac0d88a7b0d0e40ec71a81eb20cd06c615782a5190a0adc1888d9701b72b2c06d80bb81820c2c05d93350dd606c2185d05f06fa418a179c5cd19fe5b6a05fc0bf1dd90b164e089830cb62a4a14ad70b0b55089e359855d1a55086672687011cad079e3439106815702ac11382f3043201740f342198156089c179800d25f23ba414a8ee90262012c7c1821912b607f41a981c3005e149419082c52bda5c2c19142c59e462eb210ccee9009617340da828304320c8c8d8970b0a46475210cc04b0b9a0c8c1568699269608642b284d70f2608ca055c22705e60034247805d1dd202ac14ac5170b9635b441240ab844e0bcc24786c900b603dc02580f100ba33e41298f751dd20034230834d06160ccc0e18295005e149405183710ada08cc64785fb0156267c8d8865f058a476c3728f5709663f3c260878886670d3423085cd06461754776856d231602aa191c5ab0b5a020413e430b8d92016c025805d1dd2147418581fd038600bc35a83218cf65292185c2ad0d325afc9a587c104321594b01856d04650bce00692dd25be4ddc32186c326de093c35a8af71dd2173420b424f8d860c52113c00d0d32089c18a830d0d8616342c5835d037206f41798e83040e2092113c00d0d323ba4113824f0b1a162c41281b9037a3a0c4ad424fa6de55fc29942279dd2003434c82270b1a162c2478825037206f43648e830d69089e774800d0d321b0c9b7868b00b614cc156851d0afe195410c899f0d69086628e85cd26961f0419985ae83df07bc8808e0103da40b20f7d05703de407a0d9ce01209a0df48224155941e29545278e031439022685c90c4801b02240068051970e1b1c921400d801a0224037805101fa321415782a50ca21a7c363831f062a0c4414786e71936021c6d9834d0247275c05ed0051f6a0534771405181120144037c6c700b72a3c1884051855a03dc02580f1001a0224363831f062a0c4402887cf025e256c02d9109173a01bcade83dd0a0501be3e78b9d0d8e5b447d2405b859e0b2c143828f00de016c2f780bf16863e943c984b90865016e2b9864900b501be16782cb173a0c8c02d85ef017e2d0c3c98abe80b715d41908b2880a30224363831506220c7c006812100a2016c05e81551dda184c03783d72b7901be006806f0245055604486c700a2003418f8311017a183423091f100962c0c30f85070b66173c6bc8353038615b401794db279e28acac58be0817b0224006831f0d8e0c54188805100b60484156804b017a17bc30980bf1a62048e65c80e989fe0e8205fc6b307b615ac0378c88817b15d4581861f0a0e173c1ec81c3005e0db202dc28f055a012c91e91b303fa0b3417a9489190e58ac9828029259d014609080890d8e0c4418a828f063e47c402580f1001a123c96f8051157e1b3402d8eed104e0e8202dd461038600bc1b893cf29b60e82028c0890d8e003496f937706220c7c025822715ee56f42b6946106a5003604486c7001a490c5c3400d81121b1c18a800d0112321415782a70c9a186c677840d025e003415b82af054e321432680890c3633bc20680fd051e0a2c043824f054a1b9c1438617237e35cc07880510d8e0c0c247831109fe13b425c821906022bdc0b392b9017a08cc2fd857d06e6016c05f81eb01b738c46e783a71c5d02fe8119035207e15345ec40bdac020ea41928de700b602fc05e90d91c72373c09183f8817f0c2c4ec89e328ba282205ec1eb017740d41be903880b7379cb008fc120d63abc82780e9049602f2006c0890d8e0c5404486c7001a488c15882a7132e0c42006c0890d8e00347ba8310801b0fdc044828b00960f1c078828719aa06cc30b80510d8e0034090831112b60b3c02d86b300de28841ec8503173a1b342ca90e5074643e202dc08905160034090895b0d8e0c44167803b07ee012c1e380f7050e33540d992f90c2e01443008303094613b47d2850309720e7427583bd017e02ec02d40bf817e036c4fb81551c2102fe2b08169017d15867cc8f9707463e6a251c28b055a03c40d986170c362e7455f832319de0bec327857b0b1239cc25f42fb8096066c32a8e810a32070a006c08905160fdc02583c703664be430b861b00a21804181812f001a123c35984ed00de33bc27f805b05f63fa47f380c5077e18e217dc0c10ac202547a886391f45036e25180bf9f8e3f0c1d18fc8801b022414583f700960f1c078828719aa06cc97c86170c36098c0d58051060604bc247860f01b60bec00680bf0d3612e467740bf89da580495c839f077a00bc05f81c3039e15f45ec8b09149e2ecc5148ecd177d00362768601001a33bc25c92b9077a02ee38380bb01823a6a383c63921c64414ad590ec8c730fa43cc92c50066327476442fb9396260c4e189c1134a273c78e88c081b713b418182fb19de13fc25c92b9077a036c7028e170496285206dc9472c02128c7e28f891e8e3f2c7e68e971f7e036c21a80bb2599183e0448051025e123c27686170c360a2c300830300de33bc27f84b907be10cc68d816700b615846ea8fe88bf7)) (q (ReplayFast.packedGroup 6 0x2c641274289869a10da05dc58b055e0c348df86510516017c2a285251262566c2a7405182aa01bc02882b101761b4c098800d04ab111409340bb856e0ac400692f9247a16340e081bd23ce3fe44d5809f192e3a22028c15500de003417d851500a2012c15681b9037a479c1fe405185f6019400682af00a25354091962a80a3003415780fd00a20da48df8d4480a30554006806f00ca19e417d82af0ca617ac07e96d9054a1454070857b00a258ac29d8d490052095410882892c4617cc08b845f08b613040bf8461017612fc86a40bba1b202ec714425584aa52ecaf4893480a303f415782a50ca619e428a80e126b24d6c355805106210bee032806f05f50c361578db3054a1b9a0bbd4bb1d4e0dba0aac06500de05dc15b830d0b164f5cabc828b037a0554292c9c1139e27142388524882f162c2a7430d82ee0ac43238653082e5ac41864417801a05dc1588651056e01bc03282fb038206f48df8d4506d2048c1e3960928c63fe41eb8416897f5ccc1b14417861a034c093826116850bee2c681b1869a06c20bbd1bf00de01940bb80fd05f6162c9eb957905160ab407b800d19d2105c2b083550a9d105e4e689c1139e27244e285bf08e20f9491342fb8b160abc32986472b9655e414594dd25950a2e1a6823313ae0fdc89f417780ca01bc00680f701fa05dc15691bf0cf2397c72c83fd199e065c2c695790aee0f6c21e856082ef03f415782a502ee46fc6b94177855e0a94328865301fa03dc006867906d2048c2c6830d208601441308f21252a0c02028c679210a01449588417024211520aac3f70025048e1b486d281133454b0c86af2bf501be00692110d8e0034044828b00de32149119723054619f40918c8702aa19f46429675100239d44cf4155804e070ca448d42824719f415183f3266603ec0cd82fb038602a42e78537232a145c990406f8d8e0c4403780b31ab20222037c089051646fc1478287016e00ec03786d5056d01be640806f01120a1c147828b237e02dc03283cb0d8e00340bf817702aa5ba425f929919de5d54119834d0c361034221843d01fa03dc2f58f3906de3a9c6d9812282ab408419685fb23c24212037c089050e0a3c8df80b700ca1b1c0068c8102fe05dc03796e9097e4a646778233069a186c2b6406f801a1b1c1458287237e0a3c05b90211ee2191c157804b0cf21974321838d007605fcadb80f715b201bc30681071eaa14cc0aa85ad161e2adc8cf8baa8b5b496c2d6460d9faa041c7aa91db139d01be77485c90b56185c2b6806e8bfb24c4acd45fba87e3e2c42740898d8e0c5200ac089002a07b471883811c55022604485fb070a0e1c85b45fb9c460e0470f4089811238922f8cd4b037a1944ac945efac560ad22f5c251268116c61788323810a567209ac323026912ce33781cf096516b6514958a86370c6c5044595a2460e0c88b45758aae0d522b5c32523c115863c98815081914ce5ec8ab317c2380c585431f8a660c7c1bc8383223914ce88a8e3b06fa444a292c9cf139227347ea955689c71a6428e83fc89670e443f343fda8060ff401844a381ae1bea199c9830b8e0cca21bc5890ada02bc1ed8ab706c641f45ee44258d32147444944178cf22b7422f440d886e10341c283811cc510367278387227d0fe672385fc87ef0f841f189f887b702bc4e743a9990a0c021d0c4c713890d8e5f183e5179d0036032800c86bb17a4ab985b11f150d4e2f4890c8667260c4e782f127990c8e1b181eb1cd50c860d78a92863f38f41ba8e3e84ff09fc653430b833e59dcb2d42f589c62f12179c30b1c0d093e2b6823784264442115d2f90629084ea0393f483cf351421241b18f7208ca06dd3cf11f502fe3228336815713840f34051aed235244124015802a383c1c29070802b0e1c1c08e08801b00540288015001a2e1c4818236801b0054481800d0b1a162c2e580ab190a252c5af8c928157003411396dd002a240c921804124ee06e429f86ad0d9235cc685848f173a00b444781e7011743fc877837521c901beaf8823280b73e2cb2d8588802b02ac363800d0b921a6402d806f01fa005464282af27a620b418a83110ca6191c32882a5237e3dd414786e7092a35cc0438db3064e048a00ac0ab00b601bc07b80fd0d8e00342e4831f062a0c441478015011617ac2f483731dd202fc0408ad90bda2c642b682f5046502fe41088250a4a070a045c32300fe4ee413e95ea802b02ac363831500b601bc15680f7001a0d5c00a93770116103406d80bf0741036e2e4861e80b70034055805b055e0adc15382a501fa1b1c2e4831f062a185caf4832280b71b1c2e4805b062a012c07b86171dd20c8a05ed3b9064502ae0558c85001a0abc15b82a501fa06c406d93d306ba1b9c6d9821319f20d34b6c89d71eea02f206dc00d0d3202ac15786470ca606c42c685cb0ca20a9415b80fd054e5da46a484950b1634ac2f882272dba32141ae96d91b32036c0978a07081a05f45ce8e9d04561a1c3c3422ba1de4dcc71940db801a06c42c6869901560abc32386530b96194415282b701fa0a9cbb48d49092a162c6958c8506ba5b64108855f044e123c67c8775197213fc7ba80db231e2ee45e284cd1da5036e15b858b0abe036a0d8c0ab056e03f415782a5054e191c329800d0d321b0c96e860d06223dd40d885870b96) (q (ReplayFast.packedGroup 6 0x5d3c1498827129635848d380470b2a2e6a141c2f90b661a74a5986eb0a86151c195828329a60c2c19c80fd00860e3424a88b31e3637740f58f16916752cc2e38a19150e290c517890d0296358a24ad45913210c4e15786510ca60e142a386af11a9036600682af0ca20364329864d0c8e24d40a982f9062612523e7c5c7131912562c490da862716cc02883130d660d4a06cc00d055e1f3c15382a50ca2191c326865302a65da49e985cb0616125445995d501b122ce0a985cb1166054c3bf882f0baa1304b2d89310e5e02c44adc14109621ab49e847cf8f9e01940a9494b8526209c3758d61234e3af40428a42928f0be41a68369219d24d650d93cc9263596c6958207016a4d12492c5c70b7e28b2490d051204e07ac70d490d9432290c2b68a2e920709ac840482d8b7e20b2413c8272ef1240613593a491ff0b5c474c1212445238e2388a5a866b1ab419a413d8136029c14b813c91b35b7468a976887530ea437348cd88fe34fa458c085132122ae80e8e0b03d2388244bc2ef289d225628e80d8904f5e545cd9795104d087e176821f112754acae3488f81ee03f401848798b821bea43bcb9907222e0a201c5bf08051d5e173875690db16e4b2e483d8b8616fc4fe48378dce2bf4a278b36906b170c636482d966a2cf44908b14904f09b45214821837a162c73e401f95da2bcc00f8af49003171c50b47fd83d20afa3f3cc5f15c23134032813b0fce2e423fcc1af050d1fa60f193d72d59079e84382af036a079a3f3c1890ead1f3eb6e83852ed11e262e581e306160e923c3c5bf0b8e263a3c0cc5f03122e423bac3cb0c491cbe770960b040d1c7e1368a928e0f331cb1447018276358a05ed72d01791bee1368dac8dd7171c2df8a8c8dcf0bbc1758afc8dcb098ca2246d58cb62d92369cbf1181a0d6c5d5436986d22252366c0b302891af632c87e88d6b2bd40c48b2e8c7318e4a538c3b159a29b49c48b22866f0cdc018401387c6004a345c08514c519767468f031cd918e65608c1114c64e2458b4613840a0de2307c0e1006118367fc80ba8807170c62e4069806e01a21bbc34901fd0cde201833681f703ec08180310fba0dda2fec633050d17ee131949a8bf3170c35145f3a68e14822f5cbe10bc22f722d6c6592d9116a67b48383107916560a98b99154a15842ec866b1a1115de5f08391178915b6ada95410ece17543ac91ab2cb5159617386f50d461d9c3b0944c8ac3054c5cc8aa514865bec57e4545909e200c2d4453b87c64602292c53b0a4910de776861e834f213c0d3802f086d0dde0818f2684ab15141bb82548a8b444c71d837f222d0e161a5916a86ef0e141bb8e3c8a770ba41768afc8a6702d4a174525945e0b9c52145239822178460644bf98221af458b40bf8a3e02fc2b8445f8b7e170c63a44438c66491a21bc523050510ce00e802f0102189c74a92ba841b169c10644258cd61adcbb68834882f105c1bd83871cb5105e732837f22a9035606a8417227e0dec89a441787020ddc8a94337872a0cda206c5d918250ea66a0846720a90de6b6d823886d30cfc19e8c08849f00b412742c5891204041624363916222021aac3e306c50caebb485cb1a92125218ac48b08421ab43494311896212dc357947507350c3663284c7186d0bee3608692858b1ff4158428fa24639041be911e85170dc4add966c8513165472042878cb250e20d3c36f269a213c05a81a685071724a8785a884f73524a87832a84ab39041bc911e849f0e543ba40518b7e170c2e38a828083173c2a3400d80a200340208237990a01f475c422b807a0adc11f803f23750106028822b00822dba115cb7f00a106c633581cf0fcd05de33592ae80a305dc32682af00a21b24115827a82ef05dc028800d090659d20bbc05100ba05dc8df828f050e0144364800d0622120c0979747168505de028805d001a014495a8177046e06f42c6823512da06c20bbc0510d920c5402886c9046e0abc00692b5050605dc06d824f26b6492424185fd1ede0ea2127c58d069a0c347b242378e5e01420bbccf900a1036e23d8d4e80a3080402840bb90da138a037c53f0b1101460069211001a01446429605001a01bc0288c8524465c8c05d80db054619f46448eb901ee065cb80803107f610f40bb85630ac105de483889711d210c447140db854619f464483f3266603ec0cd8e8126fe4d3c03f80812dd6163421297010aca51ac222840d01b502ee0288c85001a02ecb0241558bea08da05dc00d00a219f4151972324463214037952700ca3ae407b8c87032e00c405d856d120e225c47f88e911b20bac2df865f2e5d02ee02882a3001a549cb918c8500de488c75c819701ee00c433e8065190e16342ac81bd2dba4cc4083843280a30034908815504c601bc03280510b164f6405d82b7056206ac8df8ee9054e05dc42785fd04aa06f441294bb0bf2093c2c587b884ab46fc15885fd0b1600341198255081905de77481ab27b2162c1318289038206f4a5d817715b220942fc8417049f0b149e78bd925c62aca0bbd4bb0b162c642b691b1046d02ee0aa805100de162c032800d0176012c156824f109e03dc14591e7297605dc6748355236215846958236851700340da934f1912110c229812e849f012c9ec858b01ee0a240de94bb2362093c56c8d2b082e08da127c2890b16) (ReplayFast.packedGroup 6 0xa56114829486f3066c1bc4a8f8b7e3c9220fc4bd09123c546638349083d28ae93295dd09d516964f389f30bfa28220d1c5cf21324cdc0d181e084f7145c2e7960b28aa151c016827a892f332c515420d8a26125a0ebc1d70b4a0834ab54a8989821f92541c5c123c653c2540d73d2a92150253dc1971e1129de2628bbc94b719ec47149ab832e26aa51fc2ef137d28eea6e823a94575abc0984a298b9217b430f45fb898a17ec09d9160944f19ec7c586d12079288e33b86bf28d21a4c090899f8546267cbc84a218b7a52ba50ac6771d460b42509c3e320b1281e950826e93ef16f429549e38bb6494208ac115025d0d561aa8c6b07c22f8a1bcd17b06f11cbe397846708e6270a482c69b1209276608c967506d604aa4e8c07d2ce9103e34c840e935b1a642e68f81194126aeac391b30c49268e34c8f812ae5267e91d82d6933b572499782d292db02c405985fe91c702d413093f686bb14741ae47f9833600c235ac5c50ff117ee09d922e847f149c11f45e39dd21882201c0510356170c50d83ce847f01442e181ab25d620443e98531067e02ba0e3cd191c921f42028c1c7190a014206cc38d03ee16ba028c5bf00a2100c2fd80d9001a063c11f8f870bc616cc35086852732204440d8e850d6917ee11f818f01b216cc7c38685105e204440d87590ede17eca268b3d163a17dc2668b268bf72b1c56f84cd0bee2b3a216d1890e9e10b22f1cac72af62b5a218c5b30d42203c40d91890ede1adc2fd8304880700340c7823f297e054c350899c80a300344d18051038f00340c7823f1f7a4f32028c5e31d7e267c006823f0bc6063c0288f5d0d424bac2189399101e062435a8403038e27d22f1cc850bc51e3e0c493988bc7063c006823f133e1a843c785c711c6178c9cc81890d6a27d40e38ad691c71a8411f818f11c625b49f78a128f1f120caa2882e80a31a044398050886308fc0c78ad7152e10c456785cd08fe0fcc25d8cdd0f1e425c55580f90c2635224cfc00d133e268e6428152933f08fc006818f1f7a3214006818f047e2a844cecaf51376336c2df81c7171d06a60d491748bfb13342fe4389a2ca1a22142c085261908fe64282c305de0b0c17582c3001a054c142899d14361734332868510221e0c350818f07122bec11f80ae871300341618153050a267c6a08a1b0b9a199434288190ef2205c39b88110f061f4c34c950b15e60e24756499f9e1a3ab24cec2eb1345265e08088cc931b07dc8be496d8b8e29da4b0c08507223baa190c26d0641256e2878286882303c420844b5897612d2416c5cb105925460de8f8c9297196c922494789724e4a49ac0c91b8120d628a8f6082df05bc948482d816a3aca27bc66909ed17f61f884968807462435084030b7e503c56f893d15be588462545e3a5d620443ac86a1105a16fc41e8adf2bf21dfc70181f70baa5afc41a43cf8bfa4a121c4c5c326560e221d8c5db079d0e2623a949307c20cfcaa584c5098e0ec42f18388924b0d1429848e391c629da486d79b052d2356239912e8237046c36748b3879e53f42ea9656835301140d448ab8b8e16e451f461d8c3a0a7a41bc5170b9616bc77f965a8f9f16fc3e74801816a47f23f3d01d115637f23e7cf3308ce3e123cfd5490f6a0f7a3bacb25274e2c42397c9c108da274211fc3e30d0236ac131823f0472020c01e819f077653bc4a8464d8ba608fa2cac3271a550ea6818905b03d24282115c6c50a15063e2ca85d32492063ca6982af0ca6191c32882a32e2a00341c281530a8a08ac00681530d021184975877f105e206c2ea84c10ede34ac22a8d6f2a9e0ea48a7422b855e0a8c2ca92490ca25c541c2818f001a054c15b95d11c4e34aa0d4c379134e0284107418f8b2a49240c797150ca2146428d888f0569063e0068595190a054c9e985170c9a0c2c2e992490422149c17c872f0eea06a4026959b045638a482d90d520621e7c0c747758e5e01342ca95930c9a49240a9830b0352191cacd8e8e83531a6407b804d2b2649240d4888f1a921f742ad8d2a8e5f229c2ca959302a60c2c6a5864705f21934924918f0aba566c10180491e420a5c04f869d992e39ba326c5952b261a042c5463984a60a5a2cacc8501b1125636296f6811b02349a3877486a74c4c67440d9a37e1a04028c0d9001a0d4c49a8a1b0b864bac40d876f00a2054c24a8595038f4bac407874f10221d643bf882f07a2180432f858f1c060a74afc82bf038e171c6d04595a97e1586ae38a12892b171c51343539436197c94283138b861f3a06cc00d01b20c4c24a81531436197c342877f105e20442ea84c10eb2596c1a981f72bf24f342df8800892b054c50d877f105e17542608353124a4f321a9d65b2ed2145cb05872f126247d405883fb12b50c4e06c81011c8e5dc2141c5c906a5036606c8283062600344a3432b897212c2189c06505060364157829b0ca65d0caa1974f020258a4189865915c22cfc5c887e70f022072189c6a3256620dc3b084c12b061f341704283801a0a0a153d5e92e1d0a0e06c83132a860abc15382a50ca2191c326865305060be4328832b0b9e151c979859529a6550cba786a30dee491c3b08763092a158431c85ea892b19442e78547054a0a6c24a45958cb61a2c65b4495ae9e1a8c92387610baa596c49881f70f920b7c41b432b85f2)))) (q (q (ReplayFast.packedGroup 6 0x357c57281b90382361c3558e950a820ca491144b5896a2edc2b8860f0c322ee419a8a47138609b43398aa9080a175417685c10d221b045d7866b1b724dac279860a8c3312d45db8571148e10142ea968d10f2270a307c4b5176e15c452385c1080a17542bf89c317725a3437d4571837a56942bf818f177112d62be95a51552101433585e9176a17545238b011a125bea252c5cd2d7e067c44a44578cd63f4415f4405801a270c5a784571552129452382ed04d615c43398405176a12d44898bb729c64d9cae3440588ae00345a784a5148e0bb44e1826b0ae210145d886590b8a469a2b8c00d169e2aa417f8bb888af00345a789c30cf6115c3078bb906a6172c0c7865f0ae222540d5857d038a4c1c5db460f88ae00344e188df28d214bc5db8a4713a20a4c2e0860e880b1014a05460f9aba00345a796b9160114be28e86990cf6488c97b89ad190a012c3074457801a2d3c4e18bb50a5e115ca34857f176e2ec42ec97632a41115e4e18bb908ae291c32f96e728f22edc2be8bb08a5f2ed42978bb925d620443e98571176217bebb18d8e8ae319ec0068b4f13861454ad2818f0ae6291c0d581c5293114bea348bb70bb24442252c00d155212945da8153177219cc25a8913001a2d3c4e18bb704ea176450a90cd05ee18e225acbb5001a2d3c4e1857f0b022ec45db8cbd04ea12b62ec923929c512962e6851d2d7e32840cf86b328662ee422bc00d169e4bac408875908ae2aa40a996bf03ee45fc58044578d024bac40887d3190a06ac0de8bb106a6363c5da435386a62edc4e18bb917624bac40887d3102e1ccc22b8a47094a1624b208b4f25d6204458082e7123d129634c92eb10221f4c40b873308ae291c2e888df19423e043bd4457ad6a06bc9ed8bb517661724006867b112a2d3c0e2959686a72ee44e18bb10c0202bc2c692eb102e1b6c1a985d50bb617645d98bb50a3a19ec2b98571038a1acc65085cd148e09b40d7930886a716f43048275066b00345a743118ca60ac20d9c1b31bfe0e1c1bd8dfc852329cc13589f0845316e4a2f41bf89820caa0cdc6cd073103fe04085cf283a03fc1cf839916324f4c05a80a301660f5c41b8a290c4608a4363829081ff173c18886230b46150c48b804f283a0f5c1cd85e907661afc040819b037e0cd41fa93b7037237cc68a80ff0cfe1144b0d43358b9e507418886230b46173c2a18917009e0d3a0dfc5cf0622188c2d185430102507476e419b8622188c2e7941d0b46150c0cd80811db9066e5c9831107661ab435f86230b9e50741eb839b0bd21a6c2d18543122e12b40cd867f1ada14bc23f8456836f06fc0db80308623173ca0e83351dd21a6c18884a52eaa596c1cd86b10d8e06f4aee43358b9e020434f8549066a0d2c1a943358b9e1a7ca0e86510bde1522188c5cf0622150c25a83118b9e5074327851729b60cd418844b5896a18642e7829f1ad912d62e789171dd2596c25a8d6c9727173c362861f07ae168c48b849526892e1ea5a89b2833719540cd80eb1b7d2dfe060806a96df173c5af8547192a18925afc5930c49092e03b824b1fb92d1e06e87dd1d012ce622d845d07f6479250ac5d92255185693884588c23185430849318d0e44320ebc1d7126127668908ed91db5275e6298ad5039e27ca416d34d0c3d143631d898d0a192096412882d1dc11f562e386f48e5f04ec67e43db85f235d217dc6750d290b162ae8eec83cb1cbc7f781e5091a0b120f2c9c503ca270c33a84850d261afc50a89c4858b0b1417d83db0e5e47b42c189d68e5f273c975881b0ede59bc00689b287b70f6c2c58fee87b727344e48feb256a270c2ed8ff11dda3f942158fed10163f8217dcfeb0faa0f6c39789cf0ce60bea3eac7d513af275c1a68fe28fab15f47f743dba56a273c4e687d516720f6a3eac65f13b259d434280d1101e3fa42818fd32312130430287d4967300344ca92b5139e197c4d981530ada26921eec6bf0b0d079621484ed07ba3fc459c8b4703ca28564e683e51fd10796688858113920dcc2748c8d1fca02c40be854d142a07947e04b4787ba2ce47f883d907aa3fa47f283e5139a16044e4854d0bc23f044e591b725190f765a383dd16712d1e21484ed167232347f04b39898e3fb21e6d27d24de10d41e68e43272d2c9601c8067193a03047e4429781620a5a590cb2104ea09b45194b2194c209ac5b54297813e0a5a11ac23505252c7671e837b1c7d261e4e88987136e09c44f249d193a245e45bc421f84d6087a58ac0b516412bfe9ec96770c491f7e4e689b30fbe2722486d5ed12192bee04f8c9694fb352c0de86512e29274613a9182920737bc7d1837d1f41234e7658dcf06fa3b3a42dc3e107c629f208dd5ef00fe216c46988810236240a1b1c9d11d71046e1b189768207488c33e82a307e64ccc081922d02352be6911804b0372046c52e423b99e64c2c11d4ae58afe1a422d2ca051412144c2d24add95a22d7256cc9dd140a26448d08a089597558c5654ad1958e2952566cb6d14c61a2c1358a93196e367c6594acb939e27744f3899107da3ad2563c26b15252afe0de8c8495475e7459f465da446288c64242498326092468143658cba21241ba83651f260d947488f0684330864730411b8c9e192428c867d0556046c018421984320df41c19132952f174c28d81b70a8d) (q (ReplayFast.packedGroup 6 0x5c1c2ae872f109e03346ea419d85e6028c04d8d3d139a067482e84e5064a32b42a58575088a3d4c5029053019e3abc7e081571e3201347fc4301813e028404d82ab0601281604f80a101362814757804905560c0482d4a05a0c641ac302824720ce0f1405c80a300e64cfc38e905b0bce163c12c839b25d1067683183831c0e03340ce49cda0c60bcc9f096b320ba25c61d1906085e7418c179905f019a0dd47578fc112e241724e1d0631f8203344b88eae894f169c12c84a70aaa4d1a0c8c32719b20e6c1a8904f0b1e14fc0c8901a92e3010c1d39061064e055c1a7841b1e31239e2848f5281bf05347ca80df274523260ab8f1890433c6420d88de8e5f381c83182f30706139482e43a5874a5362372c6590b7a1bca347c76f25cd19b633785db26d1137e33b82d289bb531c54b44c98cd65032221d10f12d10c8e339868e861b11943364309837a564a111c18905de1dbc38b83090dca05920cac195168908161c88efc832b08143b38223150e06542218c7a844708143b291890ece1cfc1868a05001a2e5417381af04d6171c0428c6f2cc6088c31581f703f21adcb898c78832b08143b29189061a06ac0ca84c1190a55ba102ca05001a2e54173896925ce427c5438c7b040a3192186ca05001a2e54173830d150e25a413587670e7e0c8a186c00d172a0b9c4b8872f0ba208146328189213e0d4c3b38765186e1d648c4882118a6065426084dd09be55bc35c8cb10c6e0b7c0fb9605047106560068b95042218041028c65032a04cc173909f0ece2084629818906a630dc46493b70d5a3034186891f0cb60be463796e305464cc428b8c78832b427c3b291890ece1d64a5585a10c6218dc0ca889718aa1ae42c884c91b412086262813b2a5d1cbe502800d172a0b9c63d92e70ece110e22196df18dd110e0068b9505ce281463d92e70ece208460685bf1d3d0c360068b95061a0b9c5a2430d8ba2110c14f8c0d0d360814397830d07f6196c0068c65172a0624a2785b90b8631e463785172b622b8c335856d16891cbe632800d172a06247fd4443840a31940068b9518a613145a282e70276427ca978766840b17444e68b450ba2003422182610c0208445ca85f705f2207c17e8c5311ce25b409d82632a3e3bc461b82051a85110e3628443181a12f45a285f722721cbc6294443880e2f7450a85d10bee314c2218c6f037a28a430b89c31e42027c2f9803d028a5da45a2880302763eac7d6837d1be128a60de8f108887101c32c800d172a0bbc50a85d5277e170c2218ee68e5f4c9c3974a158ba2273648b85209387162479089a7195629f248bcb45001a2e5413185f718a6180410888e6921f35d435848e7a6021d948c487670f661d64173813b0b4252ac318863d0c6e0654b71936923263682190c6590641237e29f834c8df7003415182f9051f0a3c37d8b1c912b151c6ec8519275d21e632b92eb1eaa4bb22afc55f04be45ca3f9d2c500651f065fc833d17891bee1c3837f22391b365ce848f0fe51a960a68ed48c9f003417c46398052048c1fe4315acb634ac8d796b685f7121417d431182020c4418a40bba7a62c6402785cb03723cdc05d43a98c720ea45f1800d03a22d6a31cc8e707522f8c10985c714a5188e0cf965a885b133419443a9801a2d6c2168bcd03120ea45ea86590b865dfa30cc4851aae1a949118c850546546ca9387c0885b123436083a923da1a4c202c6730b0d0ea61d48677080a0b74242921129622d6c4e68bdb0c32199c35c883b0ede571c55f8a52880b10140068b5a880b0ea4b1c8bcd06524b6441c8779098e10145d484632c4d101675d83a8858f121416343a9956a2c3414e800d05f2101419483a90eca462421692d921ae12345e643a9939a00345ad82f9161a4c044b48263075110164e6800d05f22ad433a8485296210145ed461989821ab43608bcd098e13141948bc30cea12141fd8455109e12ba304c67315c90ea652981bd0ba6095c3f483a8821319ac08482be8beb14542bf8673294a4f7c05a825f06da502a1a9d65925b1084e0de818e838f084c2ea81c70efe2f720e3c2130baa071c3bf8bd6838f084c2fa85d5065219a42879763038e5064a51919d099a243c2db8bc10bee2f2a0e3c1c717c1084e2c49111065219a42f5868510221f4c1098bd10bde2f62109c3290cd217ac34288110fa6084c2f089cb17a64f6c528957b105e2f2c26685f717810ca61948bb3001a0cd430482f90c32175431185e106a62ed2311c9c306522ecc0068b4f0c120be49c5865d176d18664e18329176600345a7860905f24e2c5db877f0cba2ee20e3c5e10b6e071a304c60906520cd486d85890c1f19742c3460993860ca45d98aa9080b073c3f4905a866b00344e1832917660cd455f87e91552073c17c905a866b00345a789c306522ecc52382ed04d60cd45548b2b16010cd60068b4f13860ca45d9938b2b8e2edc3b4894d102651945dc4329866a10141948aa8880b2c04173860f176e10142ea942510761dbc97389c28653270c194860f176e2ec42de84050baa09d430487f70fea1f4c8c486b70c665d8c296460f880a17542b8877f177115c633984b58b02244a194c4050baa237c25a867b001a270c5a78571148e09ac1948bb9031e06aca549309176e07142be8f3129110ca6151867b0a2a51a42bf8293190a) (ReplayFast.packedGroup 6 0x4f8482f8317019e414c02980551ea605ac83183c1017201a49629749209e000c329905b1e8641ac12c8c9b216101a60318007033a418c05c806700d200d404a4055800e000c04f80e705460472001d0630852015482e80931c0e3274371926f24fa53a482f843f089e41947a9800320b5024e02a830f20b9015683180550782417c1e2830080ab418c02a90651386381c0498fc080ab416c02a8461000e191c329809b0086032c22d832505564902065c0cb000d015682d80071c0e01547a980cb8592490202ad0631f8213d40ce80b91a7605ac001870925164774390871b0dd233d40c58b7f0b7e54e2001cfc102d610a40ce906301725a943d582b900060be41818054812b0ab478c4093887e064482f405589ea4aa4b7e4007a0c601541678093000e416a049cd3d078a0f041df906b20be4184223844d2675001e16781d51d5e025482e8049012641940a78e071f82418c27a80cf20a6015469e800725aa1804302906b20d2202c8ad8554800f0b3c214809520ba3f040a78e0700aa418c04d8d3d000600d401b8f192036001c83580cb20be04e47a9845108922d1a065c2cf0852025482e81d51d5e3f04067814f1c0e01540ce80b9089e5c1c7a9957902d6497a003c003000e00041678429012641940ea8eaf1f82418c27a80cf20a601540ce824701964e843cc8f532546113c1af905e859f025482e809320ca053c70381d51d5e3f0483184f5019e414c0298055033a02e404f809b1a7a0bcc82f83c1075a41ac123860501961bfc96a87971ea6000401a80370ee220ac78c901b20b605a406e82cf1f2a1f7474084a920490eb6049805520b6028c04f953f191a12e428586c90fdd0bce04a905d014632b204ac09320ca053c70381d51d5e3f0483184f5019e414c02a819d021e2c9437486ed0dfa1c841d1906105e602544bd830320b60bdc9e086b283ab3f040ea805481bf037c78c414f819a3abc7e0805520c6053c187c0cd061e3aba049c05501263f0418bceaf03ab418c1d5814fa0ba05341d38f952d324182049c09320be01540ce9063017203340678e07021e41740a7806900ce00d44109068829f418c02a809320be03347038fc103220f040ce80b901461b8c3768721029e0fa42768c8d20b50646214844102723d4a0a7d26f00aa024c066810f20ba033c8298e0720c6417c69e86010c0a41ac834905b1016152c2aa91b5082a35bc830410f819e414c0668e0720c6417c1e0819d017200e48348c9f00ce152c37186ed258a1c8408786010c0a41ac405905a821f418c93794e908523f040679053078201640ce80b91a7a0e8c1f4906109da486c7ca807502d23d0cba4905b20d6129c827409380aa028c69e9069087e053c6bb405580aa418c83384f31f810156833805520be024c7578fc1021e01cc02c9063078602e4051816d03aa4a9c98c83172556381c1d383ab01a2418482e90530086064483441d5821e418c0ea8e0701a2414c121904f0aea418c1d58cd9064e41720eac16d021e175483183c3014634ec18b87bf074e0eb41d5906120ba4d1424884d50cd2056c923410fa0d6043c82980d11c0e3f0402c819d20c607542ef879d0f320c5e0ce87f283ab381c7e0807320c6067460d86e30065043e039805920c606741238605126a3f02049c05520be0164833819d20c6033c8298fc10126418403c810f20d6091c3028934821f418483190670746417483080791f8205b40679053019a381c02c9063033a0c5c8278243021e075449a43178092418406780cd1c0e418c18b8069045a4ee429f906880d3381c9af806920350c5e83183c3033a02e437186ed24de1c848da83e903ab152c30091ee81273f040b680cf20a6016483183c3033a02e404986e30dda4b1493787212e92169c065904f062e336483540939f8205b4067905300b2418c1e1819d0172028c04983e901961804834906b03aa413cba4872f2546169a0eac5a319b207542ad84328e5f3f040668e07033a001cb7e45a7833a418c0679053019641ac1e180b907d218040668e070f4e152c8f740939f8203347039063033a02e439180cf20a6028c123824320d6413c2d3839b005e5a4202ac0550f8a418419680931d5e033c3974093a0ce01543e29061065a024c70380d10e5f414c123824320d6336482740938f8a418404990630786028c46d86e30f7a0eac8d7872f20b9236e0ce80328f8b418c1d383a31d5e41740679053048e0c0202ad06320ce0f0c02a8eaf019a033c82982f31c0e3f04831819d01721c8e02987990f2e4b1460d800100cd0bce0ce906301720fa4065860120d641a42ae91ee80ab418c83383c30172028c03982f31ea601540b98ca70e460eac1d3905d20c246bc397c49109aa10a465642f385e63f02180d06b2e0e41a2179c2f308520c022bac3a720c10c0683183a70d664182179d06702da01cc83183c301720bcc0ce88db11ca1114281419da0c6028c69e819d20ca0e1c1c0837b1c0e417482f906901a20334192970720a63abc7e0836d20d613d421482470e5e419c180816d0f8a15d422580551ea51cbe831819d20ca0e1c7038fc1019a3abc04f8157074e3c6406f90608603418c0ce9065070241741c38e0700860dec82f83250602416a0cec19d20d115d683183c300e602e4179d523074e12448d79060833b0bcc83180a3033a))) (q (ReplayFast.packedGroup 6 0x8ae0eb858300461b1494980350a2e511c1b985cf2e6e12e425e86250baa08ac0c785472c16065441b8f0903ee017411687e713ce27ccbce89b0845b0d6c81b8c1f16f655c4591422b8d8a008c0eb80352526145ca2383730a7e041a0ebc0230337173c36286288047075c011822b0036006400e88d91ba2013415385f70336352c9a282a315ee39ba115c0230c2e596c2e781d70a2e3ba42a38327069e12f4244822a8047075c2e785170a821a64362896f0045075e28b85cf0b5e34ac30b8ee927a500d60eb85cf0d8a08b428b86992dba29740e08483006a2d7c8dc90cb128e051400682f9037a518c780403584d2173c34c86c5045a075c0de85172dba297400681a703320be45c9853f090600d412a8332806b173c34c81d7037a145cb6e8a5d0d8a08b453d8199001a2e4c0dc82a709060be401a82a5a2ba38a20ebc483190a145c362822d0b9e151c2a2800d04d2063c0ca86990f92542c15788372c16075c15d86fb178a2d745878ab70e02273a134c5832c61096636283030cbe054c34288110862084c0c787a10afa21cc7aa81b9038216e42e3841f2c0a297ca538a68848717242f1965a845b5124949420b832a279c1ad89ce840f19e433a858883ab147448441a58cb2474c37b8ee703561d8c94f419d9966518c69241918afa1454065820082375b74b7a811a8317021465941758402542a0a7c6770d29052e975881b0ede1a84301877e82170d842a6925d0ef9033635f8d568133482c48240938132024c0068b630cba30040668a5901262afc0858bfa827f16f4b1a81398ece4b9a097c5d526d103b63f480028127003404940eba71a095c84e804f1029024e0768c01013215c45fe812f17f6033452c80eb012504be0668a59037a03b46008099021f1f2c321892681db2aec04c80cd14b2043c5fd85d3037a095c076410f96c6042e4ea82750b7a1964b5c8b1081eb16d43fd40ed97fa57349d540eb95764f5cae680028133300c0068b63019a29640758099058503ae1098bfa819b03340068b62819b03345fd86590b8e520c4ea40cdaa3a033455d8b1105da19ac9b486e10baa07dc0fc965b17fd03360668b1081cf208c8cc40cd819a3004138830304220a4c6ae88fc819b03344ea82ed129a51a45fd8bfd01bf143c35a40cd9806110c4ea409396c62c4417380931802246c372409985ce2c42049cc8516c62aec2e886590b861594588406985da09ac9b4405582f25c0c2f68d2a8067223c15840078ee604fc07a40039f82000c0668eaf000e32ac82e4007800e015483040079f82001c0668eae800f3f0406f905d20c6032400383bd07a60f541eb905f20ce41ac1ba84f3007a381c64f80332dfd001e8318fc101be417401a80071e3201a40498429087e110482f8f5307820dd441891df2c6d024e0348fc1000e3c6404c814b2e0a3e52034cfc120c6037c82e80071e32419c0a5803d1f2a381c1c18c9d0dc601a4073905e80d3418c06f905d193a1b8c049842901be417401a926f24fa53a482f843f021e419a01ac0071e3200d403440df81be042c757403581be3abc1c6806720ce00f4703803501823f0204ac32d07a61acc8f08095071e320c8c64095865a0f4c8f0884f0d660204015801901da03ac22c84e31c95019e255838f005a59c201ad06520c2001c78c8e07006a418c1c384ef0786019c96a86e30dd249bc3818139025e4174204820b08ee417c21491af19ba025209cd26f20c20f4c1eb905f20d610ac2ed9796825f419483184ef1c0e0e1c1e180071e3200d403386e324fa4d447a986e90e064b54300808100a6000c9a28cdd027202dc12087d71f2a03941a694c7025e36fc82f818f085611e209cc0071e3205d4034412f875204bc1a686b307ca013c214818f08f104be1939395235d043e0038f1908521114b658f528217000c65540e7879a239a06fcfc1019b001c46440cb8766164c34f4095a0c6025419286b320c20e9c1a780491d5d02660038f1902f201a60348fc0812b417483180938d6625c2022c647230d001e00189a71d5e001c7a98fc1029a14247ca4007820a01140038e06808b011404940558746418a022d063008a417420d804520ba000c655962b00aa3aba035c71904ce062a007d26f24fa0d7c007810a806705b406487990f361c8c96286fd006601acb50897b1d5e099c80d92f920a5024e031812e808b000c1d589a71d5d001e1b58003812a3abc0668e0700a6033c829800320ce3f040b6906309e601141e18007033a02e404f8099209e024c116935f16fe1b8c37486ed0dfa1c846c9818b0f3a3e5413487d68133014c0b684f3078601dc12180992e9224d437e92c5031609d45bf4093800e02840d28206808b024c7ca80451d5e05347e040458006001c329809309621abc25b8f9501363f040a58f19008a5abc1568d45054a0e540d4409395f6001a001c0931d5e3f040658f9502963c64022800700064174087906301360e8c830832d1a89032e001905d000e418c075838f12e1024e001905d1f82418c04f809312e1000e0018e07019a3abc04ac0071f82027c0a68c971f29015619385748007018c02a8003025d024e0ab80de80d3052c7ca40039f8201547a9816b00a6001c83180b927c2417c1e08317019e414c03492c52e92413c0d2800300f201d48308f9501d63742001c0071f82) (q (ReplayFast.packedGroup 6 0x3f6c1e480390192036c85e9149201607b4122807902da430206dcc9d07062d02064d073074641d205bc08f0036063c29f857d0032185c5c691b3016e4e3c8399075074641ba05bc01b031e14fc04780c9000a034c0b680b681a744cc8a583a322a103268048ffd0746402a05bc005011e006c30b80b70086063c97c944b00322e3475b80530a7e180427687710f2e03242d483e920150326021805309da023c0c792f900322e3475b80050036185c05b944b0ee21c644bd82ef0a7e00d40de820a816f5df41e49150811f063c00c85cf0d8a56a495c80b50146017e00693628087006c0c7853f006a00642e786c51c8a010cad48e5325f237a2021c0351ca2006c0c7853f1c8a0e8c729403b806a173c0ba401b80be010c01d801b0912173c32086471a5e361c00c86c504764d1c0068a650c51006e0218489091a006424185cf0076190c2a18541014e00340a9947d067206ac2308a290a4a52cc047801b159500ee2e780b7008612242a18d2f090600d40648d750caa0ab409385cf0a8247d43628a29054618a401d811c8193173c05b854100861224053834f0a8634bc2418035040219548e08808816f010c324800d0912173c28a80190d8a28a431486b12bc22c0a053d5e30a85010e0028502806b00142e786c5006a029c2a194d10c9219443218043155a321a053c0350b9e1b142c98628811b3e9c3528fee806b00642e7857d006a49dc2c985f2806b001446185028037359c5664015802a02a427540058d8a006c046817f1aea001427f9374800b036c04680190afa25b42e786c50c4a036c05b808d003615f400c896d02fa05e405880051aee00d4081839d09821b1415389170a16169405384bd034651f40a3835b201e455483d8fbb1efe5df406481cd039e05ba046c00501b615f46bb80b7003600d408184c10032173c362953f2eee02341538917014e064425e84ff28fa051c1ad915522b2034c1c08c93226d0646002977700364ec427580b50d8a0bf46ba9374828f06545f0820d1789036e00280350b9e1b1400a801b0032173c36280b32b4a4c8205bc583000a00d400c85cf0d8a005405b896d28c102de36286088037006400680050b9e1b14515801b0afa02344b68624811b5ddc312401b800a0034515819a802b54fc68b4005801a005400c8035016e1b1408184db09b2173c0029321011a5784153801b072e051c00c86c501b6582c10495e104d252cc29281950592130456c8921097e199cb7c4147873a14fc29b827b1b3a276488c401b8d8a034493b8b6f003646e200ac5cf003200d400285f3002a49dc64991b90a8e006e01f91ca802b1b142e78625003200d405b800509b217fc12f92312b7a036c1349321011a00540c7852515b2095400d84ff0c21006e2e781ef112a200c3f381b305b20dfc1bd887a802b136400c8035016e001436285cf0c4a09a4990808d09b614fc0c685370a7e06ac2ff825f246256f413d81531436006c56c831f087e005414440058cf2522428a94d30afa173c3628191028e4a1cb0c8004828f013c28a834f1a5e531cad88638816f136426d80190b9e1b1465880b70be615f431440b789b2136c65885cf0d8a02dc778825b0c4900d69248019073a08b4134800d0b9e1b14af78147006a18920a3c07b0052005c2be94890322051c1a78f2b02a508b605480a509d5040e08185d50b9e1b14312800d1ce1040e2ea85cf0d8a08b4161861f059e0bcc2be85cf15fe094408181a285e708b416784d909b632c42ea82a728c20f2c36285cf0c3e15f40ca8019073a0bcc2728e5c85e7000c2a690ed21d60f2c1d38eca859f175436285cf0c3e15f46bb822d054e0b0ca308195003213042f580a706b64a6425e84ff0a46119487742c984a2068a161c5cf0d8a35d40bf800d28590a9e0c782a70b260802153c18f037a063c00c800d2bba054c932823b0a6e09ee52e84ea84771b142e7861e845b1b142ea85cf0c4908ae17c890e814f029c61d41f983f2087a105c10710f1075e45593cc828f22044bb8961128505063218690826b574c1ef879f2e7a151a069c41722b1029e28986672bb216e42f087e480cf14642a3405597322e0c2fe8b7a806b029c05485fe80474364469814d1205006603381c10031006e15389ce803300d401186c52526145ca23837300ce5c9c0c7801b0b9e3c242a380430092013400e80192dba034c09a805527fe12e40a34135826a082c424406780461b1401a8517045600f48dc8b6f013e019c0a087c92a7d05062e793ff09724a242b3823b27ca3b1a033c0230456075c8dc86c5224a09ec0dc853f045a145c01e9293006a511c1b996dd03321b140a0802d01ee0e641b284b900ce141a0a0c09f066e0504a9f8365024a140a116c22b0046075c36291250b0600f411689cf001a0a9c0d5827a845b1b141158035066a449428b8b6f0baa08b40068ca3058508b6aa98d55098213349ff84b9149108ae01181d70b0608ac11685cf001a1b141998035066a19a465180470c4a1754164818f14aa2d7404285c704d632cc92342c983ae06ac36280230b9e18942ea8583045608b400680470efe0a9a161d2eb1026195c155c5c70ddd0a9e52a8b5d010a09ac6598ad084ab00340c789cf14aa2d74042826b1d7908b611581d7037a1b1401185cf0c4a175401a83350b06063c58785f705e9) (ReplayFast.packedGroup 6 0x22840298b1b091e23041ad830d23ee10e419d834301ae05cc04781f3071607d412281c9078623da047c10501e2018c096405380aa2cdc009959500be2cc43308683101e1d3c0298055166e017c01a9605031d017e0098055166e565404980351146522419c86892c7e204458d87a10eea003434d89a91cea02da02ac03500be160c0478b31129a0152047c54b006a017c2c186bf0b9e2c140a48b1b086e0d6c879405f81922cc459a805f144a17044d4826d0046004c049865b006a02b40068af31472023c54180e7166502b600689a9166a289413680ac81932cd44d4805f144a09b401a857f001a02b614990ac812315fcad2405f966a008c582805f07c640e202fc1bd0069008e0d5800d15e60bbc4d4805f166e004c049865b006a008c2d985cf190a2cd404880ce8047017c59b8035015a160c01140ada59600d2011c00d15e62cd44d48275006a017c59b80ad04ae036c59882ef01922c1404785351666151401190a506b6121458d4023801a0a5caf68ea51b8a109c01140db96622bcc4d491090b062cd42ed8275221659f485440ad8026024c58284651636321405640c9806a095c59897690a922ccc047c0130126196c01a858313522cd413a85d701e9017e0c780348027004c59b808f006a00341098af30e962892009c013006a1afc2c185cf2ede58644a6805f0191023e75d808e818709d4a89408f811e2cdc23080351352030c0648013966a2c140808012818755fc06140cfaa7a2cc2047c461160a11b458d9771006a0fcc45186a9019e023c3f140cf806a063c06d81b9019d036e25d83f3005a20d407c811301b6191c14583fe81b700b435480ef0caa12840a2845d01664782067c8a31eb63b12047c101070a108a01acb2f0cb200345798035166e4bac40982ef0b861bba01ac9a9001a2cbc58280db019e023c04980ad0ae22c6c01a8b30811f024404740cf9352003406785710121036e33b8311160a2cbc049800d15e6228c17780d31636119432e89f71669034e16e861907ba0bea056c9a9001a034c59780ad166e121417d80cd0122161a056ca9501261994aca80ac81a7003457989a901a62cdc1099595144a28e448040d395e626a406184851662495c9c58b34819f032404789a8819303245978b31152a26a4582932b0fa21ca4ba297571635032635f8b31152a160c2e7976f160a2a0458d835b13525aec83c409181862cbc57982ef0121031635f85810b9217a48a38cbf0c41030e2bf80552b4a28941498af304d60be485940b795e62a5459b8665016e2cbc10994c1144902de11f8b3681232bcc09f8b34811f2cd454a84c91661015635f85cf29124274192805f2ede015202fc5f51a5901562e780ea80a72cdc97588170e8e2cc454a81cf166e45b49758b3310361dbc02985510baa003457982f92b8e289410992f70b12078c8364053930a2a52021cd6d104900ee28886bc807309d4b5c4035a7f2506c995401b8afe0c8a00cd5ed1d4900162e78495003200ec00d818f006a00e400681bd000a55440eb82592b1500e600681bd200d00d600d800d031e06f450d865f006900deb718810806b0ed400dc01b0b0600642be803b032a00e401b803517c20d6c61d8005800a0d9a01bc5b9006e2fe44ee84b3158100de2dc80370f820cf41c889cf03622ada01bc053008600dc56a40438b72178428983910085014e2dc85e10a260c6c4f980438452543402187eb02a2515a01cc01b0b0615f401a803b000a0064006803880870e44b088da9045100e60ca835900722f841ad8f29187500e60ca83590a26178401c8f2900a900e6177819506b200e479486d2807316e42f086670cb6491a01bc5e122da599ca124035800a006c01a80390a0615f401b80190b9e120c1b980b50146017c09a4039806e173c2904037803600141b382c4806b001400c8035077a4ae464583c9077e454201ac01b0b0615f401c803b006a00640488617006e15dc18d81070a7e531cac387e6806f00d400d80910c2e023c36285cf003256a401c857d0b06001430084ed217639448a591490086036c029912d20e614fc0f682452082216401b90c0812300e401d801b0afa160c00280190b9e1b1430084ed0a0e189416480b70186031406480910086452c8a887b501b644ca062d07520e6031406d87b520dd032606780c90a7e1ed4820900903d600dc06088592181032627680c920163ff406280da819f09349c7914d171a574a064c0c109da032406d91492ba60e7c95c92f9005a02cc77296a7029a3ee2064d12d2ba60e7c95c92f9005a02cc76f96a7029a3ec2061c0b70d8a173c31280350032394472995d30f6a4be470a40b78d8a173c3128035016e394c1d383a31ba639140678caa816f006400d858300720c6c2bb803b0afa1b142e78625059200d400280b7043241dc29f81eb208d02de00d803b0afa1b142e78625059200642c180390aee0c6c06180050a06120c05b8194818741ec8aa81eb0706412429f9136816f160caec84cd016d014e02991b7212a5d249629669208248ec88d40b78bc2315a047c08f1bea031c710408f818603047ec404382da05c40b98f911fea3d3407295da8073023c02180530036063c29f80050b9e1b1430084ed01a602dc1e486251fb6157c01c912d216a41bc7fe807903da09140b6892d23463b7c10894628073))))) (q (q (q (ReplayFast.packedGroup 6 0x4bac0ce881083f300dc00681e502a500de00681f30cae210c61692eb05de00da0f9c1f303f211cc19441f983e607bc00287cf279a0bc41098a5683e707cc815846703f2084c84141f983de00143e78e9883e707bc00287cf03e6119c1098a6105e23a620f9c0510356001432b8213002229ac549826300ba27420f7caef03d70404032922302a5079697588110fa617ba0f1c42d1789075e6ae91a683a300d41d4826d29e5042e126810a80bf0ba402f41cd9bb638c20e4c00d0afe5aaa0c3c2e70fc1060e32c86d480b30bac26386690b7e4acc17585bf07ca07342ef85dd09da10a433484c703920744270849103ae061c0c18059191a364202cc3d507b236bc6d2807900b20c7413f41d787ca19a42638cdf09f507461f284c71b6d0736263866924010726300858f0bb234cc6db87ff1b7906ce2349606836319cc18a41a79aa610148c341a3a8d2031207fc6590fe103960728d2b0d8e0be407f419d8b861f4c1a2841125e9054613a8150833716f419f8a12820b16ec0fc4053969a2dac1f189b516420a4c853401180a627e41d4800d137a0414078810113b611bc77a833d002104160828a0b00a627e400689bd03120bbc1d482b70562191c18889db0cb611bc1d4805307ee27e4af98d9b131e06f441e4191855e04b657c851514b90416082800d1379041602989f9020a11d401a410580a627e4344881b0ede44a2029c00d020a26f40968a0b0cae08fc4fe818f042606ac4c78053152504b609689ae80d319ac034417facee0e920a5c2ed029505e6200824e82eb0cb41e993110f8505ce335856c82e30b9c40e416f8c963ffa0a8c5bf25b505362e38efa8297170467141498b92069a0a3c5b50c0d051602783c6825b04b44f8813b256a547c4f2412d8832276c32d800d137a0414177812d141608fc4fe818f037a263c0298787234d04b620c89db0cb600344de84b90d360bbc360848d1ab6165c3498d530b6614f40d586730dde27f4a398a02820b0414b1c8a0b25d6206c3b7880f2312204c32b87d913ca00344de885510a226bcada877f244a4c040c0818509a6091c01191a2820b27c44d7813b2a3e27942418363190903ae246939c819347a441985292c7902de24290d6806b02dc4ca8035190902de00689b3020a27140c480eb0cd603244e0812d065219d423e83f3016e2e1cb37889709821da43188614825b04144e2800d13660e84a5a40c9801a26cc08289c50312196cbbf80b7801a26cc15c8105138a0624177803501d603241d487df0b7a02dc06940c981d616e42e180c8820b03ac24686c1006a165a064c9cb05b6034a01ac035019204142e180d2820b03ac0de8583130617041d440c983ca00344d980eb0312354c4e24035801a26cc0d580eb006a1afc0648105138a04b49108995170e5dfc1d086590652495c069412d938a00344d982ef01d61184096832907424adca5a8659132a2534069412d890a03aa082c0eb020a15c44e44105800a034c00689b305de256a064c2ef01d606244e28005091a034c365895b139100d600689b301d60ea401a8189138a58e424689951aa6461c32286470c8619cc8de89c9037a03244c14035801a06ac01a81bd01a61964006977f136500d64c18085006a0a4c0ce8a9281d7273c00689b301d6272c2dc81d081d7273c07581ab00a103ae08285cd01d6034c4e7865f001a26cc97593a91022203c3ac91890a1a2692082c9cf001a26cc07580d30b86260c17683ce81d7273c1098332816f15fc33980b704ae1aac34840b7820a02dc2e7950501d502de4ca866b075202dc00681bd136600d4aef8982816f19cc28a857f0baa17642b989cb27be080c05b4105866a2654339857f001a06f448989b3006a260c30482ed26d61b041d041038356088a07ac759131903be5e78b0f16ba06241a940e787ca35c2069cb0701a6180447588ef001a271c5aa82e701ce2f5c32b865f0d0a1dfc41793991036204c2ea83d102da03d43b786c52602571c131827304ce293497285d10e3a18842c486ef0a9616e42f340e781a615c40068b5501ce03bc55780d30ba21afc17389c717a2558459586df04c620ec82585d50c4903be32e80d281cf00345aa89c7149a25a43b387690eca1d643a9918901de039c55740ef81a60a748bf91f9271207dc5e88f8b17a5039e06986bf2c720b745e392d90651034e07783a9160e0b9c0698bd702964f32069c0e701a62c1c1d485bf0205034e0738b0711e22f1c07a835301a60ca2073cb0704662abc476810517a219cc0968bc701ce04d63608690825b0b9ca5a8897031229dc40e92e0820b0ea49c589c68207336cb1c8bd681eb06245e340ef801a2d52073c3a90606039c526827126021da440992eb17ae0a4cb1c83032ed5039e1d4858d05ce039c5e985d90fb6086a073c0e7097a4b8401c89c681cf17344ae40e584864f4a06dd55f15b50366315936881af04ec90685a0819f15f41ae40c98cde176c50340b78a3a15fc339965b0da215ca056c6851022205c39f86db0f22208c137408fa8b60364a2c405f8b821bda02acb9b262e31aa029c2110f0e084417693cd104d00d61d488871365008e17882aa8027015459b8013166a00d4006818f037a289451c958e802726a402a8b3700265654582805f16621984341880f0f52205c39b873310221e840118093113e) (ReplayFast.packedGroup 6 0x4dc360840f097a226209cc21705de0014006807500f2196c65a87bb0f621d84b778138842f0bbc002800700ea01dc49f8847042e242c32d96ef2582093a10bc007000a24fc09b86c1090e006c9c5815e804300040038021126e003400388bf05de04dc360840f097a090c4854021800204dc360807900ee008410b823b081e12f448883ef01ae229211dc2ef00f201cc32c85c304861bdc3a683b9081e0cfc25e88d6842f003403a807900e6231c12685c3196a0d1411d87b6804304dc360800d00ea01e4039849f0f6e1d0420784bd0042231c49c88b6804301d403c849f0eee20e426683f100ee035c90c96391105000609b86c1000e01d403c807700421fac3bb82170002091465a849f049a0bbc2dc8d36849b04dc360800d116e1b5c45d4245800e003403c8077117e24dc1778d048003001c09b86c100421fac3bb82170e9a1fb438b8749001a001412288bf000224fa122c005000e04dc36080210fd61ddc10b92590fee1fb43b0872b001a01d403c8cb5093e12743178245090e1b5c00d832902720ec40af4245916e246417785b50de5008609b86c1000e01d403c80770042085c2cd859f048a057c002801b127e121c65a8918842f01d403c893b196a127c24d8915042e24aa122c07500f201dc2cd8cc50b3e3edc49b815f196a19cc2c092031221008609b807900ee1ddc01082450b36167c7db857102bd091600688cb12be0bbc32c85c30ded00863dd8761001a01d403b8245026e01e403b859f00410026006800905d60bbc44840218122057a004c007001a01d403c8073001222fc69187bb0e2e058c0789223110a1e344484009801a001c666824d0e19001e010800d000e233c00487af0b7e1e2c3a092c1112201d403b82eb05ca18c43784007801a008400385cd026e1afc14f88b711220bac1219577118d090e03c80730b860d14669823b8e820ee2010c00900ea01dc1778ccd0e1a1c5c96085a1043e22940048007026e01d403b8ccd0e1a4b042d080212aee22b210fc6590bf100860048ccd0e261d043d7400b8cb24fa2004c0070b9a04dc010800d001203144624009800e173409b8021001203140094009800e01d403b85a1001201d403b85a10eb21d9c17380070b9a04dc010800b018b1b04a50400ba5ce212a004c75f0e2a0b9c2e68137004201d4039823b001217dc425816301e2488c44580c51ac6057a004d4a112a5001e006807500ee001c00488a9119625cc2d0875f0e2a33342fb894e8013001c006807500ee002409c800b043e090c448421f8b72087a09cc07500ee22b42d088ce801701d403b800b0b4217dc462400b8bee004a004c00700f201dc3ae875f0e921c54662859f02be04dc0068091118e258c66685f71291001e03c8077000e166c3f687eb0e921c5c3a680010271001e006807500ee22a446585a10eba1d0447c807900e6556a000c5b500160024000807500f201cc03b82ef0772334c6758d0502c60f8c003834684771afc3608952843f01e403b82ef199a1c4c38b874904b104e600685b9026e008403c807300ee166c2ec823b0fd623143a686c10972120467583b926ea22ec1f193dd118e19a42808511151104de09b8979001a234417788af04d21d6409c8858826f0034468813712ae333438692c104dd04de00688d1026e2504002896500ee17dc42c887f035e171410f41378d8a04dc3dd876104df09a4457413780ea01e465a849b093a247426083f1026e24ba134c00d11a2097e03a80770b41096e03c80770b7609662ce862d0d4509562ed815e84a301d403c8077118a24cc0098093283e1682126c07500ee4b0412688bf049f168444e424d8f6201d403c8d22848b22a42d088ca80434c9c010424385d60b8a11dc07900e601dc6768d290b35088e474899e843350b44d582d2831b0b9c8bf964325ce1c9a00fc18d00ca007a0c6c2110805007e006818d05da149c174865f003d063632f85c5250903e60c692872b2202cc1a4821901f206deb6e85d3036e184c018421988f6140c25e80b31d7611ec0c68cfb07b600141a485d32b224a1c1f984c1043256ec226851506f2038414680308433054cb12824304461b9c11d8219048a365210cc6f5256620cc33586bb04322b9a122cd9106f6362a121c153007a0be4147823b961e2f141d48be102760a62111c53305ee3dbc68e8d9d2f0902ce08080b2841b0c94a4540b388fe02ca0bec58d224d02ce69f83f3044605f40598d3f2d0a33748c68ebb041a39ba059c0b3022e11742b5845882fb337469f928723ca08ec0be8bba84774a1c66e8d3f2d0a088c75d918d09ce14cc7374223820200f403d8ebb07e64a1c23f8889119a088cb42880d009247940188325284608cc116c5890f2508a68678e2907064352111ccab119908662ec921915d108369208af705f235646558d1d1475082e1009237237105562c28154841326fc0c489fa840726fc44b89fa83f314fc6da41eb8b860a1a0f2c0d30b7a2bac5008b50833b30c45518c4c80b716342c485e900b501760f58037806e119c02e819d194a2c4a0cec05d00a206ac01b86631b8501760ce81ef00a206ac02e8263006e119c0f98657180a40ac54996d5185d067601b866308ce07cc32b8685102206744218ce1180906760a981e5006e119c5b482ef0b863a6201bc00d02a60a8c01b81f917da)) (q (ReplayFast.packedGroup 6 0x22e2c480050b1501be151881f09bd013e0038c8500fa3ae468582a3005a0074158811f024a0404adb808a805b3214037802d003a0a8c027978f0402488c0808121105219dc33d822c80df00b41518281005a0074151800d040203ac04b87dd0cee0ac4642812100de1e4a04bc00d012d03ae151867b0fba025a026c53f009a345204bcc851dba14fc026d6f521b500be9f981e0805b0074151800d005a19dc33d802f103e001c157806f0a9d00be016867b0cee0a8c157806f21b500b6bc882a3001a207c0038127040204040268c86803b003400e8325278e00bc01680972f225bd44478126812f00b400e802f064a4f1c151811902220804594804f2e4100b600e802d064a4f1c151800d023232b4aa488011e6900be19293c7054600340038097103e0b4a016c325005a0c949e3800d10025e42016c36f06da076c75c401d81d60cc400e82a3005200bc0988d751d2600b419784d706e6028c0038228826303ac198832f003a00b4014802f054600341058e9309ae20041b9412d87fa14540e140eb81d6001c051823706d903ae151800d04021ee4075812d23ae155c2b18f8f1caa05ec2258a5b05f904b609682a30b120dc41b780a9032104b69e382a30d7e51a49108371088a10f436740eb8f720804075858706e20dbc05480fd825a3212075c7b904024f1c151800d23ae155c2b18f8f28d605ec22588e305f900ce328851f006503869ef81a081af5af40ca40d18526492cb3e80c901a216549ad40d180ea06f42e982b709ba06a2064c0c9232e06d46b940c98376424a05cc29d0cb219ac1f684c725b2118c0648670813b31fc466409586e63bb421b80b501464eb2046c6590cb62af203cc19700963a5203bc48d256a1b042cb9277167603aa03ac311020223d2039d63b11e6083a038c9b9131228da035d087198d00fe0e780ec801f00f401f809f2206003c03a8125023e3b540468095074e43f2007d0f3007e440c1e08fef01a242b405c803d00e2442427a837b006a01cc08f8f6b085e1bfc0b5800f00d501c60388fee807f46e401f8075807a01ce0ef8f2c80e300f40928ed502ae3cb2022c86d000a5892010c65b0d45006e00680b2800f49dc1174001800220440224001803600040398213004201dc08081ab0eb201c43d987d3000e0c0c000868100ea01e405985c3113614c424f83390df2227203bc051000101ce04e875900e21cfc00380730042217c986883e80e3001c03a807700e1027639f8007000201cc03b818f0356008442f9599107d00863ac825f000d006e00080070cae006c06b8021031e21c417687d4804301d439f81ab013a1d6400380770041035e03a8759000e000403b821300e10276003807300ee0bb434b401b8f06006c3ac800700ea01dc2d0889880e31684452405f8b6a1bd2022d2eb0001006e03c80731271001e0068006801319ec0708f810061001e000807300ee001c467801b10c21704420826d25d6204439f8221035606bc004401b8002001c46788910426231c2de8cda8013063c46340078002001c4628005118e170c66d8890800f00040048861000e22dc2388001042602744634009800201440d5865700ee516a003c00104263aec11f88c680030024006801b110a00044308075000e1c3496095af1121001e006800100122184178807500e60114462800701e2058a003c007026d01160068009026e006c442800110c20bc403a807300ee058417c88912bf21d8441d92d9243222ec27884f3090a448a00dc00d0002002443082f1026e01d40399639118a006c0b180f1058e22ec420889100b2233c2b8894d02be037c463401b8e1a1ec438987490e221e8c38b800d001204dcb1c88c500022184178807500f2348c12d88bf1196006c004800d026e3aec45b865b0e2609e438a800110c20bc40398077114e22440d5805f044a233c2e2894d118d006e078800d001204dcb1c88c500e23aec15180fd01ee22dc13e8d0f266222ea004c001026e01d403b800900362174b1c886f199a1c3496080218b42217a00dc001001204dc03a801b031221bc95a80eb10d212e4a8f886a8037002400080750eae217a004c2ef000204dc03980770012006c02281891096035c38982790296004400283130042089206bc137091a0bbc000800d00ea01cc0b180f1026204ac17c8ccb0a123a2a022c2ef00ea01cc0b087150eda59ba00dc2ef00ea01cc00d81610e2a1db4981401b803606ac1358009026e01dc0c4804501ae1b8400940d7826e006c010c1ab0041011644580218d8212342cb401b84d60bbc039807711260872004c2ef00e601dc00d82710012052a00dd76305de04dc039807700360044135821d0e861c54b1c9184803704dc177807300ee2534a34815f0036171428795170a59006e0398077109a09ac10e800984f21dac1824007808a0ac2000c0090002001c00d809312660034462813700ea01e403b848b0026168406b951f0eb60fac31a863d12461d4c97e86751d76130422c92611115006e006840704a100060038137001a01d403c8021000a000445f88cf003632d43bb883901224e140af401b800a00344678007117e04dc3608075116e09342438da300360952000c13700020084002807500f201cc03b82ef042e04e411d85a101ae1d7c3ac83eb0e2a1d9c0b180f129d6246497388448477) (q (ReplayFast.packedGroup 6 0x1c11f402d8692019a014c4750125009e40f8d74804b06bc0d58a0f001a2a6cbb2829b0ca22a449c582e70752174401281f705be1d8410f40258cce08e413193690baa17844298ab2800300047a1401f8002099200ec0012741005e000933e802b0004653400980024b92003c2a3055e59fc0038197001e157c00e801f0652002401a800d002a16248d981e1236e022c0de853d0a6e02842d580ef010e4bac40d876f009a00b40278214802b007400780070abe065c00a807d0402007c151867b0ab2195474a8cc701c6003c003855f00fa0804151867b0012189c00b800f134634ac2c64017801a005c00381dd298619ec151807d0402189c00e800f0abe065c00a85590caa331c74a81ab003e0024ae4802505622afc07880d3004e078c8468be0804f0ca433180372a5a2e9c1c48bc0804b06ac0e2803503fa01e42be81d12611005e33d82a3000e01f41008627003a003c2af8197002a156432a8cc71d2a06ac00f8329038a002401a800d002e07f42be8d2b03a207c403c87350cc6473a00bc67b05460b54007800700fa08040fc81dd0ac6152c2af801f003a26b4100925300e638a47f090891f3e437486890cf02d203041254015801a01fc00b802500520204b7a8015005e5afc43188fa803f001c004800f0546003400f8abf190a16240da81bb00fa15641008e932dea341a00fd223000e007415180151a0e321402581972476082c0964015806a0034b7a88b510ce57bc13590a0800f3ae4151800f0012007c045946b0cf60b4c0bd8027003a00d40068d9f1002207c67982fd000e0984100935f02de361c02d8014803f488c00e800d0652009c004803101de063c331868501a6206c00f876f009b28c4019ca4b213e2872018c01d001a009c65180f1065200240078101091e05145ce90e50cd2125c76883af23b6018434540278012003c00e8035054600341588abf190a012c06985890b1a06ac0da867b28d60b4c06e96f5041605ec01889051cbe32244d195290af6047c09086172eee570c28181ef009900261518677004e3214158804b00120b4c105800d2dea06d416b80dd006232240bd8abf001e288c2c380330fde50ca004c027190a01f4100800f0abe06d415182b100962afc33b801d001a017435586ad23d61afc346828d01f6161c2ac852f1d263a54004899d01561384343908d0875017600e8027190a01f4100805d014a0a8c158804b036a003c05891730ab23a4c19486771d2a00342b883a9157e034c32c80351d5a03aa02ec6770546003402e92fb05a9017633b88e90d25009e33b82a3001a009c14986bf28d20abc007800d0526186c93282a30431009e00e800d00f6007402e80d3006a02540d7800d00de19dc00782a3057240a401382d71eb248ec12e855f0a96158c17e94c3215e42940b390ab086a573a013c05d003a034c01a8095035e40a4753972d001a01bc40f8007040220040138677001e0a8c165817b1686000c679826120fe064c04b8099100e5d2a04cd0af05724294154810b1b1a0c6485140978c1e003a04ac00d00de207c400801d00ba009c0698677006a0a8c15c8a31143a025c0d58ea7012a4c043b387690fa61cc46c781f1038a0b5c0bd8b4319e60904130907f215e07fc0c987392592076431f854b06de429204bc01d0566229a04ac01d001a01ee32e81d080df017433b82a318520b4a013c00d004e005c03d96f510ce57bc0e195e480bb0074006894d0526074402e96f52141017600e800d129a07441498d5f01fa00344a68293003a074415182af001e19dc00e82a3038206e429b8e952c72138434390aa809b2d74bc58be0802b007406986591e9e003465181ab006a0f3c56e400f85460abc15182b101ee012c75d800f0cf6007400a83a900de053c01a800d1b06442402681b5037a5d3402e90ad04ea22d45ae8e5f1d26553a02ed2f9173d003e00a806f029e007401a82a3001a5814007804d037606f41588ebb038e1b3407b813d04fa17343bd8a7b2af205e4486404d852607448564015803a0134b02832900de053c0068ebb001e44245ce80050d8a04540e380950b921f24879801508564432026cebb05460ac433d806f029e360c0079109009a06d40de8e832e9a55cc873967500ba0da2026c06f2212003c6c182a3056203dc0258ebb029e19ec0d5801d006a0a8c0068097144e07f403c85cf0a2a07cc2a09529009901e65ae8be114aa0414587406f80de5bcc0068099017e01f4100819701aa0a8c1588ebb009603dc09082d52dea00cc73f8de50e163a4c1979489091e07f436285d101d21ac2037c099017e01e4246806e817f0a8c47f407980fa080406a819701320074151800d05623aec741804b01ee048416a96f50066223c03c8de50e163a4c19780bf065200741d48035001a3ab4400969f1632034c86180eb827e079206ac2230133026415182b10cf619dc33e8643003a00d4006812502020484abc848f05a2094c06a8293046a06f414a815481ab19ec33b867d003a003400286c5038e0d5c04a80e881330b3486d4097aaf2367c169406f803a0a8c33b86950d221ab4911804b05f603dc090899f05ae076c04c88e11261013eb0985e1260606245e5402d803a00d40068b0916ae25a4527401d805a00740838c85005a0074151800d000e01f4037804f2446047c092946b01aa) (ReplayFast.packedGroup 6 0xc424586ca801701e403d803715d63ab403980d30cb22a6c335806f00c200cc01a81af146215c41d485bd00161bc4923876109261754afc81d516b101ee17c903080f300dc54d8aeb1d5a01cc069806f035600cc03c83a9034654145ac9283009901e603085bd001603fc3b0883328760a1cafc859916b101ce01b8b53153622d4037803300c2014c2bf8515014e0ea457580590f1a0ca45a8869b07f63cdc3f14037806e0bbc039866b00de018401a8079075209d4973946d26d21d9c5e585d50eb25af40fb95f9002501e62b88032806f00d403780330ae20ea413a803706065dac03780330ae20b9c18182971b3a15a486a4037806e01bc0198075006a15c41d4827503ae469c0e492e080e701cc1d4803700de01e403d803504ea00cc0488075011a469a03dc2e7152101e603983a9141e09c4176803706060a4c0eb4073806615c4037403780de00cc01b80730752014c0d180d30b6e2aca039c0330b7a17040698091141d00de350830300de00cc339866b00e601e46478f450afe0744097803680f300cc02981a31e9d01ce0378073006619cc06985bd096a0ea2039c091006501be012800d16ae01bc06986591792170c44b406f801a00945e4806f0652131c55894b516ad01be019806f00ea009401986c316ae014c1d48ba50cb600d413a85bf2d722c22037c2dd00650096006803500de0ea4003802524662a6a037c035004a00340038a9b15d655843a8800d0066014c06986590b863ab437a4025806a152c003807301a6143c01281ab00de073c54882e703d5009600380350a9600fc181800705f200d4012903080e700cc029938b075101be00380ec80c300d403085d301a600cc35386af2dca0ea42e6800d000e01bc039827516b205dc54d407380c200cc35386af2dca0ea42e6800d000e01bc13a81e915d62d6454d829d08ad01be003806100661a9c35796e50752174c069806f0cb217342d980730bb200e45854073aa32086c3fa82e723125094548406f80661a9c35796e50752173400685b316b212b454d4069835e2b1a030c0690b9200d4037800d01a6196465185b30de201cc396807900c201ec13596cf14a101ee5188b59035e32ea03cc075006501ce03780d30cb2003465185b3234e1a8c5188b5903a62baa034c00d00d101be00686af0d4e00cca56806985260744003800d2ed50186522826b009900ce019800d1946001c03082130465019e006800702a500ce0198061000e02ba019c061000e00340198a9b0cca084c36e8a308067018401a821300ce0ea400292eb10361dbc019400f801a003a019d5c70065019e01a92eb0d1e206a030c00d16ba01841738b0e80c3001c1198061075200345ae8007156e00d497387670eb219ac13a93690baa51b45f0965b03ee45fc5874061920e018452a85d1000e0174119406180c22f140068007006a2d7455b823329be00142628bce80c3018452a800d000e00d45ae8ab704d601a4ae385d50ece1d6458782330dc25bec0fb965b17c101862e88907001a17dc5ae8bcf05de44a43b3891f01a60176020805c805311cc014405dac1a06f42f885430a32223a02dc68310321de402e805b142101760e78f790f1e29e2007c00f02a61dfc2ea80e480b711d477a4053801a197402d80530b0649946ce90da80b7160c35f83b280a71afc0208141061201060de80070081013e5c487ad16f60f8427b40418ba615f402980410576013a029d1b72cee4f64b3d8624809f00140c785830afa013c00180db00a6000c0ca81cf156e0f840e64053831e00142c1857d01b600342e98035134226fcad18a3f04125214262880513ae11bc326861d13b9013e020818f0b0615f40068005009232acb6c80a326be139401a820921b101060208519152e49244478a7c805b013c0288c2b0ba624a40de805312a200b41c281e680a70144615804f042606544f081bd0ba6003426e8f1f26b6043c06882bb26bd01462e180071592013c0288c350ba21964029849518323e7458f4053801a2dd432c8897184501464f0800d16ea16f432c8039163d013e533800d16ea2784ae3876714ce00345ba804f18560bb4a40404f801a2dd453382ed009e001461a82710b820a4c00681d716e9013e533804f032a197c69c89e1001a2dd44b48b1e809f299c4f0800d16ea308c0c493030ece01d45f5865b25a10136003804b80622d9c54e803f136900c60268b65009600c2026c04b16da084c01780528097012c5b2804d01262d340178b6b07ce0d3419f90e2809b00bc5b5804b16ca16f40c18a9d009a1754b608aec809b012c5b2804d16d2013c0178b6b0b7a060c3398a9d094a2bb42408f9d16c1013e0258b65136a00bc5b58b4d14662c840d7819a809b00bc5b58b4d0a221764847404b969a00bc5b5804d01260f9c54e866b0096051c5b4404d8d821822025c57f0ce622e42e58b19006e05fc05d8f30806f14543118572806308fc5b6402f805e2db40188a1f1e164f32018c02f16da00dc0d58030806f00bc0288b6c806300dc1098b64805f00bc5b389b50cba00c201bc02f16ce00dc026850f0d4214b43e8874f009501360178b670a1e07aa025ca9d15da55844da4037806e19745b64037805e130c5b34031807e2a72017c571000e00bc5b294d30356522419c8b6d042628cc28a85cf0cae023c0a9402f96da)))) (q (q (ReplayFast.packedGroup 6 0x1d4011805316f200945bb85d90b6a013432d8cd30db600a4016857f012201644c394e516e100a602f88330bb2412a012c0250fee008c0298b79006206f4a318029146a0a4c4c3818a8063172c12b802d0762002a014c02300a62de44db81ab037a1c7c51a40258046014c5bc85bf1d3e01d4026402380022dea00ac9a30ef500060038000801f044c22987f8800300040c780670a2e1a648df82130d0200a4007853f002a033c0a481c10372331c005810108461be4466867f0caa1d540128106802b0004007806704260034340800b0b16005432f86851026286c32b8ec2802b46fc0c781c103720c2c01b854b04260a4c2c7865f00221a1440b880f10361ccc8c4874f0ede008c018826704d609cc50b9219284a59bc1e885e702da0052018c53f035607d403181428047197c34288130426195c0118a40801f00040c781ab00ce172c28b8213001a195c58c800f0672197c3428811101e206c3ac91890ede00c401a8043011e2902021d5c7142e50942ea965b03ee45fc51640358016000400680670052003c58c91bf031e00c410981c10372197c342829306ee06ac01a80ad04ea1c1c42d90c6806b205c36d88110f062c6419c85cb0a2e002c54788b28063084c0c7865f0d0a204c0d58657002200c401a8023130100d6008865f0d0a206c3b7880f0e9e462440887590356163c0569385031a25fa018c993015a25f2014c0290002063c03382130d0200d4018858a806b172c28b8042806300040338035001a063c0dc81c1237e00dc17c8030806f172c113855d0c1900a603580670002084c006800b019e00143c4865f25d600a4001881b0ede00dcae3805a80d7003432f800b0002084c02684730d06205c36d88110f06019c0358067042600340058a8f0b96145c109833d11aa22cc7a5406b819e01ac23992eb101e1d3c40887a11026195c19e840b0c7a008c4c0846b147901ae50682770add00de0008213001a002c0028f3f0052562c2e391291315000611f8037001a01bc03b8153000201cc44681890efe2b5c2ea81012c524bdc329806a80ef01bc00692eb10361dbc0008561133501be0068001154100de006800b00022a8455e82ef25d611ccac588110b661e84039818915ae00dc56f849500dd01ce000865f15420bbc672406fa99a005a01ac5cb02fe00d202cc6730269015ea89800a80a30cfc005404b8baa176c06b403f87c6002a01bc6571022203c40d86f523121dbc30195e6802f002c01b803f009631340068b83000e2b5400b866b13e60cfc32c85c3043e469c77391d30dbe18ec3fe403f8016012c00b805708c200fc232846f00b2014460b92b5187d01664ef92b513d1014600380590ae2033402880ed039e2b0a02cc00b0682069c62185bd034900fe03a800d000e002c025801713a62fcc0268659007e19cc2b8918717ee024c2de83e7273d015e03a800d000e002c025805717e6013401f86590ce615c48c38bf71442024a01fc9d3157200fc5fa40578016015c00b85c30a55015e00680070096005c5be8057031230fc2468077256a3ebc86b4057801a2df40038acf13d6196cbbf966f0ece1da43b287590ea64624a128b272bf2558402c8c468097015c56280572492174c01b804b00de017462c406f800e012c02b805301220044628803f15a5012e02b8037002e002c003800d0b7e01bc4e98bf91572012c04882750cda2fd2037c01700ae018632d83e3067a556498d826301063c8202bc00d000e002c02b803700c201bc53a853b170501861498a7300222e041488061290601c617c8d6080df015c00682930016005c038806f151e0f8c6b4406f801a01c402b80070016005c03792e70ed61b6c2df951280df1e1c4cc83e30cd6182c2ea85d90bb627bc0d889ec80af00dc00b8053000a29d44f98c45000e003456a8b830cd6537cae3975b09961d9c3b4876f0ea61cfc3878a7504d65cc404292d1004216c40b28631035a128c1604037806e005c9e6403780ae005c01b865f2aaa01862e38a72806f015c5388601006d01660fb85b30baa1644b5e8c4880af084c003823f159e00340004037801a001c00b821300ae0014975881b0ede204c109803680af2e0414882ff15a500de01b8a37225229ba01bc6570045005e17782eb001a2bc2000c2b9047e00047de8af5053a0ae40a986651376380c5c59555171e3e2c0fb8b2d0d09000600082b9047e054c33286570d0a1dfc417880f1036204c3a7876f006e091c1e8858f05de59bc0b680c7002a3b0c2f340158e4a1c7400a801700ae0af2000c2b902a61a042a5800100b2098c03085c90d8a1dfc2ea85890c41018615c823f12aa00447018b3c80b30ae411f86650d0a206c3b780379f7a0c12000c23f0cca1a1440d876f22521994342881b0ede203c3a788170e8e1dfc2f2882f128a0bbcb3783050302000494589f5039e47e415e863b05424e5c2a94009884a485c08483d10bce05b438e8008806b067cb5e403387c20cf4350803308261e943d087410f8e0eec0ad84fc80670f84350815902ba56146a383ba8063434400588df219e0dd486a4025824a00f4744400b80660184012800b0d82123434986410ce600c40628bbe80630094019800b0d821234349867305ba0ca4bce8b088017001c006807301a600dc5a98a9b00de00cc7568aeb00160ca402c80b90752) (q (ReplayFast.packedGroup 6 0x469a063c3f315564f9a062c085010d012e0fb804b2d8100d604680348187014c046842081830e34ab9812080170df400540bf8706002a05cc387001502ce24884e6802f12dc00b408d8976005a030c4b9002d013e1fd8016808f1a6c00b4045a492046a019c4e9240a139a017c00d01a2001c0178033000201842e380ba8067170c017c00d01a2002c01280010cb200bc26384f109e6008c19f931d0176006c02680330f2900be01280010cb20034068800b07c20cfc98e80bb005e02cc027402f801a0344005927f009a00cc0224025801a009407980070016023403080f90312011c3ca802e808f0034003802501e602340c48101008e03ac26388890045011e0068007004a03cc04680610312040400583e1008e20cc90c80ac808f02ec04287832da605341db83390df22334075810d09c2011c661408d8b9e04b406e808d01a2017433582ef012e571c13587670ed21cfc3a986f50b6218c40d582bf29a6036a012c00d025a001c00585bf0172034417783e3004902ee0c48094817300340308601052603dc00583e701f235a2030c00d025a002c92485d3158a017407980b901760624026803300c102ee00583e724fe2f9c2788d64817316fc07940b181a60204a5a8012815f0f8400540918126225c026408b80ce19c403940598366002a022d09b0ded007600e8059158a011202cc00d003a011405980af0002170c32c80cd00b2030404580bb2eb60242045c0450bee005c500808a80b3000400680cd00b209d42e1865905de469a048cebb017d0116048800d019a0114060827101d20bb4182876b0db6002c0618058808b01142308091003a003406680b10176001c05f94b5072603b2022c00d019a024405880bb0312011400540b1801a033417680050002087c3a2828500b1011600680cd05da0f84402401d803a039c00e85b30172011402e810e808b03bc00ec0450122031432d800d019a007400b80b10bee225c05d40b180b2003406680c50cb6030401c808a808b031432d808b001a033417686f50ece25a402c401d818a124400e80ed008a0fbc32d88650115011608780ef01ce16cc05c805c803b007402280fb000a03a2022c00d019a007404882ed018a196c37a876700b225a4045401d8116031432d801d000e02fa00ec211001a03340588045053a19ac17386f50de64accb5c81870ea24b0426884cf018e0afc124917e8003000400e404b8002012a027c001009d0116000804482630004acf412f80021a2a096c0010411049e000820281b7000406d40558002015208dc00102350486000819482330004ad14115800222c2088c0011595043e000886c821b000443b410b80025e52084c0010dcd041e0008354820b000437540ff8002117a07ec001081903ee000952481f3000429240f78002209a079c001184103c6000974281df0004b1240ed80025002075c0012ad103a6000913c81cf0004a5940e580025252071c00110f90376000895881af000461e40d580022c8a069c00115f903460008b88819f00045cd40cd80022e62062c001182103060008c7c817f000457340bb800231a205cc00112ed02c60008974815f000461d40ad80022a92055c0011581029e00089fa814b000442b40a18002298a04cc0011519025e0008a7e812b0004521409180022a2a047c001110102360008ada811700045a44087800228ba041c001169502060008a9880ff000458b407d8002286203dc00115d101e600089b080ef000453640738002279a037c001132101ae00089be80cf00044d040638002277202dc001182501660008a0880a70fd400b404382665ba400b40198b9a08e400c823c806f1be400b4035895e005a018d1890a1900b62e1892480531194005401d803a00345c8401d805200740868c5f296a00c200ec303005200b400e8b3e805b2a1401489ff167e06744b48f5d0ece430cba1966280530c0c59f8029186200b462f878106a500b601a803713fe2a143b3826b2bea130401683f518125d0c39e402d806e1d9c3ac876f05de0cac09994ab0c625d0c3514029967e00b4542802918be57f409980370ece1d64ad7803080530c0c014402d86062cfc01a8c5f0f02427c3b380430e7a00b46044043967e00d462f909f0ed21d4c3b3875913fe117c436804322fa07dc7c581952ac200c2021c29d006100d62fb8035006f4c044ff827512d231d42fb8a84806b1a6c63a82e712ce1d9c3b2876f0eb246249c28195006a31cc28e8037072a117c0108c0907ea24f4570867b1b4e33dcac8829b18620b843348133037e1ae201bcc91186219a435c86b709821754673965f0042302201ac76523121d9c92c8231293e19a41c68c91186100c60038ae0803b005c0ce8b9101f2302400e813b000e0da41a682f91f522a9c797401d827627fcbce82e701e203cc9118ae10cd60a74ad984990eae1d6c3ac84cf0ea61d9c0e582c1003a0c12016c1711d762b82014cb9113fe571c3b291890ece1d643b78b9105da13b42e380210dea302431586310d7252ac26087cd0219009613a94f725cd008e82a8023004a2de4014802516f2008c0188571005900c64db81cf0a960ae407640298cba2a7a012c601004a008c01481a716e100a61f2802516e616f43008659004622f437886db2992278c073925116ee00b44c385d50ce614bc25240258046) (ReplayFast.packedGroup 6 0x122428240178052005c00480190002196400780230b8600a4084802d01a212f42e886c5000e08aa014c019012a00042e1865901f201ac19080cf00a200a201ac019012a025ca5a807c805b02bc02c401f820e05f2009c021002e006408480ff0026000432c8009001e50c406b80d5007201ca009c0010cb2006408480ff0de21b6c0048053003e01e404181512c5a004a00fc00900a6006408480ff000219640808ebb2c5a030c00f84610072041c02a40178032042407f80010cb21a8c3b080cf00a200fc0039297015a005c00e4021804200b4078801901f2000432c8009001e1bc43a08035004619a4a18808525661304028801b071a0ee201ac0f100021964a41801901f20024007807300021964a418019001250c402981012c52049a016c0f1003203e400086590012003c04a80770cd2225c959873b012d0086078801901f2000432c8021019a0252010c6590de209e400c802d0042033a016c659003236c4190806a80430a14008401f8012003c04580a68037014c01a401980ca00260068008802b025c263807680130124004801500b6033c32d82ef0032020c39e86a30de21d9c3b0872d00360074b6780010ba600ea00dc009002a012402d80cf05de0064041873d0ece20cc32d86f10e5a1a8c3b085cd0a1a00ecb92800080330124004801500b6033c177865b0022042c8d340178b9a034c02595f8802b00540248019009a018c13a807f002e00e498085d50c62430c3b380f52cb5006632d80150012012400d810901a61a8c37a87611066007c01081ab003200b2010c10901a60124004801f0cb61bd44198021005b4e140904021802a196c02486a30ec21bbc3c28019037a00b400040198a3a002400c81f72bf23214056401f8cb61bd43fb80f700ad006e177865b002a163c024873d0d461d443b388330ec2001c9738db100f2019c9c2866b0319005600e8015001203f400bc04d05de012403f806304ea036401c4015803a012432d85d9002a005c084805f0fee546403c401781a6005600e80490cb6042402f802119a620cc3b08749002a1764118949f040a1aec31b8669071a130417080430045005600e810900be20cc2ec8049007208c4a4f82050d7618dc334838d098252ac0998017009e01ca004c009008a0004861804100fe034c084834500921bdc3b186f10e5a1bd441987670d4601fc2e885790242011c040896b2c22007c00a80130206006a023c5d12252469ca12801304c617542904041800e002402280410212430c0248001008e3e7405540478de21cb437992c102760b8431d97248083002402290c30092007c0208090808b17440224041801204240208001068a011c8e8801c808f0024020800101ba0d14024810900421d847c581f705be18ec7734041837a02240204015a6960052020c5d10081007e02386c500c244e2004c049003e03e402e8001218601a40048095068a00a60d780df28b2030400d4009809203e402e90c30de21cb437b87630dea1d9c00f800100d201bc0168897012e002403b80292885002600083450af20484071808f0c02021cada9301030a099c0f48e792e4a5b3c03e86330c760022037c6a30e8a1bd43b38969018a4c32034c0a100d2013202ec0f9003e0124002805d01420134097809304d601bc0c48d0d079632a202ec01f009201d407c865b0d461d8437a875100ba001c0564075800a03e432d86f50ece01bc043909f012d01be37a876712d24c0c0c4801280bb03e406980952ac25becafc81212652007200fc0630cb60124035806f05da1bd441980210ede029408a8079030e5ae484f8127030200140008345129651641df801f0e0a001c0888067085248647ce84d48093017408280f101ce00142e3808700ea01dc0068087012e1a6428b8095017601240b9804f2b6201f203ac005012e003403a4041808258340de81a90be1017604e85bf0b661a8407f80ef001a03ac07480a905f201ec3358517002206f400c9769057607dcafc86e10eb61d4c02e964281532afc07f405d83d207b46fd4045808a017204ec5c30b72000400e81bd011301049e94075812a02ec1a940498142021c2fd8096807706f4a268c8500f5006e01d801c801f01d4024800f00350126024800f02020272024c04900ea003c000800d0cb23d7408480a90036046435180af0ede025cae380d08093265c03a8049001e000419c801b001a1634103858901f2474400e8089050502a60078075003603c2044c00f041a5c1cb8c86af011a5244650404980ea003c0008ebb0092003408082b502460372024c47f0092003c06340499d8a003c20e83511e76012477981572025003e0808b850202022403a9287001e041c00680f70526431a044c101011214fc466408980ea0404044400f820201d400789970a7e0226006804507f1003e08088cd08fe0d2c2e7961902024a1c69086ad011a03b429c80cb011219e4a20800f2b8202ca007c101250e173cb0c8d210d5a023407686a907e63aec22c8455237e003a044c1011a421ab494385cf2c320d2c04680ed0a72032c0948101250e173cb0c834b1a421ab404680ed0226022436c80a9036e0662054c6ad26410226054808881db173ca69869f105a146c41a8ec1282a475408b80b281d716fc06740e98b7e020a06ec1210b86042402885ac81b7571c00840cd81ee))) (q (ReplayFast.packedGroup 4 0x3e00080b5000a38a400790d7090a435405f800b219e32b4868400f800a38a405c90d4801302fc86a4005800a49dc0fd40058002001401e8007001a0be404d809f0146009c03680090cea4ad424282dd0d561ab4213800f1d12047cb368b3908b232241578ccf275e032405e839b1d8d003e000809f084e4ad433a803d0146026c01980b3009e003c59c811f1d11003e1968d4502e9002604f803d001221d4003800d05f23c02004c00900da027c04d8007025604740158f628013027c09282b1024a001c01e800d05f21a72002c007001a0be486d4001801200045628015001204040008013000a003c00b84c101ca006c0468053006e0e3446e8339010a51642e380251951005e00a800100260014004800f000e550c00c86b9107620e43b78779002e00bcae3812c802f00040098005003203e4004800f060e03443d684f8802b000400980050012001c00780150069004e00b8105003203dc07c86f500261d9c06780db0131005e00c829301ee001c0384013803203e437a87f700ad000600c80210026001c17c801f0ba2004c00c8009001e001c00081310161000600c81090002170c00b80010cb21bc43968051265a007417386590d461bcc77387610061004e00986c5001212f400c800705f235d489c80f901e2003caa180010cb2) (q (ReplayFast.packedGroup 2 0x24867800b054a2c5486a8cad002500263278005001238a2005c0010ae200440028e29001a435400590db21a20b146568b151aa1005e000864f000a006471440158002193c0028e29002a434400b8019a1aa02e405b40158c9e001400a8e28802f552400490ce802b002c86a400f8c9e003a009c00b21a1) (ReplayFast.packedGroup 0 0x1c00780e10002005c00a85710c9e0014714800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37944 : (runProg 6 (evenMask 217) (s37944,get4 s37944 0) p37944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h80 h84 h90 h92 h93 h94 h100 h102 h104 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37944 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R Z7464 u80 80),(R u1 Z4 1)⟩,⟨Z1047,(R Z5183 u84 84),Z1047,Z1047⟩,⟨(R u121 Z2126 121),Z5771,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,Z6802,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R Z7634 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1208,Z5299,Z1208,Z1208⟩,⟨Z2274,(R Z5918 u31 31),Z2274,Z2274⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4505 u100 100),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5523 u93 93) u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2501 u104 104),Z6272,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3424,(R Z7059 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z761 14),(R Z5060 u84 84),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1829,Z5629,Z1829,Z1829⟩,⟨Z2697,(R (R Z6560 u28 28) u92 92),Z2697,Z2697⟩,⟨Z3653,(R Z7278 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R Z7499 u52 52),(R u65 Z26 65)⟩,⟨Z1099,(R Z5226 u93 93),Z1099,Z1099⟩,⟨(R Z2185 u122 122),Z5796,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2926,Z6832,Z2926,Z2926⟩⟩,⟨⟨(R u71 Z321 71),(R Z4395 u93 93),(R (R (R Z7688 u28 28) u31 31) u92 92),(R u71 Z321 71)⟩,⟨(R u57 Z1251 57),Z5437,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2325,Z6028,Z2325,Z2325⟩,⟨(R u62 Z3192 62),(R Z6939 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4594,(R (R Z7782 u31 31) u104 104),(R u76 Z576 76)⟩,⟨(R u1 Z1677 1),(R Z5555 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),(R Z6348 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3488,(R Z7119 u31 31),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z851 65),(R Z5100 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1923,(R Z5665 u100 100),Z1923,Z1923⟩,⟨Z2755,Z6616,Z2755,Z2755⟩,⟨Z3708,(R (R Z7355 u28 28) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4139 u84 84),Z7546,(R u65 Z64 65)⟩,⟨Z1129,Z5244,Z1129,Z1129⟩,⟨Z2222,Z5819,Z2222,Z2222⟩,⟨(R u121 Z2954 121),(R Z6852 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4440,Z7715,(R u7 Z339 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5471,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2401,Z6088,Z2401,Z2401⟩,⟨(R u126 Z3302 126),Z6988,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4643,(R Z7811 u104 104),(R (R Z646 u78 78) u93 93)⟩,⟨Z1726,(R Z5577 u93 93),Z1726,Z1726⟩,⟨(R Z2607 u122 122),Z6424,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3531,Z7175,Z3531,Z3531⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5128 u84 84) u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1984 7),(R Z5683 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2787 62),(R Z6704 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3754,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4203,(R (R Z7591 u28 28) u92 92),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5274,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z5843,Z2242,Z2242⟩,⟨(R u57 Z3020 57),(R Z6875 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4482 u100 100),(R (R Z7742 u28 28) u92 92),(R u65 Z421 65)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5497,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2448 u127 127),(R (R Z6196 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3341,Z7012,Z3341,Z3341⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4680,Z7837,(R (R u14 Z676 14) u46 46)⟩,⟨Z1788,Z5609,Z1788,Z1788⟩,⟨Z2647,(R Z6497 u31 31),Z2647,Z2647⟩,⟨Z3596,Z7244,Z3596,Z3596⟩⟩,⟨⟨(R Z966 u84 84),(R Z5160 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z2041 38),(R Z5703 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z2836 63),(R Z6749 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3789,(R (R (R (R Z7444 u28 28) u31 31) u80 80) u92 92),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R Z7468 u80 80),(R u1 Z12 1)⟩,⟨Z1072,(R Z5188 u84 84),Z1072,Z1072⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨(R (R Z2900 u52 52) u64 64),Z6810,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4342,(R (R (R Z7643 u28 28) u31 31) u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨Z1222,Z5307,Z1222,Z1222⟩,⟨(R u76 Z2281 76),(R Z5972 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6922 u28 28) u92 92),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4554,(R (R (R Z7764 u28 28) u52 52) u92 92),(R Z514 u12 12)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5527 u93 93) u100 100),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6300 u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3430,(R Z7068 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z774 14),(R Z5065 u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R Z1839 u52 52),Z5636,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6572 u31 31),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3670,(R Z7294 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R (R Z7512 u28 28) u92 92),(R u65 Z30 65)⟩,⟨Z1103,(R Z5230 u93 93),Z1103,Z1103⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R Z2930 u104 104),(R (R (R Z6839 u28 28) u31 31) u92 92),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4407 u93 93),(R (R Z7693 u28 28) u92 92),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5445 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R Z6041 u80 80),Z2334,Z2334⟩,⟨(R u126 Z3198 126),(R (R Z6949 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4604,(R Z7791 u31 31),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1694 65),(R Z5562 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2566,(R (R Z6364 u28 28) u92 92),Z2566,Z2566⟩,⟨Z3501,(R (R Z7129 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z859,(R (R Z5108 u84 84) u93 93),Z859,Z859⟩,⟨(R u38 Z1931 38),(R Z5669 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2766,Z6644,Z2766,Z2766⟩,⟨Z3716,(R Z7362 u31 31),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4162 u84 84),Z7551,(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z5250 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2228,Z5824,Z2228,Z2228⟩,⟨(R u121 Z2958 121),(R Z6858 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4451,(R Z7728 u52 52),(R u7 Z343 7)⟩,⟨Z1379,Z5476,Z1379,Z1379⟩,⟨(R u63 Z2409 63),Z6108,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R u126 Z3306 126),(R (R Z6993 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4651,(R Z7818 u104 104),(R Z651 u93 93)⟩,⟨Z1746,(R Z5582 u93 93),Z1746,Z1746⟩,⟨(R Z2612 u122 122),Z6448,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3547,(R (R (R Z7192 u28 28) u80 80) u92 92),Z3547,Z3547⟩⟩,⟨⟨Z921,(R (R Z5133 u84 84) u100 100),Z921,Z921⟩,⟨(R u7 Z1992 7),(R Z5688 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2800 126),Z6715,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3760,(R (R Z7418 u80 80) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z164,Z4219,(R (R (R Z7595 u28 28) u52 52) u92 92),Z164⟩,⟨Z1191,Z5281,Z1191,Z1191⟩,⟨Z2247,Z5848,Z2247,Z2247⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6887,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4488 u100 100),(R (R Z7747 u28 28) u92 92),(R u65 Z428 65)⟩,⟨(R u62 Z1509 62),Z5506,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2452 u127 127),Z6212,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3355,(R Z7022 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4695,(R (R Z7844 u52 52) u104 104),(R u7 Z707 7)⟩,⟨Z1805,Z5613,Z1805,Z1805⟩,⟨Z2655,(R Z6513 u104 104),Z2655,Z2655⟩,⟨Z3616,(R (R Z7254 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨Z971,(R Z5165 u84 84),Z971,Z971⟩,⟨Z2055,Z5755,Z2055,Z2055⟩,⟨Z2852,(R Z6759 u104 104),Z2852,Z2852⟩,⟨Z3806,(R (R (R (R Z7448 u28 28) u80 80) u92 92) u104 104),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R (R Z7480 u80 80) u104 104),(R u1 Z17 1)⟩,⟨Z1076,Z5215,Z1076,Z1076⟩,⟨(R Z2161 u46 46),Z5784,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2905,Z6814,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z304 7),(R Z4371 u93 93),(R (R Z7651 u28 28) u92 92),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R (R Z5419 u93 93) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z5988,Z2295,Z2295⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z6927 u104 104),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u76 Z522 76),Z4567,(R (R (R Z7768 u28 28) u52 52) u92 92),(R u76 Z522 76)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R Z5544 u93 93),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u57 Z2512 57),(R (R (R Z6312 u28 28) u80 80) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,(R Z7074 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),(R Z5071 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1879 38),Z5641,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2723,(R (R Z6581 u31 31) u104 104),Z2723,Z2723⟩,⟨Z3675,(R Z7300 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R (R (R Z7522 u28 28) u31 31) u92 92),(R u65 Z34 65)⟩,⟨Z1112,(R Z5235 u100 100),Z1112,Z1112⟩,⟨Z2202,Z5805,Z2202,Z2202⟩,⟨(R u57 Z2937 57),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4416 u93 93),(R Z7701 u31 31),(R u71 Z330 71)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z5449 u100 100),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨Z2344,Z6056,Z2344,Z2344⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6963,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4616,Z7799,(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u65 Z1701 65),(R Z5567 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2586 u52 52),Z6380,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3510,(R (R Z7143 u31 31) u52 52),Z3510,Z3510⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5113 u84 84) u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5674 u100 100),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2771,(R Z6656 u104 104),Z2771,Z2771⟩,⟨Z3733,Z7370,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4177 u84 84),Z7577,Z88⟩,⟨(R u71 Z1161 71),(R Z5254 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2234,Z5829,Z2234,Z2234⟩,⟨(R u121 Z2962 121),Z6863,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4463,(R (R (R Z7734 u28 28) u31 31) u92 92),(R u71 Z366 71)⟩,⟨(R Z1388 u92 92),Z5484,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2417 63),Z6148,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3322,(R (R Z6997 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z657 14),Z4662,(R Z7824 u104 104),(R u14 Z657 14)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5590 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2635 u52 52),Z6464,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3574,(R Z7199 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z935,(R Z5148 u84 84),Z935,Z935⟩,⟨(R u7 Z1997 7),(R Z5693 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),Z6723,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3775,(R Z7433 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z194,Z4231,(R Z7607 u104 104),Z194⟩,⟨Z1197,Z5286,Z1197,Z1197⟩,⟨Z2254,Z5857,Z2254,Z2254⟩,⟨(R u57 Z3034 57),Z6894,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4492 u100 100),(R (R Z7751 u28 28) u92 92),Z440⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5513 u93 93),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2461,Z6232,Z2461,Z2461⟩,⟨Z3384,(R Z7028 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),Z4704,(R Z7851 u52 52),(R u7 Z720 7)⟩,⟨(R Z1815 u100 100),Z5618,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2660,(R Z6528 u52 52),Z2660,Z2660⟩,⟨Z3620,(R (R Z7260 u31 31) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5169 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),Z5759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2863,(R Z6770 u31 31),Z2863,Z2863⟩,⟨Z3824,(R (R (R Z7452 u28 28) u80 80) u92 92),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R (R Z7488 u52 52) u80 80),(R u65 Z21 65)⟩,⟨Z1082,Z5220,Z1082,Z1082⟩,⟨Z2173,Z5791,Z2173,Z2173⟩,⟨Z2913,(R (R Z6819 u28 28) u92 92),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z317 7),(R Z4383 u93 93),(R Z7673 u104 104),(R u7 Z317 7)⟩,⟨(R Z1234 u84 84),(R Z5429 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6012 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6935 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4579,(R Z7775 u31 31),(R u76 Z529 76)⟩,⟨(R u1 Z1663 1),(R Z5551 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z6328 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3469,(R (R Z7097 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z5094 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u102 102),Z5648,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2741 u61 61),(R Z6592 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3691,Z7326,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R (R (R Z7526 u28 28) u92 92) u104 104),(R u1 Z39 1)⟩,⟨(R Z1124 u94 94),Z5240,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2213,Z5811,Z2213,Z2213⟩,⟨(R u57 Z2945 57),(R (R Z6847 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4432,Z7708,Z334⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨(R u126 Z2377 126),(R Z6068 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6980 u52 52),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z606 14),Z4631,Z7804,(R u14 Z606 14)⟩,⟨Z1712,(R Z5572 u93 93),Z1712,Z1712⟩,⟨Z2596,Z6408,Z2596,Z2596⟩,⟨Z3521,Z7157,Z3521,Z3521⟩⟩,⟨⟨(R u90 Z899 90),(R Z5119 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5678 u100 100),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6680 u104 104),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3739,(R Z7378 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4183 u84 84),(R Z7586 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5270,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2238,Z5835,Z2238,Z2238⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6867 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4476 u100 100),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u1 Z392 1)⟩,⟨(R Z1392 u92 92),Z5490,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2432,Z6180,Z2432,Z2432⟩,⟨Z3333,(R Z7003 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z664 14),Z4668,Z7829,(R u14 Z664 14)⟩,⟨Z1765,(R Z5594 u100 100),Z1765,Z1765⟩,⟨Z2643,Z6484,Z2643,Z2643⟩,⟨Z3591,(R (R Z7238 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z943,(R Z5153 u84 84),Z943,Z943⟩,⟨(R u71 Z2021 71),(R Z5698 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2827 63),Z6732,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3782,(R Z7437 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4239,(R Z7616 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,Z5293,Z1203,Z1203⟩,⟨(R Z2267 u12 12),Z5864,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z3058 121),Z6909,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4499 u100 100),(R (R Z7755 u28 28) u92 92),(R u76 Z470 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5517 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6252,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3390,(R Z7032 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4723,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z5622,Z1822,Z1822⟩,⟨Z2664,(R (R Z6548 u28 28) u92 92),Z2664,Z2664⟩,⟨Z3645,Z7269,Z3645,Z3645⟩⟩,⟨⟨Z1032,(R Z5175 u84 84),Z1032,Z1032⟩,⟨(R u121 Z2119 121),Z5766,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2874,(R (R Z6796 u28 28) u92 92),Z2874,Z2874⟩,⟨Z3828,(R (R Z7457 u31 31) u80 80),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R Z7465 u80 80),(R u1 Z5 1)⟩,⟨Z1053,(R Z5184 u84 84),Z1053,Z1053⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2882,(R Z6804 u52 52),Z2882,Z2882⟩⟩,⟨⟨Z247,(R Z4315 u93 93),Z7636,Z247⟩,⟨Z1210,Z5300,Z1210,Z1210⟩,⟨(R u76 Z2275 76),Z5956,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6918,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4506 u100 100),(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),(R u90 Z486 90)⟩,⟨Z1606,(R (R Z5524 u93 93) u100 100),Z1606,Z1606⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6273 u104 104),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3425,Z7060,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z5061 u84 84) u100 100),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1831,Z5630,Z1831,Z1831⟩,⟨Z2703,(R (R (R Z6564 u28 28) u52 52) u92 92),Z2703,Z2703⟩,⟨Z3656,(R Z7284 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R (R Z7502 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z1100,(R Z5227 u93 93),Z1100,Z1100⟩,⟨(R Z2186 u122 122),Z5797,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2927 u104 104),(R Z6834 u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4396 u93 93),(R (R Z7689 u28 28) u92 92),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5439,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2326,Z6032,Z2326,Z2326⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z6941 u80 80) u104 104),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4595,(R (R Z7787 u31 31) u104 104),(R u76 Z581 76)⟩,⟨(R u1 Z1678 1),(R Z5557 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2550 121),Z6352,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3495,Z7121,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5102 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1925 38),(R Z5666 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2757,Z6632,Z2757,Z2757⟩,⟨Z3710,(R (R (R Z7357 u28 28) u92 92) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4142 u84 84) u100 100),(R Z7547 u104 104),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2223,Z5820,Z2223,Z2223⟩,⟨(R u121 Z2955 121),(R (R Z6854 u31 31) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4442,Z7717,(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),Z5473,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,Z6089,Z2402,Z2402⟩,⟨(R u126 Z3303 126),(R Z6990 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4644,Z7812,(R Z647 u78 78)⟩,⟨Z1727,(R Z5578 u93 93),Z1727,Z1727⟩,⟨(R Z2608 u122 122),Z6428,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3533,(R (R Z7178 u28 28) u92 92),Z3533,Z3533⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5129 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5684 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6708,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3756,(R Z7415 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,Z4204,(R (R (R Z7592 u28 28) u92 92) u104 104),Z141⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨Z2243,Z5844,Z2243,Z2243⟩,⟨(R u57 Z3021 57),(R (R Z6876 u52 52) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4484 u100 100),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u65 Z422 65)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5501,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2449,(R Z6200 u31 31),Z2449,Z2449⟩,⟨Z3351,(R Z7014 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4683,(R Z7838 u52 52),(R (R u14 Z677 14) u46 46)⟩,⟨Z1789,Z5610,Z1789,Z1789⟩,⟨Z2649,(R Z6500 u31 31),Z2649,Z2649⟩,⟨Z3613,Z7247,Z3613,Z3613⟩⟩,⟨⟨(R Z967 u84 84),(R Z5161 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2042 38),(R Z5705 u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z2840 63),Z6751,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3801,(R (R (R Z7445 u28 28) u80 80) u92 92),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R (R Z7469 u80 80) u104 104),(R u1 Z14 1)⟩,⟨(R Z1073 u93 93),(R Z5190 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2157 u46 46),Z5779,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2902 u64 64),Z6811,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z4343,(R (R (R Z7647 u28 28) u92 92) u104 104),(R Z296 u102 102)⟩,⟨Z1223,Z5308,Z1223,Z1223⟩,⟨(R u76 Z2284 76),Z5976,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3105,(R Z6923 u31 31),Z3105,Z3105⟩⟩,⟨⟨(R Z515 u12 12),Z4559,(R (R Z7765 u28 28) u92 92),(R Z515 u12 12)⟩,⟨Z1641,(R (R Z5528 u93 93) u100 100),Z1641,Z1641⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6304 u80 80),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3443,(R Z7069 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z783 u12 12),(R Z5066 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1843 u52 52),Z5638,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6573 u31 31),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3671,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,Z7515,(R u65 Z31 65)⟩,⟨Z1105,(R Z5231 u93 93),Z1105,Z1105⟩,⟨Z2194,Z5802,Z2194,Z2194⟩,⟨(R u57 Z2933 57),(R (R Z6840 u28 28) u92 92),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4408 u93 93),(R (R Z7694 u28 28) u92 92),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5446 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R Z6044 u80 80),Z2336,Z2336⟩,⟨(R u126 Z3201 126),Z6955,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4607,(R (R Z7796 u31 31) u52 52),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u65 Z1695 65),(R Z5563 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),(R Z6368 u31 31),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3503,(R (R (R Z7132 u28 28) u92 92) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z864,(R (R Z5110 u84 84) u93 93),Z864,Z864⟩,⟨(R u38 Z1937 38),(R Z5670 u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2767,(R Z6648 u52 52),Z2767,Z2767⟩,⟨Z3719,(R Z7363 u31 31),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4163 u84 84),Z7553,(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R Z5251 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2230,Z5825,Z2230,Z2230⟩,⟨(R u121 Z2959 121),Z6859,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4455,Z7729,(R u7 Z344 7)⟩,⟨Z1384,Z5477,Z1384,Z1384⟩,⟨(R u63 Z2411 63),(R Z6112 u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3317,(R (R Z6994 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z653 14),Z4654,Z7820,(R u14 Z653 14)⟩,⟨Z1758,(R Z5584 u93 93),Z1758,Z1758⟩,⟨Z2613,Z6452,Z2613,Z2613⟩,⟨Z3550,(R Z7194 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z922,(R (R Z5134 u84 84) u100 100),Z922,Z922⟩,⟨(R u7 Z1993 7),(R Z5689 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2803 126),(R Z6716 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3761,(R Z7420 u80 80),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4223,(R (R Z7596 u28 28) u92 92),(R Z166 u12 12)⟩,⟨Z1193,Z5282,Z1193,Z1193⟩,⟨Z2248,Z5850,Z2248,Z2248⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6888,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4489 u100 100),(R (R Z7748 u28 28) u92 92),(R u65 Z430 65)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R (R Z5509 u93 93) u100 100),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R Z2453 u127 127),(R Z6216 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3357,(R Z7025 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4698,(R Z7845 u104 104),(R u7 Z710 7)⟩,⟨Z1808,Z5614,Z1808,Z1808⟩,⟨Z2656,(R Z6516 u104 104),Z2656,Z2656⟩,⟨Z3617,(R (R (R Z7255 u28 28) u52 52) u92 92),Z3617,Z3617⟩⟩,⟨⟨Z973,(R Z5166 u84 84),Z973,Z973⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,⟨Z2854,(R Z6764 u80 80),Z2854,Z2854⟩,⟨Z3808,(R (R (R Z7449 u28 28) u80 80) u92 92),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R (R (R Z7481 u52 52) u80 80) u104 104),(R u1 Z18 1)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨(R Z2162 u46 46),Z5786,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2908,Z6815,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z314 7),(R Z4372 u93 93),Z7663,(R u7 Z314 7)⟩,⟨(R Z1230 u84 84),(R Z5422 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2308,(R (R Z5992 u28 28) u92 92),Z2308,Z2308⟩,⟨(R (R Z3120 u92 92) u122 122),Z6931,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u76 Z523 76),Z4571,(R Z7769 u31 31),(R u76 Z523 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5547 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u57 Z2518 57),(R (R Z6316 u31 31) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3455,(R Z7075 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z823 1),(R Z5089 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z5643,Z1897,Z1897⟩,⟨Z2732,(R (R Z6584 u31 31) u104 104),Z2732,Z2732⟩,⟨Z3677,(R (R Z7302 u80 80) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R (R Z7523 u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨Z2204,Z5807,Z2204,Z2204⟩,⟨(R u57 Z2939 57),(R (R Z6844 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4422 u100 100),(R (R Z7703 u31 31) u52 52),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z5450 u100 100),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2345,Z6057,Z2345,Z2345⟩,⟨(R u63 Z3228 63),(R Z6966 u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z599,Z4623,Z7800,Z599⟩,⟨(R u65 Z1703 65),(R Z5568 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2587,Z6392,Z2587,Z2587⟩,⟨Z3512,Z7145,Z3512,Z3512⟩⟩,⟨⟨Z887,(R (R Z5115 u84 84) u100 100),Z887,Z887⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z5675 u100 100),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2772,Z6664,Z2772,Z2772⟩,⟨Z3735,(R Z7372 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4178 u84 84),(R (R Z7578 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5255 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2235,Z5830,Z2235,Z2235⟩,⟨(R u121 Z2963 121),(R Z6864 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4464,(R (R (R Z7735 u28 28) u31 31) u92 92),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1389 u92 92),Z5485,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2418 63),Z6160,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3324,(R (R Z6998 u28 28) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u14 Z658 14),Z4663,(R (R Z7825 u52 52) u104 104),(R u14 Z658 14)⟩,⟨(R Z1762 u100 100),(R Z5591 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2637 u52 52),Z6468,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3575,(R (R Z7217 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z938,(R Z5149 u84 84),Z938,Z938⟩,⟨(R u71 Z2016 71),(R Z5694 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),Z6724,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3776,(R (R (R Z7434 u28 28) u80 80) u92 92),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4232,Z7612,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,Z5289,Z1199,Z1199⟩,⟨Z2256,Z5858,Z2256,Z2256⟩,⟨(R u121 Z3046 121),(R Z6902 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4494 u100 100),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u14 Z447 14)⟩,⟨Z1584,(R Z5514 u93 93),Z1584,Z1584⟩,⟨Z2463,(R Z6236 u80 80),Z2463,Z2463⟩,⟨Z3385,(R (R Z7029 u52 52) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4711,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1816 u100 100),Z5619,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2661,Z6532,Z2661,Z2661⟩,⟨Z3637,(R Z7264 u31 31),Z3637,Z3637⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5170 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2112 121),Z5762,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2864,(R (R (R Z6783 u28 28) u80 80) u92 92),Z2864,Z2864⟩,⟨Z3825,(R (R Z7453 u31 31) u80 80),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R (R Z7491 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z1088,(R Z5222 u93 93),Z1088,Z1088⟩,⟨Z2177,Z5792,Z2177,Z2177⟩,⟨Z2917,Z6828,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z318 71),(R Z4387 u93 93),(R Z7679 u104 104),(R u71 Z318 71)⟩,⟨Z1235,(R Z5431 u100 100),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z6016,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z535,Z4582,(R Z7776 u31 31),Z535⟩,⟨(R u1 Z1666 1),(R Z5552 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R (R Z6332 u80 80) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,(R Z7098 u31 31),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),(R Z5096 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u102 102),Z5650,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2743 u61 61),(R (R Z6596 u31 31) u52 52),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3692,(R Z7327 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R (R Z7528 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R Z1126 u94 94),Z5241,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2216,Z5812,Z2216,Z2216⟩,⟨(R u57 Z2946 57),(R Z6848 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4435,Z7712,(R u7 Z335 7)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨(R u126 Z2380 126),Z6080,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6981,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z609 14),Z4635,(R Z7808 u104 104),(R u14 Z609 14)⟩,⟨Z1714,(R Z5573 u93 93),Z1714,Z1714⟩,⟨Z2598,(R (R Z6409 u28 28) u92 92),Z2598,Z2598⟩,⟨Z3524,(R (R Z7165 u52 52) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u90 Z907 90),(R Z5121 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5680 u100 100),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u62 Z2781 62),(R (R Z6684 u52 52) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3741,Z7382,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4184 u84 84),(R (R (R Z7588 u28 28) u31 31) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5271,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2239,Z5839,Z2239,Z2239⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6868,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4477 u100 100),(R (R (R (R Z7739 u28 28) u31 31) u52 52) u92 92),(R u1 Z398 1)⟩,⟨Z1455,Z5492,Z1455,Z1455⟩,⟨Z2434,Z6184,Z2434,Z2434⟩,⟨Z3335,(R (R Z7004 u31 31) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u14 Z666 14),Z4674,(R Z7833 u104 104),(R u14 Z666 14)⟩,⟨Z1773,(R Z5595 u100 100),Z1773,Z1773⟩,⟨Z2644,Z6492,Z2644,Z2644⟩,⟨Z3593,(R Z7239 u31 31),Z3593,Z3593⟩⟩,⟨⟨Z958,(R Z5154 u84 84),Z958,Z958⟩,⟨(R u71 Z2022 71),(R Z5699 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2830 63),(R Z6733 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3783,(R (R Z7439 u80 80) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4240,Z7617,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1205,Z5294,Z1205,Z1205⟩,⟨Z2269,Z5866,Z2269,Z2269⟩,⟨(R u121 Z3059 121),Z6910,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4500 u100 100),(R (R Z7756 u28 28) u92 92),(R u90 Z476 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5518 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6256 u28 28) u92 92),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3413,Z7054,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),Z4724,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z5623,Z1823,Z1823⟩,⟨Z2665,(R (R (R Z6549 u28 28) u92 92) u104 104),Z2665,Z2665⟩,⟨Z3647,Z7271,Z3647,Z3647⟩⟩,⟨⟨Z1038,(R Z5176 u84 84),Z1038,Z1038⟩,⟨(R u121 Z2121 121),Z5768,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2875 u127 127),(R Z6797 u31 31),(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨Z3829,(R (R Z7458 u31 31) u80 80),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R (R Z7466 u52 52) u80 80),(R u1 Z6 1)⟩,⟨Z1056,(R Z5185 u84 84),Z1056,Z1056⟩,⟨Z2131,Z5775,Z2131,Z2131⟩,⟨Z2888,Z6806,Z2888,Z2888⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4319,Z7639,(R u38 (R u14 Z267 14) 38)⟩,⟨Z1212,Z5301,Z1212,Z1212⟩,⟨(R u76 Z2278 76),Z5964,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6919,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4507 u100 100),(R (R (R Z7762 u28 28) u92 92) u104 104),Z493⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5525 u93 93) u100 100),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2503 u80 80),Z6292,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3427,Z7061,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z772 14),(R Z5063 u84 84),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1833,Z5632,Z1833,Z1833⟩,⟨(R Z2713 u100 100),(R (R Z6565 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3658,(R Z7286 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R Z7510 u52 52),(R u65 Z28 65)⟩,⟨Z1101,(R Z5228 u93 93),Z1101,Z1101⟩,⟨(R Z2187 u122 122),Z5798,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2928 u104 104),Z6835,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4399 u93 93),(R (R Z7690 u28 28) u92 92),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5441,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2330,Z6036,Z2330,Z2330⟩,⟨(R u126 Z3195 126),(R Z6943 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4598,(R (R Z7788 u31 31) u104 104),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),(R Z5559 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z6357,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3498,Z7124,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1927 38),(R Z5667 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2758,(R Z6633 u104 104),Z2758,Z2758⟩,⟨Z3712,(R (R Z7359 u28 28) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4151 u84 84),Z7548,(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z5248 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2224,Z5821,Z2224,Z2224⟩,⟨(R u121 Z2956 121),Z6856,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4443,(R Z7723 u104 104),(R u7 Z341 7)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5474,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u63 Z2404 63),Z6092,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 Z3304 126),Z6991,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4649,(R Z7813 u52 52),(R (R Z649 u78 78) u93 93)⟩,⟨(R u38 Z1729 38),(R Z5579 u93 93),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2610 u122 122),(R Z6432 u104 104),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3534,(R Z7183 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z917,(R (R Z5131 u84 84) u100 100),Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z5685 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),Z6713,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3757,(R Z7416 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4206 u100 100),(R (R Z7593 u28 28) u92 92),(R Z162 u12 12)⟩,⟨Z1184,Z5277,Z1184,Z1184⟩,⟨Z2244,Z5845,Z2244,Z2244⟩,⟨(R u57 Z3022 57),(R Z6877 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4485 u100 100),(R (R Z7744 u28 28) u92 92),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),Z5503,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2450 u127 127),Z6204,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3352,(R Z7017 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4687,(R Z7840 u52 52),(R (R u14 Z678 14) u46 46)⟩,⟨Z1790,Z5611,Z1790,Z1790⟩,⟨Z2651,Z6508,Z2651,Z2651⟩,⟨Z3614,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z968 u84 84),(R Z5162 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z2044 38),Z5753,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2842 63),Z6756,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3803,(R (R (R Z7446 u28 28) u80 80) u92 92),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7471 u80 80),(R u1 Z15 1)⟩,⟨(R Z1074 u93 93),Z5209,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2159 u46 46),Z5781,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6812,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4348,(R (R Z7649 u28 28) u92 92),(R (R Z297 u78 78) u102 102)⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨(R u76 Z2287 76),Z5980,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3114,Z6924,Z3114,Z3114⟩⟩,⟨⟨(R Z518 u12 12),Z4562,(R (R (R Z7766 u28 28) u52 52) u92 92),(R Z518 u12 12)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5529 u93 93) u100 100),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2507,(R Z6305 u80 80),Z2507,Z2507⟩,⟨Z3451,(R (R (R Z7072 u28 28) u80 80) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z811,(R Z5067 u84 84),Z811,Z811⟩,⟨Z1871,Z5639,Z1871,Z1871⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6576 u31 31),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3672,(R (R Z7298 u31 31) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7518,(R u65 Z32 65)⟩,⟨Z1108,(R Z5232 u93 93),Z1108,Z1108⟩,⟨Z2196,Z5803,Z2196,Z2196⟩,⟨(R u57 Z2935 57),(R (R Z6841 u28 28) u92 92),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4411 u93 93),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u71 Z328 71)⟩,⟨(R u90 Z1322 90),(R Z5447 u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2339,Z6048,Z2339,Z2339⟩,⟨(R u126 Z3202 126),(R Z6957 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4610,Z7797,(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1698 65),(R Z5564 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),Z6372,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3505,(R (R (R Z7135 u28 28) u52 52) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z876,(R (R Z5111 u84 84) u93 93),Z876,Z876⟩,⟨(R u38 Z1940 38),(R Z5672 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2769,Z6652,Z2769,Z2769⟩,⟨Z3722,(R (R Z7365 u31 31) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4167 u84 84),(R Z7557 u104 104),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R Z5252 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,Z5826,Z2232,Z2232⟩,⟨(R u121 Z2960 121),Z6860,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4456,(R Z7732 u52 52),(R u71 Z361 71)⟩,⟨Z1385,Z5479,Z1385,Z1385⟩,⟨(R u63 Z2413 63),Z6128,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3318,(R (R Z6995 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u14 Z654 14),Z4655,Z7822,(R u14 Z654 14)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5588 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2632,(R (R Z6456 u28 28) u92 92),Z2632,Z2632⟩,⟨Z3551,(R Z7195 u80 80),Z3551,Z3551⟩⟩,⟨⟨Z924,(R (R Z5135 u84 84) u100 100),Z924,Z924⟩,⟨(R u7 Z1995 7),(R Z5690 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),Z6718,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3762,(R Z7422 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4224,(R (R Z7603 u31 31) u52 52),(R u76 Z178 76)⟩,⟨Z1195,Z5283,Z1195,Z1195⟩,⟨Z2250,Z5854,Z2250,Z2250⟩,⟨(R u57 Z3032 57),(R (R Z6891 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4490 u100 100),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u65 Z431 65)⟩,⟨(R u62 Z1515 62),(R Z5511 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2454,Z6224,Z2454,Z2454⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),Z4699,(R Z7847 u104 104),(R u7 Z714 7)⟩,⟨(R Z1813 u100 100),Z5615,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,Z6520,Z2658,Z2658⟩,⟨Z3618,(R (R Z7256 u28 28) u92 92),Z3618,Z3618⟩⟩,⟨⟨Z976,(R Z5167 u84 84),Z976,Z976⟩,⟨(R u57 Z2086 57),Z5757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2855,Z6766,Z2855,Z2855⟩,⟨Z3809,(R (R (R Z7450 u28 28) u80 80) u92 92),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R (R Z7482 u80 80) u104 104),(R u65 Z19 65)⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨Z2164,Z5789,Z2164,Z2164⟩,⟨Z2909,(R Z6816 u52 52),Z2909,Z2909⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4374 u93 93) u100 100),Z7667,(R u7 Z315 7)⟩,⟨(R Z1231 u84 84),(R Z5424 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2310,Z6004,Z2310,Z2310⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6932 u80 80),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u76 Z525 76),Z4575,(R (R Z7771 u31 31) u104 104),(R u76 Z525 76)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),(R Z5548 u93 93),(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2535 121),(R Z6320 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3456,(R (R Z7077 u80 80) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5090 u84 84) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1914,Z5645,Z1914,Z1914⟩,⟨Z2735,(R Z6585 u31 31),Z2735,Z2735⟩,⟨Z3679,(R (R Z7322 u28 28) u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R (R Z7524 u28 28) u92 92),(R u1 Z37 1)⟩,⟨Z1115,Z5238,Z1115,Z1115⟩,⟨Z2207,Z5808,Z2207,Z2207⟩,⟨(R u57 Z2940 57),(R (R Z6845 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4424 u100 100),Z7705,(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5451 u100 100),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2346,(R (R Z6064 u28 28) u92 92),Z2346,Z2346⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6971,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z603 14),Z4624,(R Z7801 u52 52),(R u14 Z603 14)⟩,⟨(R u65 Z1704 65),(R Z5569 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6400,Z2589,Z2589⟩,⟨Z3515,(R Z7147 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u90 Z895 90),(R Z5117 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u38 Z1947 38),(R Z5676 u100 100),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u62 Z2774 62),Z6672,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3737,(R Z7375 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4179 u84 84),Z7581,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5256 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2236,Z5832,Z2236,Z2236⟩,⟨(R (R u121 Z2964 121) u122 122),Z6865,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z387,(R Z4474 u100 100),(R (R (R (R Z7736 u28 28) u31 31) u92 92) u104 104),Z387⟩,⟨(R Z1390 u92 92),Z5486,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2423,Z6172,Z2423,Z2423⟩,⟨Z3326,(R (R (R Z6999 u28 28) u52 52) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z660 14),Z4666,(R Z7826 u104 104),(R u14 Z660 14)⟩,⟨(R Z1763 u102 102),(R Z5592 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2640,Z6472,Z2640,Z2640⟩,⟨Z3579,Z7227,Z3579,Z3579⟩⟩,⟨⟨Z940,(R Z5150 u84 84),Z940,Z940⟩,⟨(R u71 Z2018 71),(R Z5695 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z6725,Z2825,Z2825⟩,⟨Z3778,(R (R Z7435 u31 31) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4235,(R Z7613 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,Z5290,Z1200,Z1200⟩,⟨Z2259,Z5860,Z2259,Z2259⟩,⟨(R u121 Z3047 121),Z6906,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4495 u100 100),(R (R Z7753 u28 28) u92 92),(R (R Z464 u12 12) u26 26)⟩,⟨Z1585,(R Z5515 u93 93),Z1585,Z1585⟩,⟨Z2472,Z6244,Z2472,Z2472⟩,⟨Z3386,(R Z7030 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z4713,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z5620,Z1819,Z1819⟩,⟨Z2662,(R (R (R Z6536 u28 28) u31 31) u92 92),Z2662,Z2662⟩,⟨Z3642,Z7266,Z3642,Z3642⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5172 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),Z5763,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2872 u127 127),(R Z6786 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z3826,(R (R Z7454 u31 31) u80 80),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7494,(R u65 Z23 65)⟩,⟨Z1097,(R (R Z5223 u93 93) u100 100),Z1097,Z1097⟩,⟨Z2180,Z5793,Z2180,Z2180⟩,⟨Z2922,(R (R Z6829 u28 28) u92 92),Z2922,Z2922⟩⟩,⟨⟨(R u71 Z319 71),(R Z4391 u93 93),Z7684,(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z5433,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6020,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u62 Z3188 62),(R (R Z6937 u31 31) u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z545,Z4583,(R (R Z7777 u31 31) u104 104),Z545⟩,⟨(R u1 Z1672 1),(R Z5553 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z6340 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,Z7107,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z847 65),(R Z5098 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u102 102),(R Z5663 u100 100),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2744 u61 61),(R Z6600 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3696,Z7346,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3927 u100 100),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u65 Z62 65)⟩,⟨(R Z1127 u94 94),Z5242,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2217,Z5814,Z2217,Z2217⟩,⟨(R u57 Z2947 57),(R Z6849 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4436,(R Z7713 u104 104),(R u7 Z336 7)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5467,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u126 Z2386 126),(R Z6081 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z6983 u31 31),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z615,Z4636,(R Z7809 u104 104),Z615⟩,⟨(R u38 Z1723 38),(R Z5574 u93 93),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2599,(R (R Z6412 u28 28) u92 92),Z2599,Z2599⟩,⟨Z3525,(R Z7166 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u90 Z908 90),(R Z5124 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1977,(R Z5681 u100 100),Z1977,Z1977⟩,⟨(R u62 Z2783 62),(R Z6685 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3750,(R Z7397 u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4195,(R (R Z7589 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z5272,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2240,Z5840,Z2240,Z2240⟩,⟨Z3018,(R Z6869 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4478 u100 100),(R (R (R Z7740 u28 28) u31 31) u92 92),(R u65 Z415 65)⟩,⟨Z1464,Z5495,Z1464,Z1464⟩,⟨Z2438,Z6188,Z2438,Z2438⟩,⟨Z3337,(R (R Z7007 u31 31) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z669 14),Z4675,(R Z7834 u104 104),(R u14 Z669 14)⟩,⟨Z1779,(R Z5596 u100 100),Z1779,Z1779⟩,⟨Z2645,(R (R Z6493 u28 28) u92 92),Z2645,Z2645⟩,⟨Z3594,Z7240,Z3594,Z3594⟩⟩,⟨⟨Z961,(R Z5155 u84 84),Z961,Z961⟩,⟨(R u71 Z2023 71),(R Z5700 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2833 63),(R Z6739 u31 31),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3784,(R Z7440 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4245,(R (R Z7625 u52 52) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1206,Z5295,Z1206,Z1206⟩,⟨Z2271,Z5869,Z2271,Z2271⟩,⟨(R u121 Z3060 121),Z6911,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4502 u100 100),(R (R (R Z7757 u28 28) u52 52) u92 92),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6260 u31 31),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3417,Z7055,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z749 71),(R Z5058 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,Z5626,Z1825,Z1825⟩,⟨Z2693,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2693,Z2693⟩,⟨Z3649,(R Z7273 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z1044,(R Z5180 u84 84),Z1044,Z1044⟩,⟨(R u121 Z2123 121),Z5769,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2876 u127 127),Z6799,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z3830,(R Z7461 u80 80),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R Z7467 u80 80),(R u1 Z7 1)⟩,⟨(R Z1070 u93 93),(R Z5187 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,Z5776,Z2136,Z2136⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6808 u28 28) u92 92),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4322 u100 100),(R Z7641 u52 52),(R Z294 u78 78)⟩,⟨Z1217,Z5305,Z1217,Z1217⟩,⟨Z2280,Z5968,Z2280,Z2280⟩,⟨(R (R Z3094 u28 28) u64 64),Z6920,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z509,(R Z4508 u100 100),(R (R Z7763 u28 28) u92 92),Z509⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5526 u93 93) u100 100),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6296 u80 80),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3428,(R Z7063 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z773 14),(R Z5064 u84 84),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1836,Z5634,Z1836,Z1836⟩,⟨(R (R Z2715 u84 84) u100 100),(R (R Z6568 u28 28) u92 92),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3663,(R Z7293 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,Z7511,(R u65 Z29 65)⟩,⟨Z1102,(R Z5229 u93 93),Z1102,Z1102⟩,⟨(R Z2188 u122 122),Z5799,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2929 u104 104),(R Z6837 u52 52),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4403 u93 93),(R (R (R Z7692 u28 28) u92 92) u104 104),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5444 u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2332,Z6040,Z2332,Z2332⟩,⟨(R u126 Z3197 126),(R Z6945 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4603,(R (R (R Z7789 u31 31) u52 52) u104 104),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u65 Z1692 65),(R Z5560 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6360,Z2560,Z2560⟩,⟨Z3500,Z7127,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5107 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1928 38),(R Z5668 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2761,(R Z6636 u104 104),Z2761,Z2761⟩,⟨Z3713,(R (R (R Z7360 u28 28) u52 52) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4159 u84 84),Z7549,(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z5249 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2226,Z5823,Z2226,Z2226⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4447,(R (R Z7725 u52 52) u104 104),(R u7 Z342 7)⟩,⟨Z1378,Z5475,Z1378,Z1378⟩,⟨(R u63 Z2407 63),Z6100,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u126 Z3305 126),(R (R (R Z6992 u28 28) u31 31) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4650,(R Z7815 u52 52),(R (R Z650 u78 78) u93 93)⟩,⟨Z1736,(R Z5581 u93 93),Z1736,Z1736⟩,⟨(R Z2611 u122 122),Z6440,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3545,(R Z7189 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z919,(R (R Z5132 u84 84) u100 100),Z919,Z919⟩,⟨(R u7 Z1990 7),(R Z5687 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6714,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3759,(R Z7417 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4208 u100 100),(R (R Z7594 u28 28) u92 92),(R Z163 u12 12)⟩,⟨Z1187,Z5280,Z1187,Z1187⟩,⟨Z2245,Z5847,Z2245,Z2245⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6879 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4486 u100 100),(R (R (R Z7746 u28 28) u52 52) u92 92),(R u65 Z427 65)⟩,⟨(R u62 Z1504 62),Z5504,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2451 u127 127),Z6208,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3353,Z7021,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4688,(R Z7843 u104 104),Z705⟩,⟨Z1791,Z5612,Z1791,Z1791⟩,⟨Z2652,Z6512,Z2652,Z2652⟩,⟨Z3615,(R (R Z7253 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z969,(R Z5163 u84 84),Z969,Z969⟩,⟨Z2047,Z5754,Z2047,Z2047⟩,⟨Z2848,Z6757,Z2848,Z2848⟩,⟨Z3805,(R (R (R Z7447 u28 28) u80 80) u92 92),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7473 u80 80),(R u1 Z16 1)⟩,⟨(R Z1075 u93 93),(R Z5210 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2160,Z5783,Z2160,Z2160⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6813 u104 104),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4358,(R (R (R Z7650 u28 28) u52 52) u92 92),(R (R Z298 u78 78) u102 102)⟩,⟨Z1228,(R Z5418 u93 93),Z1228,Z1228⟩,⟨(R Z2289 u100 100),Z5984,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3118 u122 122),Z6925,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z519,Z4566,(R (R Z7767 u28 28) u92 92),Z519⟩,⟨(R (R Z1654 u92 92) u94 94),(R (R Z5530 u93 93) u100 100),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u57 Z2509 57),(R Z6308 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,(R (R Z7073 u31 31) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),(R Z5070 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1876 38),Z5640,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2719,(R Z6580 u31 31),Z2719,Z2719⟩,⟨Z3674,(R Z7299 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R Z7520 u52 52),(R u65 Z33 65)⟩,⟨Z1109,(R Z5233 u93 93),Z1109,Z1109⟩,⟨Z2198,Z5804,Z2198,Z2198⟩,⟨(R u57 Z2936 57),(R (R Z6842 u28 28) u92 92),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4415 u93 93),(R (R Z7696 u28 28) u92 92),(R u71 Z329 71)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5448 u100 100),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2342,Z6052,Z2342,Z2342⟩,⟨(R u126 Z3207 126),(R (R Z6961 u28 28) u92 92),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4615,(R Z7798 u104 104),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u65 Z1700 65),(R Z5566 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6376,Z2585,Z2585⟩,⟨Z3509,(R Z7137 u31 31),Z3509,Z3509⟩⟩,⟨⟨Z877,(R (R Z5112 u84 84) u93 93),Z877,Z877⟩,⟨(R u38 Z1943 38),(R Z5673 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2770,(R Z6653 u104 104),Z2770,Z2770⟩,⟨Z3729,(R (R Z7368 u31 31) u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4171 u84 84),(R (R Z7568 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R Z5253 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2233,Z5828,Z2233,Z2233⟩,⟨(R u121 Z2961 121),(R Z6861 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4459,(R (R (R Z7733 u28 28) u31 31) u92 92),(R u71 Z363 71)⟩,⟨Z1386,Z5482,Z1386,Z1386⟩,⟨(R u63 Z2415 63),(R Z6136 u31 31),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3319,(R (R (R Z6996 u28 28) u92 92) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z655 14),Z4659,(R Z7823 u104 104),(R u14 Z655 14)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5589 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2634 u52 52),(R Z6460 u31 31),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3572,(R (R Z7197 u80 80) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z926,(R (R Z5136 u84 84) u100 100),Z926,Z926⟩,⟨(R u7 Z1996 7),(R Z5691 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),(R (R Z6721 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3763,(R Z7423 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4227,Z7605,(R (R Z190 u84 84) u100 100)⟩,⟨Z1196,Z5285,Z1196,Z1196⟩,⟨Z2253,Z5855,Z2253,Z2253⟩,⟨(R u57 Z3033 57),(R Z6892 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4491 u100 100),(R (R Z7750 u28 28) u92 92),Z436⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5512 u93 93),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2459,(R Z6228 u52 52),Z2459,Z2459⟩,⟨Z3382,(R Z7027 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),Z4703,(R Z7849 u52 52),(R u7 Z716 7)⟩,⟨(R Z1814 u100 100),Z5617,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2659,Z6524,Z2659,Z2659⟩,⟨Z3619,(R Z7257 u31 31),Z3619,Z3619⟩⟩,⟨⟨Z982,(R Z5168 u84 84),Z982,Z982⟩,⟨(R u57 Z2089 57),Z5758,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2857,(R (R Z6769 u28 28) u92 92),Z2857,Z2857⟩,⟨Z3823,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R (R Z7484 u52 52) u80 80),(R u65 Z20 65)⟩,⟨Z1080,Z5219,Z1080,Z1080⟩,⟨Z2171,Z5790,Z2171,Z2171⟩,⟨Z2911,Z6817,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4376 u93 93) u100 100),Z7672,(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),(R Z5425 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6008,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3123 u92 92) u122 122),(R Z6933 u80 80),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R u76 Z526 76),Z4578,(R Z7772 u31 31),(R u76 Z526 76)⟩,⟨Z1659,(R Z5549 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2538 121),(R Z6324 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3458,(R Z7086 u31 31),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R Z5092 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1918 u102 102),Z5647,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2740 u61 61),(R Z6588 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3689,Z7324,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R (R Z7525 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R Z1123 u94 94),Z5239,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,Z5809,Z2210,Z2210⟩,⟨(R u57 Z2941 57),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4431,(R Z7707 u104 104),(R u71 Z333 71)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z5452 u100 100),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨Z2347,(R Z6065 u31 31),Z2347,Z2347⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6976,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z605 14),Z4627,Z7802,(R u14 Z605 14)⟩,⟨Z1706,(R Z5570 u93 93),Z1706,Z1706⟩,⟨Z2590,Z6404,Z2590,Z2590⟩,⟨Z3519,(R Z7153 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z897,(R Z5118 u84 84),Z897,Z897⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5677 u100 100),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u62 Z2777 62),(R Z6677 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3738,Z7376,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4181 u84 84),Z7584,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5268,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2237,Z5833,Z2237,Z2237⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6866,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4475 u100 100),(R (R (R Z7737 u28 28) u31 31) u92 92),(R u1 Z389 1)⟩,⟨(R Z1391 u92 92),Z5488,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2428,(R Z6176 u80 80),Z2428,Z2428⟩,⟨Z3328,(R (R Z7000 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z663 14),Z4667,(R Z7828 u52 52),(R u14 Z663 14)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5593 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2642,(R Z6476 u104 104),Z2642,Z2642⟩,⟨Z3589,Z7237,Z3589,Z3589⟩⟩,⟨⟨Z942,(R Z5151 u84 84),Z942,Z942⟩,⟨(R u71 Z2019 71),(R Z5696 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2826,(R Z6726 u104 104),Z2826,Z2826⟩,⟨Z3780,(R Z7436 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4237,Z7615,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1202,Z5292,Z1202,Z1202⟩,⟨(R Z2264 u12 12),Z5863,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3048 121),(R (R Z6907 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4498 u100 100),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1600 u93 93),(R Z5516 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6248,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3388,Z7031,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),Z4716,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,Z5621,Z1820,Z1820⟩,⟨Z2663,(R (R Z6544 u28 28) u92 92),Z2663,Z2663⟩,⟨Z3644,(R Z7267 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z1023,(R Z5174 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z5765,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2873 u127 127),(R (R Z6788 u80 80) u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z3827,(R (R (R Z7456 u31 31) u80 80) u104 104),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7497,(R u65 Z25 65)⟩,⟨Z1098,(R Z5225 u93 93),Z1098,Z1098⟩,⟨(R Z2183 u122 122),Z5794,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2925 u104 104),Z6831,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4393 u93 93),(R Z7685 u52 52),(R u71 Z320 71)⟩,⟨(R u57 Z1250 57),Z5434,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2321 u61 61),(R Z6024 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u62 Z3190 62),(R Z6938 u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4590,(R Z7778 u31 31),(R u76 Z574 76)⟩,⟨(R u1 Z1674 1),(R Z5554 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),(R (R Z6344 u52 52) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3475,Z7117,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z849 65),(R Z5099 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u102 102),(R Z5664 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2745 u61 61),(R Z6612 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3707,(R (R (R Z7353 u28 28) u31 31) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4135 u84 84) u93 93),(R (R Z7530 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R Z1128 u94 94),Z5243,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2220,Z5817,Z2220,Z2220⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6851 u31 31) u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4439,Z7714,(R u7 Z338 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5469,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6084 u104 104),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u126 Z3301 126),Z6985,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z625,Z4639,(R (R Z7810 u52 52) u104 104),Z625⟩,⟨(R u38 Z1724 38),(R Z5575 u93 93),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2602,(R Z6416 u31 31),Z2602,Z2602⟩,⟨Z3528,(R Z7172 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z909,(R Z5125 u84 84),Z909,Z909⟩,⟨(R u7 Z1981 7),(R Z5682 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z6688 u104 104),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,⟨Z3753,(R Z7411 u80 80),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4199 u93 93),(R (R Z7590 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5273,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2241,Z5841,Z2241,Z2241⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6874 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4480 u100 100),(R (R Z7741 u28 28) u92 92),(R u65 Z418 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5496,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2440,Z6192,Z2440,Z2440⟩,⟨Z3339,Z7009,Z3339,Z3339⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z4679,(R Z7836 u104 104),(R (R u14 Z674 14) u46 46)⟩,⟨Z1787,Z5608,Z1787,Z1787⟩,⟨Z2646,(R (R Z6496 u28 28) u92 92),Z2646,Z2646⟩,⟨Z3595,Z7241,Z3595,Z3595⟩⟩,⟨⟨(R Z964 u84 84),(R Z5157 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u104 104),(R Z5702 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2834 63),Z6748,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3787,(R Z7443 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,(R (R Z7633 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1207,Z5296,Z1207,Z1207⟩,⟨(R u76 Z2272 76),Z5886,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3069 u127 127),(R Z6912 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4504 u100 100),(R (R (R Z7759 u28 28) u92 92) u104 104),(R u76 Z481 76)⟩,⟨(R Z1604 u127 127),(R (R Z5522 u93 93) u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2481,Z6268,Z2481,Z2481⟩,⟨Z3422,(R (R Z7058 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5059 u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z5628,Z1827,Z1827⟩,⟨Z2694,(R (R Z6556 u28 28) u92 92),Z2694,Z2694⟩,⟨Z3651,Z7277,Z3651,Z3651⟩⟩,⟨⟨Z1046,(R Z5181 u84 84),Z1046,Z1046⟩,⟨(R u121 Z2125 121),Z5770,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2877 u127 127),(R Z6801 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3831,(R (R Z7463 u80 80) u104 104),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37944 ok37944)
