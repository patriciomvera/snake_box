import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 7969786155846221561878) (lf 57349)) (node (lf 2617548835) (lf 119852807847943) (lf 2617548835) (lf 2617548835)) (node (lf 114362699776136) (lf 1116992771199549494) (lf 114362699776136) (lf 114362699776136)) (node (lf 135255434215590) (lf 16845881376) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 900799099506311300) (lf 3441003) (lf 12752191520) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 126454307012636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131955422773392) (lf 8486403099391829803072) (lf 131955422773392) (lf 131955422773392)) (node (lf 7449960551) (lf 138003609010270) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812111379) (lf 1116978478555529244) (lf 936849888971980842) (lf 1812111379)) (node (lf 101717107859607) (lf 119858310889516) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1080983764853276748) (lf 5973401673) (lf 5973401673)) (node (lf 8121147495) (lf 8781397851398063046664) (lf 8121147495) (lf 8121147495))) (node (node (lf 118759605043336) (lf 954863185889493046) (lf 999910180702109770) (lf 118759605043336)) (node (lf 5570617411) (lf 126458199326806) (lf 5570617411) (lf 5570617411)) (node (lf 6376087639) (lf 1130484879725854732) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 855775198061051916) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335429) (lf 3195205) (lf 104463939665946) (lf 1335429)) (node (lf 11611185315) (lf 1035944471856726100) (lf 11611185315) (lf 11611185315)) (node (lf 1053962173196812426) (lf 1116992771199696950) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 61030211084363) (lf 1130534359360454692) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81000834017453136398098442) (lf 3375481) (lf 999910174259494944) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 954848888547131420) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 9150566950839874437184) (lf 14430134467) (lf 14430134467)) (node (lf 7584211053) (lf 1130525566220091472) (lf 7584211053) (lf 7584211053))) (node (node (lf 1243008891726479364) (lf 1138764) (lf 972881984928546864) (lf 1243008891726479364)) (node (lf 12953526455) (lf 131953610063926) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 8855419056655101018196) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 882809989696618504) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820755) (lf 109960223064122) (lf 999917870841004102) (lf 120407194820755)) (node (lf 125907571876035) (lf 136355146301546) (lf 125907571876035) (lf 125907571876035)) (node (lf 6241853473) (lf 1130517865075179532) (lf 6241853473) (lf 6241853473)) (node (lf 3178773) (lf 909831587729326092) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 7674638252865355120666) (lf 2483101701)) (node (lf 126455045701766) (lf 1117010364661170262) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465223) (lf 109956263641146) (lf 5436465223) (lf 5436465223)) (node (lf 131407411765419) (lf 1130511270018580522) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 3383707) (lf 792724798580326438) (lf 647199)) (node (lf 132504104607889) (lf 9150485866255372320796) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330671253) (lf 8412670170690432434248) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837136) (lf 675614713043927048) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117108525670533) (lf 15704342535) (lf 111063426596938) (lf 117108525670533)) (node (lf 1414162721943142426) (lf 119859653066816) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 8855464095949909688410) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056429) (lf 1071931485487415304) (lf 2056429) (lf 2056429))) (node (node (lf 85837127663781805736280076) (lf 131950724382778) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151012419) (lf 900814488574951468) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772475619) (lf 1130494776001740822) (lf 15772475619) (lf 15772475619)) (node (lf 3473693) (lf 828747003763834900) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 7969903251635556663322) (lf 13221798021)) (node (lf 1053936882281627786) (lf 1053968765970890854) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 1053959967663112250) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 1130534360165761072) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 864776894657298443) (lf 7453367402570055188518) (lf 5435957261)) (node (lf 12416491669) (lf 8486484144393913319452) (lf 12416491669) (lf 12416491669)) (node (lf 103367511432038939215151126) (lf 9150611991234194735176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 7453178234893030866952) (lf 2056439) (lf 2056439))) (node (node (lf 7896026205551422750854) (lf 94567328743468) (lf 999910180299456586) (lf 7896026205551422750854)) (node (lf 175926223011888) (lf 14362001484) (lf 175926223011888) (lf 175926223011888)) (node (lf 761885) (lf 1130485978969063432) (lf 761885) (lf 761885)) (node (lf 3187075) (lf 6493947545257412608012) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 1116998270033264704) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 9150548925446248644652) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909249589412) (lf 1130500273828397082) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162411) (lf 909831588266197012) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548869) (lf 3391803) (lf 104463671541782) (lf 548869)) (node (lf 11208532131) (lf 126453166161996) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 7896071254737473241142) (lf 1663051) (lf 1663051)) (node (lf 8121016421) (lf 138002668584992) (lf 8121016421) (lf 8121016421))) (node (node (lf 352267) (lf 3285391) (lf 118759604551712) (lf 352267)) (node (lf 130303739125901) (lf 774704901707366428) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 1026926274868248640) (lf 5839167571) (lf 5839167571)) (node (lf 7449960495) (lf 114357061681222) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570256915) (lf 12214919222) (lf 1071961176328224810) (lf 5570256915)) (node (lf 105015642841239) (lf 131952938975276) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 1080989262411497548) (lf 8120901717) (lf 8120901717)) (node (lf 974935) (lf 7453250292487068925960) (lf 974935) (lf 974935))) (node (node (lf 50029725442067) (lf 981884780365135883) (lf 1071978769856446558) (lf 50029725442067)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 137998104789004) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178765) (lf 828755799320117260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3260743) (lf 828753601236353050) (lf 1335431)) (node (lf 15369347237) (lf 1117009264881107028) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921869) (lf 8855401025763917086774) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076801067) (lf 138001058676774) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 6346382602072256233604) (lf 3506553) (lf 828753601907441700) (lf 6346382602072256233604)) (node (lf 1450033) (lf 7379562406379015110684) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 9150611986836148224064) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584210993) (lf 5534653800828964536328) (lf 7584210993) (lf 7584210993))) (node (node (lf 1220755) (lf 14362402902) (lf 7969876242132420296752) (lf 1220755)) (node (lf 136902151184567) (lf 622650) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 8855491114249139077204) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303956054201) (lf 972881982244192264) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 981870491076804746) (lf 116553870163979) (lf 8781650089261079969866) (lf 981870491076804746)) (node (lf 125907571875973) (lf 8855256905078282829868) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585318752055656480) (lf 1130534357749841932) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3162391) (lf 1071961174314958860) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 909828290133966874) (lf 4630618117)) (node (lf 32438747504683) (lf 1035947770391609434) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 1080973869248479290) (lf 6375989323) (lf 6375989323)) (node (lf 9224444023324234301610) (lf 1130517867088445482) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1302673) (lf 3506559) (lf 882806693175001126) (lf 1302673)) (node (lf 1080969475564863632) (lf 1035913683047907356) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990909030104334484) (lf 9150539933640156676168) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731607728) (lf 7231799291609604079624) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10256632915856606773254) (lf 16107266160) (lf 130854635896942) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 131954281152576) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956933029675210) (lf 8855491117547673960538) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1941725) (lf 7969930263337716285448) (lf 1941725) (lf 1941725))) (node (node (lf 121506572181645) (lf 954868679756480523) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 8855337969871575646252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 138001461198870) (lf 15772442787) (lf 15772442787)) (node (lf 3211553) (lf 101165002129428) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3408225) (lf 8781587012478017601562) (lf 581639)) (node (lf 33538393350187) (lf 1080992562758418538) (lf 33538393350187) (lf 33538393350187)) (node (lf 7583965263) (lf 1117012562409111610) (lf 7583965263) (lf 7583965263)) (node (lf 15906726061) (lf 138002266783818) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288604689) (lf 954848892238331932) (lf 1071947978161831974) (lf 3288604689)) (node (lf 11946721428) (lf 8855464061865049227292) (lf 11946721428) (lf 11946721428)) (node (lf 122609976631447) (lf 9150639012831959007304) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 909801896485847048) (lf 2056419) (lf 2056419))) (node (node (lf 12416376969) (lf 981879286095626284) (lf 999917876880851032) (lf 12416376969)) (node (lf 106115691389105) (lf 15704342604) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853205) (lf 1130496974085505032) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 7453178237092054122508) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 963880280480464968) (lf 12819095703) (lf 12819095703)) (node (lf 5973286981) (lf 8486529189186280128556) (lf 5973286981) (lf 5973286981)) (node (lf 6913024071) (lf 1130511268944838682) (lf 6913024071) (lf 6913024071)) (node (lf 3309867) (lf 936830091722801172) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 999903580947988502) (lf 548875)) (node (lf 11476983971) (lf 131950724382796) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 7896107283534492270646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121016393) (lf 1130494776941264932) (lf 8121016393) (lf 8121016393))) (node (node (lf 1400971) (lf 3408241) (lf 114361960628256) (lf 1400971)) (node (lf 130303739076749) (lf 8412490002516081475612) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 7896161332227578953792) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058063) (lf 138003608223814) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161191059) (lf 1138746) (lf 7674755355251759988778) (lf 14161191059)) (node (lf 135802505322647) (lf 109963377180726) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 1080992560946430028) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986667575) (lf 7453277314084833198088) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707987) (lf 1035927979182309430) (lf 7969930296323065118788) (lf 50031738707987)) (node (lf 1017928978064244931) (lf 126459138850916) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 122610177917086) (lf 1130500272888872972) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293453) (lf 855780695619272716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3195211) (lf 828755800259641370) (lf 1597579)) (node (lf 1368103) (lf 1026938371845161046) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 8855464076158700388406) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535279146) (lf 1130514568285077542) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 774704907278172292) (lf 3375485) (lf 909828290805055524) (lf 774704907278172292)) (node (lf 62125695672337) (lf 9150449837458353291292) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 9150666030031676768320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7583965233) (lf 7674476113383164837896) (lf 7583965233) (lf 7583965233))) (node (node (lf 14295408787) (lf 14630871130) (lf 7674755358550294872112) (lf 14295408787)) (node (lf 2039993) (lf 15301640250) (lf 2039993) (lf 2039993)) (node (lf 12765570287955625000986) (lf 8855419057754612645974) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 136905708208312) (lf 7453367386077380771848) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143888236557) (lf 119852807700491) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 1026915279751823404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6913040483) (lf 1130500273425743892) (lf 6913040483) (lf 6913040483)) (node (lf 3293463) (lf 1071933684510670860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 909831588668850202) (lf 10000343173)) (node (lf 58827831861283) (lf 1080983764853276683) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 126450682921018) (lf 7449862223) (lf 7449862223)) (node (lf 7584194667) (lf 104465416757296) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302663) (lf 136348770959367) (lf 972878685722574886) (lf 1302663)) (node (lf 3691405347) (lf 8412670146501176623132) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 8634040106774604464200) (lf 52232775720983) (lf 52232775720983)) (node (lf 958515) (lf 7969669054559328321544) (lf 958515) (lf 958515))) (node (node (lf 10671546515) (lf 819749693805658123) (lf 972885284000301124) (lf 10671546515)) (node (lf 105565935550622) (lf 117661166649416) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956382669815962) (lf 9150666049822886068324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 25636552814) (lf 855765302456254476) (lf 25636552814) (lf 25636552814))) (node (node (lf 990878240020267148) (lf 1026926274868150283) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 1026915279751970860) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 1130517865746268182) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 828753600833699860) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3391845) (lf 909818389160312864) (lf 1122313)) (node (lf 33538124898317) (lf 10469457948) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965257) (lf 1053968763756265530) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 138004682702958) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 981870490002604060) (lf 8781559997477323096102) (lf 11879456909)) (node (lf 65424633159703) (lf 9150638988642703196188) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1026937269984591948) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 828753600028393480) (lf 1859763) (lf 1859763))) (node (node (lf 14563844233) (lf 1080958477897957420) (lf 909834889619652676) (lf 14563844233)) (node (lf 1153027620231119024) (lf 119860995244116) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8781343810401557757964) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749213) (lf 1035937874518523976) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933703852041) (lf 8634112148975479734316) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808365639) (lf 1130522264061280282) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440941) (lf 7453178242589612261398) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 7969903249436533407766) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 963886877818667092) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 9150485880549023481910) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121098313) (lf 138001461313572) (lf 8121098313) (lf 8121098313))) (node (node (lf 42334217805837) (lf 3391859) (lf 111055641034784) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 7379517370382741323804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 8043744292016778559552) (lf 14698586323) (lf 14698586323)) (node (lf 131957436268750) (lf 999910175803162698) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 12013756563) (lf 13422878792) (lf 909828291610361904) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 119858981978166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 8486466160781729382484) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 101164197134344) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957989897410068490) (lf 1116992772206690358) (lf 999910174259494982) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 128658296356966) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376103969) (lf 137998105100300) (lf 6376103969) (lf 6376103969)) (node (lf 3244303) (lf 936849886958714892) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7969759136447480545306) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 1035945571368353878) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 100344827939107644646129676) (lf 900825483422728250) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407546245291) (lf 1130500274902138922) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647185) (lf 3473789) (lf 765703200816054310) (lf 647185)) (node (lf 11216124835161333678096) (lf 8043681221830785957916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530437) (lf 1053952271081635912) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363505) (lf 666607516339306504) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220741) (lf 15301959780) (lf 8191327243009885143088) (lf 1220741)) (node (lf 1414163272303001642) (lf 16643981370) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610379350219) (lf 9150639020528540401750) (lf 122610379350219) (lf 122610379350219)) (node (lf 892989) (lf 909801896486158344) (lf 892989) (lf 892989))) (node (node (lf 51129237069837) (lf 126453166161978) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834058006599) (lf 7822284272944942678060) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504023779) (lf 1130525562193559572) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 8781559983183671934988) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 7453367395972985421850) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 1053967666459263076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1026937269984591930) (lf 14966972619) (lf 14966972619)) (node (lf 7584194661) (lf 1130517867491098672) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 774704907143184412) (lf 909831589474156582) (lf 1187857)) (node (lf 12282388643) (lf 8043744272225569259548) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 8855419050058031251528) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 6272586614173472079880) (lf 811091) (lf 811091))) (node (node (lf 14429905047) (lf 864785690750451723) (lf 122058139484230) (lf 14429905047)) (node (lf 12819284126) (lf 128656283091016) (lf 12819284126) (lf 12819284126)) (node (lf 6241869901) (lf 9150666053121420951658) (lf 6241869901) (lf 6241869901)) (node (lf 17249018049) (lf 7453160222693544607756) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846487) (lf 1053947875249963072) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 1116987273641558060) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 137999044313114) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227943) (lf 101165002440724) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188989884648439812) (lf 3309929) (lf 909823886718533664) (lf 1188989884648439812)) (node (lf 59926672416781) (lf 116558702215196) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178546321) (lf 7822320312737077985344) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856897103) (lf 138002266832970) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14027202705) (lf 1053928081825431563) (lf 855780697632538666) (lf 14027202705)) (node (lf 105015777091763) (lf 109962706092076) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 1117009263874179148) (lf 1777753) (lf 1777753)) (node (lf 958565) (lf 7453232278088559411208) (lf 958565) (lf 958565))) (node (node (lf 118757323341960) (lf 864791193341919286) (lf 122058542137414) (lf 118757323341960)) (node (lf 1597507) (lf 131955623329876) (lf 1597507) (lf 1597507)) (node (lf 778327) (lf 1130522262853320712) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 909804095509102604) (lf 3547567) (lf 3547567))) (node (node (lf 4362346525) (lf 1117002668079775816) (lf 4362346525) (lf 4362346525)) (node (lf 114912455598217) (lf 864791188308705334) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941351) (lf 137999849668640) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244337) (lf 7453232285785140805654) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 909828289865531414) (lf 90117)) (node (lf 2885984291) (lf 119852807847947) (lf 2885984291) (lf 2885984291)) (node (lf 118760746287240) (lf 7379562420672666271798) (lf 118760746287240) (lf 118760746287240)) (node (lf 135255904018598) (lf 16844898336) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 1138699) (lf 3457387) (lf 12348604448) (lf 1138699)) (node (lf 97318390292645) (lf 128653330300956) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823360086160) (lf 9150485886046581620800) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 61030076833871) (lf 138004682752110) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3422724115) (lf 1116978478823964700) (lf 909831589742592042) (lf 3422724115)) (node (lf 135802102669479) (lf 125355869110316) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 1117012562409111628) (lf 8120901719) (lf 8120901719)) (node (lf 8121147479) (lf 855777396815904776) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 963870384875814966) (lf 972891881472720976) (lf 1269787)) (node (lf 5570650179) (lf 131955757547606) (lf 5570650179) (lf 5570650179)) (node (lf 6376087631) (lf 1130485979237498892) (lf 6376087631) (lf 6376087631)) (node (lf 3260681) (lf 747674508655378444) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597573) (lf 3162439) (lf 909811792090497050) (lf 1597573)) (node (lf 125905692565667) (lf 1053958870366240852) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 8486457137089800208438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030211084331) (lf 1130496976098770982) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 86321394720901) (lf 3408249) (lf 1071967769371164704) (lf 86321394720901)) (node (lf 3154468903) (lf 1026906483658801180) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 8486529200181396406336) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 1071971068376105040) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981046450943836164) (lf 14228185172) (lf 999903582692818992) (lf 10182981046450943836164)) (node (lf 1515703) (lf 136351656640566) (lf 1515703) (lf 1515703)) (node (lf 1117012018962530504) (lf 9150566961834990714964) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1693419988264583256) (lf 104462732017672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 711654513434574986) (lf 109955995090955) (lf 1071978764487606342) (lf 711654513434574986)) (node (lf 125908377182403) (lf 136355548954736) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241787937) (lf 999876090942701580) (lf 6241787937) (lf 6241787937)) (node (lf 3195157) (lf 936853185493598220) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 7969786158045244817434) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1026940568519524363) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 954873077803057210) (lf 6376005711) (lf 6376005711)) (node (lf 129207851638955) (lf 138000118366250) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 7453277330577507614758) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 954848888547278876) (lf 105564995944592) (lf 105564995944592)) (node (lf 990910679573217476) (lf 8486457146985404858440) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153054011731837104) (lf 6272568599774962565128) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295474325) (lf 15704342539) (lf 114361961480272) (lf 14295474325)) (node (lf 4362575931) (lf 125357211287616) (lf 4362575931) (lf 4362575931)) (node (lf 122610245066907) (lf 9150612001129799385178) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056413) (lf 7674755336560062316552) (lf 2056413) (lf 2056413))) (node (node (lf 85837127663780156267462668) (lf 136348770959418) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630687883331) (lf 7822320301741961707564) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 1130496975025029142) (lf 15504007363) (lf 15504007363)) (node (lf 3490077) (lf 855768601528057876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73735) (lf 3539291) (lf 8191264180520473935898) (lf 73735)) (node (lf 128654337392778) (lf 1080990363735162982) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465229) (lf 1117010363385823290) (lf 5436465229) (lf 5436465229)) (node (lf 7315497005) (lf 16845881528) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731785) (lf 864776899690758172) (lf 909818389160575014) (lf 2214731785)) (node (lf 12349489316) (lf 8855419025868775440412) (lf 12349489316) (lf 12349489316)) (node (lf 122610110882003) (lf 8634112164368642523208) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 7674539163777948139528) (lf 2023651) (lf 2023651))) (node (node (lf 10134659209) (lf 954857688331354156) (lf 972891881070067792) (lf 10134659209)) (node (lf 175926223011872) (lf 14630469708) (lf 175926223011872) (lf 175926223011872)) (node (lf 6241820749) (lf 1130488177992351752) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 828747003226963980) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 109956263641099) (lf 10671579287) (lf 10671579287)) (node (lf 4899528713) (lf 8412697176895033917484) (lf 4899528713) (lf 4899528713)) (node (lf 1062975421309026468) (lf 138001058578458) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195179) (lf 882786895523250196) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548871) (lf 3440955) (lf 909831588400414742) (lf 548871)) (node (lf 11476967587) (lf 128649974611979) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 9150449851752004452406) (lf 50032947060803) (lf 50032947060803)) (node (lf 6913040457) (lf 122053643190304) (lf 6913040457) (lf 6913040457))) (node (node (lf 614411) (lf 3309935) (lf 122058139484192) (lf 614411)) (node (lf 97318390243469) (lf 7084324429206577840156) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1035933474257207360) (lf 6107603027) (lf 6107603027)) (node (lf 110620845065368920025317422) (lf 138002668585030) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 12214951990) (lf 7453367404769078444074) (lf 10134659219)) (node (lf 100617327796375) (lf 136350985551916) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 1117018059967332428) (lf 66526426865737) (lf 66526426865737)) (node (lf 974903) (lf 8191120055436793167880) (lf 974903) (lf 974903))) (node (node (lf 50031738724379) (lf 981884783653765174) (lf 936856480001867844) (lf 50031738724379)) (node (lf 15235326147) (lf 128657491050586) (lf 15235326147) (lf 15235326147)) (node (lf 122610177982670) (lf 1130493675819008012) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195149) (lf 855777397084340236) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3293511) (lf 747682205236772890) (lf 1597575)) (node (lf 125905692565637) (lf 1117009265149542484) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 9150548930943806783542) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 138001461329958) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 702640716170477700) (lf 3539321) (lf 7453232293481722200100) (lf 702640716170477700)) (node (lf 35737416622125) (lf 7822284264148849655836) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 8855473088855513284672) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 5682227753418909384712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408787) (lf 14362001419) (lf 909823886718713904) (lf 14295408787)) (node (lf 16711622839) (lf 14227767354) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 9150639019429028773972) (lf 52232909840411) (lf 52232909840411)) (node (lf 140754200477912) (lf 999903580008464392) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 981871590588432522) (lf 116557561364538) (lf 8191327260602071187536) (lf 981871590588432522)) (node (lf 125908377182341) (lf 9150404810258172526636) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585318752055590944) (lf 1130488178797658132) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3211543) (lf 7453367388276404027404) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 936849887898239002) (lf 2483200005)) (node (lf 58827026571307) (lf 1053962166686400519) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 1117002666804314170) (lf 7449731147) (lf 7449731147)) (node (lf 9224435015574619766954) (lf 1130525563669954602) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1695889) (lf 3539327) (lf 101166210400294) (lf 1695889)) (node (lf 131954281685136) (lf 1080949679992700956) (lf 131954281685136) (lf 131954281685136)) (node (lf 990910679573102740) (lf 8043744296414825070664) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153054011597390000) (lf 675614715594063880) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10256777031044682629126) (lf 16644104312) (lf 107764488126532) (lf 10256777031044682629126)) (node (lf 4362575901) (lf 136352327729216) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956933029675162) (lf 8634112179761805312100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754267504860) (lf 8191291192222633558024) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 86321998758028) (lf 963875879145439243) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768226848774) (lf 9150485875051465343020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 1130511268676403222) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 104463537012756) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122439) (lf 3440993) (lf 8781650062872800903194) (lf 1122439)) (node (lf 26941055131661) (lf 1117021359777448042) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448841) (lf 1035953265466703930) (lf 5436448841) (lf 5436448841)) (node (lf 16175177957) (lf 114361558278224) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 963856091224653852) (lf 7674755353052736733222) (lf 5436088337)) (node (lf 12349374612) (lf 9150611967044938924060) (lf 12349374612) (lf 12349374612)) (node (lf 135804653068439) (lf 9150666034429723279432) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056403) (lf 936823494652723208) (lf 2056403) (lf 2056403))) (node (node (lf 14563860617) (lf 1026915282369413164) (lf 1071975470918910040) (lf 14563860617)) (node (lf 141300197744817) (lf 16107044940) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832853149) (lf 1130500272620437512) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 7674539165976971395084) (lf 3260675) (lf 3260675))) (node (node (lf 14966579351) (lf 963880280748900424) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 8634103141776224976940) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 137999044624410) (lf 7449927751) (lf 7449927751)) (node (lf 3326251) (lf 7674755343157132083220) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 7674728322658879438870) (lf 286739)) (node (lf 12013854883) (lf 136348502523980) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 8043681236124437119030) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121098341) (lf 1130496975964553252) (lf 8121098341) (lf 8121098341))) (node (node (lf 1663115) (lf 3457393) (lf 118760007204896) (lf 1663115)) (node (lf 792728653582860428) (lf 8486276978811053899804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 8634031095177303195712) (lf 5839151123) (lf 5839151123)) (node (lf 131407411994831) (lf 138004682096710) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403111059) (lf 12886007872) (lf 7969903260431649685546) (lf 10403111059)) (node (lf 135801968320663) (lf 12214435894) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 1117021358502264908) (lf 14564384981) (lf 14564384981)) (node (lf 16712130791) (lf 7674638242969750470664) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 1053942377691824182) (lf 8191327254005001420868) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 128658162139236) (lf 1613893) (lf 1613893)) (node (lf 122609909481630) (lf 138001058463756) (lf 122609909481630) (lf 122609909481630)) (node (lf 3326221) (lf 7453277316283856453644) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3244363) (lf 855777398023864346) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1026938369496236043) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928820162573) (lf 9150611981338590085174) (lf 59928820162573) (lf 59928820162573)) (node (lf 13355929156955920744490) (lf 1130517866820010022) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 139275) (lf 3391869) (lf 909831589339938852) (lf 139275)) (node (lf 11215908654132681342992) (lf 900805692481929244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632852) (lf 954873077803089992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 5534689829625983565832) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10537312389) (lf 15301640199) (lf 7969903263730184568880) (lf 10537312389)) (node (lf 16711688377) (lf 15435874362) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287955624935450) (lf 9150566962934502342742) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 140754200232120) (lf 7674728314962298044424) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 51129505521691) (lf 119856096297018) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412670170696942895236) (lf 1116987273641410604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 104463537709076) (lf 7181475939) (lf 7181475939)) (node (lf 3326231) (lf 7674755338759085572108) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 936853186433122330) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 1080983766665396314) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 128649974612026) (lf 14027448523) (lf 14027448523)) (node (lf 7315742821) (lf 138001461411888) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 10470088732) (lf 999900283486847014) (lf 1695879)) (node (lf 1499315) (lf 8486457122796149047324) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 8855401035659521736776) (lf 48934106488855) (lf 48934106488855)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 819749699509993516) (lf 111063023042630) (lf 12282159251)) (node (lf 12886466742) (lf 119860189937736) (lf 12886466742) (lf 12886466742)) (node (lf 1810525) (lf 8855491124144743727206) (lf 1810525) (lf 1810525)) (node (lf 25636552798) (lf 7453151215494289850380) (lf 25636552798) (lf 25636552798))) (node (node (lf 120956816359564) (lf 1026926277485690944) (lf 120956816359564) (lf 120956816359564)) (node (lf 48933166964805) (lf 1035922479140929580) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 1130522263792844822) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 7453232284685629177876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 936839987327189024) (lf 1188959098322862084)) (node (lf 59926403964941) (lf 105563585773596) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 1080990361923141690) (lf 5436416017) (lf 5436416017)) (node (lf 62129856929895) (lf 138001864179780) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940557) (lf 1026906483658555403) (lf 8781587019075087368230) (lf 14026940557)) (node (lf 1396180759362289702) (lf 100067101294636) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1108004270019068054) (lf 1035944469373550668) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1728691) (lf 855775197792616456) (lf 1728691) (lf 1728691))) (node (node (lf 14564139157) (lf 1116987274916986924) (lf 111063425695814) (lf 14564139157)) (node (lf 140750441922744) (lf 125358553464916) (lf 140750441922744) (lf 140750441922744)) (node (lf 6376087639) (lf 137997836664840) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 765688905285763084) (lf 3449251) (lf 3449251))) (node (node (lf 2214846493) (lf 1035937874786959432) (lf 2214846493) (lf 2214846493)) (node (lf 5436416009) (lf 8855491092258906521644) (lf 5436416009) (lf 5436416009)) (node (lf 65428391780423) (lf 1130525562596212762) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457325) (lf 101165136347158) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 8191264178321450680342) (lf 1106053)) (node (lf 1351717) (lf 981901273039798283) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 981884780365316150) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1621361843396968520) (lf 137999715713060) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 114354578571296) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 8855256896282189807644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 8412679173491640680512) (lf 14295916739) (lf 14295916739)) (node (lf 131957436235982) (lf 1130525565817438282) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161240211) (lf 13422911560) (lf 936849889374634032) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 125356540198966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762026697) (lf 8634040113371674230868) (lf 136903762026697) (lf 136903762026697)) (node (lf 16577781943) (lf 909828288926007304) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421711769747) (lf 1116992772475125814) (lf 1071967769371164742) (lf 87421711769747)) (node (lf 55531042086981) (lf 131956831289446) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376071249) (lf 909804098395127820) (lf 6376071249) (lf 6376071249)) (node (lf 3260687) (lf 972878683977744396) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3375437) (lf 8191120065332397817882) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1053959969877868630) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114897932) (lf 954868679756480570) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900137643) (lf 138001058709546) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385035) (lf 3506557) (lf 7453250308979743342630) (lf 385035)) (node (lf 11216124835161333661712) (lf 8412616103305648078876) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 117112149942421) (lf 1080973869248512072) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 7453151213295266594824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 15436144742) (lf 8781623053369664536624) (lf 14295408773)) (node (lf 1414163272303001626) (lf 109964048269376) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610379350171) (lf 9150666042126304673878) (lf 122610379350171) (lf 122610379350171)) (node (lf 761917) (lf 936823494653034504) (lf 761917) (lf 761917))) (node (node (lf 18143888187405) (lf 128649974464523) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 8412580083304722071596) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772459235) (lf 1130488178931875862) (lf 15772459235) (lf 15772459235)) (node (lf 3277083) (lf 8781587004781436207116) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 909811792090808346) (lf 13221601413)) (node (lf 129204227498147) (lf 1080989262411497483) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 1080980466318344250) (lf 16040714443) (lf 16040714443)) (node (lf 7584194637) (lf 1130522265537675312) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140957193) (lf 819740903416971292) (lf 972881984257458214) (lf 1140957193)) (node (lf 12282388627) (lf 8412679153700431380508) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907479) (lf 9150566955237920948296) (lf 65427317907479) (lf 65427317907479)) (node (lf 811059) (lf 855768600722751496) (lf 811059) (lf 811059))) (node (node (lf 118208171532435) (lf 864785695783780396) (lf 130854232637510) (lf 118208171532435)) (node (lf 1581121) (lf 131954818023496) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 137998776573974) (lf 6241869853) (lf 6241869853)) (node (lf 17248952513) (lf 693631310576697356) (lf 17248952513) (lf 17248952513))) (node (node (lf 6375612447) (lf 1080969471201902603) (lf 6375612447) (lf 6375612447)) (node (lf 5436416071) (lf 8412670155297269645356) (lf 5436416071) (lf 5436416071)) (node (lf 130307497435301) (lf 1130493676758532122) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260711) (lf 909828289731313684) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989885118226438) (lf 3342697) (lf 936845484885409824) (lf 1188989885118226438)) (node (lf 90673421238059478307651620) (lf 117658213859356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131955422773448) (lf 7896107289032050409536) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856897071) (lf 114361960931408) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 936845489248239752) (lf 1053928084040663068) (lf 7453277332776530870314) (lf 936845489248239752)) (node (lf 101717107957927) (lf 11543347244) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 981902372551442508) (lf 5973401685) (lf 5973401685)) (node (lf 958549) (lf 7674593206973476683784) (lf 958549) (lf 958549))) (node (node (lf 118759605059732) (lf 900819990360948790) (lf 130854635290694) (lf 118759605059732)) (node (lf 4765294659) (lf 136353669906516) (lf 4765294659) (lf 4765294659)) (node (lf 778319) (lf 999873891919446024) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 1071933684510359564) (lf 3383707) (lf 3383707))) (node (node (lf 4362346513) (lf 116557561364556) (lf 4362346513) (lf 4362346513)) (node (lf 119310502109321) (lf 900819985864540214) (lf 119310502109321) (lf 119310502109321)) (node (lf 135255904018658) (lf 138000118136864) (lf 135255904018658) (lf 135255904018658)) (node (lf 3260721) (lf 7453250300183650320406) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 936849887629803542) (lf 155653)) (node (lf 2886000675) (lf 119856096297036) (lf 2886000675) (lf 2886000675)) (node (lf 118761216090248) (lf 864791189114060854) (lf 118761216090248) (lf 118761216090248)) (node (lf 1108016365720846502) (lf 111058526748704) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 3506539) (lf 111063023042592) (lf 106507)) (node (lf 97318390292621) (lf 131951865233436) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955422724240) (lf 954868679756578880) (lf 131955422724240) (lf 131955422724240)) (node (lf 61030076833839) (lf 1130525565414785092) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570207763) (lf 11543830572) (lf 972881984525893674) (lf 5570207763)) (node (lf 135802102669463) (lf 126455380754476) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 1035953265466703948) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 7231889363602151653384) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029859676187) (lf 963870381587218443) (lf 999913479236993104) (lf 50029859676187)) (node (lf 6644392003) (lf 136353804124246) (lf 6644392003) (lf 6644392003)) (node (lf 6376087583) (lf 1130488178260787212) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 7453232280287582666764) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3211591) (lf 972862187813208090) (lf 1138823)) (node (lf 15369281699) (lf 1080980466318344203) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 9150539923744552026166) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930565173291) (lf 1130500274633703462) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 95118293082253) (lf 3424633) (lf 972891874627551264) (lf 95118293082253)) (node (lf 7449468971) (lf 1080949679992553500) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8634103152771341254720) (lf 14698569923) (lf 14698569923)) (node (lf 62129856946225) (lf 1071978764957499486) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243039678052057092) (lf 14227767307) (lf 1071961176730878000) (lf 1243039678052057092)) (node (lf 16711622839) (lf 12885426234) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 8855464092651374805076) (lf 1794139) (lf 1794139)) (node (lf 141303956299993) (lf 909831587460890632) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8043492070650799079562) (lf 5100748811) (lf 8191291228506517274698) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 819749694074175532) (lf 125908377215173) (lf 125908377215173)) (node (lf 5973352481) (lf 1130525561656688652) (lf 5973352481) (lf 5973352481)) (node (lf 3227925) (lf 972881982512627724) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 8191147086930162090010) (lf 1409392645)) (node (lf 126456052375686) (lf 1026940571136852058) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449747535) (lf 963880277192015930) (lf 7449747535) (lf 7449747535)) (node (lf 9224444023324234498250) (lf 909820591069544490) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187979) (lf 3441023) (lf 8781442903887011250214) (lf 1187979)) (node (lf 131954281685164) (lf 981870486714155036) (lf 131954281685164) (lf 131954281685164)) (node (lf 990910679573217428) (lf 8634031099575349706824) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1085498367919390896) (lf 6493929528659879837704) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295408773) (lf 15704612970) (lf 118760007991384) (lf 14295408773)) (node (lf 4094124077) (lf 126456722931776) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 8634112174264247173210) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105581) (lf 8191264170624869285896) (lf 2105581) (lf 2105581))) (node (node (lf 86322065875085) (lf 105558217064459) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687948871) (lf 7896107278036934131756) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007331) (lf 1130500273559961622) (lf 15504007331) (lf 15504007331)) (node (lf 3522845) (lf 7453178241490100633620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 188423) (lf 3318163) (lf 8781559990880253329434) (lf 188423)) (node (lf 1417261) (lf 1117019160754192486) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 1035947767908483130) (lf 5436465225) (lf 5436465225)) (node (lf 16175177963) (lf 16845832262) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 85771235721244) (lf 936839987327451174) (lf 3288473609)) (node (lf 12349489300) (lf 9150566931048665137180) (lf 12349489300) (lf 12349489300)) (node (lf 135804653084887) (lf 9150620998433449492552) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 8781343808202534502408) (lf 2023635) (lf 2023635))) (node (node (lf 12416376981) (lf 963864884028997643) (lf 999913478834339920) (lf 12416376981)) (node (lf 1441187618913386528) (lf 15301640268) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241820701) (lf 137997836353544) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 855768600991186956) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 109960491532360) (lf 12819095707) (lf 12819095707)) (node (lf 5436416069) (lf 8634058105779951190060) (lf 5436416069) (lf 5436416069)) (node (lf 129757741613220) (lf 104463940362266) (lf 129757741613220) (lf 129757741613220)) (node (lf 3244331) (lf 7453367392674450538516) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 936853186164686870) (lf 155659)) (node (lf 12013838499) (lf 128652189450316) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 900819986133090358) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098343) (lf 138003608223776) (lf 8121098343) (lf 8121098343))) (node (node (lf 1155211) (lf 3342703) (lf 130854232637472) (lf 1155211)) (node (lf 130304007577765) (lf 7379472334386467536924) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933443) (lf 1053947873035124800) (lf 5704933443) (lf 5704933443)) (node (lf 132507192090855) (lf 138003205521478) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 1105978) (lf 909820588183830570) (lf 10403094675)) (node (lf 105015642742935) (lf 12214288438) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 1053968763756265548) (lf 8120901705) (lf 8120901705)) (node (lf 7986798679) (lf 855780695350837256) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029859659795) (lf 1026920777309929483) (lf 972885277557702724) (lf 50029859659795)) (node (lf 14161633475) (lf 131956025983066) (lf 14161633475) (lf 14161633475)) (node (lf 1004422578034032798) (lf 1130494775330652172) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244301) (lf 765688907164893196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3342663) (lf 7453232287984164061210) (lf 1204363)) (node (lf 15369281669) (lf 981902372551442443) (lf 15369281669) (lf 15369281669)) (node (lf 51132458688525) (lf 8412697182392592056374) (lf 51132458688525) (lf 51132458688525)) (node (lf 13355938164705535475786) (lf 137999849930790) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 774698310208405636) (lf 3187075) (lf 7453250307880231714852) (lf 774698310208405636)) (node (lf 62126769446959) (lf 7896071240443822080028) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 8855491103254022799424) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194641) (lf 855760904141242376) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537312403) (lf 14362435670) (lf 972874282441424944) (lf 10537312403)) (node (lf 1581241) (lf 14362001466) (lf 1581241) (lf 1581241)) (node (lf 50033349713947) (lf 8412697199984778100822) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754200477880) (lf 1071961174046523400) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1286173) (lf 117656804573242) (lf 8781623070961850581072) (lf 1286173)) (node (lf 1026937276696404162) (lf 864785690750566444) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1585317652275527712) (lf 137998641659924) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3227927) (lf 7969876222341210996748) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 972878684917268506) (lf 4630683653)) (node (lf 58827831877675) (lf 1053962166686400523) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 119852807847994) (lf 6375989319) (lf 6375989319)) (node (lf 9224444022773874507946) (lf 1130534359763107882) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1302667) (lf 85771235328007) (lf 909828290939273254) (lf 1302667)) (node (lf 1466419) (lf 1116978477548535836) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8412679177889687191624) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 7453160220494521352200) (lf 958563) (lf 958563))) (node (node (lf 10256777044239291965446) (lf 16643981323) (lf 909834889216999492) (lf 10256777044239291965446)) (node (lf 4094009373) (lf 13422395464) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 8855491123045232099428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986864223) (lf 8781650052977196253192) (lf 7986864223) (lf 7986864223))) (node (node (lf 120956816408724) (lf 981890277923356683) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217821735768159698950) (lf 954857684640301100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693667) (lf 137998776188950) (lf 7315693667) (lf 7315693667)) (node (lf 3277089) (lf 909808493555613716) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3490145) (lf 909817289648668704) (lf 1237127)) (node (lf 59926672416811) (lf 94568469331996) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843418185) (lf 1080989262411497530) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 138002669437008) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 963856091493089308) (lf 7969903258232626429990) (lf 5436219409)) (node (lf 1499191) (lf 8634112140179386712092) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 963886874261880908) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056371) (lf 7453223270889304653832) (lf 2056371) (lf 2056371))) (node (node (lf 14564139159) (lf 1035922481624170540) (lf 1071978769453793374) (lf 14564139159)) (node (lf 141300197695665) (lf 16643981388) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832803997) (lf 138001058430984) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 7969687071156861091852) (lf 3293443) (lf 3293443))) (node (node (lf 14966841503) (lf 981894678989979720) (lf 14966841503) (lf 14966841503)) (node (lf 4899512329) (lf 8855464070661142249516) (lf 4899512329) (lf 4899512329)) (node (lf 7449927719) (lf 1130514567479771162) (lf 7449927719) (lf 7449927719)) (node (lf 3375405) (lf 7969903248337021779988) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 909809593067552790) (lf 548883)) (node (lf 15235080355) (lf 136348770959436) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8412616117599299239990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584129097) (lf 1130500274499485732) (lf 7584129097) (lf 7584129097))) (node (node (lf 1155085) (lf 3482023) (lf 122058542137376) (lf 1155085)) (node (lf 1062946280693907620) (lf 8633850931400998748188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586627) (lf 8855392024062220468288) (lf 6107586627) (lf 6107586627)) (node (lf 131957436268774) (lf 936859781019861066) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013723795) (lf 12885426187) (lf 8191264189316566958122) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 116560447045686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 1117024657037197388) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 104465953783816) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 1080963973643681803) (lf 936859778536783942) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 131956697071716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1004422578034032798) (lf 104463000838156) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162383) (lf 104465953816588) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3260747) (lf 7453250302382673575962) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1026938372113596502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 8855491097756464660534) (lf 59928551661581) (lf 59928551661581)) (node (lf 13355938164155175485482) (lf 1130525563401519142) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 253969) (lf 3416479) (lf 909817289648947236) (lf 253969)) (node (lf 11216124826914795126800) (lf 7822320292945868685340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726246480931749908) (lf 981894675969966152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107185) (lf 828743704423596040) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286293) (lf 15301927012) (lf 8191264192615101841456) (lf 1286293)) (node (lf 33539064422427) (lf 15704342586) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765561280206010400794) (lf 8855464093750886432854) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056427) (lf 8191237149027105013768) (lf 2056427) (lf 2056427))) (node (node (lf 15944730714125) (lf 125351036928011) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 7379562415175108132908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181492323) (lf 138001461182484) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 7969903243938975268876) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 972881983452151834) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1117012563684425818) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 131948912148538) (lf 14966989007) (lf 14966989007)) (node (lf 7315742797) (lf 138000521019440) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695903) (lf 10469212171) (lf 1071957877524906022) (lf 1695903)) (node (lf 1466531) (lf 8855392004271011168284) (lf 1466531) (lf 1466531)) (node (lf 52232641470487) (lf 9150548940839411433544) (lf 52232641470487) (lf 52232641470487)) (node (lf 974931) (lf 8781325793804024987656) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 94561892663307) (lf 114361557975110) (lf 14429642899)) (node (lf 12886466718) (lf 125357748158536) (lf 12886466718) (lf 12886466718)) (node (lf 761947) (lf 9150639029324633423974) (lf 761947) (lf 761947)) (node (lf 25636487262) (lf 5682272791614206427148) (lf 25636487262) (lf 25636487262))) (node (node (lf 1302559) (lf 1035933476740448320) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 1053936877918847020) (lf 4899528773) (lf 4899528773)) (node (lf 6778560549) (lf 1130525562327777302) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 7453250299084138692628) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 1071947978161569824) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 109961632350236) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 1080992560946430010) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211051) (lf 16845881414) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879456905) (lf 1026906486276390940) (lf 8781650069469870669862) (lf 11879456905)) (node (lf 1396180759362289686) (lf 11543199788) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1108007568621101206) (lf 1053958868151468108) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1126035161941164210) (lf 7231871349203642138632) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14564139145) (lf 100059450884107) (lf 114361960628294) (lf 14564139145)) (node (lf 140750441922736) (lf 126458065109076) (lf 140750441922736) (lf 140750441922736)) (node (lf 6376087631) (lf 1130514566271811592) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 101164465258508) (lf 3482023) (lf 3482023))) (node (node (lf 35736342732817) (lf 1053952271081603083) (lf 35736342732817) (lf 35736342732817)) (node (lf 5973286921) (lf 9150638997438796218412) (lf 5973286921) (lf 5973286921)) (node (lf 61029808136231) (lf 1130534358689366042) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178801) (lf 909809593067241494) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 765696601867157530) (lf 1138821)) (node (lf 1315075282931302404) (lf 981901276328181844) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1053955576127045770) (lf 1026920777310109750) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1621361844068057160) (lf 1130514568150859812) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 936859778536783904) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 864776894657544220) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 9150548936441364922432) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877774) (lf 1130534361910591562) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7748434236364146507923) (lf 1105996) (lf 972878686393663536) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 126456051843126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 8855401042256591503444) (lf 14564368585) (lf 14564368585)) (node (lf 16577650871) (lf 936849886690279432) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407194837147) (lf 105557411708939) (lf 972891874627551302) (lf 120407194837147)) (node (lf 97926681079912863791333380) (lf 136354877866086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376071201) (lf 1130514566540247052) (lf 6376071201) (lf 6376071201)) (node (lf 3293455) (lf 999900281742016524) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3391821) (lf 8781415875692177211418) (lf 872488965)) (node (lf 127005875298467) (lf 1080981565829988363) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1026926274868150330) (lf 1695823) (lf 1695823)) (node (lf 131407411962059) (lf 104465014104106) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647179) (lf 3539325) (lf 8781415882289246978086) (lf 647179)) (node (lf 132504104607917) (lf 8486403079600620503068) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 1117002666804346952) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507057660081) (lf 7674512142180183867400) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1745045) (lf 15435874315) (lf 8781650074967428808752) (lf 1745045)) (node (lf 1414163272302936090) (lf 116561118134336) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 121510733439179) (lf 8486529214475047567450) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711431637323710524) (lf 972852292208869384) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 33537319477261) (lf 128652189450298) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687899719) (lf 8633941012189639344172) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 137998775877654) (lf 15369789635) (lf 15369789635)) (node (lf 3293467) (lf 8781623033578455236620) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 936833390257684506) (lf 11074183301)) (node (lf 94569476931722) (lf 1080989264223535204) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 1117009263874179130) (lf 16040845519) (lf 16040845519)) (node (lf 7584194605) (lf 999895882152001584) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 85765799510027) (lf 999903582021730342) (lf 2214731789)) (node (lf 12416606373) (lf 8855401011470265925660) (lf 12416606373) (lf 12416606373)) (node (lf 65426780905495) (lf 8486529204579442917448) (lf 65426780905495) (lf 65426780905495)) (node (lf 679987) (lf 7231817306008113594376) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 900814492534374444) (lf 936859785516154954) (lf 118209782145171)) (node (lf 35738221944865) (lf 136352864600136) (lf 35738221944865) (lf 35738221944865)) (node (lf 761941) (lf 16845881461) (lf 761941) (lf 761941)) (node (lf 141303889133760) (lf 6125012663782550487052) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 2080595991) (lf 1080969473014235200) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 8634031084182186917932) (lf 44535120453641) (lf 44535120453641)) (node (lf 129757741859012) (lf 1130494776270176282) (lf 129757741859012) (lf 129757741859012)) (node (lf 3309863) (lf 936849887495585812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490004101) (lf 3359083) (lf 972874282441244704) (lf 13490004101)) (node (lf 90673421238059478307651596) (lf 119857237147676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912791167120) (lf 8043681241621995257920) (lf 114912791167120) (lf 114912791167120)) (node (lf 7584211023) (lf 138002669486160) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 1080949681804935196) (lf 104465954062378) (lf 1204243)) (node (lf 105015777091751) (lf 116559775957036) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 1117010363385823308) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 972878684649324680) (lf 100060658843659) (lf 936859785918808138) (lf 972878684649324680)) (node (lf 5033730115) (lf 119861129461846) (lf 5033730115) (lf 5033730115)) (node (lf 778271) (lf 1130525561388253192) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 7453223273088327909388) (lf 3178761) (lf 3178761))) (node (node (lf 10625612834976808796176) (lf 117656804573260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119311039013001) (lf 1026920777309962294) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108016365720846502) (lf 138000520839200) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309873) (lf 855780696290361366) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 999900282413105174) (lf 286725)) (node (lf 3422871587) (lf 125353654517836) (lf 3422871587) (lf 3422871587)) (node (lf 972891882211803272) (lf 7822284278442500816950) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584145509) (lf 138002265882656) (lf 7584145509) (lf 7584145509))) (node (node (lf 221195) (lf 3539307) (lf 114361557975072) (lf 221195)) (node (lf 95119232770189) (lf 136349911810076) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 981890277923455040) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 138002265882694) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812127763) (lf 11543863340) (lf 999903582290165802) (lf 1812127763)) (node (lf 105015642841255) (lf 128654404042796) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 1053967664244621388) (lf 5973385289) (lf 5973385289)) (node (lf 974951) (lf 765686708141637640) (lf 974951) (lf 974951))) (node (node (lf 32437539397651) (lf 963870385144250422) (lf 999917877283504216) (lf 32437539397651)) (node (lf 13624713411) (lf 125358956118106) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 76973665943564) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 8781397853597086302220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3227975) (lf 7453223280784909303834) (lf 1204359)) (node (lf 11611185285) (lf 1080980468130512980) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162635) (lf 8412679167994082541622) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076801099) (lf 101166210785318) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293049477) (lf 3449251) (lf 1071971067906097184) (lf 95118293049477)) (node (lf 7449468967) (lf 1116978477548388380) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 8855464081656258527296) (lf 14698569875) (lf 14698569875)) (node (lf 7584211025) (lf 1130534363252768862) (lf 7584211025) (lf 7584211025))) (node (node (lf 1243039678521843716) (lf 14228217940) (lf 7453367408067613327408) (lf 1243039678521843716)) (node (lf 12953526455) (lf 13422362682) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 9150611997831264501844) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956299961) (lf 936853185225162760) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 981871590655615114) (lf 9328754746) (lf 8191327257303536304202) (lf 981871590655615114)) (node (lf 117111478853765) (lf 7084369473998944649260) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585318752055656528) (lf 1071933684980760588) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3277077) (lf 999903580276899852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 104465953931290) (lf 2483134469)) (node (lf 1400875) (lf 1035947770123173978) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1026930672914726970) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023324234498218) (lf 1130514568553513002) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1187975) (lf 3473791) (lf 104465954029606) (lf 1187975)) (node (lf 131953275011216) (lf 1026906483658948636) (lf 131953275011216) (lf 131953275011216)) (node (lf 972894631594852500) (lf 8855392028460266979400) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464107209818288) (lf 855766401699463176) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237015) (lf 16107233392) (lf 122058542874718) (lf 1237015)) (node (lf 4094124061) (lf 128655746220096) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 8855473103149164445786) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105565) (lf 8781559980984648679432) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230797) (lf 105562445021248) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 8633977040986658373676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442819) (lf 138001058545686) (lf 15772442819) (lf 15772442819)) (node (lf 3178785) (lf 7969687075554907602964) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3375457) (lf 8191291202118238208026) (lf 319495)) (node (lf 26941055131685) (lf 1080992560946429963) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 1053962166686400570) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726117) (lf 111063023394890) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 954848891969896476) (lf 999890383050162214) (lf 5435957257)) (node (lf 101167016476820) (lf 8634103132980131954716) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610110881943) (lf 8855491107652069310536) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 74771488571400) (lf 2023603) (lf 2023603))) (node (node (lf 14563860629) (lf 963864887586111532) (lf 1071971072872398928) (lf 14563860629)) (node (lf 1441187618913386528) (lf 15435874380) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241755165) (lf 1130494775062216712) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 693631313126834188) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 954873081494143048) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 9150566939844758159404) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 138001461231642) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 909808493555925012) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 972881983183716374) (lf 286731)) (node (lf 15235063971) (lf 131948912148491) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 7822320307239519846454) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584145481) (lf 138004682096672) (lf 7584145481) (lf 7584145481))) (node (node (lf 1269899) (lf 3375473) (lf 111063425695776) (lf 1269899)) (node (lf 130304007577741) (lf 8043555121041219354652) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 1116998268757835840) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090831) (lf 122053643190342) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 475147) (lf 1071950177185087530) (lf 12013707411)) (node (lf 135802505322663) (lf 105565330604086) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764553) (lf 1080990361923141708) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986798647) (lf 792708305905909768) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 1026920779927552054) (lf 7969903274725300846660) (lf 50031738740763)) (node (lf 15235375299) (lf 136354072559706) (lf 15235375299) (lf 15235375299)) (node (lf 122610177982622) (lf 1130496974353940492) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260685) (lf 7453250294686092181516) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3162443) (lf 6494019610548032061466) (lf 1335435)) (node (lf 1026915284114751620) (lf 981902375839809622) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162629) (lf 8486529194683838267446) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355938164705535475754) (lf 909818392046288934) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 774704907479523466) (lf 3219847) (lf 7453277329477995986980) (lf 774704907479523466)) (node (lf 62126769446957) (lf 8412580074508629049372) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 9150639008433912496192) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194609) (lf 7453115184498247565320) (lf 7584194609) (lf 7584194609))) (node (node (lf 117108525670547) (lf 14630469643) (lf 1071953475719970864) (lf 117108525670547)) (node (lf 16711688377) (lf 14630469690) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287955625001034) (lf 8634058128869695373398) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1153058410315055288) (lf 882780298453483528) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 18143888236565) (lf 117657073008698) (lf 18143888236565) (lf 18143888236565)) (node (lf 954873085387358340) (lf 900814488306401324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859683) (lf 1130494775867523092) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 909804095509413900) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 999900282681540634) (lf 9463472261)) (node (lf 58827831894059) (lf 1053962168901124186) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 125351037075514) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 138001058758704) (lf 1941613) (lf 1941613))) (node (node (lf 1695883) (lf 117656804573195) (lf 936849888703545382) (lf 1695883)) (node (lf 3959873587) (lf 8043735265026314502172) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 8486466154184659615816) (lf 52232775721031) (lf 52232775721031)) (node (lf 958547) (lf 7674521149379438624776) (lf 958547) (lf 958547))) (node (node (lf 84023517546408279781031942) (lf 16644137080) (lf 936856486981271620) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 116561655005256) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224362949183415074970) (lf 9150639028225121796196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 210014640652382) (lf 828743704692031500) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120956816408716) (lf 981890281211904064) (lf 120956816408716) (lf 120956816408716)) (node (lf 1646665) (lf 981879282807177260) (lf 1646665) (lf 1646665)) (node (lf 6778806341) (lf 1130514567211335702) (lf 6778806341) (lf 6778806341)) (node (lf 3178789) (lf 7453223277486374420500) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3514795) (lf 101166210138144) (lf 1368199)) (node (lf 24741897609229) (lf 100066027552796) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 1117018059967332410) (lf 7583965261) (lf 7583965261)) (node (lf 15906676909) (lf 138003608961118) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 981870486713761803) (lf 8191264187117543702566) (lf 9731940489)) (node (lf 30239992635415) (lf 8855473069064303984668) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917878962176150) (lf 981901273039798348) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1859795) (lf 6272640657369000624136) (lf 1859795) (lf 1859795))) (node (node (lf 12416360585) (lf 1053936880133685292) (lf 107764890779716) (lf 12416360585)) (node (lf 106115624272048) (lf 117661971955796) (lf 106115624272048) (lf 106115624272048)) (node (lf 121510666338460) (lf 138001461084168) (lf 121510666338460) (lf 121510666338460)) (node (lf 3318163) (lf 8191048000041778364428) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459926) (lf 1026930675263766600) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973352521) (lf 9150611975841031946284) (lf 5973352521) (lf 5973352521)) (node (lf 6912794663) (lf 936833392740794394) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 8191264177221939052564) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 936831191234428950) (lf 548899)) (node (lf 12013887651) (lf 963886877550231636) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 8855337975369133785142) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121000009) (lf 138001058660388) (lf 8121000009) (lf 8121000009))) (node (node (lf 42333143932933) (lf 3359091) (lf 130854635290656) (lf 42333143932933)) (node (lf 1062946280693907596) (lf 9150359765465805717532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 9150539929242110165056) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796814) (lf 1130517869235929162) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161207443) (lf 12886040640) (lf 104465954111536) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 117659958689846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 8412679184486756958292) (lf 14564384969) (lf 14564384969)) (node (lf 16712130743) (lf 882806691161735176) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897477251082) (lf 1080963975456096310) (lf 972888576092618822) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 136354743648356) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376104025) (lf 138001461116940) (lf 6376104025) (lf 6376104025)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3293515) (lf 7674611231267590848538) (lf 1597603)) (node (lf 10847144912192639614982) (lf 1035945571099918422) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939109294114947084) (lf 9150639002936354357302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407546245347) (lf 1130534359494672422) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385041) (lf 3441021) (lf 828755801064947750) (lf 385041)) (node (lf 91882494649641645491191824) (lf 7896107269240841109532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 102762974726248130400518164) (lf 1035937872303718472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419363537) (lf 7231790284410349322248) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295474325) (lf 15301640203) (lf 7969930285327948841008) (lf 14295474325)) (node (lf 32439015923739) (lf 16107044922) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287405265141786) (lf 8855491115348650704982) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2056411) (lf 8781532959386884407304) (lf 2056411) (lf 2056411))) (node (node (lf 33537051025421) (lf 125353654517818) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276696404100) (lf 864785691555921964) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6913024067) (lf 936830094205911060) (lf 6913024067) (lf 6913024067)) (node (lf 3195163) (lf 8191264172823892541452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 999903581216423962) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1035953267949748324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 136347495530554) (lf 16040730831) (lf 16040730831)) (node (lf 7315742765) (lf 1130514568956166192) (lf 7315742765) (lf 7315742765))) (node (node (lf 927828394321723526) (lf 10470121500) (lf 104464745283622) (lf 927828394321723526)) (node (lf 1466515) (lf 9150539909450900865052) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 8412697192288196706376) (lf 47834326425623) (lf 47834326425623)) (node (lf 974899) (lf 6125012661583527231496) (lf 974899) (lf 974899))) (node (node (lf 14429708439) (lf 94567328596012) (lf 118759604551750) (lf 14429708439)) (node (lf 105565935550622) (lf 126457259802696) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869909) (lf 9150666050922397696102) (lf 6241869909) (lf 6241869909)) (node (lf 17249018097) (lf 855766401967898636) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214846491) (lf 1053947873035026443) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 1080958476085723180) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076771388835266596) (lf 1130534358420930582) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 7453277320681902964756) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205138888510980100) (lf 3506533) (lf 909820588183601184) (lf 9740205138888510980100)) (node (lf 33538393350157) (lf 10469605404) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178595529) (lf 900825483691229248) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211047) (lf 111063426048074) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940553) (lf 1035913685531148316) (lf 828759099868315690) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 105564659515436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553951382) (lf 1080980466318344268) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991349) (lf 747672309632122888) (lf 991349) (lf 991349))) (node (node (lf 101165137297544) (lf 864791188308672523) (lf 118760007204934) (lf 101165137297544)) (node (lf 140750441873584) (lf 128657088397396) (lf 140750441873584) (lf 140750441873584)) (node (lf 778331) (lf 1130517864806744072) (lf 778331) (lf 778331)) (node (lf 3514795) (lf 104463000141836) (lf 3514795) (lf 3514795))) (node (node (lf 2214830097) (lf 1080973870792310856) (lf 2214830097) (lf 2214830097)) (node (lf 119311039013061) (lf 9150666019036560490540) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143526567) (lf 137999715434528) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211569) (lf 828753600967917590) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 101165404782618) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1026937272601968724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173398212746) (lf 1035927976699068470) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1925227) (lf 1130525563267301412) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 972888576092618784) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 900805692213379100) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 8412697187890150195264) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 999913474338046032) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 622603) (lf 909831590145245232) (lf 1220629)) (node (lf 9076653868811560468630) (lf 128655075131446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 9150548947436481200212) (lf 16711885013) (lf 16711885013)) (node (lf 1117028512710705334) (lf 972878683709308936) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120407060603027) (lf 105562444922938) (lf 1071971067906097222) (lf 120407060603027)) (node (lf 117111478853827) (lf 131957099724906) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376005665) (lf 936825696159399948) (lf 6376005665) (lf 6376005665)) (node (lf 3326223) (lf 104463000453132) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 7453277323980437848090) (lf 1409359877)) (node (lf 100066766635142) (lf 1117010364392734806) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436465227) (lf 1116998268757737530) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962027) (lf 138001461362730) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 3359103) (lf 828759099599880230) (lf 385055)) (node (lf 132503030833297) (lf 8855337961075482624028) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 7896161336625625464904) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419117745) (lf 5682272789415183171592) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10537312389) (lf 15436177510) (lf 12752191558) (lf 10537312389)) (node (lf 11584825526706189451290) (lf 117660629778496) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 121510733373595) (lf 8634103167064992415834) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 999873890375745544) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 131948912001035) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834057990211) (lf 9150449846254446313516) (lf 47834057990211) (lf 47834057990211)) (node (lf 15369789603) (lf 1130493676490096662) (lf 15369789603) (lf 15369789603)) (node (lf 3375389) (lf 7453160227091591118868) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 7674755346455666966554) (lf 13221666949)) (node (lf 128654404575370) (lf 1117018061242564708) (lf 128654404575370) (lf 128654404575370)) (node (lf 1071978771065200842) (lf 981902372551442490) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7315693645) (lf 1130525564072607792) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 85771235573788) (lf 1071961176059789350) (lf 3288473613)) (node (lf 12013838485) (lf 9150548916650155622428) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038939215151174) (lf 8634103157169387765832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13651122103079349665842) (lf 693629114103578632) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 118209782210711) (lf 94563100622859) (lf 972888582535184458) (lf 118209782210711)) (node (lf 1441187618913386528) (lf 14227767372) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 761933) (lf 1130480481410842632) (lf 761933) (lf 761933)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 1116998269764829248) (lf 6375596059) (lf 6375596059)) (node (lf 5973286983) (lf 9150539918246993887276) (lf 5973286983) (lf 5973286983)) (node (lf 129757741858980) (lf 1130496975293464602) (lf 129757741858980) (lf 129757741858980)) (node (lf 3326247) (lf 972878684514615316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13490069641) (lf 3391851) (lf 1071953475719790624) (lf 13490069641)) (node (lf 90673421238057828838834188) (lf 125354795368476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080978823360086160) (lf 8412616123096857378880) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584210991) (lf 138003206357080) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 1116978477548142599) (lf 909828291207708714) (lf 1543675923)) (node (lf 105015777091735) (lf 117659287601196) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 1026940568519524428) (lf 66526426882133) (lf 66526426882133)) (node (lf 991351) (lf 8191102041038283653128) (lf 991351) (lf 991351))) (node (node (lf 118759605059720) (lf 100064886882358) (lf 972888582937837642) (lf 118759605059720)) (node (lf 5033746499) (lf 125358687682646) (lf 5033746499) (lf 5033746499)) (node (lf 52232909938767) (lf 1130534357481406472) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 828753600296828940) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 117653516156939) (lf 1335331) (lf 1335331)) (node (lf 118761216090308) (lf 1080963973643714614) (lf 118761216090308) (lf 118761216090308)) (node (lf 130857387704486) (lf 16845832224) (lf 130857387704486) (lf 130857387704486)) (node (lf 3359031) (lf 7453277321781414592534) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p38465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a1a3b8c82d01861dc43cf476f8faa1f743b0876f0efa20ac96652fb8ed24be63cc80c2a58b4b141508737258e377c7218e491ad2113c3558d4718e6063c97bc0c30f2a1e643b087690efa209c966d2cd00ed4bd606183c90f324bce44f8826a5e3019c0348e2ca5df022415087370e6a4bbc22286ab1aa6351c639824d056a1fd43b087950faa030c974818f1bb94bbe39b8e331d164ba422787dd0ede20ac1e483cb06fe133474b92ed88b21652975c1ff04c54ba61028234a5cf0234972c7370e6a107a971c73f0dda1b8418d837706a54b861bf84d907994b7e92992dd8066098a96dc0670e6a08cc93681ff04c638e295dc44f1ca949ae315837f0a5610526dfc08f24d51d9695d92a524fe39c43b28dbf1c754afe07e8107251a377a6dfce7125761d9439f80891b7e0ddc1a9835505da0c340ea81ed03ca4afa96ccb9f049a2cda96bc073000a052215bc2b70185384e26c8e648fef22bc3fb4dbf9ce24aec3b28e4e951f024c22980d68ecb4a9493f806f0e861cdc39a82fd06b208fc06680d503aa07b40f2803703fe08240e784231b7e1d946fe8de11b22385471c8e5f1cae06c4295826f151d1d9603292c71c264b5c3b2826704d6362a96bc2a11c0e36746f68e9b01d206c422892909c271d0c0e787371b1e384c6ef8dfb1c8e392c13a81b10a562a3a6dfc1e9019a49fc6df8dc2995b227c3d64cab8e6a32b43408caaa5ab13646e352bf8542371c6ff8de300ca041c0748149257e4b4e3d692cb913e1e6295dd2cb25750ade3ce82b725a31dbc3fe52cf83ba077c6ea52cd80120f22965c20900de1ba437085fb04814b263158b8aa58f021c0448ddea58b03b40728d76a57b22b43d452bba57601bc37692bd047d4a460329290a58701cc0619263a4c61df2960c4d9029d4afe6e38e6f00ca11440614be580de0bf411f47bb91121eea3b2c2a501121cdc39a844b0c562f9412a87e30eca1e5c06180e91bb214ac7064dbf80664a3401b87370e6a03540f681e9084637146df8dbb1b9e3754133862b0a562f9295dc6ed25764af617e82e2a57700843a0808d25720a5492d80aca5731cd41088262a56f0d6c0fe52b586d24ace17e8352a5630a7c03380c324d21e641ad876906a61f641768232a55f0d6c956c2ed06a54aae0ee8148a41b0acc9068232a55322b43ea52a7915e1eda952c7410e6a0a5c14d92a38122082c13152a1915a208a94fc8af0f2d4a3e0838065251d4a761ad843d253707f406192630f8d4a6639b9297811e069a94ac6ed0dc201b4037831b24b94a4e06482c2a523041c061928f8f2e1e643b287690f6e1eb40ca857302954a360f29252a4e303a4938806703fa1f1c3e587610ed21e543ea8781018608d403d83bb1d254a2e3d7928991121f6a943c14900e64a163d488ad0ef94a0e19683528f9307f409087c9250322bc3d14e71a5020cb4738528186a60c8c738527f8e6a49f6048825ea4f71dbc3ee527986861cf293bc8c3116a21fa93ac7dd01861dbc3ce526b8e6e49aa939c78d0ed21e94090527183aa1cdc0eb81d91bea375c937c08f24d549b61028232a4d7044c0d552698566499e06192658fea498e4568794a4c3015c054525f889a3a4a92ec0d106b1496e0648358a4b301bc92bc209047d224e192872c8eeb1dd4449525580aa47a2929c73724a3023c0d5480581aa0d523bcc7791009085610982150de91dde3bb88a8a49f20541b1524d82b20c6a0dfc18b037d492e37f8752a43b487440343bd8e1a0ef426f524985a60b92923c717064a1cba922c7170eb20ca439752438eae1caa920c15909e548fe8ff80388ef71dec40a523d841648ee02c822ea4731c2c3a95237892e489291ac36305ea48ce40a87ff91821ffa918c1ed06ad48be19882e4a45b169c915c84d116a21a2914c1370399489e24b8513244b15b409b84c4a4470cb409e82e48e471bdc39152218e2a14643ac832f0e5d226e44d86de909f229c427521f90c221bc40748599182216290ec8c111411dce3b9880305e9214e4608852a4370b0406b488f917e230444752198b4e121645288a710d511ee23d80cb0909485e2ee87490985485638582f2a4271bec27e84890961484600f8035075d483e9078f4907b63cf2907c3ef07be3cea906c7d5241722b43fa52098192032c2c8400180120014000844107b2134c1e3814b240f20a4902c8890f5d480e06780d30071480639e8873114e22da8ffc20d041e1bd28fec7150b1547ee36091f988ba035a8fbc6e30dde13c28fac7590e6547ce3898730a3e30e241c582df0de947be22a8482a3db01ac07a8080a3d704a4110803889eb13d437284eea3cb35d42958d7c8b1f024c1c391e48b17163c06a858aa3d301ac07b83f90101479e22a8590a3cb114c20d51e38e7a0d8445988b5102d478611682250071477e2ac840d0caa4776297873d10b2476e46088b0a3b3084412e51d78caa10343184871916a21c28eac27b23a71cf43f98895117147462ac840d0a69473e2aa8530a39b044408d81cca3971d448e4c8a1238f230445f51c5823606928e1c6ef0dca08fc3004d1d8a06142468e51c18dee1c1439151bf8936127401c51bda37a195c5cf51bd84522c228ddc2cf23730d0c19c51b7a31245e42fa90dca36b15542b984910a5d46ce281850d18f546c664e8501190546be157865d04f5) (ReplayFast.packedGroup 6 0x4f3c9e8c449089a107c74353cf83ca018c9e78823115a1df49e880411c02038c03953d38c564e0470753d185da079492b8e18a79f4f3c17681e501aa034406687370e6a08fc01b9372a79f4ec40c184db03ca4f3c3158e3ea4af034492b53cfa4f2079406a87351d061a7403193cd8bce4b8473a53cb87ae0f229e4c5e704814b3606a80630e6a1a742f38dcd07c64b326b2c0e31aca37f2975c0cd0e6a49b411992d7a5d637ea943c063259621943ee82330026001c94352cb80c61e143d892d6a4bf114492f4239a59608e26fbcdfb275637da3c5c78b24f3079493c53c786b64f1613282c2a7874ee46c1535f889a37323c5c1e5019a018c39b873526c2380407180730efa1dfc45688af0f2a1ea43c5935f01760a7c1518e531c7e4d9c9dc826304ca365c019809b035a06a29afc1e503ce3a040ea806326be36d407f814b2783136473a535f83ca380407181e71d02075406a80cd00c64d7c6cb8085018611249728e78a56f07540648741053237dc95b82c2a77f0a8c10280890e6a1e6c3ed80c30476179c341869d24be3a9a9deccad0f714a7e00c80c3253e1d8a951c8650fd1385639a8e15254638e29ddc2ff26f94eae10593aa905b204c41653b9811a1cd4142825ea76f1e5c06153b5807e018c07181af00ea4d6e9ad8120a767075494c9322a763024495c53af81e20b0a9d6c1ad03624c346c953ab8e6a02441418260a7534ccc0fe4be584122f929d3c06301b6026c03a93a5a63e1e329d1c10702914e862aa84910ae614c29cfc1e506a9094e0448252a73b1a449cdc6e90dc217ea0d3c08f0e861cdc16180c901e2069c929810d03a54e6619182e4a72f0d0c1b053959186202645a8808a727018c07181d903fa052465687caa7231cdc2c5538f8fd221943c8538d81e20a2c161530d811a03c4145930ca717229440c538990ca1db29c3c73d114622d445952638186498c03a5385803e013c0e981a8a70705941b953818d761a623bbc77710a14dfe24285a8a6fb0da41a953598dda4d629bdc32d05c54de6461885b916a216a927ccad0fc9201e9ae88071182493a452c8a711494dde3ce80c2a6eb379c93ccdbf1b91250e6df8de2909b215c43788c88d4b22d442644db89b64a0c3524941826a0b92352c6ed05ca49846f144db8e6a1cfc26d82a90d4a2d1c19683728d4b379c6df8735166a1bb437083430d4a4d7458f937506311a9639a8b3506861dea26dce011bce357439a8b350e6e2e2c39f83751ca62d1c1ae8e6309b609949b38e3f04da4dd440388c1116249e226dce531cc60d740748de71b7e37240ec87370e6a2e2c4a18741160e250471f8297053a4d7c6da80ff26ea2044352881f1196136a9bac735166a4d741918b1e89b71d443aa870b09b6160c99849419bce36fc39a8b35128a1bb43708247067a204440f88cb0d4a1d4438592b9063e2c7a352c811103e232c4318807118222c439b873517161a94228844b0ea61b5429b46a585421cd46ae8b350e6e2e2c4a1894124ce1a9493cd2790ab22da29b9c4231cf14dc61318e3ea4171f8490582b28ef70d843bd8806a6df1a7c34a536d8e1215e43a9536ba65239e29b4ce7908963a0a9b3c08f0e6a097a9b2c1e506b14d8e1f6804300ed36fe0f18dbea6bf023c39b935ea6c3023c39b803d007e365c6da935f821a07140d4535d859e0cea45fc8c1117e492a9adc7a3115e1dfa9acd26105c947966ef862b1bd9358e8f28d62a6af063c2c28df2a6a34d441aa92830e7e4d561548376a6a71b2c34c5351a5061cdc37086eb03d207b427b8e6f1602160457f534f88ae035a9a6c29d053e388a9a5c45d0b214b060328e4b1c864afc0f092c0a69301946b48e4307c601ea9a3c44d1c594c0e0779302a4c304349464dad819203349304d819b5a4d1c6c081af1b094d1e0dd81b11b5536b66d68dd9036a362215bc7350d2a1a7434f843d056d4cfe99f8358a6474c8c6dd81d71b794d160ea8dfb03ae07646ef8dbf1b854d0e12a80c3253e1f8a9a0c8ad0fc14a0e1919282a67f0c841aa476986b60d4a3b0c0670542030c3cc87690fb21e543b087f525d249b4176835306b619dc15c52b181221cd412f826304ca07fc958533d86b60ae299dc0c326734b2c9365337913e1f6299ac1e905fe0d62999c7cb263f227c3c04daf80ce4c7a6b3ce7105421d94999933725be4cd40f48dbf05fe37741a98df906b6075c0b481651ace36bc03181af25354cd63b292df266e370499a81d91bf14b7e39a8083010e02246ee8e2303ca4b7a99bc0e91bf14cd63b28dc100ca39c499982a101861e643b487ad265a019439b814b099a162c2bc8e34a667113c716533180ca030c969814ea65b03f4083932ca65f2304403532da51a3772995c0d506b14ca639b8735264f024c20f53258bd6354a6b2c0e901ca3592991c1d903ba37623fbc7e30fee0ad2990c6a90bda354a98fc03f00e54c7671885f51d0d4c6e457878aa4cf499c15a53199bba4c5e2fa8deaa3b71b7c39e91db112d4c563ca87e10186063c12c5313a61e1d4a988c6f724964c3e39e91db117d4c3602c80a88faf0224033820525d209543eb930b915e1f8a965d2cb0fb14c2603392e8a60f075c0d880c3013a1e544568788a60b016c0565303811a013c05453018e6a19d463852ff8e86058c0e652e788a64b9a97ec44b089e)) (q (ReplayFast.packedGroup 6 0x1124295835e9b53035406687370e6a108c73a837909b211341e647bd81aa1cd42f3869d0bda3a0a3b6c14309910d7e6ae808703aa018c3ce876d0f7a030c0ca80e5035a0d2c9ef835f0032205c1c18385113322d444c86de8f634dc40ea80631b521ec41194da981aa033439b8735053e0a8c1538e531c7e3a0c13193b90d3200dc6cb86bb084639f473c84291625359e08386830006035403187370e6a0d4c1768d671c0e14ac6d4829f05460a9c6fe8dfb1c1e4ee434c8d890d7638242148b629b53018c0ea92eb0f631f7443287b12745359e0ea80d5019a1cdc39a84231c0600dc26c8263029e37ec3d782a3251249b2341cdf900071a0c9e780031ace36a4176937d1c5136a66b38683279e000c0f68e35268e4cb496f81a71bba038c0ea80d500c61cd49d193930f5e06c44448d8d0f364ee40618e230b3e0a9471993811c6d359e9e786830006051c06a86e90dc21cd471292e31ace1fee300869c846f1df445687a90af2052a001c1ed01c6018c70982370f961f3444f88890f021eb43ec879b0ff601cc0ea8063000a052c0018e5f09b23952001c03d000e000c01d80e303aa03540318735053e36a415c80c3046a06b434f86790d3249c211bce1301c6075403181fd035a08dc3d487af115a22243be87f50f361f6c039803b0006001c01e8dab1b53075406a80c9019a1cd414f82b30572030c11a82650d3e19e405486991b5136ae06480cd0156364211bc1d501c607f40d68db90e7e08dc17683531c260ddc0f681a7019203340318dab020e06c40a585791b4a387c02c80aa9b57376c6f98579029603fc1708daa9b73384c07181a703aa0334031873525761df43c088ad113e1ea43e587f903fa36e46f0829f05660994133825f1bbd36e60d681ed03aa041c0d781b1029615e472f8da51b720a7c15982651b59384e11b82ed03da038c0d381d500c64df46f18e6f020e398470b92bb0efa22b43d48e13029539860d38de3010e038c0ea80d5019a018c9d593ad1c764a3c15180c308924b947344237834e07547108e611bc2378c1b482369cc3075471080e300c6021c08393a327261ea43d781ad036222b444482370efa1e6c3ed92bb1cc20da49eb52bb80c64aea9ebcd93261a385a9e7c68301c6069c0ea8063279e38ac7108de71ca6041c9d193930f5206b40d888ad27ae365c3be8075261a010470c53cf8d064f3c71552cb820e021c9658192a79f069c07181d500c61d0c39f8de7010e041c9f081ad039a073c9e781fd00ae0dd43e587cd2772227c4448e3f0f021eb43cd82a30296030c9f28075077239d29f2c0c9019a010470c828b01591a0e1ad93cf0d054f8e0d38de7020e021c07180d5019a018c39b873500ea1df4456875f00320de42118e7906fe39d29f0d3d7034e379c083814703de038c0ea80630e6e4f7c03a877d115a1ea494353df8192033401d803d0156365a9b8c0cd0e6a07fc1029370a7af0f3c9eb8e7d27bb0354064847ca7af0f7473a53cf834e0bb41a98de7020e051c0f781d501aa032403187370b1613340a587a9115a1df49e683cf1cea0f7423e8e7ca79b038c9e0c06300f54b2e39b87b9113e1eb4943c14b24f313342c5468386b6038c0d381d500c649e411b8ddd010e4e8c3d487af115a22243be879b0d06030c9438e1125770104039528781c60324066806300e600ec01e8d8d261a02a4712828726991e2e01e92ba8d074d1c3c5423781c6069c0ea8e210d06378411b8ddb2756377c1519286846f038c0d381d501aa018c39a8201250e4b2c15388651bea1f7411b468383aa38849e080e300c64e8c3d488ad0efa1a0c6c8803d00e53886071829f250d1a0e03181d527461ebc44487db0f5222b43be80e301aa1cd4341928700e60a9c00380411c4208de11b93bf8bce1a7295dc1b10135388672693ab1c411a0e03181d527461ebc44487e70fb61e6c04380e301aa032439a82050546030c11d85e705861a741328255277e1a0c0f68e829cc3075406a87351c2a081415180c304764aec2f3869d1cc149e693c8743034e073c9e0c06303aa4f049d187a9115a1df43d788890fb6038c0ea80d500c61cd49438073053e0a8c15380070082385411b93b90bce1a7472653c181c6069c0ea9287053e0a8c6f093b91bbd49e60d381ad03aa035406680630e6e1cd46ee8087020e4e8c3d6889f0f72065493c841f1c6149e6295878b9c6a07b471541a783ca1e2c71580d5019a1cdc39a93b127ae35949e881a69acb0224042808b1bf6363c72392e70b3e39220d3d3b103ca38fc0f2936127ae4f3c93c81e503aa035406880cd00c61cdc39a81a7035200cc01a80fd084605243d78889105209049e68e78834f01c40d38d6503ca069c12593d703aa018c9e080c284970a7472941a7a7ae07940ea80d500c61cd40d3824b2782030c1528e011d061a649edc6bb27a7167c73e53c1a79e49e40ea80630f32227c3d6857902994ade19183188497060c26d80d50e6a038c0738e091b124b9c9e98e06834f06b49d8818309b607940ea80630e861cfc04a80db03a64f04132824b04de030c3ca88ad0f8e069c95b93d985c20dca9e0c0db27ae4f3c93c81e503aa018c04d878d113e1eb49e0814ca7af079c0f28e80a79f079c0f293cf1d014f562238e90a79f1e2c0f293cf1c554d8e0319362a79f035406687370e6a) (q (ReplayFast.packedGroup 6 0x1a246974dad86be07a40d98003256a36ac0d393b1258e075403180c30f32227c3d68dc71bf21364737435f835a36ac3fe81b3034e000c9d892c703aa018c71f8e831c020a940d781b1018636d46cb8797261a36b44578e1904ca1d8c3f1835e9bb736ac3fe8003034e035406880cd0e6e1cd46ed84231b820e1c6f44df980c6052a6fbc0210481378626c8dce9bb7000c9d881a71bb3136c8f28df49baf18ac20a4dc18f32227c4138379006e018c1eb93c9079136e6176823e9b571ff42278da99ce23a0a3fec1b301aa033439b87350d321aec3fe84470882107c74b47fd8366000c0d387fd1bce4ad46f147fd8ffa38040d980031b0b4ad46ff42f185e238323fec3e301aa1cd434e85e703aa018c39b87fd0ae207b411b81071b0a0f2441488890f5e4a1a6c2c009002e4f8a3fec1b300061ff47408d67a56a39ba3fec3e30366035439a86990d761a742f381d527a607a46b381070ff9359e0d98003034e07bc6add2b51b8d1ff603187fc8367000c0d381d501aa018c39a81b31bc2394c0f481ed0eca371472f869d020e179c72a83e3089a1ff626c814b240e0f2a3c5c3e30f151ef69948e868f17018c97b435f80064ec471f81a7258e035406680630e6e1cd40208203003209541bc862b26e506ce00180d50e6a06cc34c876506be1aa4741435f8006035439a81b30d321d941af93b10e6a4b6471f435f80064ec406a873503661a643b282ef01aa3a0c1af844b26d50d7e0d3800327624b1c0ea806324cd0ad697e8e93088e3a7211bce8103d637220d9c1b3034e000c9d892c703aa018c39f87410d9608dc13282b5053a09ac3c581ed1b4a0d7c973877d1d3622b49ea87b18f2a030a3c5c237056a09ac132835f046e0ad4135829d0e7e1d0400186cb034e4ec496381d500c61df44568795018639d42238d970e9b4b9c73c435f81920334031807b00e60f8c01d80ad1b310ad600181b32762392c0f68e3e846f1cfc3a080030d9606cc34f81a727624b1c0ea8063056a0a5c97382371c96390c72381ed088e0bbc93342378e7e1d0400186cb27620ad414b92e703661a7c14e835f03da08da1afc003034e4ec496381d500c63a4474d844724cd0ad6001869f27624d44177823780c639d41f182b50ffa01ec43287848367035406687370e6a4f4434f873f0e821b0c2b881a700064ec496381d500c606cc0f782ef046e398c180925685df092c71f4237a4ce38fc1338e188367000c0d393b1258e075403182ef25660d6c11b829d0366030a11bc00303d24ec40ea806300e2370c95f823726910bbe00181e927621cfc1bb835305da0bbc14e8e3a85df069c00193b1258e075403180c30f2a1e64456889f0efa209c3d692cd2746378a001c2ef03d2000c71541b3a4ca0ae2001c74d01aa1cd40d9869d0bce0bbc0f4835f0006075403193751c024dc4740808701c61a0c2268e748e9b035439a81b30d320bbc0f4835f0e9a0a7c7008e8127b6394a3a6c2ef03d238aa0d9c2ef03d206cc1c2ce83054e38aa0d9c2ef03d23a0c17781e906be3a041c282ef03d21d340d9878b1c561ec40f493708f6311440ea8063010e030c3ca88ad0fea07a434180cd0e6a38fc729825f04ca19dc15a478b85de07a40d38de683670bbc0f481a70366379a3a6c451070a069c0ea80d5019a018c39b87350e9a136c6ee878b258e479406184230f324c646f58379070e227c6f4882727951e2e0d381d5019a018c39a8263277207fc6c28085262e1a0a3a6c451070a0754031808701861e54456877d03661d3495d8df68e9b11441c281d500c6021c06181b30f2a22b43c482ef03d2021c06687351c7e097c9dc82650f16365a0d9c451070a0754031808701861e5c45788310fc61edc17781e901aa033439b8735083e021c22881d50e6e1cd47008e2b26e2357473c852b0c56319c12a8413082a0cd419b874d03650e1617781e90707038c70042ef86be000c0d381d500c636ec6e08dd5010e0bbc9af83831b860e146eb82a70bda1a0c07280db278637121c2c003034e36ec1af8dd501aa1cd46e0935f05de021c0ea80630d3a1a642f383850d060a7c6e286bb1b7a167c6e84683a4ea08d21c1c00306be37549af8dc105de069c6dd808703aa0354031873505460e0c6eb869d0d32179c11a87dd10ca1e74061838581ca039c6e286bb1ba10e0e0018dc105460d7c6ea935f05de069c6dd80871ab6075403187370e6a1a0c6e7852b0c56319c3a68335066e36f407180c30f2e22bc3db87e31062095420984150367198c00a8383070a476c0d981948d07069c6dd808703aa035406680630e6e1cd42118dcd06f20e1c2fa8dcb07ae0f24413889f0f32030c0718dbc86bf000c0f581ed1b910bbe066873503fe08141318dc280070bbc0018e0085df000c1788e0d05de1a0c0d380d50e6a37646b3835f053e0a8c1538dfd1bf6383c93f82bd0d310d7e0d38dd9010e075406a80cd00c61cd46ff83691bfa03941af8e0f0d3a1a642f3869f05721fe444f87d9046a4ba496b435f9bfa114495887611bf50bbe00181a705e20bbc6ec42f183da3802177c147000638341ad868301aa033439b86ed0dc21cd46b3831f05de0a7c15182a71ca638fc741826327721a6401b8d970d76108c73e8e79085214ac5b142ef8f620bc41779371020e018c3de82350fba21944158da91cf2) (ReplayFast.packedGroup 6 0xe0c935876498c331840c28dad1b2236a4152809324be077c04380630e6e1cd40618799113e209c94387651cea384c9478e7ca50f061492f808703be31846d68d911b520a9403180c30f32227c41380031c9a4a1c73e92b51cd9398606582ca9b2336b40018e6101c603940738d9124d739347044e6198c206146d482a51b5a497c0ef808700c6030c3cc889f24d64a243ec882701261cdc39a8e131cc24a3e229841ea51336a473a8e2d0ec23952935c18524be021c0ef8c611b520a9403180c30f32227c3ec88271b5a000c726926b250f000c70992759cea49c61aa83691cc949ae7308e8aa4cb000c72cce2b1cb20d5292bc2ed06b1393604987370e6a3932730c2a50006018c7198e7d040a17d41ac82ed0475393622980f91cc2108a709c06307ba024c39b87350b020f1c1bc842098c31cd46d6818524be077c04380030dc21bac6d48e132762390c71f835906aa069c176830d06b6370c27b8dfb020e13649c9933103161a246304e139c9a384c6d64e5986d238a2709c7370e6a024c7094e4d9b5a061492f81df010e018c7268e231c7e0a9c0d392fb0f5a000c1ac82ed2582370c99a8e3a9b43172c1174d919b224b9c72c41a78126000c39a80d901ca036c07381a704c600a406b84531cb24ee46d04e85807a027a709c263006e10826d6c1850a563a746d68e47054a497c0ef808700c6384c06180e31c0d384e0c2852b1d3a36b472382a503be000c0318799113e1eb43ec8e7906b20bb43d78e131c6136b60c2852b1d3a497c0ef80871b5a039406d8e57277236726d6c0630e6a024495c82631c6207fc153931d0d051ebe031926c830b1cdc39a8dad0309063698f87e4830b061422b85771d36021c00187350d321aec72f8ddb1c96385c14e87350d3a179c74880e5088e1e2a0c2c5771d363a8421f818d030a392c3d78e1783ae38323d7c7350d3a179c2bb8e9b00063a041ac87af1d22369621f806306fe36926f4c0631b4b0f741e441858e6a1a6434f85771d42039c6f480870006018c3a080912572097c1318e3504ca00a410580d7057e397c14d829f24ce02940c28a70831b15dc74d8ea1019e032c748837f07ba3a040c68e4b1b4a385c96747f5a4da1f543b782b9915a179c3fa82b90d293696001835506b20f742bb8e9b06fe10fc0738de9010e018c39a87af0792179c34a869f1b4a0a7472f8e1f86d239ba6d2c43f01861e543cb88ad115e210c3f18da48f5f0bb474d843f01ce021c03188271052227c44487990f5e030c1518e351c270c349d181b2831b000c1ac82ed1d42039c04380630e6a4ae41318e3503fe082c70f804100ee1df4456875f003206340c48e129b4b11d420684250852095c7428da523cb09949824d9181ca036c6c84e8381ca11342f7878a9c6f486c1b492949bb71cd4048826300521d0439a809104be098c06b820b1bb537a60c581911bd238dc6ea80031d020d641aa82ed06b64e4c70642b98d3e0ae2730c02b01ad38de39b87351b5a14ac6f481910316000c0d98e7906b20d54176835b2726381a6f4cde91d02385e99a8e6e9c273a84043843f1c26392c151933a9c273a8421f808703061d0c9588e5f277236940e7842914ed383e9938e789bd314ac39b87351b5a39e499a8e689bb703cc14d4dcb81221cd413180370e6e116c2114dc188ae1ba4370873501224ae43fd4dad8126116c20f4dab8e6a1a6472a86bb1d15361637586e109ee1cdc39a8e811b923a0c73e8d9709b24b9c6d68d2e8e9b36949738ea087073a0473e8d970a561d320d3ce4b1b1e392429592e71c8d000e0d380e501c6000c6fe8d850706069a6adc00900e9319e95a8e3a98cb4ec471d47fd8f3e030a0d9cdd50a56373a0d3c1a703da06ca1afd3b11c7d06ce1af8e74834f1ff40d98003034e07bc95a835f1cc91ff61af81e91ce90d7e0d3800327624b1c0ea80630ffa36ac1af8df51bbe376c15280c286bf1ff400193b10e6e1cd46ad835f18ce31940f68e3f1d06384c6d6c62b1cf1319639b8d5b0e6a0d7c6338e170ffa069c37486e103de39c434085fb18c90d7e6ad8e1703aa018c1af8dad03da4b2c6e44dad9c2e36ac3fe81a700064ec496381d500c607bc7388dad01860a9471b81071b8536b66e0835f9c2e36ac3fe818906be07b471b8dac9ab7383c70b8dab0ffa069c00193b1258e07540318dcb1ab6030c73087370dc21cd437584f703de37a47384d5b9c2e06cc0d3800327624b1c0ea8797115e1edc0ca81071ab637226e5ce0f1c2e36ac3fe81a700064ec496381d500c606446e580c31c6e39860f68e419c7e0a947414e3780064ec40d381d501aa033403187370e6a07bc73882a51b86392c26c852b1bf2391c3d7842311120de41c38829078e0f5c7204dcb83aa1cdc3cc889f0f5a37042b881ed046e49e46fc4dc18f32227c3d68795115a1f1c70b81b30006069c0ea806303de4ad46ff8dc103fa4abc9d14dc19c2e36ac00180d501a2033439b87351baa14ac6e784231b820e1c6e54e179b561ff40d3800327624b1c0ea8063028e07a411b8e3f1d060a940618797115e20c4709926b1cf1384e0d3800327624b1c6d581d500c61ff47418e3f054a030c06a80d1019a1cdc39a84231b820e1c7394e0f8316061c1af81ed0ffa0d7c73881e900064ec439b86e10e6a1bac27b8dad1bd30a946e18e4b09b2)))) (q (q (ReplayFast.packedGroup 6 0x1ba437087fb1ce218142fa8e6d149203e406b4c6198a6291c00185f318c1314e6298a47000649c2630cdff0b3e31826ffc00306aa0da46ff4c53948e000c1aa836918a6075c6ff4c5398a6291c738800306aa0da47148003148e0d64176808700c60a9c2fa823898a7000c523835506d2115c6298e6c847308e40614c53948e1174709800306aa0da46298e649c27077c70b4c53948e000c1aa836918a638a26c9c2a324d9314e523845b00060d541b4808718a60a8c2f78e6906fe3694001835506d206140438825115e20c420784291c764ee46c94c5380060d64176806301861e6444f88270fb217bc6f480170475291e0c2800318a639f407c8e13087a291a709cc531cfa03e40c280031c263a0422a8a469c27314c73e80f9030a000c0ef8e13148f386c73a8da91c561cdc37486e10bea18145238a4901ad386e39a93809c27314c73e8e2b010e018c22984571cf239d41c28da906fe17d40618799113e209c1f183c898a7314c21e8441088a1fec7494c539c56314c00187370b220614043845d08b239d46d48e790bea0dfc6d28d5b1c1b20946d6c8af1061366604880d69b23110c7484d8d80c6030c3ca88ad0efa01dc00386829b171cd4048825f1b130afc06b4c5398a639d26adcdd7081e38fc21493b91b2d314e043806308820f7462987fb070a3a040ef80c30f32227c4138579078e0f2c1bc837f08164c7474e4c5387ba110404380631d0238ac0ef8c531b520e142fa80c30f32227c41385790795314e2208185010e018c22d8e7906fe314c2f78da498a7209441388af113e20c43cc840f018610a415181919b2e4ee471f418980c6314a0c2c003030a062406c80e301ca036c0738e011bfa36241aa808d1c120da422a819098eb000c1aa873f267e0dda0d3c4610e7e1d0436386e90dc21cd40d38e5498e7030c969814a98cf1cfc3a0873526a506260c28737000606242c84c539ab60f1a3cec18303ae4c8c7008771861a0d622f9c7370b21102e39b87350707024c2114191a52a035a0c4c1850dd21b8439f87410e6a115422e8da9031239d46c581911caa1b1c3b281a78d5618145cd8681173d064600192750313061422e8da908aa1ba4370873f0e821cd40c48e7d03221b1c3b28e330c0a17d45cc867517350646001818508aa062473e835506d239b20c4c18508ba36a422c8455087a15c404380630e7e1d0439a83dd03120a940c886c7034e1d9473c8d5d1ca6149c31586ab18ea063c19a80c30f2a1e64456889f1086209c23a8da5084e17cc98941a7830a117422a873f0e8206443638da903120a941ee8459087a021c0c180630dd21b8439a8605070618ac0d380c3031e1dc433b8c748707000c0318e57263a4bba0d3c799113e209c1ee8063070506460c28459034e064473c92b51cd106460c8818508ba36a40c487350c564e6c6c84191834e061422c8003031606442058e7906b20d54176830d06b6381c9c98dce881710f4043818508ba36a40c482a500c6063c0618799113e209c1ee83838e6e0dfc20541a7830a062422c8003034e0e0c73c835506d239a21c1c18508ba1b8437486051b52000c39a862b18e217d472c41a7830a11746d48189054a116421e80870006018c0c780c30f32227c41387d924ca08142fa8da50476495c73c4189830a11740c481a727621d9471f41a7830a117422a873f0e82062436383dd1b5210f40c186e90dc218140d38383031e1dc42fa879d1c491dc69808c7287070e0c3a6c2a1054e38920d3c06300e238e471185f5258906260c493b118ce38fa0c4c18508ba36a422c843d019e021c00180630dd21b84302874d1b1a314c0c493b91c460a9c0d393450ee106260c481d71b11314e2148c529b1b1cd4723931d1cf2097c9808355057a31ca629c73518a61a04628474d830a10f40438003031e062c6cc874d03124ee471f835506d238ea0c4c18508ba36a422c843d1b1e06246c64d99830a11746d48459087a391c7188189854e06223a6c03d06fe10a404e878d113e209c3a64d8b88aa3a2a43fc06f01ad1fee37486e10e6a1fea3e7c87f116a1d86461874e8e9b018c39b83dd0815107e0498459083d102e93c83c68707021c03180c3070602443ca88ad0f9e1cd412f826304ca07fc1058e11008208721c1c09100c61cd42fa826303fe1a0a0c4c091010e018c061873527564ee412f826304ca07fc0c48e870f2e22bc3b18795115a1e2404380631c363664020840a8313021c03180c30f2e22bc3b18795115a1e241c180410e9a38c46c6837f03111d360318dac87071e5c45787630f2a22b43c4808700c638746c5837f007a06260c4809a834f000c031873706fe17d41e68da5099a392422a8594830b06141c187611d22069c3a68e811c2e359e7538d67054a113c0438063040a36b62fa86828e9b036c073874c8f3b1cfc3a0873508c21aac363868118e9069e0c283831d4e3a442278e4b034e1e7474041a7834e1d861c1876101c638326c8c5eb18e11d860c283831d4e3a6c2258e810f3a392c31587611acf38d46b387648ec306141c18ea70f3a392c04381830e6a318472f876126ae2cd2630c0031c3e0d523cec0870006018c39a8091257238d41318359054e07fc17682330fba21943ce8e170185102e742809b081606260c48018870706140018dad1b22318407180db01ce) (ReplayFast.packedGroup 6 0x1cdc39a80c30f2a1e5c3cc88ad115e227c3be88430f6e209c71f8077066e0cd46d48d5d0d56352423a86290c461a042af8de907961c241c091da80ef061404380630332001403b425f817e000c22e825f1c3e1dc4967425f88b6117405f93b107ba0c040c2800300c61cdc37087350dd6097c1aa835906b60bb417e830d09ee1a1c15b829d0d1234bc1278c5e856f0f74180808700c6030c3cc889f104e1eb472c86891cde0adc6f046899cbe13646e246879c96391c6e1837f258213643d982b9905a0f1a12fc45b08ba0c04043806304be092c0618e810f32227c41383dd00c639e41bf8579078d097e1af80bf87ba118418081850dd21b8439f8741017e1b1c302825f1b520aec35582b91ca50aee39b87351a921a046a342b980c6389434485f50edd097e1c2874d1ce102fe1ee83010006018c39a845d057202fc0ef8e1f1c6a397c1aa835906b60bb412f87f51c95097e067873504c6097c0ff826524190ae622e8301010e000c031868706b20bb415c8e351cbe0a7c06193390f390ae618082b9048e0aec9a682a31c490aee15c80030d0e0d64176835506b6116c1ee8301010e018c0618799113e209c3ec82bb056e1ebc71842b7810e018c0618799113e209c3cb88af10620f740c2837f1b4a10541e385e7099a0adc1268e1c8577018c72b837f078e393c26c93351b890ae6001868706aa0d6c22d80cf07ba0c0404380630e6a0ae4131825f03fe082c132879d0f7a0a7c7188e11008201dc3be8781115a227c41187f91b4a0aec2f3936e8f7b0c0404380631cae38541bf804100ee1df445688230ebe0f1c00c84d9099e04046e28e5b02ce36c23cec735019e0f74001835506b60ae412f826500c6030c3cc889f0fb249a4344c00306b20bb406792db1c490ae603187351c72388c14f80c31b1a0ae43ca4687819e0f74180808700c61cd43438e3f04c6082c7158e531c320a7c02092628d0f116c06580cf07ba0c0404380630e6a092c061879518a622b42f388430d2a1a7c23a8e791ca610a421292671b2e47947394301830a000c39b87350552291c0378301087a17cc3ce8dab1b52112c34480f901ae1a1c527479d8be610f422386891c9a386c15a4689a6523a5a2f9c43d088210fc3de4301948e000c3ce8301148e4ec403782a9030a021c0c1800300c61d0c39b87350be631941aa835906b60bb418686891b5639c46b382a501861e6444f87ad1ab603e472680d7011a293c0e7862b11e2381c0d88d9c9acf000c7248dfb1b8603e408380d7272602340d88d8e8d13021c0318e430d120a940618799113e1eb46fb4d5b80c64e8c6e84c658be639d2344ce9308ae3a2a2f9c301148e4ec40c2800318ca0d6495a82ed061a356c70b8e711b9e1a242f98d669ab73194523800306b20c3417683012762061404380631ab639c46e786891ace115422c8e491d2e0a946e346898dc21bac2b884f70d11373e6328a4700060d6418683012762061404380631ba2370c72682a51b9e371e0618dd71b5a1e5a344c0870e6e1cd408384d91a5e1a249984d5b810e1cdc37087350dd6117422b8dc709ee39246e88e1d020e1364697824f266131961808a4727620614043800300c631946ad8e1b1cf9371e22e84571d4131961808a4727620614043800300c631946adce4101861e5c45788311c7e39f46d48e4d1bae39e2632c4571cf90c0652380030f3a356c523830118ca4ad471d8e6e98cb356c6328a4700060d6418682ed06aa4ad418093b1030a1cdc37087350dd615c46e384f71b52387434c8e37057a293c12689689ab70c046ad8e811c77000c2f94d5b8b3e3802180ca4706024ad46ad8e649bef4e8c6e64dc7810e018c71d82a501861e6444f87ad2746371a6adc301148e000c1ac830d05da1e7495a93b1010e018c39b83dd1bee39c46ad8d6708b2319415280c30f32227c41387ad24f239626ebc37f1bad39661e3801506fe053c6e74c65948e4ad46324d679ace392a6adc3dd030a021c03186e10dd615c46ad84f7054a030c3cc889f104e4b54719c7370e6a38ca6fbc301148e4ad422e8e6f0dd60c04523800306b20c34370845d09ee1e749d88185010e018c39b87351ab637dc0618e1d049e15e46974e1d8e6e15e462f4df788b60c04523800306b20c343ce80630f32227c3d68df71b9e041c26c814a9bef1e6444f88270f2e22bc41883dd0602291c0018359061a0d5406580cf00de061404380630e6a0dfc6d283c7081e179c26c84290d2a37dc6c182bd0159356e2cf8dfa860339d470e8a47030a021c001806307ba39640ee8e1f1b52372422c8e7906fe356c419889f104e0c0272cca47276238747208185010e018c0618e590f2e22bc4188e811b52116473c837f1ab539661ee8e1d148e0614043800300c6030c3cc889f104e36a472c83018602398a72cc5710e6e1b8439a86eb09ee372426c8e339a5e1a041e5430180de0c0411f82450066179c0b084cd0795387e0ef8e809c3b1174709ce0118c3167c7404c538f32227c4138da51cf1291e0018a4718a610f463087fb1ce2113c7458e4d0569318621e84410be63642629ca4700060d541b49295030a1cdc39a8c5318c2384c71980f91c9a386c06b8e311ce20244527862b1c45384e523800306aa0da47098e649c2f386c7364e1398c2314c523800306aa0da494a81850e6e)) (q (ReplayFast.packedGroup 6 0x117434c869d0d3e179c6b78e791c0218a473e84231cea03d4034837f07b60f2441188ad108611d42d284251cfe39cc02a83fb010106161ed92f480ef06449d892c700de000c39b86e10e6a1bac70f8d6f1cf238fc7008e8101ea112429581851b5239043158a4b00ee118473a8dd7106620c444f88af104e1e5c06180dd1b2e3614027808102d60f3c73f84ed099e38ca0c8cde7032239e439f83751c0208dc9b48da91ca603a40eb8e2b053e019c6ae80870dd21b8439f87410e6a1b0c2fe82b50d5217b4990852d0a4e32ac34182390c4e18841ae82070e16476a15acda91ca61ba4370873f0e821b0c2fe86a9057508de7318e531c0238ac0018d6f046e0ad41808629000635bc07b82f11c32080422e80e903ae0a7c03380870e6a4efc34142f180d60bc2180c45d0e6e1b8437583fd0b22162c0f584f285e3014c04042b588ba319a11bce0103ae000c6b780871d02112403b8457046e376c0b481ee846f394c0748067053e030c3cc889f0fb238fc97485ef1ce906ae13280ac834f1e6c06141919bce021c0d581d501aa4bc43fd82b5070a39e47158da91cea4dc41bf85f5046e372408381a70c5638fc0c893ab1c32011c00c8763115e1e5c41280c325c2037417841a78dc238ac06a87fb1b5239d42fa80031ade1ba430287430e6a069c638818b15da398c0b781cc846f38ac06a87fb1b5239d42fa86e10dd218143a18737028e08dc700852b034e18ac71f8191277206c40e78ae08357379c0d5824703224eac70c80471c56019c2f993691cf2021c1c287350122098c0ff8e7506fe0c046e4810703ba00643b188af0f2e030c06e8e00860338ac2f98da91cea17d437086e90c0a000c6b781ab048e064473c87350122098c01493b90e860c043a68e7d02c610a40e88d8115911d3607c845501ad17ce6f381ab0be611740cc87350122098c12380030e6e1b843758d6f1cf239f40c88e811cea0c04214852b1b9213dc344c4d919f517ce39a809104c600a46c58698860300cc01486ed0dc21bac0b483170be605820d5ce3f0602376437081ab00061bac6b78e791b5218ac0d3852b1d02398c0ba84f327210c066f381ab0dc21cdc375830109ee39e473a8e811b9213642958b7c835706ac6ec86870d1205a473446898dc206ac3748e3f0d0e181439a8e2b1cea36a42fa862b034e31c40c592ff15d91a1e0018d6e835706ac3fd45f382d613b2211ce7d01d638020d5c45d030b066403bce131cf9000e0c281ab00060d6417e935900ed0e0644487a6860311743fd4077830a06ac001835905fa01dc6f141ab835631d40c241ab830a01dc00186ed0dc20d541ac836912860c6a0c2c07700061cdc39a8de7011e06ac01a8185084239e20c2c07726ea379c39b808f000606ac07e802700660614180808b070238ac9d882ef0c52108c03185f3018518a62238e748be7018c3cc889f0f5a36e40a4438180ee4dd41c0842383b238021c0c1851ca601dc9ba8de70e6e023c00181ab021a36d41808daf0efa22b43d48795053e022c07e80630186052c21e8449099a1654740435f8d5611d2180c0e301ca37f215bc40d16a5061603b84db0006018c39b8735056e379c9ba8da9011e06ac9b08035030a0224152862b1cf2108c73a843d08a611641af8e7d1d020f740f09262856f01dc00187430e6e06641af8de71cfa023c94c81ab004e0434180807726ea379c9b08063087a116c22e8e791d0239d41bf82b686030c0406b435f81c6039c704430181e2074a15bc3dd09b201d41e3824ba5421df20ccc4571c35061603b80030e6e1cd46f38e3f017f023c96e81aa80ef01dc07180e51bfa02fc03b80e31bfd02fe0cc818500ee036c07380bf1cfa1cdc39a8d971b524b9c9648e78834f38ac6d487370dd21b8439a86051cea17d46a2419980ee0394729807701b6064205fc07701ca02fc22b8e1b1ca502fe03b80e71cf901de1808c751cea01dc21e87370e6a111c707407780ee0c0463a40779cea092c0cc8077034e021c0318301017e4ec417780c30f2e22bc41881850e6e1cd473e8da91bae39e412fc093251d092e1af80be833301dc0d38087060202fc9d882ef0e6a39f422b869d0bce1e2c73a40bf9cea069c043806303320e140618799113e1f6405f8e2b1b5217d497440bf8dc206643748605070a069c05f8185010e018c39b87351c5638fc6d480910bea351434181ff0cea098413292668333069c0cc8e74834f075c700419983320c04125808700c6030c7158799113e1f6403185ef25d106660cc8dc11c7d066603b8e7c817f0c040cc92831c9d01de2f980770602097c05f8765034e39c212fc07708c2000c05f835904be0bf4732425f86023954633800306b20bb4043806308ba38b4748829f03be4ac406193391c8502fe73a807788c20c040c287370dd21b8439f87410e6a097c36380770eca39c430282b7057638942fa86751a8901de05f80030e6e01dc2c88e1e80ef097c1c093b11c82061418084610e7e1d0436380771ca50e0623083010e7e1d0412f86c7030a1ba437086051b52394c15bc6ab0575097e1808461017e319a0ccc3011ca502fe2308301030a1cdc39f87410e6a02fc9d8825f0eca1b1c72981991c3e36a471f84590d5639e43158d488333061418080bf2762097c3b284610e7e1d043638e531c8201de1ee808700c6) (q (ReplayFast.packedGroup 6 0x112497048ad82024ed2453c085274d227e8d991b086030764180489b83b237e244ac1d91c4122360428e848faf0a8c3eb488b8006358a039c06300e501e6031807880eb018c03a45d78df2175a0c9c087032508ce0338232813f021404f4255811209520cac08703290f2603483c88137021404d4411811610421e3c069078d0f3603483cc879701a41e54197810e065a11dc067047508d60338234829f01940a7414b80ca052a0a6c065029905260328148881f022c20744138116104a04ec0850139028604280a0896f1bec25b44b58df612d2259c6fb096509660448258882b022c20a44b18df612c212bc08904ad22261a491ae90e7229c44d4855914e2152401c8a7100521be4538872907b22d4459482f916a20f23f7c8b50fdd1d9e44f87668fa7227c3e947a5913e1e923d8c8ad0f611d7e456875e903f22b4417481d903e2072408c81f10211f1640f87c490db21bc436486190de218242bc86f10ad21464378850908321bc42047c390de1f0a441c895110520fe44a883e90eb225443a476b91821daa43ec8c110f9204e409888c90f7204c43d484990262122432c865111521e643288788f9b22243e64763915e1d8a410c8af10411f4645787d08e7b22f439e48b791761cf2459c8b30e7922c6458873c913b22e439e4897916e1cf236fc89d0dbd1dae44b86de80331dac00c47678ece00623b1c76300311d7e3af80188fbb038c03187dc95c3019c6c94a4b820e0194955441b8126106a058c08d016102b604680ac847f01bc11f441d81261072210c0930841191e39a8646848701bc121424180de0902122c06f0489098e048826284bb024412e4a4781224762130c09104c1152e39b854a8c971cd4325454d8e6e15322a7c7370a9d152639b854882c301b40b040ab811a02aa054c08d015102be04680ae8c931cd4324464d8e6a1932322c7350c89020603580809287023c8e241a5811e06920d1c08f034506a604781a88aa31cdc2a848438882364241cc713248520c602991ec904f000c6bf4823800635f23fdc0031af11fe60018d768feb000c6ba47f3800635ca3f4c0031ae11f860018d6a8fab000c6b447bd800635823dac0031abd1eb603584da8f47113c871407b80f6436488f908f20a2440c73b87e31e4a0cdc7f08165228116de3e581fc892b482c12a433781d2075c1028087053e019c08081af0f5a00fc6d7835d0efa1dfc45688af0ebe1ed43ea87e10f4600643de819525d249b412a81230b6e125419b870f04da15748ed47e382d245023eed3a900e51f661708f7c8f3f039401f81010f3d1e063f2889f0f021e623dec087020206bc0c947b78b8e00e23d7c2e121591eb607281af275236ba3d4c75d0e951e9e072879fa6b636ba3cec8950fe51e6e17090268f3303946d747978a2a1e5638a872a8f171e2c0d881af1ea51e2e7bc81b51f991dc60b490488187167c877407b80f6436488f90512206402c14f8087040a423c07480c31f4209ac0d882550fd221943c8809b008a3f843b2c16f2281030e828908f020e0774043862901d2030a314c04f01de06ae04681aa8187081414f806704aa1f5c3f287e3113e22bc3d687970296030c1e291728783113487143b982de3f1203dd0d9223e41448818f25201645041dc81dd01ca0814043829f00ce01ec08380e5040a021c14f8067007e36bc3be88ad0ebe1f5498a8019046a0f048b943b983ba03941028087053e019c84783b9035e01ee7f086290fae09543f287e3113e22bc3c0879700f6030c1dd91728c53099c31443b9820e07740438067032a1ee43db889f115e1e043d6879700f637e406183b922e518a617090b28c4f0b84855452d8fca1f8c44f88af0f5a1e5c296814a8c430b847eb45f3878244aa296c57f0185108e2c88593093e153a1c2c16305c90bbe4098838857322b43da407780ee398a0ccc08501be09d4023809a832300649c487dc80ef066403b818300060e149d882ef26ea35bc73c8e011ca601940ec816f011603a46da80ff02ea39fc0c881e71d0217cc211419180ee060c9ba8e010332394c0748e790116000c6b7819103b201949d882ef00de023c3a1929903a616940778e7d010247a41e7852d1ce639d4061837d09a60ae43cf45f388924f52296c06f09b710f406b438580ee36fc0c1800326ea35bc0c8816f02ea0e12211c4d118e50e163a186eb098a39fc7008db51c56000c6b786e90dc2169473e91e91ce639d430084f3095e17bc2698d18860303fc0a442bb800635b20ccc0771cf2000c6b7808f0e861cdc39a81992772098c01981a903a605bc73141999c02060c26d8e3f0c5636a40cc8e7d1cc6000c6b781750b4a39fa15ac10d00710646028808f0e861cdc9c240779bce06449d892c700ee39e471f82b51b5218ac6d48e530dd21b8439f87410e6a1b0c2fd8e750d524c9215ace531c0203a40eb80031ade4ec417787350c5239d4034837f01861e6444f8827056a115c34e85e707920f5492a8e72856b380473e8c6708ba318211cc153023908de104822e840f055c279407783224ec403780030dd21b843a08735040e35bc73c8e3f1b5218ac03b8e750bf609042f58021041247a470c85df1ce617546a54077840e000c6b780770e7e1d0436080f50e6e1b8439f86eb05960dcc0b4817509e6162a103c077032201bc00187350332) (ReplayFast.packedGroup 6 0x1d7c2f993088f4f038c0eb80870f4e010401f8621215d1e9e151806700e61df43d88441225508ce3148233217640d4784829f010e03943d38fd502ca3fec0ee81070f5e019c10092bb00821df43bf8763257a4aa40a58235078644323d3d035020200fc83b81af0f4d357e064835485230a443a5426981e6072405542678fca35dc65682ed149508ce11980f31af218a413382688f034cbc45842678466357c6bc82670f02015c0eb80f3035706ac07480f3040a019c14e808904aa1fdc3f2930b0d3e4c7c9db93c1087a0f3c23f47818f02016407981ab1ad908ce03d823301924cfa6c5c32106b1361601b83b0892b0364064829d07e61ac49e0877d092a1e12119cd790c52357c6c28ee120be08cc7e281730b4a41826c2cd5f1af2099c233805700b21e02233cd8508ce099409a80a888cf075c074820500ce0a7404482550fae119c3f2930b263e4edc9e083bb232936160eb80e9040a019c6c281ab08cd361674a83371fd5357e0db90228f3747fc11742699dc208cc7e28c650f3508ce102829d007e1e64632877d0efe409c954934125020164119930904aa0964387826504d20b3c054833b035a202c090880301fe0bd2233c29d011209543fb87e526164c7c9db846727811e066328781035e3f3a314cd5f0c52430c81f90fb00ce0814043907902de05d47eb9133035e040492a9127009a12bc0dc912a8c53357c02780ef0c5240d483b81d702de05d40b48fd522263fec0d78101010236061fc910b221a013425784d30246052c6bfd2bd0f4118a614e8d79040a35fc811816f02ea05a47e2862920c23fc407f825503b21f94656814b09a6416a6bfc07104cd35f6257804d037135e61e0902c9abf357c898817520f216948994d5f9abe44440ba90770b4a444a6afcd5f205a417c102862901da1ac43fb4d5f853a022402780ef00d6023403d83c1036e019c10280e902de05d43cf84db83ae1f9c98587bb09b64eda33cc04f036e03a41e0820500f6357c0d586789ad712bc0914679840a0a742bac2550fca4cdc956823284cf01ec1e081b70aea05bc07481d7040a019c14e80891af235ac21e820504ce1f5c3fb85e70d3e19e434d8f469af34ddc951825504ce35aa6bac4411e7115d62ba80ef1ae915d60748205053a15d475d88c1035e356c77680590f3e35de0eb87e70f9a1da63b481fc8aeb0234102829d009e05a40ba879f01d2075c033829d01121f943f3930b195a1eec9db843d1aee06bc08081950aea35e40f6901b234e052c26991989af301ac06b4d779fda3efc083814b09a63f9a26dc1d71aee06bc08081950aea136c0f691a50b4a469a6bbc43d1fd6110c7f781ed01ad35d6064835911830bb417f831d1d991256968933d1ae106e61bd8123070200620dbc3c1040a0a7404481b901ca23047028f7904d600f412a84950fee4a8c3c8888d0136196c2b381b7195535ce039803d1f2d35c610292a91adf08cc1768350831b09ac01e818c9adb0394102829d0fae09543fb87e50c1e1eb2460c1b91ada421463288c09adb06e4632906d00b20f04102829d00f63f340808799007e1df43bf92a926824a04119825505da099409081ad24b602a23cfc1ab04a91e063c082670f3e3f3a3c0c0e5040a0a7467d82550f023f3a6b5c2e11dd9359e2f79196856317bc8ca41b98372037c1588f788fb70dec1e442b1837203b405c80b501b20f0414e807b011a3ba484e806b1ace41b46b587d726120ac43ed87df240a204c34590a308ae035c0f681e921423fd4083814b09a20bc41fe909e9ad717bc84c4d67840a0a7413382550fca4214656816f02d205d46b1cfcd1fea427c080814b09a642623e9c669052906e61e08205053a02246b18e051ef209ac12a84950fee4a8c3c881b920da1f4c17090848fa73de43c58d671f9906e612a87e50fa634bc02381b70372087c32c8caa9ad3207439e4d67808a026a6b1c3c100f6358c77447f7853a1fdc12a4d63809e03bc056820501de01ac0468067053a0224132825526164a8c6b18067011207540f693b72142113484c4d6389b64ddc0ee8ff502d242126b0c6591079356e102829d04ce356c12a4d5f809e03bc044835b035612526adc2050fca1f4c6ad4d5da402175a6adc04b0439352e2f78fe69a93215c36f4d458f4204820a4c10703ae1e343c78cad0f9a05240fe82ed06b60d42313d27301350f06838807b07823be431390cc8f5b4c7c9e046278f5a3f4c6a282670c4d351e07980ac9a8b0a74074862719f7080c020818d84aa063403947ad81d2075c0d7803f00e61f743be835b257a33ec1a943c1a0e203a40eb829d011201ec3d68f8504d606c4866816902de3fe47e981cb00ca011446b809b07821e2407b807f0f6243ac2328a749a5f011c1018d1981364e3c12a47ada0e2023407790cd078303a40eb829d011205a40ba8ff921da019408383c125f232b40a584d321c50f063d681ed078243ba67dc2ed05fe292c7fc4cab8e7a20741b14c7587160e2437a4c7180e64a145254c65853a0104133820304aa1f943e9821c98c31d5c3994c5f8fa61f92629c8b710da169a576c1691ff52306170906c917b4d6c039431d95c21f6c9028a4a862b0c54373831c8a5b078429648bb83be4a4224ac29d09291a0e03386829173037498348b5853e3a0a3b7c0690edd22ce09c91ea915f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c13281ed04aa1f946568d912005364e22690149adf0a8c044806701ae10f46c98d6e9b37363c03582a30112019c18e908505da365c0f69161117611348a94d9781ae4a741a84d9386b64a6a6c8c107029642148b084d1035e457c0b88fda878b02346c782a3040a02240338369058605d41328255018606b41e287d68a5b1f9c3dd81070a5a06526c7c1d703ba3fd21e2d30b00d64edc21e80d703da0f147fa90190b3a406a1e2d30b276e1f9c3dd87e5195a041c0a58195078a14b48cc4d6f85460814044806725f24cdc6b74d7f84ca09523f1c06b0112023498180d704ca10f49a142498002092407a8f248493092482847a380ce0c0402580ff07711dc63b88ff08ecb05bc82442499afe363c79287e30eca402c08382491fc2450402281751a8a45fc95e87a29b1f06c48474d7f9e4a3e8403d87e320160a8c1029141020e013c124817522fe1e7c3f28cad0f47052c269917284e30774805424983ae423a084c1ad260602a47748057035e3aea061c04f015501ee0008e2f205a42ec03d8ef901863e1401e80db21b235fc83881d71b261e8c6c780f921d60fcc03a88a70efa1dfc138827304920ae498d8193032e027408485590b3e47726c7c2a521e2075c06d803d1c5e36443be877f05724c6c04d809d04ca09c413982490abe0b240c9819711621aec084885921d6167c29747a3800240b403d8ef901863e1483881d71afe036c01e8063010e1e8c07c90eb07e601d43be877f0f624c6c231809c8f470004816807b1df2030c7c290d91afe036c8388d93007a363c6c981d71afe036c01e8063010e364487882c304ca026c3c487a30f61364e1b490cc8d7b1afc35e874a9b2301d416586bb07e643aa6c7c77f26364f1404d4d8d854a4be26bfc1b120e11f7602c8c5e81870004078808d00f63be481690bb20e235fc86c80c30076010462f90aa8187038c0eb8063010e1f74039835b0efa4c7c95e82b901863fe4083889b149606542b982ed246243ba061c06d03d2035c21e92f9054a43c43d791f9018643aa6bfc0f1035a06bc7e98d7980ae02aa03dd02d000201ec83890cd1f0a03740d880f521b20da4161826502de05d40b48fd321da3fe4022859d013643bc0f681489aef19b414c407b800240b485d9071219a01ec86c428d851a192c37882e49ab704d446b474d83da1d32697c04f01ea317e14580ac843f07b48fc42038406095462f821e9a331a6c34c8c658b82192a3b3c37b078d136e34780d680f70da407a82c304ca021c046804f271a05bc0ba8169010242ac7e98ff90406012c080806500f602dc075825521d61f941fc876721c60dec870407b9ff2019487680f500d6021c2ce90ef03da1d348fc90f1054a136c12a4001800201ec88c4aed90261f7a44ac10b02c11ebe0f4806d269d01ee000807b21fd19e663a83b28c4300f40d887dc8aff158c39e449588ba1a6a233c31106121bd21e0c29f0bda1aa434543378b76192a13cc7a50f1908ce2e08600836f4a0409141ab8cca192a03dc00120920f04102829f00f609ac12a92a30f22037c0448067000206dc0eb81b11af24ddc13c80a1009210f4231914d1e36457407b83f908f901ee000904900023e5c0db83c1000201ec1198f1b035603cc24a915c83570cdc02b81d70356119a19bce67066e3f6a119c0ef0cf1000603d82330002430c81f90fb1f260a8c83c81b101ba17cc857857f1e2206e431047a781ba1dfc3c1931b0f9a02740fe855923c515fe7c990c3054640fc83c81b101ba17cc85782e11f2640fc83c81b101ba3f5c02290c30546075c080808700ce351495e82b90f6206542bf814b02d23ffa2bfc525087a13342bf913503da16522f9c26f1a5d0ee66bf812084f300f406d8d18837306d4080803d01b622f2000c23300f60f0414f85f301d2000481a8f69040a09ac12a87e5263e1e9c14f90351ed208141dc80e9037601143d74001800206e47c7803d036239140eb80e90fba01cc1ae877d0efe0ae498d92810136027413c855f0e7a20443ec8fd502ca3fec08388952376064a3ecc101024106e614f8205037200f46bc41b99b360cdc7a98c650fb100060008f0903722bb23fbc431013906e60008f8f03623c240b781751faa072c88981b9215a352c17880f70fed352e08381d71b021fde2d291108373086c13a829314d90006102829f00ce00046ad87f71a9606e23fbceaf1d9a01140b28eba837305bc3fb80450371356e0008205053e35e475781b982d23d62000c205053e06e46ad80011a9705bc6bb826b008a352c3eb4d779ea6013492a8faa9ab703a4757826b0362099c12a400182de08140eb829f00ce1fdc0228fb302ea3ed40008fae8fef075c04380e91ea63fac13582550fee4c2c23493b68373041c1028087053e019c6bc8eaf02de1e2c6bb8f5301ee356c7be82f124aa0ff47d58fb51f5e12bc0dc4d7981d206c43d74d77840a03a414f878b0f5e3ecc0ba85a51f691ebe1358d188be717cc81147a79dc218a601e80728be706dc83b43c1a05a0f0485d423380f618a411990c3207e43ec78890790f4e44c407980e303ae021c1518067011a1ebc039877d0f6210f42f98fff1adb01b40f480d68be7021c08385f28f5f03cc151820500ce00ec056826504aa1f5c3f2930b263e4edc9e083bb225517ce151820500ce01cc3be92a90f62) (ReplayFast.packedGroup 6 0x601d800100f63c24071907680f7000401d80b501b241dc06e80eb1f1e444403d816f21fd01ee83b90351faa04040d790ff009e05a40408ffb02ea36048894001807602e40719023007602e4071807b000202cc0a4908506d2059418e8ff4816700ec05c807b0002052407180b3016a02dc7e69085007e04049dd8ff504061df413480788407081403392bd25521d7c0a58203261109a61f1909884070f0c84c41b998ea0eba0a4c03b0172038c84740b98076000405c8ee102921d9481180eb20be414469790271f8a012c8248d2f204e02dc06c836924aa0b0c82c82650baa080a0a4cf6901ba408a05cc03b00f600040a480b903720ac40b7828c837302e40dc8f1b06d223041a941b982c603640b7908501d645740b7805704d206e41479003063b4ab418e428f86d639a43a541b9851e02b205cc0b903710ac675780dd1dd106e60dc828d9f2e037484241b9840a02dc06c8369058609942ba40b981723aec0dc8f1b1dd20da49dd938d1d9a3bb495687a28173023410280b9016a02dc06c806b009e0a34842808101d60f3c19a836d0e9a0ac48b08fdb04ca04040d782550fca1f9c97987bb032a15cc2ce91971ace0f2a1b6d08501d6457219ac3fd22b90ac602780ac851b03641b48169058605d41478205016e0364161826504aa1f9416580b50fae0a3407582b10d7619240fd8b46851b32b46b14149829245040b78f24843b0db43a5414980f600ec0a48f2522820814059806702ea3f84847917f020203ac8be925522e235f48b941b99d7606bc77441499fc206bc847403b80f6000401d81490372087487f4273891614ba10ed0351c8a0aa41468fd502ca3fec0ee8107043a3e3c01e80730efa1dfc15c931b04e6026c04e8193032a0d1433187a720ed09ce0d89076843b3f540b28ffb020e07741b480f1271a015c856820100824aec638877d0efe0bb495e82b90fa2052c10e819506a207b4139421d835a0872146c03f00e61dfc9409035020204840d7907684cf03c43ee421d8152099410e4149807640d40008f09037243fc07a836902d205bc13382c31ff63f547c7826503ba041c02281b520ee026c3c68789029232b415c81ed02960654139c573222909c616982e284cf05bc7ea80f520ee06bc0b48ffb009e02040ba8d4b222506e601d910282130b1c060c75b06e500ee03d8001021206e401d80c11ed200f4039877d20920814151934104aa09941b492931ae1030601d904901e20a8c1b4938d204e4aec060877d03aa35c2060c2a30112019c67d92bb04ca1df416487b11ae20f140f69062807700ec0eb81d501823de401e80730efa4aa492b8ae0818300ec078808d03be075c06081d50546363c850806d23f21d34851909d213217d41ee876f261100ee01d820505460a3412a826704b20cd46b9877f26360aa47cb9085007a188413981b1013a157c73391e284cf0814151828d04aa09941b493bb058603246b883510efa0bb4039831d007a3d6201dc2a300761df4102934104aa09943c187cd25522b841768267210a0eec1388fda877703c402b80a9035a1da2133c03b0efa0a8c102934104aa09940788369058500ee95d80f100e64f0401d826718be42c2133c0f105460814044806706d24e34161826504aa1f5c98593b7077642d20dcd051021201ec000826701e23e840dc908e877f00f41f3843100ea4e9404e41b9a2820a8c0d885f3037242ca146c2a30112019c3f2930b263e4cdc9db807327824c2401e83bb1f5d099e000807b0212099c8a0908f04e205947f04271820200fc0d788bc84cf402c1389141020e099c85987dd1f4206e60dc82e11fc1099e15182050112019c02092bb0efa4af43d8875f02960efc8b9424980ae02b2084c07b000209240848ee10ee20a3407a82a3040a0224033826705860b2c13282550fca4c2c65693b7078a418c0f6876520463f141a882ed06010f16228844320ca1aec82f428d83b2408a133c3692091042608480c901ea0d541b48f1a82130a340848ecd27763c6a084cf1b054608141b481091d5e3ba40d8826682130da415182051dd20424133c267078904261b48ee903ba1fd415182050112019c08481af04ca0a3c75d825500ae4c2c9db8d751e8609a43a586bf05950f166bf82c2851b0f1404a846303d205a4296816303960a340eb9084851b0a8c2f9806b040a022403390b100a642143c587c703fa0d6c1618265051a095447d930b01ae10f49db478b81124d043d88255087a099406b82c7005e23ec1178665066d14b60b4878a88c7025403382050546363c231878b0a591e7e33287918b761772296cd8f0546081404480670f3e366c3c88ff503da406c6c987b1276e1f1c985852c8f3f235c6ad81ca8f23363c0358d6f1b363fd23c5c1b12109118e04a808906d205bc161878b04ca095498592a3276e1e4404d80a1008a01242318fe524aa3faa1e2c3c50f3e4eec7cb479f83d201ac15182050112019c046816901ae10f484281d70fc64ddc0d381ad25461f34296c1fd278e09521e2c2a3040a019c6c783c51eb23e5c04483690586099412a87e5195a292c176816f0f1614b49188fb6878b363c1e28d912006013c046806b0546081404480671b2e07b48b0852d0f3d365e151808900ce035c21e92f9195a292c1768d97210936461e28d8f0546081403381ad0212)) (q (ReplayFast.packedGroup 6 0x3a1c3a287470eae3a9c2c88d190c923ee44cd88f111fa23ec2bb86752311266e0c5899a9f73023c82a90570b3a40824cdc9cf14a6293c33a81f9212d202e01680cd02c2236c4cd85191f6a3a1c3a38ea71016262a7dac1651ea13ece33682969f5f195c126833f0c5e220c4064fab910618ba7cac0c5059514b6223852c9f2708a414c4f7d849a2b86570862e81733a2c05c88d69ef334643244e85a61e1d42471c3451cc902e647180b9019a0d647424f77913a1dd43594f59941a05245034f538316293a788c6f105d13ba67748a690cba25ba774c6510cae25c2742cf510e8e4e0a73fc613129139ce73986590ca629a2739ca590ca22972471ce8b019a0d444718e7311b5238e05c85530e921bdc7458911028e023404882cf0e0a39fc471834305ea20044018809107a20648dd8361055209b414b88d89cff03341a88e73811a3d440b28e729cfb39f473f480b811e236c4bc818b03f2408205cc0b902da059c27c8e8b028e3a144058ef911b5202e48880b902ce05b4788802d019a02e40b084f91d4e24440a38ee9131502e6066802d02c23a9c74580b9101623c41ac8f509df31c1477c4f51811a3d4473ece7d1f9606d47bb4f51811a023c73f47738ee6231273fce7f20413d1e408935c9dd31c141678ef89017033401681610172364474589111016236c749818b1dd1202e066802d02c236440a3880a9dd302340478ee91f8d3c460c5808d011e407c7b181bb1f81202e167880b0e0a23a42848ef985ea1c8c3bc88aa9ddb20c41bb480b8e0a0b3c1a3818b06761dcc4054ee9a04a06ec7b640b9819a0d6405c4ee190220cea74ec851115247024c9c0930122195c3308e9d13253aee2b89310817300b4066816502c23a2c488813d01713abe2bb853081733a9c046808f017228744789055212606c47d24ea78126023c750c49f0a9d02e605c818b11d214248a240b9812601dc06780cd011e4154810859d084602e2446c03d00ea4e944464e9d8292263a50ec50914393a6e2848a229d230d0c7484e97881a45fa749c50913013a4638282cf24693a2e046808f026a072a743c7150e5d3a1616682e490e721cc4624e83818a0b1a6adcd5b112d36fe6df84b09d031c5428c87590e5d39fe7e181bb1ec939f60d781b11ea139e62bb89b29ceb0234739ce731f2a06c48404e73811e411a738cfdf209a06d47cd4e6f80b602b2734cb7316be0e5c5a74e678cae1a0441e88c31c91399632b824d11624cbc19c4e63842e086437a4e5f8412090272dc5930192120272cc0f90901395e04584490f6139562ce85a51e95394e09c82ea9c9f03c414280ac9c9b07940d14e498e0e1d42722c2831c87082c12e48bf917e2282720c5b30bad38fe37b8813a3820d249c347eb86920abc8f1436b86d60f1a3c7d3790a61188601e84290139096640987ea831f1eec3c7809c8017112c31582a501c210a404e87892682207c20884130016005c310818f04b138ee43688b69ad701346b54e398ad6074271bc11924a138d63b1877e98e70194639419383ba064c9de814a9c67018401c4e318b8638be38d86f49c5b032c34c4e2b889e17ac1e44e2583c6044c0b04e2390c2232442f88830cea18b4369874e9c4303c40564e1f849a19d48844e1da38247243a94e1b89f6451270cc73b1c2e15e442591c70e9d2a86550834b1875385e24484fb0965385639d8e0989123822709c57926da38462d48e0f90da2322704c4fb26da12cc703c84f1189381619883729c030cc44a04dff8eb237f619787329bf71c5c6fcc7570e5937de24f854a9bd304340d14de78cea1d426f1c6e7245d378626186ef0bb9376e24c84c29bb30d0c19e4dd78cca1d2a6e8c45301e612026e7c7570e9537266df84b69b8f19ac36543b79aea10e21d6c3ad00460eda6e2c05b1b870e1c1d74dc18de2178a6dfc851116d36e62b4849909891d9632987648c6319443184db5893213226d8c22905d136be19682ea9b5708a42ef4da982b21c7427b4da5892e131a6cdc3a50995365e44e88830c65364e37785df0bba01841c483ae9b23125c2624d8f85a60b9a3f6c87d0fd9360638e8159063118c633a86309aff16ec3224d7d8b7a17726bac87d107535ce35285791ae321a42d34d6f8e3a056428984f0890b12143914d67874a485a299c5770a65358e42888a90e45356e42784b29a971bfc3914d2f8eb61d2a67dc86910d61a94638c8a509661b543914c5f88de196c21b4b478b7e16f401c41c18ac20702570c87d116123069c58362917b086c42ec14305d109f6157827c8fcf0cb41bb47e38aa61d2a3ebc2bd0d951f460b981cc8f8f16ec2ef47b78a36490a3d3c20b04c11e8e04580850f451d9604580890ec91e8e23784368383021c042834b03f207023c5d3a10ee321743b4c8a50e451d962d9863286830b3c1a046218116112c3d845f380b602aa05cc0b920ad15d60f08ffc8a5b0dfc1f1836c829f019426c88af240e053a231c1bb013510f602180e507da01d21e2c5c10c890eee02183d706db0f241b5c24b00e90cde7dc85f51f5d0cd62c3849f0a910c760f1811303450ac62e08698851f04640d1418d81ca0a8c102818c851b0584273818084d308bc16a82e4840703840248431013d052633383368173068c94b811b0a9102d60f68592816717243db407b811a074201dc56d0e95) (q (ReplayFast.packedGroup 6 0x10c03a839d10421dfa84fc2bd06ed427606980d10b2542662aa9312a10b0f741f3914aa0f31df495083c686531c5c1948ebaa0ef122425850718e2e0c9481a43bb86f60eea836c06d092e13ca830c6010562180a803c33120c241b403684f522d2456480384d3125141b606980d100da164c2c88715093e13ca832c0d3018e11f2831d06321ce17ac87a50638bde17b48d150618662418406880d30a32164c8318357228d418e830925d0eb20dca830c0d100de01b418a87171d760d5282dd23920b30d8482bc81d119541562b683aea09b0a0c16150478ad61d2a81fc66f04523704171503580de01b4169831aa05b19bc2f250278b7218021dec70d1a920ef20c4c78310520f740c450258c82190c2fd476f8ede08d2811c56b03a540861bd83d3078d2b6e2818ada854f08041538234a037032c34e5019870e106a80ac101036a0652805c2a101be4be2801c54324a13ffe10a823e9ff70e3c37a423b854608ea364c05f07620ed425f84048d8b1b143a286c89ff30bb41ac8f269feb03bc0404ff1909e206231ec45b0c7a0e3c20e485f9106217a7f7c18306753fb6036806b02f13fae24b8fe78e3a1bd2711c32324911f3e32885771c461b6436a87cf0c59388e2bb86511c463f5a256c6d9095a175a704c55d1c113f861a68fe084931d240e7824903993f962dc85dc90ef210443b4dc38bbe17740308dc29fc3198c04c8fdf913a20fc21d4fdb85ae04c41744fd78aaa15dc2974fd58ce616d43164fc987420ea401c4fc580b602c2632c093012231927dacef121920f5c8654e9391b63f2c1968fb51d263aec4a48fc3129d3a4e46d8fcb12923ed47498fc38c1a24fa749cfb5065a033c4a7893f0e2a39c4496869d0cee3a4a7dac8db1f960cb40668fb50e260d644a4894f019e024c0488613127205244a286991f8319d48a44fb591b63f2c4a488db1f6a184c7c989389f6b0cb475d894e9edb1c4c75dc7590e593a6e3ac851f0e5d236e46d89109d27033c06684cd0af2164c8b64e71819e024c04886e30e2639d26f2c55d0df639c24c0c5df0de20b8a46dc8db1302253a3f6c5dd0bca16bc10d862f0fda09ea405c655101528be049808f0ad615324c0c32d0eb22602506c7130e5927ee017823e93c3033c0668093011e1b942c9855093371bcc17249939c7616a24c3c56713f52606066895386b20dca485c6f1045e0b8a36fc6df10a212c247dc66b0e95236e4a9808d011e242c4c08fc512a6242c19688db1302007401788fb027a08bc17548fb884e23c42aa86f7059e024c048814911c623ea4c0ce8b11b623a42ae85090e0a0d1437b8fb511c9236e1a286f7011a023c4c988db1f8e3a4c4c0855d116e21440e781cb0ad6047c4cd490b92a60d1437b832d017215844858a0d1326260439e88b1084e1f1442c898b03164e844c38a2f011a023c28989e11ed928be2b084f912fe02640e1811f02f52836485856112a60d1437b832d141a198439e883d1022228c51791c10a0628646f28a1d03164d726f2c093011e127c75d8550945f02e419689531216379437b8561068a283433088b1238e1cf440882cf0e0a0cec0c584271d364db45174e9b884e033c06680930122144c2c891f71f8139d6325864d0cca1a6a6f2c6f70ac20d1450686610e7a204416781ad1bca109c7388e75067539c616788e29bcb238c5114a0d8e0a15841a286f701260234048808f12f620f445187231bca28340a48a1f084e29140c58a0701323d8a6f2c2cf0ac2238a506c1ad011a023c74d84271cea28347b1497b8cc63792485c56112a60d1437b832d01260244284890b12f61c1439188a3114220f48e3864f0cae198452c8ee10c9125ee28485610dee02340478993131e20f463888a3023e1c8c73887030c2e261c28b897a9f831934770c6710ea1278604c897e9217158428483450dee278441e88a32382242a4f0c0930122052432b894492a7254c770896313c23f0c46c4f4f9f923f040d88f4e9f871c144b183470aca1bdc2848723114620f44b0cfcf12c1278638285090aba1c8c45186a513c13b864a9832d011a023c21389690aaa3b847e180cd011e062c1ac90469dc3109c4b482cf0dee15b446c8961068e062c7e78ee10e793f0e7e188d89e8f3d1c39e4fcf812602447e74fd399f616a24f0c08d011e073c0e5856b023e27844b44fcf8cbe19544b5814912dd3f362b3855b14093e4e04680910cde3e4a7e5c08d01220af47d94fc7811a023c7e2c56d1f87050c0e84fbf8e3213ca506c09914193ee649c8609127d3ed63318f598ed2225a7a9c0cf019a024c0478ea70b261532740c0cd01260d6403b4e759ea623ea638c55d0dee142445b889710a231c26f2c0930122195c3308f589b67103429749e1891612ca4cdc4b30916262a213c093011e15a4213480b8b6609342068632884f12642a740b9884e033474580b906b200b4066816110163a0473a890290170ccc7da8902884f02e47458911005a03340b083511016109c7da83311205109e4cd89031b66109c2a9855b1d4e2952213c9e112060d1c1678093011e3ee4408833b0316295424f8de50aa2285446188c90ae207e441e886d0b56109c8474fb9811e232c6f28a550316411a6f2c093011e127c2a88571247136ce046808f0df636546f28a2b036a04f46d9499b819e033404980910a32) (ReplayFast.packedGroup 6 0x346a8d7c50709f631ea8cbc5070a1213ec66a5111a72a1d4284fc6530b66365a809c6ff1eb1402e2818f589fc713ec8c34fe18ace3f8270ec70b1c390a360f5828c9df7116c77d49fd81d227f20c4c0e703113f56042900a9f5f0d147d74e198e12386272dc4551cb5053e0f0814e9e67194c8884ebd811a404a0dfc347037d011e0238fe28ec7019c3b14eb987c63cca3e7c6750f9d1fde07087f68327041c0c94463808a118a299c5550a6515d62ba91228f47196c3d143bf81c20efa457c069115d229e01e88a686fb10fc1be4e9b83ce3af2720c1e72299385e0228eb89beb1d6c84f49e18e2a27826f6c6531c8137ae1998e9a9bbf19447ea4ddd8aba385a3e3c66b0f8d0c0603283009b97021c0458ded1bd602246ef93b11bba372c6fa86e90dc2465a8d3c737035200d439a929701aa0e0c0f280769aff199c6bf411b83ce046a7e7c6631f9d469609a8e229feb013c7fa51a38aaa157c50142898c760a248cc80ad004209828ccc0cb04c200dc20e51978bea181449e519588de169a8c4c50f098545f628b84f4a2e7082412151718de218028b0c5bb0cce177a8acc6f30635454e44a81808edf03cc0574017802e1dba8a0c45d226307b42c8423b840a08ea550caa106860d1c5554aad86860d1c55650e18aae4382635c6130c1a31aa888c39b1c8135368888d4d0cb619646834d4da222353432f8d10a223194432a86531a1143862b285631589426e30a909a99c719dc33a8ce2a15b1c6c2dc85faa1572d743068b569ff3483c1f18ff8a13b2d5484dc619172d400e1cd83991699046e08d9002a02701ac07791f8818703bc0614fed841608ba7f4c4990a953d2e0f38de8837f156c0df4f438dea31d4789c5c500713c3e3ad86c686fb0df4212840e9df7190420e4eeb8236151c9284ebd88b24382758c7571c770cc439641b78a12140c50b4123836e0f8c035812300da3c3c8568ece93fb06ec84d48cf80da3fa41eb83dd2025180e2ab848b096108763a791c90e45048e0db86032262048c1ed821c88cb38ec2d6421d879e419407f806f00d63d0c77d8eeb088e0dfc0ec821d02961ecc41685ef0799087603584cd09b242747a54123a28244c47f6860301fe06dc08f83cf01a6031c037806b0056006c83283af083612ac25e851308ca3bec77581d9043a3c4c091829f01d23ac405581cd0a8a3d2c22684d9119d087600d83cf228200ac1d880d3083a3fb41d7851308ca16ec33384bd20ca102c898911100d6087475e8eb1271a177a232c1b708d627f426c84649d7b006c1e791410056034c1d784ab0836419489881b70c0601ac75e81229dc71a342ff4123808a149407f8eeb03b206ec09187a1257a0ae489381951e9615147714ebda2623af4855514d8a8a06928a0d1311e1e42c289ac4a90de93fb6301811f1fd944c61f181b6a25701b40be512783c213640a55115823e05f284dc27501353b9e157834906cd0fce1f683f3231506de77381b7079e034c06383f308fa426a82ec0c7003602b280bc4ab024506de88a905d1e1e3b9c301806d202e03fc071803f079e00ac00d83ed231601cc1d7877f095606da88cc56b24a14176787860301a2009c0d681af222a068c82e511587e63b9a888c6031e33047c036806b02ed3b9e0358ee7079e419479d8ebd8b3e119275cc1bb1d711d8e04482050ec53ae606e809c9d6f1c7418f4eb58856027213cc04501ba09e2301c06b0c063ad475e8f191d6e05cc75c4f199d7a3ad40358f18a16301ac836cf331e5e0f9479d4eb780d60f540b98eb69e3341b478c4fe980da01ac76483d11d9d3cce1ed8f329d7b0fb475e4fe384ea027a75ec3e31d6a180c8a581731fc53ad63018eb507c601ac1e7802b00360ebc25f80d3018e42c475e4eb59e1e3ad47f4806b07e63ae275aceb502e6180a7ecc24d23753ad61e7802b00360ebc0358603097e3ad41f18fd8a21b00ac00d84bd075d442e37986e709ed43d687a8f1907d6452a87ac3e107a63c5a79ec7030e45395626c89288c07180c1e790651caa0f8c035920e9cab3fe42b8806b1dce395479e4683840a1a0a877c2a3261143b64a382af122543ae336874aa0db0f5478b4ff987e60fd48ce49998d4a12da301c3cf01a6031c03584650c06266475ec47d1d79003641492f3240a4be4006814a9e670f547994f498b72177a765c6ef0dc613ca4ccc6031e1e26624efc90103f2277a4ccc465200e03440358ecb1e9214342838501145228fc836871d1ff22662765c06b08ca05cc78e48b9810e22e2301c6031d9611941f1817307ea0f3c06980c708fa4672301c3e308ca0f3c06980c721d517fe30186e30bfd43ae23e8fe8a1cf0f5c8a74ecb88ca0f3c1f18eca9e1f0f3c8324ecba0ca4552232c06b07b61194509c3f31e3109e60dd827888e71bfc3a7446587e611ac80384650a1a284a232c3db00d63cfc873846508e6034c0688f3d02e63ae47738ecb099a164a765c06b00da3b2c0ec80ff00de3bdc0688c73053e3c8c787836906a9439e03580d301a2022c0438f391dbe43862a28590a1b33834207476d8ada1db2861c37f081d42ee2b4874a84f3027413c8122a16b199420e48cf98e6144c46750b3a10a3c62858c06b07b63ae2857c55d0b510db691584b6802f005c003836ca15b01b403583db1d9542ae03583db1dcd428e33585dca143)))) (q (q (ReplayFast.packedGroup 6 0x43c08886f4a7e31bfc9f8540b8e261802a04d2510395501e3c78c62a15742ac5ad54058ad615226d5c5bb0cd236aaa01cdcf0ad6106aa00c4a70a954ffe2388cd919694ff611485e29a37129420e45058a0a142c27f8cd08a0b33142828d1aa7f7471c94153f98e3217f24aec12312b94fde30486170c022d5a9fac6170c262d6a96ec6ff11864b721ccc39b073148b691688b0a7e71c24426874ea7e31c243858c2aa7df415c3a8478f8e121604248878f0e9d0e661cc8cbca7db122c2488d1ea3a315b4262485f90be474268bc5031a2d402e37b900a8d9f15dc385923911864c4c42d86cf239d4fae3ad921b06ed4d362ac934ca7d31c6437a8f138b863c4a9f3d33b00714f9624b8d910992143c03083b127c700dc117484d909a13829f0c7191e854f7e36e8530a5ef1a9497b48bf8dfe22fa94dd36d253623123c5c5030f154f6e2878d909a8b1d7c6a253d78fde205a9eac4a10b864ca29e9c4a11c614de62ae85771d5e4de491c4d078df2341a65dc39b073232ea9e5c325279548c633a9230a7a31c2424885810f1e1d4a921c521248538467088752a79f1d5c449c71711254f2e0a182e4a793145439853c78726175a698c5770af234c29e2c1370a3e131289ec675055e44f27d5c89d0b663eaa9e1c85f0c594b6e01b84a89a0f341c44b4beba5b62faa8c7c11f09f212ca7d6c3952322463c2148faca77f032c2c953bd826a0ba28e5d1cb0e451e2e381878aa77712848f053b988ba16329dac0d509013dde15783491eed4bde43488c325ed4ec61578b40a75b0cb44a053ab89421bd29d4d28110494e9e1929248a45b21642985213827e08b41744d738a0e35cc9094603872a11ac283922d0c054bde384857925ed497e2908dfe90f315e492f461b90f2186a9d2cfc90bb94e8e1958730a7270ea42f053918e8a0dda9c7c83d0ec14e2622c841ca70f0e5490953858ce24ad29c1c5b925694e060c181cca6ff16e42f053758cd63d2290cc66b0bc933d62ae937497bb48643914bcd979a198c32a8bdc979b33d432b8bcca6ef008401b83aea6eb157c2aa8cee9c5f16e471753738abe32ca9b8c40d0ee13abe2458eaea6df2dd43088b4e98471c143808c22a6d7141c60c53698a1a31e28cbcff502ed32fe8cb8cbf26d112de2ae84b6a6d3347c2808cc8a6c311648da462f8b6a19cc317535f8dee3d629adc0f1058d46a62bb8681081a46a28c2c0cb0b1942560638038a12342448c285a5212942462ce859b21214d662cf9136a6af424c8c1859f230d01ee047807a98131c8c382870318114d4e06582c6a69b22c442c91d0a36b0e1c20e47cf881a1f3a6b8c5731ae246d25eacbd50caa195c3288bd699b311bc2358cd897eb2fd432a865717b12fd65fa86631a254d262bc8503255211ca9a3c56d026e14742655059a0b21d429a2c52123e534461c785dc97e711ac7f04bd597aa34443318bf2a67f0e1c2104bd58cb619745ea4ae78ce21b0a54acae70cc22a52696c5771a594cf62aa855f1a054cee38d85c50de94ce630b8b3aa66b489c666518b87de0fa41ef918aa6634dfc391532d8cd63f92994c7190de94c96329865715214c862b0855f1599168628e84c48b2f4c842d0859726470d8c82b9238a643470446088a10b324832970c55f0ac22b1a93bc68125c249dc72452e58cd64b92787c66d1e1d4a3e94784eca63b198441e5319891234ca432c86510554bde3a792f70b4d173e2e791daa62f197c1cd8dbea62b116c36053098a421cca983c5ff0b8a08fa982c5790e9d4c062b1889ca5ff0b0c36252fd8ce24baa918d0592505215e436885710a21c24244857924614bee38d831a8f2b14643ca4dbf8df636fa43bc43910ee175a97bc4610ce21b02978c4610ce21b1a977c05901614bae15486c49ff70e347fd52e9913a220c97052e58eae1b02971cf490bfe42b492c52db8ca64b6a96bc0cb25ad4b862da86810c594b7e07c82c2a5bb3b843604d0790de3cca5f5cbeb0cc2197c5ea4beb97d6198c68352db8cae19545e852d785864b0296ad1d304fd4b4e04c88b7108210e2561c55d0ac2157c56152cf80b202aa966cad70ace33e2965c1f919554b261548294a58f19543298d0aa58b03cc05552c188a6116c36352bf895a12c295dc45308394ae61cd9076a56b1c642fd52b387fe015420252b18e124c4a957c61117214ab60c58abaa5571c242c09312a553383c2d3529d81aa0d5a15ac093098613141c382b49a5b15e4696529b8dfe1da294cd21f067d402e381900a870703541c14d7190b635c294ac0f701014a463408d3ca51f1bbc2fd5289894200e2943c15922f94a0e3858750a4f31c642765275871e0e1c2ee52718432082c2ef438384c600dc1c147718dfe14243b88fd6a4db128c01c526b8dde1b8c276526990da16b2932c5b924ad498e42884b4a4bf1c1c33b874ea4bb1c5428a84eca4af1c4c2fd52358a420ffa65fc5030a1a32fa7ebc48b1fad48c625884df07a2169a915c4a30de9485e8e3936ca41f15dc8db520da38e48e2905c581228d12de28484b6a403454c0bf51ed8052098a6b4cd6906c922fe45f87228c6b16d43408634a15f15e427d81f926da383c85751eb8a0e13ec6684ff19fe237728f4c1f9118323048e051e58cee3922787c2bd1e1d47660fc8464a38b141c2848ce0a13f1be484f51b18a02) (q (ReplayFast.packedGroup 6 0x49842b687430e8e19ac2968cbf28a619ac2dc87191b262eac37a452d8cd64984a278c690f8e08b42b6856b0e861d1c0b28d9309721b2c3619453018a031c06480f7265a16e45d59211075e31d49f092510bf2148c0e582e10a59513e3e3856d289d1f1e93087470cd63d243e394538972406c3615409a03612e29acc50926dd41f69ac907ca4c315ac93081652526514c4a0813505ae5022a29d2612526514c2b5856d28a24b7c3a381650cd60b840e5925124224cb4a2486c0a8a7059493082c3019204d42b581cb1c6e0ba2a28d44f0f8d512680d82c2a7b319ac2ef535181960b0a93fd27f26a209ac3ea47f780921fda930c75b02ca19ac82e94490e961d6c0e781d324c24f628eac24d23a951262b5875b02ca5122a27c66b0b76370c9b55449a75a04d419682d703960dcca22c1e524a14a361c38038a0bb0cb4a084d8b8a125112146c0ff02950596146875b02ca19ac2b681430e961bb490982e9045202b46a380f10d9505961468165045201646c54dc58dda4eb26c5c75b011a417405680c9019603c49f58d8b06e905961468165039236ba0b2c66b0eb63fd43a586e90576178c6e281cd02ca1b8437581730ff613cc65f4dc59b8a01dc908928ca88f18ac12a543f806e00cc39b9251251a0354a15c40b00ed50561c6841aa7db15b40a184c909961bbc3798499093612742f182e523c21f440689250a77714344ae5319a632510c9dd51ed82424a04422518583d605e284ac0c9230914a640488990a520cea6bec24124991e7e0e28180851b35f48f6828d0cd64fb43cf941500b2089404691cb212a02b23cfc28d0f3d4fb6a15805927da47b4146932d1a8e02b4078901b0d8950ae146866b282b178c37893bca7db35f48f6828d0cd616ec2f1805927da4daa9fec34306c54fb605680cb08354dae2dd866b0c96082ca1e4d7d851a19ac6be533d86864d7298cc2d31fcd4bfe1a2935ca3db47b437882292779472e2b591caa3db19ac14693fca397129c0cf8d231eb34e242a74d238ad650142a5841d033e480a650d3ed2632348a64ec19d0a9531a63a3856b25824c9a61bce09169d25766078509183112e6365942b0d85117e5ae846b16d90a364ae866b1e92016c046845f04ca12e47ac828c97571b9c16986cf9ffe1802146c05b075e371425c845f04ca50cc4ae866b1e92016c7fa808d005600d41c492e31cde1a4406480f11abe1b2c03b8747051a32fc2c9940524a207341709144851b1c6427993e109da0b7416f82d3051912e622f8265286625742dc866b1e92016c04684f9287e15b41d184bf097239bc06380c9019603c436286cb0ce21a3439f91b5039a060c8f68039286a067c37a8e2f0dfa1c648e5933d0d9e32743c78ca08d9f31a41a2875126d6230c1268809186d117e4ae866b1e92016c04686cf08be2eac7acc3a31cde031c112941497cf4784a1a92fe97573714367845f12ba16e43358f49044a51240a494331fea3fe45da8bc3178e2f045e58baf0df614242ae86550dfe0d0c7ac46cf92ba16e43358f4900b6023427c943f0ada0e8c25f84b908be50cc73780c70192032c07886c50d9619c4346873f236a07340c191ed007250d40cf86f51c5e1bf48e58bbf17662fd45f3933d17560d0c36751ed8066083492893e123da511aa26c71b28521bd2a20c2291e9150fe4ae85230e3216e43358f49044a469411f8600a5ff04b4172495d92ba099402d8e2112ba0994046805b28664bfc2ec822528823714a1f5441a866016c046856d0746050c73781cd018e032c07880390d8a067c80d841b288130de9ae8c36a87f51240a4943f0d894bfe33585df287616ec06380d30d3a4bfaa25c6fb1ccd5126335943d04c1511e24c9404a88b1434621495d80b6117c710895c94270f6c50954438e3a48aa4aec45f2866023433586c50d961d1c4ae8dc5070e116c737863d2032031c2ef814323c2067c0e654418cd616ec325927128792576335845f28661b1402d808d12ba50ec11285d9287a50fe80d80aca87b0974325543b8bbe1bc42de85bf05d250e60968038a86f14245e1543585aa0b5c01c50138dee404aa14c2d9285150ce02d8d46a8632f2c2838bdea85f07ac0bf542d893e50128f6c58b093247b2a15c45708f950a616d8038a84b115423e445f8452117aa0fc6ff239547b62c5856b0a9e06742c9845d08aa1b1210ec6ff0439117e02d808d0f8e117c6e28387236a034ca0f515fa2ce167c8464f9b8abe11ac2d64d338af234ca22fc05b1f360294046866b23da0a548af856d074604dc91394250d7a177c37785bf08be509e091891888bf00e4a14942708bd50a601c80d703360732a13c58b033e153aa12c077273e0732a11c3430ea64e5419e51ed8f8e47b402d808d22be50861d1941f826e50729b5d36b18d150767ed82e905aa00e28afc05b0cd60ebc2de85dea23b050c1755055833a07327cdc66b1b563e6c14a86b90bbe1ba42de90550e953e6e335927104c514b67cd911d22be43448ab8f1f01be17bc01e852ca837066c0e5541984521f1aa0bc577163150562b691bf007204bc2624eb7a28216442c581eb1d6d504e114829aa49b1c749265411826a0baaa07cda90a454dae1a1911106794da69b58c24992f4da46418507192d4da62849368a81b0cc417554078aee3282634d40718d1446688c81ca821f) (ReplayFast.packedGroup 6 0x3d042f68ef69073033c34c88390d394f1e37382e28db3121c36c93c72a2118162dc8604aa7b19b46e7553b82560554289817caa7319542b3883c955715845554ad18ac2157456855378122024c0a45535853203c405555338ca24d7a9f7d3ef27f954c61a6856110794c0e1429302aa5f3f2c46d424b8496530aa96d31b1c2d01e61258078aa53100ca9485f28313039c0c451c5a38a3302a95c4790d9554a607980ef0809549e38583471d09549633485c10c8d548e2ee85df05ba018411286f518ea129c01c52c9868646ec1b0824725915486052829aaa3f0d0c8f143c588120f12109c21305c518161088604aa3b043c01c54859e96152213dc34504f536160108d84a8830b5417150e98cde5102872c66f0bbd4306a4280389f07127ca0a4007a1ca43a486080071f05546e24b92418e3a490285dc737217554662bb8472909b1c244268752aa2f1224384936d0af213ec42655158376011406e809b0cc6385aa3fc04f28fd544ea15838700ed35be24b8d6eaa1b017c261545b859e0ce280fc5c128b53dd6a86901f1ee954462b684c8a313125c8c4550f8d1a0f12a86c1bb1ee9542e89f85ef218d466e06d80748ef71dec8dd50f18df6159441e50e3a336438c2f590f0a33717bc2f6919a84671a64119869a9eeb3dd40d78f62a03f06d480f5509aa0e2e5c5d186071739541ea838b950c1a2e42a83c6090c262e6a7e1cfc3129127ee4fd80d6aa0b0b841bb5503807a026aa80c107029553fe0838194a9fb3cfc2958f38a9f71e9409354f988b24062a7bce6304b9005e2f78016a9eb0dfc22383c888ff032406a847ea9e7045c0b051b588a646d2a77c01f29dd53c604480871ebd53be01a83b0a6af19bc2ee4ab98aee2ae28f3c1eb23cd424684893568423084411f54ed846e53ae169832100ba0b92a74ce610d354d861c7854f0a964d842f054e78bd60f34432c8650d15539622884450b4d52f633394bc85ef019403382f6a9c71d1414a54e18cda0a52a6fc15902fd53764508f3ca9b75344a14924c887f10fc23a53c98e2a4f22a6cc6e70de21cb43a285dea537140c94d54d7a86a00e409482e4a9ab0cc4984c7572611534e1928df8a9a3170c300545f86460b4ca2f844aa99f04f428e84c6871f1bbc2a5854f071e4e22439c8730ea5533639b856b1b9d532e1a58362a9931bcc37384f0a7970b4c9e554c78b8217f2960d2c10d1e1912a62c34f06dd52a620c8548a617128c27952a3864249227d5c3471079353e1908270906f1d6c1ba477380c24a32225c3231af9104e43488c30b4e1a9c3a744118df23eaa1afc4ff2952352a12bc65b16d1094e328865516d5028638587732471027e6a7865f1a25002e1bf844700d2022c0ee87fd276e0bbc985931b081e094c0c580a0801303b41af40078c560a842258429001609ac0048007082209549518836801710a4135862b054203b4225800b013e1e249a0881f04ae062c2094293812202341498906a54f00fc08081af01c606549538074851b0784268828ca043113481054c3888e0dfc1e354c18202075c0ca4219a4fa097410c8644a97f0ff407b9424a97b16ec3234fe98ad23fa2a5dc829240a052aa5cd05727f93fbe1678fee892703fc24984e0a29345242fa913ea96f15742b088e6a32b157c8ca53a183164e822d0c56d026e1682a5ac51d1b714cce07181fd266601d2a59c12313d315e44f454b1874a428a998c55d0a124cc2a57c4d921a5529628e94a49c6b38d403a54ad859e0bcaa55c66d0eb60af436154a99146529e352907685631c4c1588600a81716e4037940aa94b0e9445d54a38cd652861d28fe4a93f13340db84fb145151c673182629c0b1d6470249fd808a27f2a2dc66528b54f162b693c49d7b07b475e404781be011a231c0dd08c51e8e2af87a29fcf15ac7f34ddb8cde51c245dc5691bb51fb632b87ec9137021c45d400d80ca00321b5c1d9051906261f3804300e900160c483dd240a226c00a800506d55276029923ea63b1be498e549b8b4e383e7078752a933145c2025229830648a29c3c563270d525e02f83aea92b07e42b085a8a9271a743605491a922356432d8d12a923194432a8d14a91f15dc91c548d81aa1a62a45c647148e1812a44c08f0126153aa43c15d063535ce2ae8d72a90b50a4a2154838d224ad2a40c6e50dce0472a3fc0ef015951f62de83a30bb951ae2b5946aa54f4a9c3bf4ea78ad63a9aa3dc1ed06a951aea02854f066a079c06b53738aba4dca9ddc45308f94da638d86008a5b4eec9b4416582ca14b4114946aa8430eaca1054798abe402aa3bc499093a4942a3ac35503ca073aa39c42100ed51c62df82230bbd51be34682629a6715dc6994ea79d4e472c01c546da64e01daa35c66b28d30a642ef92710b76518aa33c5bf27b151962508390a7571c749d5546384c60a62a30c57918a52f9e1168be6a8bf08249264e3185a638c213dc24d04f549fe04081788f6b1f8493f87b49ae315546b8545d8746126c264545b8d1a191aa2cc6d70ea532363318657191948ae38c922aa8af198c235855f08c914b609a81650a5a074a946c0932519515609a81d2a8a71cdca148c68a89f3a842a6940188aa164a9f0c55d0b59074609a81d0a4c310742de8dc29fcf067ca004c69893e3f9a5d5c4230a991f1e72286468bf3370c6bf452da89e))) (q (ReplayFast.packedGroup 6 0x23c3a287470eae0a5c21186990a9a499412181df0fbe25b4907896883bf024479c8a6303be29a23efc091055e387c8918577149d1ede2168e812a6e033c0668093011a024404789bd0fbe1d143a38757052e108c34c89c112ae153473c913c885b1edc4cf87b72a6e27644bc82cf1f26256c32b824d068a271c049808d012238f47c59103067210b43c047df818a00743ef47b7811a024446d866f052d08ee86285ef225d000600087b70476253a457c6e722e108ee062801d04761d5c3efc0810a420cc439943cd811a023c0e58e7d11ed08ee74080cf019a0094062801d010227ec290882b24ae1f7c92b80c5003a020429080cf012602441e682330e561d14324823a9057033c0668093011e2784395874717551f7e04986e5011e1544738871304771a5411d47b78002253c17fc717018a00740408521274508ee11d82ff140e181c50842ff81260bfc53491a914a50bfe3038a590f9e291211dca6314c229243e78a0883bf1a048844185845e353a000c185127e00040c2891b0bd6253c194871729a603341aa80cf0d363cb2000c185123608ec20785ef14ca000417f8a61019a0d640ef42ff8bde26443858a570df2024c04886490c9a193c3a287490dde1cb4395948914120bfc524832d137216042ac89d506864c4a000c9910e1600bc12180cf019a024c04680830122023c338869b0d3a187c000844706b254bc4ea89b927de3ab476d8f0303ae03741518682881f00bc12180cd06b23bca17fc5ef14ae024c018801d012228e43cb851113e60ecc1ea86151e0a3cc479b82a3088e0dfc31594e684771b8c0178243019a0d640ef823b05fb033c04980911ce908ee53085ef1de5077e06780910c3e1a740ef8f030c563cb20efc0931e490616066890b030a1c6c1ac418583be495c0c281471216179c48d80cd012608ec2fd86ef0b8213dc1ac82ed128a0bf47a284d912590bf604782fd0c563d344578ee485fb02440478f3f1db108ee17f83cd12160bf411d43cd819e418217fc1df24ae06140a3890b1236033417f86ef09ee0d64a6985c1012629545358a4109b23d142068a1485ff180448582fd1bf2253a0efc90b019e03340498091011e077c2a685510e921b9437785fb0c020d6468c94fd06a9077e48581df084e1cdc48d80cf019a03140498091011e108c2c987490e8e1c6463282ff1dbe120468c8eb90bfe27e417e872c85ff0334048835906aa0ca47e58a5f1456285453589c312e60e6c1268f048477033c04980911a321d14396894e83bf109c018801d076906162f3891b01260234018801d030a077c7548ecd24ae1494213823b076a3b2211dc37f088e0f5421590d90791077e06780cd03be1c642738591019e0314049808d0062007404784271d421d1c1da872b080628ac50a89f908fa141c7d641df819e03342c941859216024c048808f030a3b647848ec31e1614ac11d4185830a242c06681df06b2024c17f8f1a83bf242c11d891b019e033401681df081a0f340b0871b05fe0c342ff9369046617046fc8a6a879b20ac11dc0cd06b2033c049808f0e360bfc18685ff26d208cc37785511bf229520efc91b06fe111c48585e7019a00b40ef87b7081e20cc9799337079a0f2426683d502c20bb4186823b1de91ede1bf84470bce0334016808f105605843db87df105a0f241ea8edd0a563cd2415c37f088e179c066808f099a20ac1e641df92360dfc223890b0bce033404781df106a0f3c1e4882b905649ec3db8358906b00c400e83b08f6f0bb4186823b1dae14ac77f41df86fe111c0668031005a0074207883325e64cdc1e683c9099a0f3c1ef816107660bb4186842704763bf428f8a54830b179c48d8093011a00c400e808f1d7e3aa47698ecd0a5611340ef837f030a0a9414e8ed51d8a1edc2078833106a4bcc3dd83cd0792405426783cf07aa3acc7688ec9097e0eca3dbced301263b340478ebf0a5602347548031003a10a42158ecf1d921aec3db83b11dbe29520c2c0931d9a0dfc0478ebf03be1134295808d1d52179c04181851d9e279420a840f08561edcaa28ec893cb077c226806905de1ff406e8ec08f6f1c4c0498ecd011a3aa406780c5006200742158ec907620ed43db84809217246c4a7890b017227920c2c06901c2061292bc0cf019a16424f2c5e70126023c7928edb13ca3b1c4578f2a93cb024c792808d1d5a033c018942b019a031400e808f084616442c98747084e1e5c23e83b51e4e3ae421489e4915f077408384d9297622ba485c713019e0314049808d003a02440178329064a1cb43a287571a320b2c92b8297121554fe40e9396a9fb00746a78fcb046d3cfe083814f1e150a4e4a28293049a244279cc97114d209344e04edf819e0314018801d084e12041da84009237246c76f8f3e85fb033417e83589dbf023c76f80911e0e024c79c87f3019e033438983310e5a1d143a3875718ca34642118f4129fa1534aa0491b927e253ca9f89390c16033448d832b1e46497c1ab55458062007450a83b5081a109c52a4f3f94be033c0668031003a3cfc2c88427142a0ed4515839b1e5d3cfe0478edf01263cfca7e857914aa2904aa1c49f0aa154fe0478edf01223c1c0498f390fe6033c066953f0e5a1d143a387571a32108c2a68f410c9253f4aa0c62b149d54fe067802f1ce21c5c34e82431def) (q (ReplayFast.packedGroup 6 0x242c03d8921081a19543db86f725d106fe0fc81be83a3125c994418583a2061448b41d180f60f3400081d10f6e182429487970dee031400e8091005e0d6c4158907045e0b0c80f8349128a22c4997887d12220a4c3bd833d234a062c46b47b78a4a21ea3cbc0910ca619844b7901f12d91dee405824d237625fa294c529079a19b403d8525011a024414b82a910f607440008091079a20ac80f89450ca624441a186258dee478a294c987079907461e6807b0a4a000437b808d0122023c415901f14b206144e98797131e1c14294855303a224fa294c9b7059e0d0c732896b012e0aa48f183610ef6416c3128529102d1e5e4db852506460b4c8d288f5127e062c3cb4185803a00bc0c24797819a0d546c093d114690f363cb807b2a6e3e4c1e689d51d1623f21e6c07b000254dc7c98ee91242156437b83cd116221f448d80c512220b1c3db824d120d1ede03d840d012602448eb86a921f50f367c983519d161faa03dc07b084e24c203dc08d01220d441e68f930cda261c04b8299124220ac154821b203e1f7c4fd87b712b60d0c4d988df0ad601ea3efc55311d201ee09a807a8f6f0244415901f00021bdc44b886f2a3e26ac4de8f33136d0f3606287b700021fb43ef87eb05860f323efc6f7026a46944fc898b10f625a450e8813139d10461918d8e879b0d443db808d01221f7c20887471ea628144b488f1079a273c04c81f91ee5104646b83510f6e23a43f68001120e1f7c20881f9122d104647684611b8e1b2c36287490ce223dc52783cd0822291247bc6f70126023c2a68ea10ae227cc4c948ed8dee20f44348093011e16ac232857113e6550c50e47dfaa6e25e23dbc351065a1d6c1bb8e93234a1fac4748d4f0436264408f87ed0002007401782a9045e23dc49387b712d2258c3ef88ed12cd249e8d289ab13661f7c47689ae91ef54dc8d28a4f14461f7c4768a3a8f6f000437b91d486a324c400086f7019a03143db95371f2623dc164892706a224b448d8911122e241c1268091055e43e2496ca27142227744e0899714d225c42b18343059e3992493c0c51f260b24a9b808d01220c8c8d28927142223f479c897101323e22493c3230122245c48d89d9055e244412690f6923754dc4a248f78f6e3e4ca9b8bd500023a4c4c88d4f234a047c3ef892d0fd6249c476c6f7091213fc6ad856512351fae4ad88df068a23623efc2d30e6e127c717945e8f6f007401789c711da1f7c0c2ce930f6e06123efc563138623dc00086f70126023c3f587df112e20f44348509140e15ac50485710aa2121c24f8dbf0ed20e6c3818a34941352542d3846f11f9281e2b18093011e15342a78571090e169c6df846f073629723efc7eb06861f7a4fdc65f0caa29624fcc08d011e38e24f9c5090a0628624f2c0911446407c51049e1891213fc25949d99f26241a4eac9711e72258450849c78002289c3098a1e93873f0c000499fa38248748dd4991a5463a4a4c3cfcb122d25ee1268d9692f3024480f882a92c3024c0468091011e02647c78f5f081a062c4de495b86960d341a3899f0f6e255a49fcfcd11e2156447248e991d215944c348e991d2246e2b188e492172514a9b893891ef193c6328e7291db00045088613140d23461d2918890f7157c2aa8a04907302340488d7690573ee400047ed92f625823f5c00113a6184c4ee47df800226dc30989c08f6f3f2c7c98797927239fc0004697892e533a297c40d0caa4f0c297461d86624f222cac66918c910b637386f10bf50bfe01e861d233621ec3c3424f8cba1faa04bc08d01223eca001c3e307e50006000894f012e002c04b824f0e2e0c94001872c849f0cc41274251819e033421385110b19093e066809706ae000c396871513c20334067859506ae24c4905892c8007000c06780cd018a024c0468091011e1d143a387571a32108c16586490a9a0a5c06282cb122e244448387df1291025e1948e92804b09344e1400b819a0d52003c561068e07e46b44001819e024401780012a6e002c04b8241000e4f3c5358a6513863e4c4b9824d0d3a0942003c097004a002c000894f05fe033ca9b8697005e090406780c5090224fc003824f1e010f364d9824d149d001e04882510126438c046808f0bda17ac003902a84a309442f685eb2171094688785ef2179093e2f78f40804b002c12893cf00020314154800b04a2009404b8a65000254dc535866b005e090406780910eb63f2c4e18973068a093412794930d0249543f64251818a0b2c194894e812f000400590ad012e4f3c4a74097aa6e033c34c40259f260b0a005c00b012e0092127cf070bde3bba04bcf93000100960628e930585002e00580cd06b1002e0009537012602340418091011e00941e688d114d602e44e18f231db63c0c7568f251e1a3b1c127824d04a2037c223837f03ba041c00581a7253e10343dd80970329103e2b091d8879b00040129537019e103c34e83cd085a1d5c33586c2879b0004a9b80cf0d3a00bc12183cd1ded10b6067869d14c6298433a8f2c881f54dc067926503be19ac34c43cd8bde103a0efc5b90e26180492c8f48804b253c21687b703be54dc74080cf019a0094062808d003a023c04089fb0f2e1484415872b0e6620e492b871302de072c7a883cd11da23c42c091b683bf3a04a9b80cf019a024c0468091005e) (ReplayFast.packedGroup 6 0x32ee2818f3c92f713ec4bd4c9da43620da648c3fb075931ce65d8cc7072e33da5d5c56326252bb63ad8a1095432a84a2a400588820012550c56b22812a7635c86b50e952a2e92588c31012216c9ef833a951329a45458343151129a61a48345153929961a683471765298e37d8dc88353068c0d481e70a91297652e8b6514c339a452e839516a9297e09f812d1e2529768018e6894b3039c2209078839f073c02b81cc94af04449444a5385a638c49f34a4f8cda42ea524d4851d4129165a39356947704340d24a3980ae4b124dcc2290e9226e46e082e8946f129c25291e0946b50d4a1586f49463145c2794a27a7fe33646804a238c96116c80c4a219442181c3078b5494432d5c30a8b90831f012406e81b1031e0652124c66d0491287e1a3935e943b4a4469f4a198cca543c812901e94231cd46eb4a098a421c5c39847d78eb619b43eb4a07a86a0ba2502cf110bc127ee2dc939293f353ac6a742e785a60c8c09c82e693db089c09f82e893d30b4c1918d8093cb128427949d9864609c24eac32313b227524eec5c30bf5276602e805302f9275601c81291c45274e16983232499273e17d823d17ca544ca2188ce938f0b4c2dc931926e9270e19083729383079c9764371857a0dc24adc06f12b51a0e1518682937b144c6c849b987460eac260941c936f0b5c0968db093670d3433192d2935f0d3433180990ace4b52317c6510c5d26ae1d284c70dde428a4d3c66f0bc5265e33894bc932745849b0498f849a0b3c1a28338931719c49758360930f13fc4bd497f8ada13141fb951092f712241cd8563096125e609681cc92e3089c0a282e8925b03a449646898a561a224b7c74703a525b60f281ca92d7351c01192ba92d3496495182c292cf016c94649638d2a1a6c22d864a92b7082446749578a0614246484945849a2c9a49fc21124b20a62073c3dd01cd085610a8240925b0a8497c47db88820f443ed49278b76178a490c3e31c55246e0ed8e56922f03e49a7490b88b2151420d48e991d2052a47ec71b047a17f247bc0e300e923d61529446801b00341e348f187a21d9a476c6bb090523a694293c091cb170432085fc879717ac1f180790795237e0f48160822f01bc18586f518ea045c8df84a891b301ac07a80d691af115c2c948cf98ea38ca345c0cb0d35039e073807484b30a9412a82590d151a0e0448682846b2bb411a488d8abe198c1a48fde90fb3dd47a7487b977214245df482b888631ca409c56b1939202e1bd8e2a8fd7008405547df80c20ed23dbc0db111910fe212843e8ec314245a7440f8696103a399c68d298d0fce639800d030b00541e3401d8eae00741f981850e5514ee0f3853b252d061622a8519030914e62c88f5301ad0fce38a8455030b4f742c9401d8cca1d5c0c2872b003a42ec8fe401d8eae0614399832f0eae1cd4332874b030a1cac38a87170dfa1b8c373801d0d8219c436582a90ae247f4a6685390c9639148b083f315420ba408f85111c3231ea288c34b06862a7a1f9c7610d4a4dcc288874f07e654fc465451198f246bc28843f397f6416c61c4251a72e2c9a0c2c66504a21e4400e87570d821a3434786710ae214642c9858b03da42ec27c86650eae4dcc0c287070e9e230c35283f31c0a1442294c65f1781144663d8c7718fe4ae463c43f38e0e1d3c464886d118652541f941859986061465b839b19b90fce38383f3299a2aea1f9c5b10a220fcca668ab487e712241f94511a99a2ada1f9c6f90d4a226425882cd0736380455943cd86920d2c54642518cca1d5c360868f0d96147c28c8593019207b42948e05075a45848268148830b333c661855d09124bdc258401d8eae199436587b70f2e0f3400e81ed07c60f6c793401d8eae199436083cd0d9614443db801d0d1e06141f987df0e2a09423efc7570cca1b04347859284a3094439647b7879a3ae43ab86650d960f34288817507aa0f6c8a745119ff203d4040805507be0f541ed919087e714442c942518e6a0eb42dd95232695007600e80312a6e09441d943cd8cca1d5c36583cd07e61e5e07a877b80aa02021f9c77b02ea0fca3bdd18b231a0f961f2919c87e7452c1f29154879b19943ab86cb0e6a3fe41f98f3b07ca3cbc1e68dce8a5318f4293cdc307590fce33287570d961cd41f9874b079b12f41a883ad22c239140a443518a7253e2149c22522c10616035802b003619943ab9007030a1c4c38a89e920ca3fe414983b121620fcc1a884d9119d0d4651b860b14610a4e39a8791221a1d2a0c2d0070ae201b409189e90aee13dc24f89ec80f715942b38cf28003244414983510002061403d83450b9603340498091011e242c32b824d06aa440c81985270a564c421a8c9d903090a4e1e681852a6e01ec00086f71f96236c4c891a5027a1fac149896f11b2255c4b18afb0316122c32a934c85270f347e5818511b646944c8813d11d21fac149807b00021bdc294865706a226e446f932d134e0e4c20692d28a530f347e5818511b646944c8813d11d21fac08f82932a6e01ec00086f713ca2984245932d0fda22dc1c9926286a309341e68fcb11b64694193807b0126024404790ff206210340c588e48527061400083cd05263f2c1a889070b96242c03d8921081a19542da87b70dee25ec4884293830a245c149834913b10a4e00081850b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37346c181b3099e06c456c4df18f6620b41e48e030b4a3a320a6ca4b029a37c42688df2a2131c6c10485fb0b8638f2880c32d06dd43de044808b222543be1a58caaa1c70824802c1632009412e5d18b0b055e2d2a802c169249208fa69ac5791a69095610282a304a93f7633485c904b6191a7ccc55f0ac22b2a735c4a7023935168fb93f894d302448fc47dd83ca0a3a3e4d1c123924a0a3d2ca870c122a023d0c06b00a254723ccc1a10b1237da3b1c5670ac62ad2278c49f09e1189e37286e30a961d243234381a59a15942b18acc824f014c1344067a35a1aa489b40199fba1f74093831d209601b492482eb05ca02e410682d70032446c9868e4524b23e6488090cf008a06d4102806707020de401c8061229e0dec8aa4109819207a40849292870304040438d4480330b941758127249202e43ee831d209601b47ee87a1044e4964a1a90cf06f20e0400c80e9210d0e063ee8fdd008a3e6487b92ce8033019c1328101010e189c7cc8287220208143b180190efe0e043cc812121de3c72313c101036a189a3d0c2e5024e1b9c37982eb1fba1f7418e904b020239b43d094f71f32440402281b501be09ac31347a18fba016487b80a8824f3f7480290870fba0b9437986e7024e3e6487191630f4205da093c1d901fe39ac02281bb01ba04843e487a506b61e3404d809d2a2a0994534855f024e478a811d02303951f768a182e505ae0bac87f87dd21f543fe0e581d30ad6511287dd24906a51f7687b87dd24920ddc3a390f9a6ca073287bc0c924920d648a147a19fea03bc04690ef00d603fc1fd914f22aa013409087a125424af4405912722ce459410f9142a1df06b406150e3818613e40a3911480f30f5c03c50d987c64552811d0231df9049e07f80df008a39b409087a50f1a026c13594f7220104967ee8265079e436478e803f21c6049c09281ad01fe0404802831d2095438e84383810f0609941e790d91e3a00fc0718072a1b33fd47cc908708c606ec02294fb0f19044637a82e50222233a862c089053a4be2241c0f9090541365918509162901e63b3804300f13e3604480851f1938367998e0d29853d2e337904d1bb63f2229dc11b1e9614ec2625009899e134480450c383ce11649298035081542f637386f10bf92fbe85e8d0b0cc62fba85ec6610cbe2f6285cc6610cbe2bea301c5770c0542ce38385770ea5346668c8362a163202442d833b0dba473a853d21f0a6541fe22b8482951715dc545507988b6106a832c80910060ce4179501590c6218440888c92029415e82b924aa09b41342ee505b98aa197c6365055a6722d0a826cb4704561792815cddb27492a2e0c5855b15154096a0a84f28c53036c31450218ac24b2a80ad4591db5400e0fc94ca8b5b43c443486fb072a11ac2838a630b5a06ec7ef4fcd83f24ff27e1cfc320f61aa48534fc38d621a9c83f4aab8aba2aaa7dccb650cb22daa7d9c62304a93eb60fc93ee9ccb39946a54f778c861bd27bac49f1bee3dce18e84ee9ebf1b9c27942f985f20d4a7a8c3f71d950ce69ae83391d9e4a2c8774f4f822a237a7a6c6e70dda1bcca384f458352153a7a0c577117d215e2bc8b7c827704ac09d803889fb13f442b4f3f8e3228c279dc1d7254d235e0f688d69e731c24982427b8cae09ea79bc0e52781002622280089e6b19949604edd80663b72799c44721853a0628e8e8091db03e44764a4f8eb6293a504c32b141123c622088f09e631c644ee4f2f850e48f23dad2a50f693c9615e94e09e3700f48cd4f118a26546a785c71929a13c2626790209e0f06bca604f05864e53123c8c6670f213c06332950e9dff0214a784efd83c649ba77bc7350dc21ba430086949deb03cc2f94ef380d6527236fc6fb0dbd3bbe24f946a9dd31994a1e4ee58cda518a770d0b528053ade22e8eb69a0f197c6834edf8cba3dda43bc65f10ed3b7600f91ca8c0715743014edb86860cea634c73718d13b662b5905498bf157c62f4eaf8aae3aba16cc2d926753b5e33592e29dab185c9574ccb8af2332a769c59b228527062a289c09da3017491f4ecf83ba5402766c26b2a053b2602d838707613b1e32087a690170f544054ec58dca4562761c66b0d224b8a760d0b322a905060a0812f1e2535de3ac8d769d7f04f44de4eb98af2526a759c66d00753aa63ad82c10cd654aa750c5792625214e2bb949a8b6f122438185090aba1c8c99888a3114222a4352885310da278483b84e10926169c02681d9024203ac3d285b69d1712642d048578aba215a6abc1f91aad3a0609d83a7098d39fe37d8d5a9cf31c249cb90570ea52256a7988950989130e1cf84c29ceb156c0c5922c9ce71c64947488f8ea2223c3594e71892e13b2734c3931fc939969c593fc9aaf48e482b94ca86e31d6c1b84d559aaa355c3408d589aab19d433b8d5491db115c4764e578ca619845de4e3d8646535c09c92489c7351ac20b80d7102716244094e33869a02642b391d30501387e38a8f830de938662e085c504c537e633195309baf1a6c3224dc981124d0a10ac2150635370692d82c69b1f0c941384d77865e0b8c373872e90bf103442f862c9ad351fc0bb4d3f85a64c6268cd23305e533de09a8180924f199c4934899859e226266ed45f1a9d33662208474999f16bc3698ee10c8d331e8098d4b117e22ac2cc881d27f9) (ReplayFast.packedGroup 6 0x24d4482866f2591025e01389ef120204d417486f127b201be03788af126a182449d4027920204d406880c7004e006c4d680ad012d26b64f789090a1201bc11489350c12277c49d45cf8b9e2404484894b0e0a244c09a806d00d605e427c85170e4622ac40e836112260d0c4d6870509f21c8c4fbd217114127c632785de93df173c4a549df8bfe266e33887c89203242406989130662240427c894b238222ac40e900311a52406069833100da01ac0bc811f08060e4c4a588e78a123a7425b45cf8662034a25ec13d02f106de2e78dbe81a712f448980d31202266c50b81b7197622a443689a111ce07e46339494934301b403589ee933727c4a13490191d6509a069c4bd284e034c51488eb8a3a04f44d044bd80da01ac4f780d3122612f4a13806d00d624044ef834b13e205dc1b18a3f023e3fc23bbc06b00da05fa25ec913284e01b4035855d0a1212f40fc89f102ee23ac08f8776897b12f4a138bb1206a1bf46339330897b14244899427133627dc5d884bd0e4622ac40e93fd1359319e0368ff31caa420a5d8c5090aba01b428b917d134215c408f8fd293ef266c489942703f223ac4f8c06d00d6145c0bf48eb80da01ac47589ef826a05da4cdc4890aba142479e88a30d4a3c6425947779e7a1ddc4f049918286266ca88435f8aca0d7a069d07101a64f24068806b0a424802069c0d106ae048c069806f13de502c4c840d380de034c09189f70eae1cb43898991aa1627c2069c69f01a6048c30389f081a7034c037871320c1260e187900e897b1c0c382898286e30d141a38a9684d31a6c323412586e2264491182d70de6319c09e8daf065a0494264806100725174134412586e2210c28e84f9027a488c37981250dce37ac37886ed065a49246338daf0e92154c2b68569097a177411780230d9e2ec45f58da12026374e5ae8b970c162e726d0c345068e29b25d8cbb10836116c12e86469ad320c40bb4371a44604f46d78229108614743738deb06e252ac1c64371827a0cb49248daf24461b9c4c886cf22e60dc406480cb27d608ca1b8c13d065a49246d792230dce37ac421851d0452144c17883711e9e05da1b8c37107191b3e37886e70dda1bcc3674991827a2642421c13d065a49244d08e9310852686035912a908704f46d792230de6131c030832d05ae1b9c6f58c67108600e41d189a1071934d6030826898e70d141a38a8c976353dc32549a180c237d41174125a4461bcc09e812509921d2437885dd24461bcc09294cf0dce37ac59c84ab964e185c5984125a4461b9c6f58b39065a04f46d78c6724461bcc37686e705ae244403089a1073e2c9c196813d1b5e319c91186f30dda1b9c16b891100c22ec44d0839f045212ac30b8c4f08d604946fa847a976304f46d78061065a244491186e705ae1bb43798c671a6a2ec44d0c039024626825d8c39324461b9c6f5839f0746313c6398bb1188e31bc2358aa30dee3f824d0c0391de601b44d0851d02f934d609e8daf18ce01846d04c73827a0cb4924856d244e07340e98e251ad1210e74094d7073e210a633c2d524451cae1d2851b0e561d143a38de0899715b426549438dc61b9428d8d668f431b0425dd2df0d85043e08784bb1da11afe2df82090bbd1a26028808087e71a9c358913a87cb0b9c040438d871a4fd484e8b94871b2e8c84d8b5c812f44640e940118412025c11f8e5f21c600446e9420387aa0f92008c053012e02040358209106203dc06583f318ce031411f8e5f0bee0b4c35f871b094a438c84a80c9234a1bd44a191bf064600442f380d91fea4a8c19481710f4247c41c6950527d61d1434485dd046e09941018dbd213634d46398dd5a3220f6c8c64203999646ac8d091930d62080a665c5771995374e02980811abe3732344c689200136f68d083db2355004604b883100a6020407b80cb07e6319c72f85f70412004411f4117861605642528116802313e438d80c500d60b4c19186bf0dea47cc00843f38412014c04b823f0102397c062806b221100468df8cbe801b0fcc008800c9a4f02140458f68871b024c37a838d0f412f968458f9d0362413a410c4570d311a268969129227244cc89b9043084a1a22101c7db104a4bcc98d8847040610fc7db47ab8e3a13cc76586eb0de61afa1cec7ab10420e7251cc6f90df6349a4ead1bf09911afe9d590c0861f0c3c26c84d122ed0c3e8bc84d3230d025e10490050412025c120411180d2113c97a4097812e01ac92c80012211025e1878111012e01fc1ff845709010c3e104830e812f082404b830f82e2388c11f409782220824029806b1b7a0c3c76590a3046e025ca2f9172812f0e2495a86bb012d0c3e0888dbd08ee0824029806b1cbe4cb411b866d1ba62f9492c830f060e02d49248941027a28e46ea86bb0d7e4e6c88485fb0e96275404786ef0aa215ba6eac66d0412025c14b946f2211374e1048e5f047e373638d8d829b7b04441ff4dbb8276131a6c1c2d3256d2b660b18e2293ab024c0a68e3c894b1cdc2524843a37e533a252c6f50633129c18c43899e7e12849364319894a00e20d9c50916f105361c68e3082230824120806b0002496488485f70e360bb42f390e300fe0fec92a83cf0412388c16f8323234a2754088831906f20e1c1c48737234e4ecc10f8d791f7e39b44218df1029a36ec6e98dd51b7a)) (q (ReplayFast.packedGroup 6 0x40ac40e935d1572062c7e68c7c957b0b3c27c870526464fbc7488d190c1215c4338814709a208c455e8d45156d300e403900719ad07d628886f7182a2a646018c0d204106de4ae8511036e2c446c58cbf192e471426681f503f22aae2848ab49183230432f8c7691831bdc3048fd3190107d6167870506c63a4468c88170c1207764048338836f2574288904f0e0a1c8c45188a1115620243ff881d283e09b4167935d28b63be417b82f303ba081415181f5036e3f3444d41b78e0a1c8c45186f715522aac63c8a1f263a06dc7d9924f1d9d09b62888c3923d22a7a0facd4b1156207445f941f08a2228c6608abb18fe43c446083610c4609b40fa8dc89883197c620504f982a2fec54c8c0f0dfe159463dcc0d143d257663d8125071a31ec4ae84f9024f04d41968daf1bea049c0c0495d871a31ec4ae8b27059e3be40a39043826a0cb46d78df5024e05da4aecc7b12ba0e32609c345263925764ae875b117e15dc60987370ad604d49d68daf21d6074c16a923a9db710643224c7ba086413c8308edb2536489c63d4edba0e23b6c27c81370996489424e86f30dde1bac372856d1f8e24644ad93f69db70b3c2b691c1114620249148edaa0e34a6c99a5061a09e4a6c9138c44a09f410c3828b27209e418464b8e1d0e464a6c2b88577114631ec63e88091fdf15ac7f78df6a0c32d3c0d685091135413e1a18b3a91370b3c8e08e1d11361f22821cc1517f6410c94d92271821410e601834312ba331c606c65f181940d60c188c310124d72815d1c7265e48e42b8900526b940462bb9098a00f4c8c4038571200b060c7f44fc999b6489c2aa8fc8a00306bc9ae4ff38316156c7a34ff1842217fa3b1c76319651a0e16786ff0f92470446088a3114222ac70e81db10121ffc40e845128b60bcc9cb80e90d05226e46088a31156114477c8809103a4d74a2d8361054a03a444d4cd7a55a335a7e9c70b107a4c4c40088c30ae20bcc17a87510462051c3388d449f93336c9558cd4822f045c55a4fb78d26035a29ac24d0a69398e731826093ab53bc4ea4535881a12440c592990a693e76471855f19793da603089a08f17062c3c54f5f86463d2a208c13d08213d2e09e9248921b1244486449b8ac2157c55941238992048c24e849b044e249e11080388a2314444938c389e8715b40e94f19853a42da789c02104b92ebe11089a08fe31fc461c8349175d3bce16e8d34822f2b0427f8ab68037006c08b410f8036043a4eac01b13a929a600d8a688f57006c3d544a58036129218cc01b063136ee00d8dba8713006c1c4412580360492768c01b1da104ee00d813a9ddf006c7a54ea7803640aa0a0c01b028138e600d8e389c7b006c71e49b9803626e24e3c01b138d281e00d8a06946f006c51b4a45803629124e7c01b139d295e00d8a569d3b006c7894e9380364fa252fc01b14bd3a3600d94da946b006c51a4a538036294a64ec01b1939136e00d84da951f006c54749678036259a467c01b119d1dce00d8772922f006c48b4e6d803651325a3c01b168d14e600d85389cab006ca6b4e0380363a9a6f9c01b1ddd37c600d943a9bd7006c9464de18036514a5f3c01b17cd34fe00d8d3e9b6b006ca1a4d99803650826c4c01b2839356e00d942898cf006c9f542b580360ad25dac01b1e852ec600d8fc8947f006c6cc4a298036362210fc01b043d1d3600d874c942f006c90d49ef803647ea459c01b116526b600d91e081af006c06b4039803600e24d0c01b237d252e00d91c2928f093c57c42b7856e2d623b4c70309fe1da21e6c3cd15520d345da493588121542494c34526bd249e1a18347155114a633085288b9b15942b18ab2836f1c0c24482cf036e17342e886de924736fc36a935e923b1c149af490988123c02482c5c1291523ae923918f274d222610d824d1111234e3048b5690ff00cc96d47f1868a0d0c5da40b181623f1402b84c88eef02c47e28059124d0b2607882c8890b04f426442ef80360c64a5480388167006c05942818a2636e2063c2af15f100ae17784148053006c09f9438804f03e443f401b804e006c197801b0eee14840139221003652cc803401b9296006c013832d0eed006e0158027018e13e419689a1284e23ac28b94b7124624a446984890e06006c01482c700d708a433789808053009c01582a9057a19ac482891d13020d34331809904360a043b487f08037009c19689a111a61bdc015801b005224d43098947057a2414117834d0cc236bc08f8d5a8057509c013832d0056252c23089a111d62b0c49185090eee145c4948703090a15e42d3402b80d6509c2028027065a509c28b8929284e26b41c984f9004e268428e8ac3124624243528869005624744ef89470af246524efc75b1b8d00ae015801b076926b6a13806b080124ee3798f5e8247048c174485d8286217437995109233050c42e86f30989244e2b08bdc921b0d1c73a4909a93e41da480c5691b69173e0c1933c861f041c18744bd8a4a106a187c5250329048e37984c881a7437c2f7917a81a3050c26540978cd21d2a013c0d30646048c013891880db0c3c8084027804e248c28e806d00d612f2037d2250de62172013c9091202173c4f78027012e01b409a82e90de61b9c03784f909fe13cc494406f8e0a1c8c06885cb00dd0346455881d1146202448990ed121a) (q (ReplayFast.packedGroup 6 0x270c1a789dd15721a3c3eb86ff023e086c338875b15d21d4446188c50fde2dfc13d86b506ed09ee36582a90ed22ddc62c827b17b52fa6304866116092f2e0af88b2975f3fa422c8aaa95a30964a558ad10002057c45989dd13f2353c1178037254604941da83ff02e21002574c60911a638245ba4ad184b2270e3ad89c2956b18242af8b6691a718245c04813893e204a459ced511a63b545aa415f956a09640af8327000222cc22b86bb1e0a319a459c15f04b252ac4594abd82f605fc0289294957711f407c836e956b09640af8327156a0d3c55c86910fae22ce4fc8d4f046e22ca55cc75b0002285c1bb4ab58e36057c12c87d705a60c846a794ed062d2aae24c85691e8a04342a74aa985821b2a54fc00101ad1cce80f868d0e6652ac5234a998aae158c5b14a8d81924efa545c6910bf5293e332868d0d8127761a7893482bf3d7c0af495d92e22eba350c73709321bd20a0c6ef028225fa2fbc9a11cd9057e0af86a1118217dc0af86a111821354459c71b000222cc2fe45f789aa08f438d85f6926b11dc23c80d6921b529c46149098aba15e437b931291fb05bca9448c18a12140c5b748bd8042089c17480571dc9057e169815f027a4e6215ac7e5056922ce2e288b28bef27740008e3c82bf057c2fb84d50e3617fc2fd823d000222ce2e18e3c8f4317143d048998ef605e23d0c6ef0b8604ec26245f78f562d4427f8b4e86170d2c544415f82be1354798800113a608f471e415f800213e43b0830b092e0b4c2fb815f1d6e15a46dc8c690fca04c474e45f7892e1c6c276430b8ec213e412c8f3100020b4c18585f702623a7447e80388bef125c1d884c68617125c4b887e50e921d1c3d0415f8bee3efc0af830b18d24d2a3f2d50d09891d863b087ab8c2e142c5b9478b8dfe15542bb8bdc8ec71d243a386c28ddb3b4426446d98d2217fa356c1ed01ad0966390950904b21c841c686a18e3a056428b8f3f250e3b2c24f85fb228227a21afc45d01ad0966390838d0d42096430986f717060d7c5bc851d027a2cdc6dc86ad0ae62e32356c51d1b722dac5c6865f12190d7e12c85030e06158430986f70e460d7c45185d11f562cda350c2590c26469454245b78af216da329c15d0f55189e3318e328c470e7c09d452d833e39aa12cd1a504b10e662bc86f7073114a62af855d19e11356338941e88270c6452943998826135441e425984b2353412c8a7f073231b41a385610dee3eac40b85291f9a329a294d2a3023e404c63884f9108634921ccca7f0ac21bdc1cc8b31068e14a48108b428a534a8c08f901318e213e44218b728a2315e470844d58d5a1a849a4421d8af2140c10e42598a22096497081250dee14b431184d515462abc2948a9089ab0b4c26a46238c1a1bdc6518be90a5231aa26ac7350e3617040e886f509321352296c6f718da329c5748bed1f9a205c6fc8d0884b3096428887210eba19a439a82d32a0e29fc85d85c103a21352288c5110a5a188c951811f16062dcc59883450cba31c2311cad118da2ba46928bed0dfe142450f85cd8cc63422296c51104b31cd400082d31a9e27e4951950714fe088438d85c104b2129426a45298cba0abca8f451194fe2dcc5a18b3103f2142473244d596622dfc3c58b8689a30b4c711832311660b8a1ccc6511725096652b932884ab128474941f58b9a1d8a0dbc46f1fc100ee1c6818719c2306462586f9036e00ec56083470ac207d41188cdb149e40ac5e58661116108c61a3948f0aee062c85888c283eb0e340c38ce11832312c0db803b1582332416781f519b615841a386f90e1608c45e585291d4222c49898cd5265e15c424f935d073232f40c18935136508c637c8cbd0cbe549c33894aa80770e340db818719c23064625875b059e1be41188cc90ada2844674803b19b6293c7ce8bca807708c4664856d142233a42d9865302860b3c37c870b0aaa523c2bb88e3118621cc5e588710cda00ec36c86ed117908c616781f519b61cdc2b58a1121d633a46f28bca83eb1be4385948f0aee122c461887310b616c42d98fd719ca242467441b7830e312c6708c8303ea2b041a186f9036e40820fac1871906312c67086f9183208c466481b7028615b46418c4b068630640fa8fc9200e16640e69035247108c637c855d036e07d61a1870b20223a84458931319b6335499785711fdd06de32f8cbc830f06dc09281f512ba061c5558b27238a158416787050dee142412a880111860bcc304875104620964661426d868e2a2a12cc6710bfd09567d5865f1965061e0fa8705036e25741c6869f1a96228c4508809238e1ffc1368b27059e38741a3941f1df20bcc2b8935d28b6051c0c384d10ac2081422881e10e0a1bdc50f8c130ca6095412c87e50b6232b444c84d502951346404834728b6091c9ae81830ce2330466b90f126da188c6668cdf093e189c27b426d9a96228c55d8a9f283e19c4a558ab518e62a342e6931c83eb06dc4ae8c15024a2a6460785650dfe2fec2968c7a83bb1c6450c41b792ba14440db81f504da13e455c82cf03ba31fc55491b30ac223020eecc03157a07e4167870506c64c8c7488d19102e182426881dc957b0b3c3828abd253616743a980a10c12230c83288c498072aec0fc8c029573144437b8c4718722a7c620902084db14446a588bf04da228c45088ab1012) (ReplayFast.packedGroup 6 0x25145ac401ba5b22c22003c14f000e000400d831f18720c8c9248007029e006c18f89d902a6004412c811f121218345ba8e0917013106337941282a7053c00d831f000e054c27c8bad074a100a5d6c1b30c1a2eb20a9c14f00360c7c003800102a630e61d28a53044a08b44d094ce8bbb17745a44a538002178450285bd05f5273e3378ea6921324245bc4259845a089416980010e3a0c6c0ae89cf0e82304a0a9c00713b2053c00d831f000230e400d89d928be1bfc1918007045a08a4169814f02a6193c12c82e50dda047c484860d1c2a2e02484ce09170517763068b4484b3188c37b883d1212230c3068a5304b22e020a9c1530bb924265bc89091705294e9b68b6e92272e645b38b8926e22dd2311c7b50c1a188a3dac55d16f10c7e18f872121550c7e30c8611173502a61a28af68037001c00d80a907420c1e00087bd13b102a600380a90b72178438d891281533104200801b800e43a4003871b029e1c84000801b0e82199c4ec83070152032c1788225045a0c8c3de8e311342409c65f8523063e0c340bf431f86464512183c007003627643a0831e81531a64856401b800e16e438d814f00023d242ee80610036032c16382f105a646943de8c7501520e1c3da80768037001c7a485b90bba053c3908307234a006a183c06100020c1c01a84a11e62294c39a8698860f01846ad83af1bc20c1c8988d6e9883001c623814f1882199c2408e2d2159311e22b90ac988311ec2dc80011e92177461cc3a10f793056716907e8ddb2cac1a28afc83eb007c1d58abb28fa00042ee86ef0dd21b8c376407b83ea184403d4a93907a54e432b8afa93334b7408f899885cf1bdc3088b0515023f845b3412f825e54420a7ca93000e0b9c0a74c138002304a173c66b00020c8c173822d044a054c85183a11ca90b9e19185df05ce054a609cbb1168e1772606c3a5268d1a3e3479018979b15742af8b5e95cf352c93488a883470e9428e8c0c82a700040d18153168d2a4e003814f0cd63f941d0937500021ef2489c011204d17de2848bcc847307e47cd417d9526198c564414f829e1c84003816502fa08e4609951b15ce1bfc39188a910da244c2fb8b3a92273c444894c138dfe13e42898723122622a459d886d0bef29d42fb8b5095cf14342818b5092271bfc3088ae717022a042bc891284730c8c11c4969a59e0a5a11cc007000225a40a98239168e08b41734239a492001c3358721029e364c11c896926b2058c3fd84672289300e57c8a75135e2d324b4c721000e053c33582390346428c2ef945f02fe20c492a86c50ce225a211cc66b0a460b4c11c4ae78c2211ac5b349df8eb60da4573941e82fb053c390800702ca300c0be812513bd3036a3e80010bba1bbc2df8dba93bf054c335832719ba1d6c0008d93197e27e49518b4702c61fec233837282fb04940be41a38de2277a0bec66b064e33743ad80011b2627e46a792a305a604a40be8b471cbe1b846e183150e960d3c2b781a30aa22a34a1289ee9807053c66e872115d304942914abb800217942ef83ab168d28660008b47119e428a4f4c10b05d1277e371817c939f26b42de8d3e92d31c8465f941e9047495441889de8feb35cc5c047bd844a38f20bec17d063517de2bc949485f716fc09d42399afa1afc926417d8d7e09020a7c721000e0594335932d26ea053c00dc0610b721c6c000801b28fa18046ad823d0bee00e44d0813b234e08e200dc0610b721c6c0009377075e364c2918cbf204e00443fd8e2f23e2006c17d817c829f1c6c0ac814f092e144c279414f82b21c84003814f0cd6364c7df940f28f627a218fc5b9000234fa183c1590e3636044e7831e829f4cb49ba80610b721c6c2f3866b05da0004183896928fa18046ad823d00221a842fb80391432162c99f939d2a261fd407e8823061a1fcc0a787bc92d34cb49ba80610e3619ac0008d932422148c65f902700221fec5294307a65a4dd4030871b0cd600041938e8d047a0044183947d2a7600e2183d375064e1c6c000932d00c23a3400885b915161d6c33583af1b2636a41838dc70fae0b044b482bb23e10c1e9ee8abb0b220c1c6344a9186920d2c54844079f8a51fc2034ab589124c5a426c56315911e9633882a90ec5188e2ae855f19e509ee28e8db90c4622ea12cc4890af22134704811f028e05da0afc0010cda28a4365400782be096437f827b000e19c45988b431722392446288a51a9608747d6850916fe29fc9138b7284b31bfc13d80070ce2057c3048b33168a0d0c3a891c70dee2ad44e188b0800f096457486c5055246940af88b304f6001c3d2871d02b2145c6018b3114fe2d0c82b8fcc8f4b001c5fd8b7f166239e45a140078e421bdc30487a516662d144e1800695d346940af88b308c209ec37f8be925362dfc38e81590a2e300c7888ae8980715c42bb84f1170d2fa639086f70c121e944e18b33168a0d1c8104ae995d22fa25fdcbfb0af22dfa5fdc57911a52fa65f48bcb17b92fa65ee8bdb8a122dca5e5c609175b14245ba4ae9956a14a2544ca8906160d1c1a68bac95a3154420e82e3157300dc011822e93bb1c8430487a503f22d124e1c6090cbe2d9a3b4c6f70c122fa45998b0517121bfc1a290108d6b1ad45bf92e120151ad630488d328f22d9a13dc125064e2b440af82590002353c9518cdd1796)))) (q (q (ReplayFast.packedGroup 6 0xcb4821812706e6145c7a746d78dae0d241a18ba48daf2fe41a28ba68c4b1bdc45891c70dfe189497e87508caf1bdc03d8611128a238c1a286d70cad081e38c8206804f1f8c01345978e76165a278c7190b12145c0ab84f08fc7157c2b08a76804f009c4cf80070fc6006ca518a95004e001c2829374952b19c4460941e933f009c00d9375265a0ea41d0832d044a000472a47a18f422ee244dd1c1115620744c587c88fe3213460347a19876263c649456587363f82013c7f10dee009c44d899914e6159434190128acb0d245364027804e1fc42b2801b133e04f45f58a950bf714740008763098a1e8437285fa933f15945f588d99526404c988867109f223042b88e7285cf04f4a5a40278fe2001c1a98a892526006c013813d0a3a36e417392971cf9009e94993510552006c37f80270cae236446090131a9622ac40e83611cae267a54ac67115271bdc37f8e8491b3000446c9498804f000435d80270bfd195e003872100f6184432b904d26bd1fc619687f091374c9454a47f1824a25a4003889b00021fc492c86d9142e04244a38a931b4229c2549c89b133224765f5891c9333001c537489b824a226c1a6834715e9226e5f5889b12d30cb43ad83769137226c3828007065a1fc492c80010db2285c084935f128f13e446087191d96180244dc125113525160038b0c913701ec3088823069a05b400386f71136341c4d7824d17f9226e10d8bc8909b14248094823800e2c4a3f8c007178511ce003941708e51dbe38c90268c23001c5794407a5661b3c1ff8c7507690e6600084971d023cfc18fc6cf02aa3a4a173c76f080d05b60038b1480f7001c58f401b80360c7c00d87210732006c03d8a7505ce2be41a68b4d0ace2d64571816d13320b9c57c86f70e7a204459d8fd9164d05b603d8b5900360b9c0b686f715f219ac196898104362514601407b80360b9c03d872107310b9e00088b30452376c87292190de216f46d8805f025200e203dc611003601ec540856716cd01ee03d86110036001c17381250b5b2c145b38b1d168a198c71f407b8c22006c2d6807b109a2b4a3b0c6630caa2fc21f7cd0d07de307a2d6c61100364dbc5828a8116ce1d8433185ac8ec32c141a68a808a5b00d472a44ab8ce23df21f7cbd31916226c62843e997322c745828b3311362d12173c3ef07d20b9a24dc6f70e462a4c45143cd82aa3b2a1ccc16511650b764b4829482db006c45941178aba4d7a00dc0070e4212ac00d90e90075006e2558117000e1c840008acb0076208c3b0801b0ada050c48c8bc128ba13e45f382dd135a26640b6852d0e0a0e643f8935e803712ac24d84ab15961d8437b8823079a2664458932f1676006c4a391bb18912f1611289a0978300046cc937e923315b40a1945d1232131424e89ac959712ac0038721159605945718761079a2c4439081650dee126c76b88b10ce24fea571cae3178219545e34ae38cae198c65c4acb8956061e0038721030d1a0e45891c724721674655450b8a162b2c2ac8ae28a17159c2ad8d00895712ac874850d0a1618645ea800716422dac5848b370abe2f121efc3df1e45142e28590e909571d842f3861718d24154255850d0d05000e001906c9427284c86c8f1c977703cc967499b827626f2285c50d0a161c84996839302ca001c37b8bbb13363b5a5f9c23f0bfd2eee5798a6f17e62c4a285c50d0c2e142c634499f9776329464d8c3d26da4e544c74929869a2eea3b0c125022d142e8e0921d133d045e3b090e90a162d3c28581170c322de2285c50b000e24a4588870516b22be459385090aba0d14a994bc9800e312a494c007022e142c60b87051792208c284855d12523122545c5091245142e30c811716122cdc1a2850b0ac62daa285c117000e18643b08b210e0a2a2c285935e978b1c144944bc38d9e0b8a545c64f237a3d22411c82319ce195c5e44999800e2c42411c6510cba2f1a08bc1170ec2001c39087e3197e31623f1d375044a4cb400085b90e321b3c54583532a261bd425188ce8acb0d341a58af68a0b49642ff41178ec24dd4996866b000e1bdc3ad89990a0a045c60788231786331462187a7059e093447187d50fc514168748760822f26643b093750e42059400386f7044a08fc62c84ff18e6045c28285ff18222f1462285650ce2195ca934c73800e1d849ba8225047e4cb403080011e1631b61968e5498b3001c3b089dfa6ea089411f84d50bfd14d6167853493331d8487489990ec24dd499680070f4e1d6c37b8823162a2ddc57e8b2b049a0b3c3ea88e30aa623ea4ccc50b0eb61d849ba932d072619ac0038225047e409c37386e10e96154c2ff89df065a266417249df8eb61aec1ba89df06ed311e59a8a8304622e2a4cfcb031726263c255489b849a267a3d5caa311362aba3b0c7610e420e3462385e718b21eaa635c7210c2e00ea634c007163531663368df5057a1d6c4ef8374988f1c8400381870dee185c6238b7317262c0c59882cf11c6158c5b24c4b8d9e4dea3d5d055000e1c840c387ab0956311c341c3430d05311e0038b110c2e2c6a5dec17306e52e7e02c805d03a524261a4834315e9094e6468afb0caa2ef20a7c14f0c1a094c5cf414f829e354c32a8d0e8733157c2aa8cb50c32340212cc5610731054e2af930f1e71053e328865b1a19006e00d861915f2) (ReplayFast.packedGroup 6 0x756013801b08f219b400381d50d764e6c0f788bd015624fc2ff41ef8de61b9c7ff90bc83ab11e433682dd04223d3445e80ab05360884a3785fe83371474262851d098604ea03dc98100f5049e01386570036049c5e6802707d22604308830b068601ec0afc9c316ca19545c9412782be001c09386910a0a10b49de412782be009c09387d703de08843368001033628a49c681d5026a25bc26a86c08337009c093801b21d219b436586c50e7e101a093c02721d2057c00d8007024e009c0af800703de08840cd86bb17e5066e00d84790002035c0af802703de0884003835303aa098c0cd41d5800e08fc27c88c1128e1c640f5894b09d9066e003815f03361b3c4a0419b800e009c110823f03aa089c00d815f00020b8476c825f19ea08740a8819b0712162a10ec461000e000474e803912961bfc1c8925507ee2f7479490f72242436c45a917683df001c36793bc8337066c0a881ee82bf006c10e8479004e0afc06580c902be1cfc362869d07d2101e26a84f9000e230438c8406843b009c00d821d07d300042d6421d800e009c27785f71302009c00d84ef000e17dc23b87d70c221bfc39188ab103a087415493970615087623b866d0dfe1c8c45091c70d961b143a3867108b608743e483e9066a11ca2fbc66d0db208fc3f5893e89df009c00d80010b5a13bc2fb929b07d117de27780270cae230400380270cda17dc154941f0ce217fc10882dc8bef4a6c2fb86d7967e2ab435ac34b14e1195e1968df48bef230445f86ff0e4622ac40e83610af22cfa277c0270036000427785ad9dde08a431284f182520ba2277c01b004e001c27782071302352c455881d0c220c2c7328fcd068627743d58998840f145c33680010e3213c410380d689e31b3c377894b0c02088410882e905c623f414c44ef8cda52ac34e875b0a2e2a7c27882070ade1bac3a543ef8dee18445f4902114fd0fa64698b7e83eb11e45544137859e3eba097c5091a2d01ee003935f0daa1c143808c2310464c5c6174027803601ec09b80270cd600042b694b1074a07d4377812f168d009e09b807b0cd6006c0008135179a189490982e9044a304c01385f71182128c0aa83e90a121bb21f4c8c109f24c442b884ee804f01ec09b801b000218940038027275a2f3437f87231142471c3ff83e90dae16b43a886810bda52b459a43e9800e009c37f807b0002006c09b86250e4622848e392130cd604d41748225182600d476e93ad179a0fa4809846107de1e2c3a886811715189637882d505ae05b65d890a2826f01ec0b6862509f215b400d81370b4207344a280c928ed189603d816d004e189400383530036489c28e8e8b0b162fec8c3462580f605b4003801b0002238c43d459782864f6a24dc48b1b650c2e5988609166505b6013807b0036001c09389810c2224240b68597123905b60b6855d0cad0bee8da840282fb2a444948aae80f705f4013801b093613e417d81250c220c2c0928611027a2fac3f184f900361bdc00088970d6a1a0c43784971b4a3a041c9839f00f6086c6c44611968614b63048b4480f7001c03d8ded16350bee000866b296251f417d89aa893705f400d849b29620e9437794ce893705f4013849b0dfe1c8c45091c700361844a0f88bf291e1da42b88bfb0ad2143c7ba449b8fc61bfc809852d09362da43318b068a5b29dc32a8a8287df1d841f7417d8a5a2a2400386f702fa225456185f70e7a189440887f10a121e8244ac00702fa14b40138981118213e454486ff0dee2b0c2fb883d2626230c2b8875111362254390904d12261a04623489ba36a49ac8514895893e3dccaa1417d8a5a2a240be8ac307d3009c003901304a6226c1f4417d8a5a009c2308ac315121bfc391901315ce228412991c703f205f4724868115050fa637b83e9163e399c579452d912a009c00d8001130219ac196852c93032f2c5ed489580362254196866b000214b64c0822d044a14b460948959586009c3ad86ff003622543a4856f117e507c5fd86710d820cb428b849f0002118423c847701821ceca4d857115a235b4a644895804e2b0c5f586ff00361c8c80988a10c22471c45f941f291e15c45fd87690a2e3dd23b4c76914391cee3ee81e50bf737a41724027800e009c39d92270ada17ec27c81431e862514a3f80c9112a05e24a2c4cb1cde3d0a2fdc73b004e15b400d814327b61bfc4a287231156207445091c70ea22b2c338890906c20aa42fd499f82862644172898b874e0e7c6da487b8ada4d1c09b8e6f03a51cee39d937500364cb41d0802710f6000467a8edd13591cee39d887b0aa6009c003800111821c643678cf50e6e127c37a85c30b8a297c7018b9f05d11cee013887b0e76267c4c58cf5152a352c45f88ab103a2b2c2cc8362952b1cdc0038719093e1b3c37a85c3117e4aec2b8942c931721ec4cf873b152a507c6a588ab103a262c565d29b167d2a5600384d5260e4ad24efc10906e607b427b413f85c60bac09f8db4805300a417448d9805236d4172487b928a277c2fb872111b22424592834510f5277e4a28a95000e277a54acbeb0cae1c149af80a9921202a459241e983da07a427a4945804e006c003800111c6267c761932d26ea2a7c1d08e6f044a26b4014941a8c2318441a28944933f001c01381270035238e06480cb06b23272093c75b275a)) (q (ReplayFast.packedGroup 6 0x234c45a84ab0d2a1d64196873b26563aec373937b05ca05c41bb8483261a2f945098ce322bd234e2558759065a234c373937b05ca05c45de83770e764cac241930d17ca284c2bc8cd291a71d64196872c917b42141e88f1689571d6419684ab116b2ef417286e70e590ef654d8abf15ba2bbc5528ad5059e12242da86fb0779226e8ad85ef21a91c463888ea09087210c66884fb1989210e8f591b0858f0b1c28f8842858f48843ac832d23ea3aec37382e5023e05c41bb889b117a22d403582c701f2284a45eccd11c12331245ac32d1eda28821ebcf1f07ae455a459c4891c2a39fa44dcd371c1234a244ac3771b820dca411c49910460e1c2a745cf8b9e0732448c50927c12226048808d053121ee7fa8ef08bf70a3c2fd476184521d8241cc8391452548406b42bf827a0afa437c50319d9217e1148f93207e0b8c1d083a91b690e661108a06857f0e647c98229057e36c4a2e83ab1b69208e24c8f591fd11fc611483a5057d1da63d587688fd7091ca2d47b59b6a0b8a0e8c5b903a11eae4c88fc70746095a3d0c3a31b691da688e81431a6a26423b0cf930cde177c37892131be11c167c989b71ddd0afe7ed82bf134e1bc44b847019166374a376c0db1d990016071800483df07bc328cfc70ca11bae7e3899e8db33f1c48c427b884e09ea369c0351db9188e0438d268bef1bdc51c45dd86123d3a2d6ca230c8d165e03192c28a5f018c71a45298ace26ca1e5c44f0795142e22e80b48a0b127c71c401787c6005a263c65510bd130e1ee8a588897127c524440b8ab214ba1f9c2d30895087610e943087d3102c77043b58ac6341a1cccf9313710afe7c98a4484af2f9c09f421d8a1a50da0f7cfc71b31045e555841d01aa37a45d740a998ea017c1da401b83de02a400d8027865a01aa00dc01b03de02a408b8027057e05066d08a71069a2bd2054c1ef022e009c00d80a90cde000487482290bba17941a583a90282130a054c0a9022d019e1f9806683df009c3909509000e07bc10e814f03de045c0138b4906862cda10ec117004e2a141a38b3683df184c08b800703de053c5a18343166107be3098a7f068e2cc20dfc1bf15460d2c61e41bf86860d1c55741178732006c01381170c1a087412b81ef000e1bdc58a8b1d163e157487481bf113a2bcc36782bf0f3a2c34587888927790e6610e81a3003508760f781170c2631a20f7c1ef0e0a045c30980271a9a0874263935e843b08740f78399022e184c1f44399804e006c00387211d7e1d0c1cc950889ab15b42cb44c78abe2d9210ec1ef022e08740f78117098e184c29444c783de1c1426a41ef8a16006c0f794a10e9223441d2937f022e095c00085ad0ca208944d084c709f21f8c282450b979a001c0f786cf022e095c38286f7107a228c0df813505d2089439188c109df08fc3b741ef803607bc0d1c1a30a3a04f43a48d9a83df045c01382570e0a13ba0a0cddb136e2ec45224117804e0fbc0a081ef004e35343828117244e2e0ca3c8b6a822f06cc08b8b78829f1b3c9d6414183de1c14013801b000e00040a7850b0bee1ed43678141277a347492c876e8bef009c277450b8a3a2462277c623175a4d7a15fc135065a4eb46d7806b05aa0b5c1168c130e8a1d241bb935b03a507be382802700361bdc2fb81ef09de0b9c2858d4d107a228c0038723057e3afc3a1839883df07bc2fbc5f7037e1bdc0a780270986158441e88a30e0a2eb439146bf8ae249e2328c14310ba54441168bc4895707b41ac4141829e43a49af8027000e1bdc3698705028230d45d48bff09564e0a145c28b1c4117de013801b074a294c112822d000226847cc8007098e143c0a084f9029e4d7a263c3a5098e359c2de813a829f009c0a790e917a9124624885811ce910b60bf812711bd06fe013801b000e1bdc0008ac3085a43a45ea85ad037e1b3c2fb871927061dbc338823f0066089435f8c4b26fe1d041c98bb505c60ba4243811f02de52642308897107a213c44884b50d662bf41578b3c8bef009c21688c121d22f5456185058dee225c00388a51e7a470458b41bf803610b487485ad004e2f5456180070dee000428287190ede1b3c11f8033044a1afc625937f0e820e4c5da82e9090e127c08f873d112e1f1442784b518b62b5464a81bf1a4116b611689fa8a0b001c01381411a3a10b48748bd515864d7a216cac3000e13bc3098b9316e62c6c284842c89df2b0c01383ef0e0a06cc26ad35f004e3532261ca850c1a2a02103c49f040d11ce2398a770ab229f2239c5670ab62d8a216c7052a65095e3288256880f0d1c7f943ef800e2c821f4c50316fd0afe2818b82843b184c5ed42078a2e49e20f7c0272a0d057e3818705184d050638187051851049e0c0810b02fd009e00d8001004e049c0a081238ada050c09183a7073e08746c44141824e049400d802702820fa4308815f06160d0c1f7419b874a48620a0c127004e006c0008407044e08844d085a1000e009c0a087d70036049c0f7869103360d4c33686b921760afc28e82070b1642420cdc127004e006c0a08407044e000411089a10cda1b2c3a3819a880f001c36781d483df19b4003800127361b043a381ef12e2075410ec2211342066a0eac13d05d105060938027003600040ea856d0282050c091897f074e0e7c37286eb0de612746c4895b0c01) (q (ReplayFast.packedGroup 6 0x54d414a4025804a25ca35ec4710e6517ee28f84c50e8e1cba2a8c54b0aa21d2495d9315083917361a683491561120e32d86591a150bf637782fd13410f7633288fc86e3460c79483dd22ed0cd620c8aaa863727cc51584fb14810a2e2e388fd24061a6a12bc417066903061cd852880d701ac32e865b0cb22f42035c06b0b9a2fb2035c65f0cc22f5a00cc32d003201ac0608d4f0022274a060c0190182014c48c40c1923a006606091a50031030600c832d018237d412b82292821095e0359221024a11ec35e413f827e088411388d88183006419680c106de0ddc3a3813521f1030646d8019065a030412b8023026a50440bb828b204503060608019065a01ac09a817706de055c1ac40c180324eb418d80c11572236c00c832d0eb60b7c6da805906e24cac1b943718eb6285c4b68372818300649d6831b01820b7c77986e706e10ef61a2878125fd0dc61968ebb10850c6e82e801885833fe401d4019865a0aec00c41d18e6e1cd4a3641ab98ca1fe2098c37114ca2a9a060d3530905006600c8d4f00d6517c035801905a627e49518d4f27a6274c0948209000200e200cc06b2442006406081aa80330cb40e88019018201ac09885b91896017416f822504523a0c12a4131824a00ec1d680c108f6251200cc0c108f60cb409882c1003242aa160c32d0262074636782e48263030409881ab865a11ec50990aa82630cb4035812902722f0c16f81310122031446d939105b904c638c8e9d04aa0824300401987660062084c9ad28fa1d24a2e40c180d648843ad832d00d625a415e82c10182353c95189f905a61c7408481b902621c746a794df19ba271c18d4131805e08bc99683f282131c7416984971fd604c48ff83bd045e033c33581d10b7611f4a4940c18eb60cb41b9932b12d20af446d82c1065a035c08480c11ad20baa060c96905820af446d80d7024a17ec3ad832d00d603040f681e50356550c2b788fb0d7b1fec01d41ab865a01ac3ad82bd11b60b0406b8f8313be1b9c171805d0dc607b40f28129121206ac99390a315a106ae00181aa8bf725a4160832d00d64f7435e847d284a114c092856f0bf6550a41acdb104521bc487247fda92e0ba235ec6bd08f51fe639a85c104ab48ac12a8038876711ac2388b6a80d70ecc19687f900d62ba409a832d07664a8c17582e510620b5c1b788df02f50ece03587fd0eb20eca3fecae90ffa01aa34cc699075a20d46c2814300de3da426247fd865a33da399cceb08de32f234cc56d07590ece09a83b280d7049403546918d1a3fc480f45f9a67e01dc952925b259d0f5e3468904805700ac3fe430d92263bc2163d0f507ad09a613485ed0bde456a134d0cb0bd64352035c06b04d21d6c196869884d301ac163832d1252252c1968eed00a60bc43a380c501ee2a342918cbf071a089472a803505de09a46de8d310c3234ca0d5d451007501ae03582c703564dec18691610dce1ccc38041ab80d61a440948139065a1d6c16386651bea0ddc1b982c1117a17e435d8e450356024c48484db0f22000c1a7803a835706ac0a485c9045d17e647e80911fda02cc2fc48bd80d61d6c196837705821a440948139023e0b1c75d86e312b61aec72281ab1212000c45e495b8cca1b049dd864480d701ac163895b22c20e324adc06b0619244e86583dd219d10b64b1864684d3332c8b4406b865a256c13482c70e6a0604093817f05be244c1bb842d06de1d14188838d2a6e01ac6c983bc922709a41638e4512260e324adc2690a45244e2dd86671b86052247ec6470c92024c0594843800600ea134c2c7065e3aec7b683290dc61d641978e05108622549958e450cd209a2471c65d143d210e197875906ed0c3619793c71d750b1e163832d061a24a4196875b1dd90c36163830d065a0b8c6a786f127b21b9c75886cf0e011fee1d68002861b0b1c18686918eb60ece19688e306e50c3616f812900ba047c19682c70eb637d4a828373076631840bf8913061a32fc1888c610ff61c041128a18861b0b0418688430bfe1a446b68ff911f9210e35d85fe8767047c29183b311791fd63fa8b7487670b1c3ad832d1eda0ca41b98df500ba0d64995869d27ba000c97283b28d333bb449443bd80ba47fc37a8ed10b7a08ba137d0a91efe09bc85b42c7858e252c1de88430a460cb4494894b10620bc400d80cb01ee356434c806692970cb43fc42c7858e0ef423d8ff916b1251e00d8ba0858f0b1c29143b3a7c60eca163c3bd058d12461a38490928b0cb445a431b865a4a8c16994ed02ce0c6a216c32d2202148c21643bd80360ef2489c42d12260dba49fc2830f4d24a6138891d85d6014448cc081019203d41ac9100922705fc084920092131dcc1c3822507651fe63ac8eed0ff123f64f38e0913d5238e17285dd02ed22f661b8b508ff335dc0b882ea8fe71fe43f483d10fe522d676088bd21ce3c7239dcb6d081a2e3a1ebc3d722a10ef619683bd197e148c39d88b519aa19d42bc916b22d2234ea46845d0b2522d639d8523197e19d48b58c1508e2458a39dc523197e33ac69d857922d22a348f79163095711ac68a43bd865a47d43ac8893065a3db434a873b09f20cb42558fc1077912ae34a873b09f21d6419684ab26560ef445a867522da459c2388579156d22d62418376877b2b742bc83bc8e770cb47b68759065a) (ReplayFast.packedGroup 6 0x15a46dc88bb08961f9409589691bd5208e10a81450d6a2d0a02bc05728c50b661cd84b484f7126416c827a8d6b208c35a8215104629cc1a38b24920b091c8dc48238036208c309860911fb2dac5b381dd25362d82411c65f0c26182410a801b11b2051442f882291b3159c421485f90861bdc0fc90ee90872a1454081dd28f229ea411c01b100f18445a481dd28f22cfa3d0c6ef0a951e062b589048ef315a4411439980420e623bbc2d30d9d1cae4a1872a84b31c2412c414fa34a053a2b2c6fb0ac91a869b394f686730d0c66342ef86720bba347c7091d71063e0eb818e842b08540a287211a9e0cb46258df52a11178ea8c92f10f1515368e387390cb6416c618902b1862523c6a042159a9e085225cc0f709710ce604780930a99085646d87211b5e04d4035415d82ba085202bc057067114d62dd86670c961a3ca5e436980ee0da415d44f18b26500422e86c6895305640bd44a58cde0a6a242c3871afd10e62b3843887df07e463b43d782aa1c7a1bbcafd0cc62d7a19dcfb711f90ce6131872e85eb0cb442f40298de216f42df8028822f3f6c5a340b38e4201aa054d537003501ae03581450152050408b801b02e60b5c304861305ea02cc58e81dd07dd02ce37b873d10221de437f80b31d090bd600d830b03ba2cda16bc6f70e7a20443bc86ff16622c6c53f80b32a4d045e0928ac2815302a42a98ebf158502a637f801b15121bdc26681731d0a1cf433887791022045c05440b3899a02ca08bc6ff15121bdc0598b0f204229ba059c2cf05e60bd42f6833881531e04185406b80d602cc0548131070226aa054c125016601ac05482cd26422fbc9f88131022e1be46198c6f1952201c4db9006822f1cf49898a17102215c46999005067502ce05482d705aa1bc4059801917621782059c06b06ee0e0405486f113e202cc31283530de20e04059866b0bc63f141eb937527e204c439e88b71d0a20444288117108623644b6891c822f0b5408b43d78df625fc6ca411782623a14338811681670d4c09882c5209602cc72891e30eee2464658437781521bc437987a10bc61d24242406b80d60ddc6d780a905aa27ac0a286f10d9e006ca84875b1dd2284420c856e86ef02a40a2806b0d9e05cc5448ac300f505ce85c8b030cc62d92035c14501521b9c00d817300761c04035861706ed01ae32783d700d505ce37989dc828b458400d40b3858a412c4b18e5123c63e445df80b3191d02a627880a903aa05cc9bd814506a60e04098937522c20b1482589631ca21cf440891e311b105ce0ea82e901522b0c9bd801b023e458400d86910dee2a240358897109e1bfc9af86f71a3a2784309824f1685045e12e94bc8167026455840a985d21c7c25480b3022e02a20a2c381151226aa054c2e30e3e1cdc054817302de100c3804117a6f61c7c25482e906a6458400d853528ce04e425240b38e6e051435080b3022d14d616286952096355489244a992b60ba438f81d52a1204e429a8735016612a24adc2e90e3e04f44ad8535803614d24adc73512b512a637a84a910fe3fec7744a2f81924ed22d6c25b0b59256e33385bb12b512965a384a4944719a40d5438f8e8e0e3a510c0d50839287e2898da4943b2a1c5b68099161528661a5902093d704a409c803893c32bfc4f08afc90bb15ac0cf897886ef2cc45818b6516fe0d14a3c4059815a39bc02c4373a75a04d41968daf05ae0ddc1b9826721fd20e6336883880b3016442e409fa58e027a4e3c9c713d62e5250bc649187e4084553440f89f2103a4f9c65b0cb2322235ac3430d6927ae32d8fb8900f2bac6198d43024a062c4038ca8935726cc4d549e7857a19b400c82291d5231042f985e493bf090c8b9944093bb262ca67480783f2201a4e3c65f1f71270e5f0809919f926e6112816c93232644584866316d526de57581f9195114d60988535161526ce4608b8509f62dea4d5cb97170a2db455a8b7a934f03e423e416d968e05b22adc4fb19f914d65c78a870ab62e3c5d08a87170a2c8c59c853516d9267e1d294ce8c6f0ffc20184530c6d26663c8801a92c7258c5ec865b17ed264632e865b15f5237e0e988df039919263248ab1068e30fa4adc95b0bc5263e37c8d5c92db25b49c38d3918562f847ec8c6287230e4401c4117822e3fec555497f97be33e404c8ad692db30946958bdf1fb231724b4c25b0e5d19261a58343154d171e32386490b8e106a4b1c6630cba3452073c04101cd256e63a913487230c641c8494ba73e51ec2a548fd91fa02440598edb00710cd62138db9066a04ea4a2c45d1bad237e02d88de9253197c39e47818b824ad22e6c5cd0f022efa48ecce90d0233923c0c5cd0f01246600d8caf1816236433a870b2221244e2b58e3692130d0c41e873d102e204496448d9803632bc6058bbf131e30fa45ec8d911790f561ea8f2107c645ba1eac3ed07aa3c8a145c5c905151e861d587a089930bf4264428b81660a2c04888fc9087210c62b4905945e0c642a548df83a602b4064925091b30d141a48c3e917b2ecc1a18bbe9087323c6108bd91fb2344a3fdd17b07c63cb23fcc6e712811cce2f685eb21ad18fe39b90468c6f03dc240448389061ccc6a844ad913a298c6df887509590a2e34a863f0c6e0a2a3c0c34b152d080e8c582031ba90e4620c83908e67196432f8d148e5f))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc31e85df2146151c433871f1b863a6c2898f748297054408586c50cd649d422d841d0d1a371c3ab87370c7a177c851854710ce1c7c2668e9b1df6187c04983cf044603f47f381a10226136c06c822925de01fc28b822b0526052c79590dd1f4e0634883414b82960782149cffd1e1a15d447441e19d5a3d5c0f088e88297052c2cd900c829701940f0814b11d232b47938f030886037a115cfa52242403c8c19105230e021414e81e11055088e33589ad0bbd045e11582230071042e3359275022e391439b810b0a7e2a74a5e841d0e961d6c1149350822f19ac04993d90bca0a4c1d581168527054433593d90c7a1b043ad927522c210742df86f10bca042c2a38e9b0ffa458406585e50752348c2f9946326a1042e33582930bbe042c149c66b24ea1bbc2dd9389071e1542085c15105261ae4335927508b6107452790bb1b861cdc54e853d214601840498303006628d4312810b060b27aca40410b82160b94182833107ad0c0e04989ac852719ac93a90a31c8a054404986c1052652f43a3875b019611643bc854b1b86129c4e782c2852710742dd87c682a319ac42a8791070e024c0a882931c790ad62ad8cf8852719ac149885482a3024c229866b10aa16ec8b0879120320e1c0308151146e28d20a8c2b50cd621543c891610db649641128ee307ee114c80c80930ee60c0c49a815109ea520438f82e118c10c0e0d08934856b19ac42a879122c2114c80c86db0b761cd4293847d09323fa407b8867056a08243b9810d022649641818176856b19ac42a84530f2240642dd85270e6a15a415a86e529790ad615a866b10aa1e44049838724e238f215ac66b10aa1e4422987350b76458480c852709321b6c7f488671dc615a4435871f0a3e089415a486b8cd621548b082250cd621542dd879108a6406429383870ad2024c4cd48678dea47fc08c877290ab4aec8da8d108db71e441a887350db61b9635b88fa8db745842dd866b0c8e08a472146bfa14616f42dd92bb08011ad6034808b088e4be2265c6a90bda2e6a24ec56d1b724744265849d11bd1a4623b87e289bf1b6c4828cce87871bec5d541499c8605221cec66d057a0a5c7928bbb1e1d0c0624487070aba15e427d8f390d6a4fcc46188c511921a9442a886d1bba137c2d4804d06020f0c1ce44e18df64c0214fc35300ed037e06f90c481cb13845ae801b000e0a7c34880e489c3138453a86bf18c2039235fc56109f214647098b5089c313845a7851f278a1b9439844e189c2422439887150d7d13862ae84f90a322d442bc8709091216a4434886b10ce1a9442a91c70966138426f8f39023e051c2f5886f16ae25bc50640e581ca2d6a14fcb5716ba001c00d870122c245cc83785ef210503965a6847b08de421a00bc0e5053e005a226c3d119b1061695e92a109b211340c2912691fb010c03a818901c641ca46cc5171c4921be290919680db402403643d99e460f64793485f9ff6106a421c4570d35208e865844d21a500960128a6a9033492402e822502ba34fa329cb7b173a2c2ca258ba085b70b6c5d842a388b21642102c205054637221ffc3a527d9057637786e90b7a1c746ad815d00710b6e120871d05b508f63b7823d07fe4acc3298bb089fb13f44644807803227e42d68cdc900719a420c841105dd1f96543834716711f8e33284db0d811ce6465936c8daf148400c46bf89f6141c5a846bd8af24ac2256c6f909590b6e16d94868caf1be432c86568d6b243479c46578e1a19dc2bc938e89571af42558cea8c23142443745ad82b23cfc1c4823d1d89104e39b84128b43096c17745658cd24d1c74585a1074e1bbc2d689a0812f1cd404b414d8e6a0534780427b8e6e09ea2a6d5250c961a4ca0a44b78d221c02225c5c11f6e4ad2208c9450c890cd605983350eb60dca19ac0b30e42172c0a7950886170e6c95f84b685df15ac7f382ee85af062c75741bf971a08c459b40b38b9602cc309860911fa006a097ce450d8502ce32f86130c1206fc03582d7044e088400d80b3025e1ddc511929b0dad0b5e54480b2837f01ac0df8221044e0494390801b0e6a184c00082d71a96228c35286572a122de42e08777130e09545c142d780361c844c089b30eee288a0dfc1410032049400d865f0c261824421806b15721f8c3ef86130036197c390901309f226044d981dd07fe2c245bc84610ac904be308834b150102ce00d880711b2217a035c1450d6a2d9400386b5028a06fc97080b300d61bdc809883d09f204bc45188c3027a0cd491c8db91a5906fe10a81450d6a06fa059c9d90165057e20482470c9502ce03582d70166051435a815f0e720c2c208872309f204bc56d813d123236e440a8d2d241910463278739114622ac404881d12321f9219accbb184d0c2e94d8c2685af08540a286b500d64a6c64d406b803601ac4ec86b5028a4b8410a81450d6a06fc16b406b8d7e10440a286b510461ce435f806b14fe246440a91c71032200c452881710121bfc225854d1a961d4427c86711fba0cd4348830b26ba52b40c585ed1a791afe39c88230d6a051453f89191032205445291c71a961bfc35f89810ea21bbc9c2491983f20d8a35fc819102a22948e38d4b249613e435f898081670004059406b8e423f3c035444b8d6a05145fe826d089630b23f2d2c91545112e3348513092e) (ReplayFast.packedGroup 6 0x15148668e0d099a2a32093c0df219e10c4837818f0202049a023c19720de03d485f835d1efe021406f90cf21961104034846301b2032c02a83fb008e10a4866838729f2242c1d78525205212fc0eb8fd11e0e06d43dd90d5034e114478c4047832e03d485f835d1efe037c86790cb08820bec06c81fd2152011c3c988490d6211d20fec19708c638a40fe8a8c8333211498d819883fb0fec02a84e509c631d437a85d90761065e1ae90cb08c641bc07dcf7f1de200f406f90cf07b6054c07d878d0f721f2c41982a901be433c06c8e270b46425429283c7085210cc8668545205206c40eb81fd2a3e065a1e3c0d90192385c04e8f33078d0d7606f90cf08c6432c0778ef120de054c06580b5218d054e26684e7000a3fda062c0ef1de2010c865837b072641bc07890bf01be433c17d80d9019603240628e27080210f43588b5b09861e1c3628c67109219c459d844d06ba10bc0a9423f888a08fa231c0df219e434c2cf906e88a310c477d83872191113e292901887b70bec25340e79de2039c85443c79fa20aac86642fb81be433c1ed90ca85674edc0ec827782d63fda0ccce17024f05c47e840df81e603dc7bf8ef10c5203dc06f810f9de20f8c86540df821e4354079906f01be076c0eb81d921a6431c8148ff715420c7206fc199021e435407b80f31efe41bc07c90bf01b2037c13b8126855706b40d89029021a453213bc77f26364c7c778806308060bec2c78641216e4314376882303621514814412781f242fc0798f7f01ee3bc408790d50efe4c6c06f827703324c7c031906f01b2049c15590b7218a1bb441181ad0362390481442ab821e43540658641264e46d48cc88bb21922984337926084ef1edc023826504d642a476390b681bf4334865819921a21df4950931f021e435407b8ef100c603cc7bf80f9217e032422394c329ea037c26684cf0bce42dc869901b092a18e435b84f084eb16748694199821e435407b8ef120de03cc7bf80f9217e118406c84f904ea09dc0cc8fd084ef1e0c3e6877f26361df40318e27037627f42318e172a2a07f437690a904ca09dc2af82ab216e3b1c629891b219909d60ed81d921a6431c7fb84e711ad0666865877d257a043c86a80f71de2018c0798f7f01f242fc0cc8447104643340f884cd09ce3fdc7678e9b205107c646b90c683331df4950931f01be431c85b8199099a235c869818502ce3fda0ccc3c729860de477d90cc821f03dc77880f31efe00f406c810f1f6a01d4865844f03e2434c07c90bf054203dc778806301e63dfc042906f01b21df40cc87b103ae40a20f8d06f03b603cc7bf80f71de2114407c90bf021e43240318fd5263e10f20ccc77f26361df408790c901f242fc15080f71de2018c0798f7f007a021483780d903321ec486381d91fee044c0f8842b219a151477e41f1813a06b47264199889e432a087c0f9217e0a8407b8ef100c603cc7bf803d010a41bc06c8e292196113c2cb90d107c223dc3be877f0f0a4a843d8931b25a2431c0ed81d703b2434c8148ff7021e42a40cc827503e20aca087c0f70302044c062810f099a13ac27483c706f23b42087c11301ee032406291530bba0c444678c75041e47fc087854310fd165e865844f01f242fc15080f71de203cc7bf803d010a036435c859720de076c54690d28d7341bc35c81db03b2434c2738ff68d73432c22780f9217e0a8407b8ef101e63dfc01e808501b2165a343c6f90cb222c231ec2c50662445a312c75714191816387867720b117ee1978f6c8b4319a414d87d3014e16822bac22921c914d629a87908ab73944a8f441d8c8e10722a8c0190e0a279a29fc7eb29790ffe1ff81648a7b4d5431345399c86407a293c9c720250cce1999344895331947db43d9879e0064169838f86a60dc61b8838f07b1129e98f8f1a80db01b44c144438af24aa479c41b5836a04040438069089e0a840d387bb097a06521f8c4550d590f5e0448d8c871f0fc41f0917486073af45504297843e0234550423f8d4e11d20e8c5250b1500c672193d88047008c0e88031047e1cdc39a8023006a00dc6f5825f0fe508fe16180768063008c0e8803700622d6c37486e10e6a08fc77b88270bfa338a018c02303a20aec593802303a200c49be86868063008c0e887370e7e1d0439a8035006200dc36186cb04c61f545ac8b53049a2be4343829724b6511410f92e711150b0e00c835283a30204065925b03a1095601886cf04a90a4e30294bc828f047c0a3817a827704f409d85fa850745843c880610cce089436781aa84570cc47a542238a3212a20f0c7150a321cc20d0d4b926d90636114814482a31c4c758414b8eae1b0a09dc6f3245d042e049866b02a249d4085842108361e448b080cb01aa116c29a87e30d8a0a0c3ad82c2821719ac93a815102161b1422d863d083a177c3468e5f0cd6054408586c50c7a177c851806124ea116c20e868d1b8e1d5c049814b031a068424c8fe9044a28d44d6813b0e3e13aca4041a1831a052c335927502a2042c362863d08b6107434680930cd6177c8518061075e371c3ab8747146e28d44d6854b0e3e1e64272853900fe10120c6c66b02a2042c362863d0bbe024c93a87bc8297054408586c50cd649d431e85df0296024c3de414b82a2042c6e387470eae052c0b286c50cd649d422d841d0d1a)) (q (ReplayFast.packedGroup 6 0x33ec44881bd18e103661e790a106f6432a03cc3cf1efe002485485d5090201ac34f82fe8087010c03c816721a101e60218163018a13e4201801c80873fdc86680790086434203cc0c5219205c477890cb088e01e401e90cb088e05c477880c52192133426c90d320de012686580e3077607c413440439fee010c7fb90cd018a432400e83cf01b2432ca61882510524c6c9028ecf205204540d681c520de3dfc02480dd1d69045600e83cf2196530c41492051d9e40a406290c920de045421580c31efd045600e83cf1c1a149451d81e704e9036627c817e818b00f400e83f707f205fc004801d007a000483783f721a21674869845503d6035a01ec03d022a4342021c4d3219501060f290c6807b432c83781671fee07640b88ef100c6433c075801d0a2e0f3c09e8bcd1c4e110400284d909ae434c021805f00020314814808701b21e343dc8107217e01047bf803d0362229c04e8433266653fc310834923b9041e004892d01e3435406fc21f218d01060b88ef120de059c7fb81d9219e03ac00e8517000a1364869804300be03148148087079e041c1c984d709ba148427c813d1c4e4f343be92a1257a292c06f90a9008203c4866838706a253e42a089930d9103c65e6837f29ea14bc2f482d10dbe1daca6e8b7a81bf04d498640d98f5a3bc2062cef100c600741e789c103ce43343d680010882002442386b501ae117486a823f07ae0a8421490b7217e393c7bf404382e2100400ed06f018a05c4778801d2192010c06f83ed01b1037e00e90c9001235e47bf843101e2433a06cc04300320fbc5594043818a05c477880df003a43240d68129219e010c1df8f7e808703640d680091c5207140e4902902a6021c0eb8b5b02e203ac0048ef100c6010c0c493330efa0d6c23487b1055a0b2c85f412981be03140048e2902e23bc407181290272072423d81538492373a09cc01d219203140b88ef1008606b47bf80f1013a1e3498f8fb51e3504a600e90c9018a05c47788043035a07147bf80f1013a1e3407ad31f26c503c6004842b27ba2a3c86640df818a0074864813d0a4605c48378ef101e203140b880de81e3010c07184cd001201d43be92a101e2433ca1290cb10461d9a078c15301df167c86940df803a3ed2062d0d1018a007486480df1de20fac077803b027a031486889d3197d03be09e801d018a037c86490d11de20fac5e68e27027204a400c903f192e0874863824f00162d6c5a390a2818b00748648009008e031407790cf0d12162c2928ef103121df440f837d219a1164a178592818b011c00e90c900121334743875723de433c06f82aa808f434c868859d20dd0076004805f2196011c00e90d101e2434c26780c481e3007402390d1022a03bea0081eb157900760b88ef1027a011c83781671fee148c86583ad01de433c186800509b2434c00e8b5b0d4e435422e82b10929007633592e5003a1d5c22e8a0d292503be004942521a613641f18b50808f432c09e8009099a03bc0b88ef1292e0eb41c390cd0a32059c8378ff7000a433c23d81651af23dfc1f1804681df4344004906f0b3a434c2d280e7a84a433a062cb5107c2031206fc0090d1103661f381711de103160408ef0808f092c78d40098012118a006c59f219d002602382fb01be003483780fb01b243240778ef111fa1df415c80092052039c0788f7f01b20314864400981b2432417d80df01de3bc447e877d103e002402390cf019204640d28e4103f903c606c90c905f6037c0778ef111fa1df440f800920de011c86780c9036203c481490cd02320694292837c81df00248378047019203bc7bf816101b2432406f90cf01de3dfc0048047001a41bc07d87f70f120ae486385dd0fba42547fb830f2051039e84a90c70a4a17740ca81071fed00260d680d92192037c86780091de20efc0cc4009835a036486482fb01be433c07a80ef217e3dfc21887f70f26212400490d50606431a06cc047001a41bc07d80df219e03640738ef101ea03bc85f8f7f010a063c86890cb00d211040cb81b502e23f440e58045034e026c3c487b1218e0a8455090d4836b41bc0738ef101de3dfc0c790d1032e0fec17d8a74832f011c06481ad02c306c41479028822b433c2d2906e81f7076486385dd1fed039e038811501ce05fa078c1bb032d039e83781151fee07640388063008e037c86780d92196110407d80f1217e039c98f90c5216e085c0b0808b010e4334814811912cd0586038906f219603ec07890bf00c604547fb81d901be433c22080e7263e0034863892d0a164352073c071008e0bec06f90cf01b201d4073803f03690456023800d01920454169816083fb14940fe41a7808e1b9c379826504d6069a155cef103121df495088f1219507f61be90cc834f1a8485b400d81be433c0d384cd01be433c86381fd21a2139c7fb800d1de2054c837400da196011c37382fb01be036406580c901ea42fc83781d9001a0a8414e90d5216e085c12e83550fae08ca0fed0c709f2011c37386f309e6011c184925a836b0b7c7e8415382a6432a0d3c441219506660628f7e832f0aac7e8404781be433c83780470b4a43420c7d06f01be049e2d290ce808f118c865835d1efe065c02390c901be433c218906f01ea42fc17d812721aa06640044127a18e450406f90cf08620bec29281272052) (q (ReplayFast.packedGroup 6 0x747e890cb009201e402dc16b21a1012600e8fd1035a06ec9818f7e8013002414e82a1218e42dc86a80910f5d011e01f90c9003a3f44009836b008e3bc406c8f7f1fea00747e880ff0082433422483cf0132432a023d2050f0602dc01f9363219100fe01f9255021d00fe01e90d1008e40a4047804903c601cc02090cd0026112400e8fd10012018c01f80e300ea1df4950881f1236035c22b90d521960dfca6194f50ae61a1420a4049802600747e88ff700923bc401f80e300ea1df40c290ca809300f486883f7022a3dfc77a80db16a2144c28c8c9102ca11ea023c03d21a2004c02090cd003a3f44080852b1e763c1c77887b9195a05ac7fb9127219500f62ce80138082433400984472195004e00990c6802b54b49db4013808e00740c0801d1fa2011c8688013219212bc8698041219a002400a90d51d7a087c7bf808f085609e40809028802b00747e880132192013486981ed0012012422a8a3f216e010486682a5002a1d34047808d2052072c43e8f7f119a10ac45c4015a17e42dc1528041219a18ac86486a92196202c2f588648027012401e804721a20fd4071801d1fa200fc86981ed0012012422a8a3f11ee1dfc98d80131efe06ec04d801504dd004e3bf92810efa4d0400e8fd1007e07b40048455147e42dc02090cd011a50cc77a821f04ca06b486a88f500260482024c047024e4342023d0d3008e0124062809d00b60c32062d0d3008e0024a12405b9fea3dfa024d0d3008e0024a12801d1fa2434c06f8ef1007e038c03a931f018a432c04e8f7f00b601247fb81d90272039a024d0d3018a02747bf805b011a011c0248b5121960104866844706fe00747e880df1de200fc07180750efa4a841e4870d263e01a427c808b0012389c71481eb01ce075c07d9029218e044c712821f0622435463a85f1007207fc3af8103020a352424940e7811a0104866844700d2022c004810701ae42fc22e90d507ae393c85b40df818a011c004877a813b00747e881bb0139031600480c508aa011c23e40c580824334865844706fe011c02490c9018a21143bf80df079201a404590cf11fa03ac21f8ef105661a7c2f3867b092a435206fc049008e2094062c041219a00240738dad018901268658041219a007406f8fd0808f432c02090cd003a3f441e78049008e037e26684e7298604fc7fb4049879e010486690cb06fe111c00e8fd100120fdc1fd90cf1de203ac01f807500021df495083c901be09a2023c041219a432c22390c9008e0ff40248ef0818b07441be4047a192010486690cf084a03ac1e790cb008e40a40f380c5089a211c42292f31b5a1f6c1be82690a4a4ee2062c00100121a9c1af90d4808f000402090cd219e1094075801d1fa20024023823f01e1011e0d78101009a47b2020c0471efe41bc00e8fd10376010404e406580ca018c7fb807382d63bc2027c64124f9011e837804f219e011c22c80ee808f013c867906f00e64324023801d1fa204a406284cd09ce432c7fb844107a21d9c09fd20706d503160628ef1018604a400e89c1039a15ac2c6813983da431a062c04f219e0314094906f003a3f444e088ad205104a6837804f01de433a062c07321920f4486540418082011a04cd12709b21ecc416876680e700747e881391efe013c04e81bb20dd013e0948047818a3dfc039804f001202ac04c90d321a2432c00e8fd1008e40a408080c51efe06b403c8139219101ce04c90d3081201ca04cd06f21a2169404c90ce80e73bc403980e320dd011e74d804681fb00d492840c5a0de0384869801d1fa206ec04e90d1013302640f580c481c316748684073a1a24334039859b219d01ce868801d1fa23bc401f80730efa4af41468ff721a23bc4049801d1fa200fc00490cb099e0f2c86a87af218d01161258074802b027401e809d003a3f440228f1b114e1df43bf92a12502038400a87d92051005685f8001003a3f4407e813f21aa054c865892106f2005480b87de82a74354a5e91b5219a432c1bf8920827f115c35d8e5881fb42fc1328061003a3f447f6893f0416176c2ec8121003a3f4407e80ff1bd63fdc32281e3122d0386132826b1c8642da04ec01d1fa2027407f8ff7020240a404a902306390276867801d1fa241bc04e90cd0126433c2cf90d308b2002435690c6813b0384022842924e6027209cc0090be6024c1c3813f1cdd04a6020906e822b3fdc06c80db9fee00740bd90cb297e52ba06cc01d1fa203fc0dd804507720daa020c0d90012010454740d9a196036477880e3003a3f4401f902909f2114c2308409001211f41e783f700ea3cec864877d1ae24a8495e80c51d9e1d9c7fb81eb10450366229800907fa11f2062c009151d026600e84f902f501e678493a91ad501c626784d904ee4342021cdc710624f6201ed2551de1007609a80091af2002401e804308a6120400e80711de2432c0b890d1001204f40b18ff709a60314864837b0086024c1e78c61136613d474d90291d9e1ecc4168e2b01e101c60388f7f007a010c22980c5219200741e7813d023e0024713807900ba03642e585d101321edc1328ab91fda08bc85b820f04d642fc2408453216a1aec20e409988a611841cd848114f2026457e8df5167a103c20140d9879e036c03890c908a611845e6800901b210d4240869f0d7e0bfc53f8b730a12) (ReplayFast.packedGroup 6 0x1e60728b5b018e02a4024801916762d540828b4d0cbe157c0838b59021e53343368af90692399c03c410f818e2d545a6865f020e2d6402480e516b60adc93b8078820f01240728b5b0152363c588870b00322cec0828665299a2d4c083901081cb01246c78b1100322cec0638b55020a19640728af9169a157c087866912122c9a087c0c716aa1964588870b00322cec0828b590cea3a14083c343164d039600c8b3b020a093c2af8b4c818f012419880c70092536417140c78152039400c8b3b04522be41a4804902062d3c0828b4d0ac6198c39e881d020e031c12841078eae1fe439641058152012437c86fb16aa2d3c081c3310f550406a2d8751048e19c41ce40e586620122054ca75009202a419880e4815300640fc8b3a80f305445ab404980f22d740038b5d0092086c0a2803a80932d740c38b5d169a1bdc0c685bb0cce2be4003899916220e4c0758a7500322cec5ae818d15f20d2433385bb028a2c9c02484f90db202a207fc4b7071903ee33581de81eb07e40d0405b80b64582078c7570cca12ec52740ef808e03aa076c66b07fd03ae4d7815f0a51039e1d08fe481c7197445b40e18cca16ec018863f0a69031e5ad80c7167501ce1a6807281bf376c41a916100ad037637d91e281b71d6436b8dfc81b30cc4a0840cd86623182062c331027502de33892648153370c0a4409d93862b7a04dc5b3131d02662dd94b0812b0e944cc408f874a1e42046c21124b20a5200bd17f22423ca48bb90db088e005a03fcaf115ca1034566407d9cfa01c45788ae51d2e2b3203cc01b16b901d63718e3a80e7159c331889680e30fd41ef4065a6a23cd202dc665025e52f2014c7f516ad00360148225001a2ec420140138e1215e4009405389fa4db2026c1fb27c203b41b340499a96507c4518671101214fa023c3931331011603083b10a361f7a01fc717274500f67a98412805b00b43b78029001a0aec0008818805b000401685b900520824277800d057634fa016ce5f0053145c30e8145005a00348b0921907520e840148b0b27b2253c5a385bf080a11e47a8847724d6056c8f38a291c0617cc2524029828a18745b6802d03362dec2b186fb27b245845d09375173a16bc01e894f069a00a4543403d8d022db432a8ae1049a2ce2016c1450c3a2db402285e50e9223445bd85630df645845d08ba3007e2e74339802d161611bc76f803d1695011630e814522c22e845d1803f173a19cc2da802d16162db4000839307520e941d08b7b0df601140238a87036e2e8a023c49f028a45845d086d30ad62d1c4c98de103062c8c09b8b38808b2db42b1839317422e8c33985b5171e011439d848b098e025450e8ddf0306220442784b5023e072a01fc61d028a45845d08b6d1746000438c937f13f63d242dc876f07421d0401f849f0f9e2e3a01fce6d1ffd00b630e814522c240b4872866f07260ea41d285b9173a00b401f87610e5d0116a488ba117462db439d8673076e18b201fc0952922091c5d08ba316da2dec3178563110a2104237843a805b19bca34400d80020034016803f07520e840b78a06807f0034016816f140900f62f086f126f500b630e800d028a00f43b78b9d001200b48b08695007d00f6006807d0a2e00f41fc8045047a2f0a022c00d00fa00f410982db048500f62f0937f0b7e0574121402d801a48649ec83a907f61bc4765800113d22d1a006c0110ede00f400680cf2a6e1a72006c02d001a014c4dc403d805a003402989b9005a145c335803d0d82495485186ef1d96490405c403d8a2e033c0668093011e1cfc3a3842309ea4a1c05c402d8c3a00f401683a1001a26b2016c61d005a00f6054894e805b145c0068053168e26b431b9464801b1874008876f001a17642ed803d00920fec1fc815522fa4c2c373802d08221a5400d8011008900b60aa8035005a00cc22c90191216011a024c3fb006a00b40198b9d003605548be930b0822242c37384592032011e4f58e6a808b3554022401d865a0072022cb6d008211bc5d14041a1e617bc8cf403f8bda226a01ec035005a00cc0298c6d001a0fec1d283f9006a00b401980110ede18740aa807f22fa4c2c373803d060a079c48584db1afd00f60aa85db094600b401e82e1023a08a40f38e6f13de25bc00d85cd0702194a006c00d007b014c00ec035005a00cc72a401593d60b92006c5170019004e37d9312801b1e44008876f0c3a05bc0aa930b1d961b9c8518db10d2a0cb4162801b173a412c6aa823a801341bc009800d0026076c02090cd003a3f4401f90c9009a002401e8015079e0ff477890cb01c601d498f86b4802b002401f90c900824334009844903b6022c00a8f7f008e0114778806301ea4be2023c0e310f5005601e8009007e432402090cd002611240ed808b003a3f4406e842b00ca0052022c03d1fea3dfc0b58114807b00f48684009808a002477890cb00e2004a004c03f21920fb401f90c90026432c00e8fd1009a02dc03a877d0082433422483bb030a179c7fb8009217e09a435d8842808b02dc00e8fd1007e43240268041219a011c77890cb1f6a0112023c013008e0ff40704047808e3fdc01f90c9002615c4020801d1fa2012408090291dfa0c74865942d16a20f4c02d4049808e3fdc00490bf009242dc15288ed21a901260238ff7001242fc01f90c90026)))) (q (q (ReplayFast.packedGroup 6 0xcd40498bcd0cc2172c03d4093869214b2048c0b31606198c970817d0dee1cf441e881d114629fc0488093109a2dca049c06b027a15a46dc93e509f23cf45bf40918122327c1368c3c81233f34598407f8bde455a03ec0910126033c7bc4071aa6e19bc08b89690071005e09e801680ab2b340fc8c8e802f144c02a84f500ee3694a7792271b72125c7af80c300aa01fc0d284c5002e49ac0a3803b253a032c3a48169071e4eec22b8645003601f200bc0771b4a125c7af8db900aa40640a481691b0a49e41a9803b071e11f407c824300e2005a0a4c05500fe051e7af8359228a42042ce914680ff055c27a40559b72369403b920900aa07ac44c405580ee36e49048497098a36941a887491b0a53bc06192271ebe06942c8934b253a01547658645003600eca3182f100f901566dc85911ebe4a749a59209244e01dc6d294ef034a509424b84c506a215c43a18749018613ac03f83b100aa0dc401d407f871631d4322801b00fe05a41ec8ac11832355c641407f90fa01fc5608acd08d64572061c13d244e030c03b8f5f0a26287c77a82c0827f006403bc49700ee533a09dc037025719a42e4825b01e901de75f8077073e125c7408749098222246c4407780ee00041cf84971d0204ac8ff803902aa28c2095d2270a1e04ec0aa812b290214ec8be413b80020e7c24b8e81124d01de2878f5f0e86462439a8737267e01dc0f4835882231d6c75940f58c8e41e432540e3969607e454340b796962864543408f89f645a2034c34501c5018e1a18caa80570d1c2b085790e12023c32d9313068e023c32d846f01ea19fc33e84cd0e1215e42b080b70d3e018c2c58e5b0a4a04440fb81f3005602d473d402b88b23a54744808b00d20dfc0154111811e11bc38485790ac2383c2d54063868e023c32d846f01ea19fc33e86770af21a7c74f8e0b08f60f3c0fb81f300c6114c7478e9906fe022c088406388f60f3c2408e5901ee03cc72e8d7b1b46018c78d931f1fa903d6082869f0ac215e438484cd1e724e3c22188c711921be4280877510da1acc2d580f51d4a3a7c22b869b0902179c07b8d7b1e6e186c3c240f5835a396c5468ea308ba164c0f38def035e06c46db8d791b3d02de34f861f0cea4e3c05b8e5b11a63a8a05bcea510423a7a047c08f01ea02da047c08f068e15842bc813b029204fc0a39239118604a41998d04828f0ccc60f8521248904fe2bc87090ea60d1c2b088c3119604a440e8fcd191104ee1a38561027e03d409d413f835a04fc2fd808e8277322463b89f30df211c409bc50128c102de0478561035a04dc09f813b18ee11c428080b7088504ee2fd813e826f023c0a4872b026e33cc92f90af191504de04781470e564db4465881d24be3f34642408f868e041409b813b02922e740a3808f19f1051e1a385610af21c2427d814710d2230c2d3874f0d46004a0a3c6a521e241dc3278e6882770d1c08285610d3e32f42558146826f0d1c08285610af21a7c68584830df2195c094871109222e744348c211a06004c67c827b197a12ac09d408f868e15840d694a5026e062c3c78675020a023c6894137826e001c6814149868e15841e7867710f2195c46188c910121a9442d886d274204140a481511a06342ca528cf882a30f3c33b8561068e195c43c88c310121a94464886d0292216c9d088cb103a15e492f8151190a07e42d586b106c9054639582e719fd05261a385610af213ec2448301096640042d4413f8e1204fc0a48cb70cee3eb400c8c76829304fc2b08471028f1404347413f9592183c55941398e260a4a09bc57908e6306c6268ac524720d1c46188c9025221b409b813f020a04e4681413f8d3e32d4513813b8a02169a09cc4cd0b161cac290925f19de0d4c7f14137958e33fc60e8231189d04a637c8d6080b7016c6bf875b06a6042a093c2210535014e01b83e8807f00fc542812f16b604a45a48053023e04f45bc8b6b0a0e158411c839506d9014e0938ba3066204a45a4803f150a07e41a58561025e2d6c175922f0dce04ec5bc86fb0a0e014a01fc127174600fc0a1833105ca1bcc9e24053825e2d6c1d98b6b28ae11945848229138d00fe094803f024e2e8c198812f16b62de4283835300a6451428c8b82825f00fc590812717461484198861d170604bc5bc86eb05ce06fc542412f9c12051ca8b4129824e036c5d1403f824e2e8c1948b4902522e0c0938ba30a32049c01f8ba28253469454281f906960d8c90b8814824f049c94d8b82824f25240938b4900320cb419a8b95028a08941168e5507422662093c12709f206cc2869237092e008c059899f1729049e390835b0eba352c45f88ab0aee20745c69003150a18fc3278339166d04862ac849a81e31a34078411d8c3e006a08ac32b044502be2b182d880b3016405740a9869202a2089c55704e5043e0178398820f1cdc2fc41058a060962072c7470fcd02a632e827c80f308b44dc40498b820a2a011c04906620124063802316b62d5400c8b3b00f2181c5ab87131622196408280a9026a031487d8b27179a0d0c388868316a214648a24079a34a02a2011c019015201245938079279603941a9802280f3006459d8343018e2d545a6865f00f2086c0828b4f14ba158c1da873d107a263c5ac88111186199426f40e58eae3acc198876880471cd439b802328e5) (q (ReplayFast.packedGroup 6 0x40c2022c087011240ec22d8eff010e022480e859f0b3a40dc81c80f30a4211f2002c96b206e167c80e400380060014042808b0c464e7c7d04005800a0114001804901aa0d5403d81191dfa02fc39a80a68093012403dc0031dfe4e7c001807a80930014022800300921c5438b835302323bf40524049808a01241aa81191c6e3bac05f87351eed04660018087010a3d92024c04507061cd400280450006106c42f803500923bf4a2280a7823202960428fa71f3e3d5c26c8577145901260018087010a3d9417c8f62800b01140018087010a47f402480c901aa079c0f5862303963d6c7aa8f670b161334812851502e24eec75580051ed501260228003054647f404580851b3a188c9288e37023600cc37a8591010a022c0448f8f08ba3864024893c812f0214044832b1f1101ee04280891f15012619b82411f0901162b58003010e021402294751ec90116001808b010a067402283551f41011639b856b2a7a3a6c0228049010601ec282404980922a3403dc0cb033e000c0418097280a106433487370ad654f40e9813305de096c7ee869b00f60a6204bc0030ad6020c04580850112151c7c7825b012e0c62024c08300061cdc2b5953d0092025e09981d2809319a40cf819d0092025c01c825b1fba12a421640978cd2067c024819d006e0cec401407b8e263b42001c07b0cda53340018dcb0eae3acc5e680fd1096025c50189cd1362286c1a186fb1162195432f8a4d1b56290a04bc757010e022c299857710c2232404b89c92472122c4758976812f021c045853310c2232443188110aee02246ec9239134a26a44ba86030e2e490c4d1407b8256000c2b5809700f6276c0528083010e02244df8dd91022232c9b68a3d1bee161c40980d680f715ac05280870116022403d80a720be40dc8298287050a0d54a3d894b01aa168468d40a78106021c045808908de26946ec880d1022220c465863126da479450589ff127a204c22540979ba228bca27407b810e02244e2899d0f4620ec99791a5068225da001c0970e8a1d5c0018153033a067c053815d00f6276c0ad89be814f029405380490c8a192c12d8a6905dd056e0e28087011237644068811107e232c9b6815b0f4628f4a168571247204544ca415b814a020c6f989fe82a7025c3ab812b810e022c042808901fa20ec09d8c5f138a26940958a028277021c045808913b626fc528812ba14e376207ec08701124cbc07e89cd1bb226c207ec859010e022c2994003812e1d5c0018045264e108406a80fc808b057474d80870112151c0af807b02a6276c4df925d1bb228f440887388007000c04b8e9b0eae1cfc3a281c5014e01147f3854705de105c024820d23fe387c38b87270e4a38940bd4045812e000c6d581c5038e0294053873f1d3604648d18087008a290c9e88a3282333bf438a910b09ee217c06a8eea808b3bf409d82870eae374439f8745008a24f438985c10a9a54944338693023248d493f41198eae1ca4119801102ed011610d85e702320bf426484c5070e011208cc7072346021c044815b023215e44e294231349046604580850b6221dc1cd86071449000e041809702c23a6c3ab8dd10e8a029c00181190eae37441c392348007025c0b08dab0eae37447648ff50006008a08cc11929c604ac1778e61083504ae052812b1fba067420b84a90d35046639f81c7014e096c3218039273e473408c86f50e4a42420b0c0970eae022c044815d0abe01ec4ed8a67137e0d0c84f876114b5057e0ae846b0abe021c0458085011201ec4ed8a67137e19546ec84371082203a03dc087011602140448c5f10764cbc03d89bb1bb2275a0aec087011602244e28a0f141618c444388111bb226920a9c9e313ea01ec5ad4097838a071c04b8153052250320adca330c0e28f205fc383017d054e6e5943f04c6372c04580891c8e35948618e4a82a31e9c13082d505d105264a8870b2845051e05493d71dcd045e1a3833c8127036c4a6407d810a17b42f78fb10c823e3203dc08b010a022462f8d750c61012e7e5807c807700ec2e58c6a80770cd401d804b00f6255c04989f7181101ee00d807b0165024e19a803b167e012e059804b003601ee03d80f9016501ee7e38564809700ec025861116c23cf445186a5179a1bdc5948343107a174483b8b5e80972f3437b865f00f6012c65d88a3107a0d0c595407b96de197c5e6839b165a0d0c545404b8e06261c27f8d628077006c304807b012600ec025839b16e9012e5e68b1d127a1bfc5ba865f0a12239c6a587c91146228443886a50ffe0c2c258804b0dba123c246921505ee0a9c100819081271354059403b866a00ec0498bb7180a01dc64285091a9622848e39239291e15c464382070c12322a049c0b309aa00ec5e6809315f6045c3048cf2822f045c3048c1e822f14246a588a1238e02cc00d87c92472523c33885711fba045c1a18c4d0ad6204c12b82ef18a21834113883918a9045e00d85090f9219c47ee8d4b1142471c91c857d0ae222a443694e5291e22ac40e88a3016604a4026836105520a8408b8a031402499a08bc56b0b422e7c1774093803601ee0ee8092807702cc03d82650b961c840038617007603e60a1851d093901ee13280070166006c03d8613007e1a3480f8539042242f49de40c385a6353c19094ed2499024e309803e80f7) (ReplayFast.packedGroup 6 0xc00d802b122a00640018083126e05142dd8225045a00745d883908057011448a400f922a228c00780410056011619a80028057202400189b50056001c4c640418006228c45280070006063442d88090fde000c37b8087011601044df89550eb619ac29989b10c7e237403989a48083000c0a2821b008200ac4a84041810e02140448345067e09fc167866312f900ae04380890681003e451882f0116021462f891e8007024c007894d005625dc022800312b20d34044899d28b608c440889cd11964db491c89cb0ae21c5424f851909d900ae02280930006003c4ac834d129a021c042832b0ac201240e1811f022a272c4ce802b008101260078093129a08ac4e486fb0f8601142b0832b000625644ce8069008337ec4ed400f808a07e402281c10f86206ca6580448007003c001808701160124477853310c620440204049812601241a3834b133901262b0800f129a024c043808b010a01244e6853310c61f140e1811f274e25dc118899c8093024c00781c101fa1efa007c0490126003c4ed800311c227143d1865b107620fc997899d0ac2021c0448347067e1b4444e400f8126000c02488e1001e19a44a68757217627244e2899d068e014ca0c89d080a7022c042865f0736138441f84388093021c0448045069615840e087bf0f8a4cbc6ec89a5009e26d40078087011201140e087bf265e37640249419137d013e37c89288093021c044804503821efc9978dd90f8220fc045808518be2692022c00311a9003e04980870112011400789bb13ae376440787c30381003e0228093010e0224024800f022e2672007c561010e02246ec800f0caa2692024c04501160224406880f11061f0c3b28635127a024c87481c113a10116001808b011223e4020880d11061d9431a88f321d224f2020c0030126021c04488dd1bb22382007c08b01120d2c0e087c10f8a220c0204005810e02246ec4003929a024c001832500060014043808b010a3e5c00790488007001400180870116021414f8353008a01244aa834920a23e8473b81c7009e26fc15782c9223d013e04580890eae23ec50889b517d626944dd85b30abe365a024c003000a01141a9829f010e022c04280891bb220344089051220639dc3ce88cb211e012491c91810ea6013c08d86fd0e0e02a4731893d01e22652024c0870112376440888cb101e21840458571009214cc9b68989285a2612024c0870112376440888cb250619c41a185990e7a193c10c4045810e022c4ac899d12ee0d149ae880f10222184465853324724db44e68571285a272a002c003010e00142b88049008a25644ce8977068a4d749ca9238808b01241a98045000a3a6c2b88003010e022c0428089009e243c6ec9423101a203c36a870b1eca1e744308537051202a44c494cd1329013e043808902922552024c045000a3a6c38b8dcb0106021c04293a7025a0c941698d8f1ec63fec4d68f2e808b001474d8087011201141a99032808b021c044832b2061010631986cd0e79003e0e293a6800b001402081c5001e4e9c1988353011243f2020c00f010a02247c5809706a5003e0028003010a4d9c523804f273e003c05f85471cc61c4c49e80411f523e042fa8f9e8083000c0e28150801f000c0278a47001e17fc831893c801f190c001804f148e00140078041008a01240ce813b00a619dc49e40498c86013c523804900a71c4c2fe4049927a3bac35087150cee0122022c00308a6014c12e40418c86000c020875704ba00dc03283e8808301040078005273e011403386a70a320122033c085008a166c7d24045810a3e8a020c00f0c76000c0278a47000a4d9c0e381c5008a01ec3a582c9008201f4033859b20e641ec052872711ca132a052d47f0f3d01f628c8fc30091019e852907d0d5604ec0ce83552125010631d804f00f60b24523859d0082012403387290e4a2394134893c808316742cf8519022a0d4c8c1400f8c76000c027800526ce003c0e3804500f61d2c16480410b3e16748d6872922cd01067e1813b033a0d5484b400f800a0104001804f010a003c7dd859b0a323ef2007c00500820214001800f009e3dec02780850b3a3ef428a807d08f501060428003001e013c0208da7014a11847bd8599014e012403ec0f100fa24f2053c57912ca3b7c4e540a5809e02147dd859f1ef50106001863b009e291c9b381c7008a01ec3a582c900923f0c2cf859d235a1c944728041127901262bc8a3c801f013c5238f87008a41d42cf90f2800b000c002804f0006001493e80050006021c04280890c76003c7b7906b008a419c03d82c9208a1aac09d89db137e15ac6fb94230e1228f2022cf131a8d003e002863b0006291c02292df0c3e003c0a58dd0801f003c05e80bb010e02147ae8f711ec20f042f68234808b001431d8003010e02140228f6b20d201ec02482c90d52410203dc757275e1b1a022c0050c76000c03d8087010a167c02280490d8e4ebc7ad4049827615e42b5804880f71d1c3ab8045027615e4024cdf7147901162cf846f12be27140428089028d001604380891dfe40ec0228005014a40dc03d80490b3640e203dc07b000902966e884530cca171c323856b0f4101ee0448087207a3bfc001807b1ba20b1481b902f0d5600fa03dc665299a4b5c2e34005810e022477f80030009012604380890e52))) (q (ReplayFast.packedGroup 6 0x198c5944007835a2f3401d8007007e022428480b50dfe352c80988a3114222ac40491c7103a3f345a181730072040458d40b5800e00fc04485091a9622ac40e8fcd0a12352c45091c70dfe2f34023805b028a063405582250fda05b4059801d04a502ce12e89970ea1022601d86f716e619ac0a2818d04362bf408e8b5f16ee16ec0448790800f00ec05a80b316e60514082822516de001c27740b38d3e2f3428485270a121a7c5e680b3008f011c49140b5979a00ec3068b9116ea023c37f850911c502ce32d803b16ca06344c840ab845a0512054c9010061029e6e28110814b0fcc0ac838881331524018403b8166469401d4097a5362dfa047c18d1609022e39b841f06d1021e01b810e810b1d6c042403380662752037c14301a201bc8e8849d0d32262c4ae40858cda18fa03ec14d09a1016e002805a80db0d4c036407385a627e46a78321046e4bea02dc0730046186402d803e808b1bcc022407380361c8407f40538eb60af433685e30c7e00c2024cdb50de900c60188049168100c600c80310c3a0124018858b00a632642bc801f066214840478b3c80a7497c0184049810e2e1c029803100520124874872116020d24042405380a600c408180730e16012487480290c3a2c0442b8b7116c626441a483c280e701f458c404986b601f4018805306a60cc406c8087170e00a403982290092445a043c053234a2c641ad82ed00620d4c043808b009218f2045cb630abe021c3858053007e24c40458b7d0c2a008c42b846f293613ec0918b70811700c4043803f0c2a1874011408780a600c404386e71c01021e758803080d7183c011403180d62e3c00d808b010e09940188b86810f025c0458087170d025e0458b8f003601ac0188be281172e3c03e803a80d72e3c0458b41007e025c37b818d1602093c0358a9916e1025e01f8b8f0c262e1a045c08b066a2e3a049c75b01c1022e0458b87171e021c2dd86671332051400c83a11c8603d2045c01b171d021e0c68b8e810725ec703936c806316ec018407da34a014a035c619012a008a029c05300d6497c03e8b870df229f40418b411602198450c408380fa2e1c0418087007e181c5c4408780d6021c1978df4810f01ac3ab808701162842043c06b00a6021c045c01f0add021e33693cf1b9e0a7c12f933f2469020e2398b6300d6020c027881d010e400c53e40878bf62d02035c06b171d014e0358b8f0662008c0438615007e1894029408780fa2e1a024c049171901f603e866f0452037a03ec06b171e021c03e925f007e2d0402480870e56022c0418097179e197404940978092021c041865b01271cac06e8b70811743846778567159d021e03e806b007e2e3c00c804900fa0014011899116c62c64236870b111e19c433a8677171604e45c44085803200145c7803f16322d0402486050e1641649188b890ce204e45c5407d80d600a45c7406b88e6020c059806b170e29f401f807d010901ae035821b010e1bdc00d80b30cca2e1c53e8b0116c616ec0774089872603aa043c18d01662e1a042c18d1602051410d86f70c4e2d8a041ca7d068e2cba01ccd4f007208a40414039803a193c39a80391a5e012e15e80e48073353c01c82290652542201cc64f0096353c11089f9007208a4194814d000e120a041c3211bea3532012c025000901f635486af152501d606a80cb0d21016e0c6805a80c3184415a4031806214d202fcddb045220d42ef85bd13d5016e002801b0f220e4c0a2821b00be19c402d405f8dee16ec01481650cd6031c02f8af314de03ac589405f8a1a1f22014c0db279e01d403093510cd61d5c3ca80fb00fa524c2309449019a147ca6a805f048a4a4c1ab802307aa1fec1c9802880fb01d4030929306ae042c03e406d80da2e0403fc73301a501f68b0806126d501d603087570cd61b0c44980fb003e0cc49849451281101863ab80750ae9008616e8263004202ac09340298e6600a202fc8310f2e1792021c66b0bbe20c425c804280bb196c9af400b864e201a001c00324cd00160118323000a017c16388b504e2388c0b3813d00ba0064030800b1abe0fc41aa847f279e503c2918ec50412295a030c3151b9a397a02fc00500fa49240b88202800b276402f8323000a0b4c0308ad90576388c09e86790e2e1c6c380405f800a0c8c1698385000a056419182d30576017c18383a318ea1c5c189800905ca059c0038b9d197e01fa02fc2d30e3631d4183400580320c8c02f8d5f100a001423e8a1280bf0c8c18a805f0e2e1c7416982e31ebe0044191852302fd017e6c1832305a600646af800502ee0aec09e805f037101f607b8004802b1bc42e1801480e70b147ca94e900d201cc242903e80f703244a0891328a901ce114866f28220bac6ed805680d3019c3da82211ca9019e1138e5280cb4a7405a401f818a04f46f1401d803e0072029c60b171101269d88b00808b25c44d04041a546496a012c7f1181a30e42138973120654dc52a8a15004a2582015c6fb0afd003e09f8016800b0bc41f24003921e003c00180051186492c45188171a9616749fe4005921e2024002800f922a000c19a8937008200fc015800f0006022c4978d4b0ee2006c28689250132008a020c9150006003c02080070e46183449e800300360cd400c89370506025449584ff1249010637f80028057) (q (ReplayFast.packedGroup 6 0x1ae035807880e304640388127024620e2038c11d013200c4096812b1071017e055805e80d7197c32a81410005010e0508042809316045c04043825e4e2401840018a260002007c09b128d000603b801f0002000c03c8085001e014c37c9237016a043c7f0400f803e003c000c071000204f450f85d907460eac4de8743008601dc00f849700d6044438c804880e304f44de87490a26177c1e68aba808704f450f8513075619aca3e813d00ee36443a3811b0172176402180710e32520c7389185026501c609e8d910e8e01dc335947d0756046c05c85d9008605e403b813d0cd651f41d58d910236007c05c816502aa02ec25e80bf00e24daa05fc7472926269c34e87628177033c08440b9a7b216fc1e68ecb24d6480c0ab8132814304340d48a211bd1027e3ad895280ef068c09e84970a1e01dc7df8f5f0172027a03bc01f0a1e48dc03b80a1024a040a050c0a10436000434b898b03a902862879237003e000c08885b100ee03c424b80a10726533a050c0e1131d027e2878d910e8636941d38f5f092e0c7c7df40758aaa15dc1a180d721621b54074404f812604743a3804f0cbe1954001894700ea36ac07f404f8126013c07d80ff1b5603ba027c095017615b40628093014204743a380750006027c0278f01203e1024123811310c6218440888c928b246e203ac76102ca03948b0879100ea113c9b5409380f204742b68093014202fc071c6fb007502fe2a9931301d6154c45891c726261b5405f40a18aee0472049c11d0aee1d2407b856d023a038c04a80910ec2000c0278083018e06b409a91a5010e024ca4793791186064c42d80a102420b344a389ed035505066d5894681c70d0c02640bf8aa61d248ef91dd0eaa19c41e28946809f1be408885b1009e04742b680bf0076022402685770cbe1c1c1a183c2809f0414026807902221be42e585530cbe013c4589509103a471c0718e490f4a0d9205fc0c5012a122c2bb870710e60b3c8d280be827f046c04c413b83f2361a09cc03502361312035c06b007d008e1f18022826f140401141338a4a1642098c52524a100c62a58030825f153c018412d882e00c2095c19d0061049e2c3803082471624018411d8ad600c208dc5690061046624f8030814b0294002406f8db201ba00ac5c5002901d60678074822f3f1c09141079a9e312a076c71913c900a601480ec8203157445940138aba004a07ec735020d03ae383811081af405429840a781d615e41408b3e811b00640714085872e008a030c46b0045012e59e8a190071008600c8021128e012c5764021a9561d6c33682bd0c3e008436584770d3900862a880030b663f2c15e875b0cda035c3eb94ab03ea11843388021014e02141ba87af052e018438c84f70dde0234300406180622f3407e93f10202102c030885280431d6c33681f5057a187c01040d78eb619b40fa8fcb0fae11dc06b82bd069e20da08ac137004503a6461875280c70b3c3858343107a22c4989951f00c6200499785850b0603a417982052375000e0018b96804b000c01240e38006038a05bc003016d01560018054813b000c04e411180062e72087c00308bd042e00187e4813f000c04f410580061922081c0030b9904060018ca081ff000c4b140fd800634ca07dc003090503de00188bc81eb000c09840f38006412a078c00317dd03be001949081d7000ca0340e580062fd2070c0032641037e00188fe81bb000c48140d580062902069c003145503460018d1e819b000c61540c78006318a062c00319f102fe0018c20817b000c67e40bb8006323a05ac003150d02ce0018c248157000c4a7409780062f7a04ac00318ad024e0018c008123000c62e408f80062ac2044c003167101e60018b6c80bb000c5f0405b80062e12029c003161501360018b4a808f000c591403d80062b7a01dc00316f500e60018ad6806b1264018401b844a38f400bc03500f22ae2003c373275a417439f87470de61b9c5cf879a8007001c001809500b5001e001803b0e422d9400381250122005c04b400780b600ec49c851d00dd000e01d8bcd000e006c53f8b3116e6142437f872311562074454886d1142471c01d893316ca00e434f803d2026198c0b980531686492c9cb804d0af615f43a882a1000500f637f87231142471c01d8343068a2d0c0298b02807300ec5b286ff0e4622a4436805b025e271c02e846f232a0ce41a2860d0f1615c42bc8b4316062e440188b7f042a088438c856b1fce127c113878109ee13b401e88d880372f340c6801b16562bd428480890072011a044c01b1656063457a800701120d2459285b7165a14246a588a910da051411280ab00b62ca4047812f08de4654306878b0ae202cc599408f965224440c6814500b601e4049885d016a2cd200dc007011206340a2805b00360d0c1a2890715fa2bdc28485b715fe2bec047803f00f2024c42e8b07016b4dc4018408f9a9622a44368145044a02ac23791950c1a1e2c2b8808f016700c47f384ef0ad600f200dc145031a016c5e680b500361fb41bb80790a1221747a0803080371bfc0a28225031a1bdc41e801b118602ca05ac18d179a2644809801b234a23041418bac811306345e68a79028229b428480470cc629da003c03b035a001c0a08347031a2cc2003cbcd0076001c5988b2b031a14248098af50073) (ReplayFast.packedGroup 6 0x41988001000a001c00080030c3a0004005800900062e0400f85211c362dd2005c001268a000e161913f0586000c0118f148013002416185e7048a542a004c001279200042f380090a4200046ff8c610d36210c94e845d00190026000800b0a4200042f38245001237fc03291488017179c12280090016003c2f6916b0b3a45b2007d08d0bce09142f68008801b451c769914480171484000400786a6036c000400594120012001c00300023fd400380d9026a0bc403d81ca800f0004002801903c2001c00686e71d620bac00882f10192032c546828f00021b9c39687470de622bc119800a801b48bc000400b86a600c403f8049228d001e00081e1003200140b1805102e2020463091f3151a1a2c4ef806c80070cc4000c00700060afc0058053000e04f40008003001e15dc0548393001a046c01a80b1034615e405e809d007a018409d888c8017003c003813d0016029a007c003001a001c000802527e2068c3a988cb11922074436808d00060034005810301c2001c0d1800106c6227c2d4400d800e000c00580ab0ada00a436c876903de194407982c502ea176c3f087a88007000c0108017000701dc00780030df2002c0038001001a0384082873d103a4aac063801d0079003600381170019003e00680070a3a04f409c400d8016001c000800d01c2003c05e80550e1204dc288400f801a0384015800b0036000c37c80070002197c0428013020a1cf44588027001e263c40891c7018e19a426f400d801a01e4001865f002900ae03c802b0006174c00680158abe001c2b6800300361be40028143002a010c023402b8006174c37c800b000e00040708105004e016a009c003010a002c08180f10df20184009402780c2045200ac00702863f1c043804523a213e400080c7002a0254030868e80430084006c0070ed200040a18fc70ada01bc3e881d300b2032454680a328ee00cc3b681311b0a37ac006402181f2001a00ec00b1f9a013200dc00b0099005e07880030df2002c05b40158abe0252009c0e1000e000408a809d1fbd003601a813e80170494003c01700560064190800b002a001c07a806b007600b4009805a801700ac00b92a3023e353c16989f90642005400380f5001a00e4035800329da08bc303802f041e002c08880730e36058c18b82bb08ce121c01d89b31cfd005e023800d0112005400380f50072006c0018687265e04a4461801702221c2c941945b1bce19c412389470b82193420485f70006001c00a8053007602d406080788037005c088802b002a003434f801911b61b3c196801d05c626b407387451129005e00686770e0e022401c801500d6014c01d83450df63a12003c02b002a0cb4003905d026a0dcc116896f015a099c020836e802b00ac00c801505ea000a00ac03b00f20e6c00686070222005c00d80ab005600641968517002a01a403380ed094249e4013802102c6041c01b82df27aa288c04580fd0fd10086015832d0041009e01b832d00ce371412a40218eee0b9200bc0790076016c00b80830005006e03c803b001a00e4071802b00d6353c9518229023e000c00d805b0912181c057811110a222dc0a7810a803700ac6a7822113f202ac0524017804e00aa006c03f00d6012c006801705d6047c01d89b30202016a00bc03f009600ac00c80210036236c00b804f044a08b472a404f807e012c0068bcd0056008403585f700a6016c35e83450111006e00689b3001a2f34015802100d6013c04b80d1003617dc35e83450121013e01592a3023e086c0068bcd004201ac080805d0036000c0638345095a0e6c05e401b80560064010800d2546047c00d806b01a60c6c08080d4801b00ac00c801d0a2e013c006802d2a5d013e01580190a2e0084061804f26f624ec0ab809e809f00ac3ad80210436001c2fb80b500a614f403c404b865a00ae01d86fb005601ac05b402ba34a02240268047005600e603c8563007500ae1a9802b009e01ac01c813500d6010c3b085f680870d0c9c08f46807303cc162855a8057022401c91a500720014015809b008617dc03580e1020a20f4461804b01ba4aac01e90b30646044403385ac8097026c02185f70056041403580e1009622c442c82d68073026c021802b00ae04142fb806b0006099402f80b3080e00e202fc48b008e038416784070e16023c06f91db0b66018a02bc02b009a01ac0498135039a060c03a402b8136010c2fb806b179a00ac59e8343009622c4049932f234a04d42e780b2808719b402f402b80f21bec035802b023a02da015c09b0086251c0158dab000500ae02189470136158c37d806b073601341a184e1005620f443a88111186015c088901f048e01c48dd936d03ba0332038c59500f9015e2d885d704364db405b807100b5010e026809b0c3e026400185630df619b40358343116e21441da821b121202e404c8003073619b402182e905a6011a021c563023e015c25a8037090e010a04cc66d0131026e035804d0076014c03c86fb069200ac2b188110136024c04480a10173469402340a1869220f44619283077a3f64a2d86710306251c1238979039e0f7204dc03b00d60134029834900f200ac40e80b51f9a0222035c06b00f2198c02940999bb608a43b08057106901de001865f00f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38465 : (runProg 6 (evenMask 217) (s38465,get4 s38465 0) p38465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h102 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,Z7244,(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4521 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5429 u93 93),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z6316 u31 31) u80 80),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3805,(R (R (R Z7444 u28 28) u31 31) u80 80),(R Z190 u84 84)⟩,⟨Z1102,(R (R Z4916 u20 20) u84 84),Z1102,Z1102⟩,⟨(R (R Z2080 u102 102) u112 112),Z5593,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z2836 63),(R Z6592 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4114,(R Z7647 u28 28),(R u1 Z392 1)⟩,⟨Z1375,(R (R Z5065 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u48 Z2247 48),(R Z5729 u102 102),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z3020 57),Z6817,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4332,(R Z7784 u31 31),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1674 1),(R (R Z5160 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2413 63),Z6032,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3353,(R Z6962 u31 31),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z7298 u31 31) u80 80),(R u65 Z22 65)⟩,⟨(R u90 Z895 90),Z4572,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1922 u102 102),(R Z5462 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2722,Z6400,Z2722,Z2722⟩⟩,⟨⟨Z271,Z3858,(R Z7476 u80 80),Z271⟩,⟨(R u7 Z1139 7),(R Z4969 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z5630,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u52 Z2879 52),Z6680,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4148 u20 20) u84 84) u102 102),(R Z7701 u31 31),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z5099 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2288 76),Z5765,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3071,(R Z6848 u31 31),Z3071,Z3071⟩⟩,⟨⟨Z638,(R Z4374 u93 93),(R Z7827 u99 99),Z638⟩,⟨Z1741,(R (R Z5188 u20 20) u84 84),Z1741,Z1741⟩,⟨(R u48 Z2467 48),Z6084,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3412,(R Z7003 u31 31),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7348,(R u1 Z38 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z4616,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),(R (R Z5521 u93 93) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2761,Z6464,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R Z7581 u99 99),(R u7 Z315 7)⟩,⟨Z1228,Z5000,Z1228,Z1228⟩,⟨Z2180,Z5666,Z2180,Z2180⟩,⟨(R Z2925 u116 116),(R Z6749 u80 80),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z484,(R (R Z4173 u20 20) u84 84),(R (R Z7735 u28 28) u31 31),Z484⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5119 u20 20) u84 84),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2332,Z5825,Z2332,Z2332⟩,⟨(R u126 Z3197 126),(R Z6868 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z676,(R Z4412 u93 93),Z676,Z676⟩,⟨Z1777,(R Z5247 u102 102),Z1777,Z1777⟩,⟨(R u121 Z2544 121),Z6184,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3455,(R Z7058 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,Z7384,(R u65 Z71 65)⟩,⟨(R Z1074 u93 93),Z4696,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2030,(R Z5555 u93 93),Z2030,Z2030⟩,⟨(R u62 Z2790 62),Z6532,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4071,Z7606,(R u7 Z338 7)⟩,⟨(R u90 Z1328 90),Z5031,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2212,Z5696,Z2212,Z2212⟩,⟨(R u121 Z2954 121),Z6773,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z545,(R Z4212 u102 102),(R Z7756 u28 28),Z545⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z5139 u20 20) u84 84) u102 102),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z5964,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4464,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z5283,Z1827,Z1827⟩,⟨(R (R Z2610 u116 116) u122 122),Z6252,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3517,(R Z7139 u31 31),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R (R Z7258 u31 31) u99 99),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z4536 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5434,Z1871,Z1871⟩,⟨(R u52 Z2668 52),(R Z6332 u80 80),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R (R Z7449 u28 28) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z4923 u93 93),Z1112,Z1112⟩,⟨(R u57 Z2086 57),(R Z5602 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2840 63),(R Z6633 u99 99),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4130 u20 20) u84 84),(R Z7659 u31 31),(R u1 Z405 1)⟩,⟨Z1379,(R (R Z5070 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u48 Z2254 48),(R Z5740 u102 102),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6823,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z606,Z4339,(R Z7795 u31 31),Z606⟩,⟨(R u65 Z1694 65),(R (R Z5167 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,(R Z6044 u80 80),Z2440,Z2440⟩,⟨Z3372,(R Z6972 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7322 u28 28),(R u65 Z26 65)⟩,⟨(R u90 Z908 90),Z4582,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1928,Z5478,Z1928,Z1928⟩,⟨Z2732,(R Z6412 u28 28),Z2732,Z2732⟩⟩,⟨⟨Z294,Z3863,(R Z7491 u28 28),Z294⟩,⟨Z1182,Z4979,Z1182,Z1182⟩,⟨Z2131,Z5641,Z2131,Z2131⟩,⟨(R u52 Z2885 52),Z6714,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4154 u20 20) u84 84),Z7708,(R u90 (R u76 Z469 76) 90)⟩,⟨Z1427,(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),Z1427,Z1427⟩,⟨Z2308,Z5783,Z2308,Z2308⟩,⟨Z3116,(R Z6852 u31 31),Z3116,Z3116⟩⟩,⟨⟨(R Z650 u93 93),(R Z4383 u93 93),Z7841,(R Z650 u93 93)⟩,⟨Z1754,Z5219,Z1754,Z1754⟩,⟨(R (R u48 Z2477 48) u64 64),Z6100,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3422,(R Z7008 u31 31),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R Z7356 u28 28),(R u1 Z42 1)⟩,⟨Z1025,Z4632,Z1025,Z1025⟩,⟨(R u7 Z1992 7),(R Z5529 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2769,Z6476,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z320 71),Z3885,(R Z7589 u28 28),(R u71 Z320 71)⟩,⟨(R Z1232 u87 87),(R Z5007 u102 102),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R Z2187 u122 122),Z5670,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2929 u116 116),Z6756,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4180 u20 20) u84 84),(R (R Z7740 u28 28) u31 31),(R Z514 u12 12)⟩,⟨(R u62 Z1515 62),(R (R Z5124 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2342,Z5832,Z2342,Z2342⟩,⟨(R u126 Z3207 126),Z6874,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z696,Z4431,Z696,Z696⟩,⟨Z1788,Z5255,Z1788,Z1788⟩,⟨(R u121 Z2551 121),(R Z6200 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3470,(R (R Z7072 u28 28) u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,Z7391,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1078,Z4712,Z1078,Z1078⟩,⟨(R u48 Z2038 48),(R Z5564 u93 93),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 Z2807 126),(R Z6548 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4084,(R Z7617 u99 99),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5044,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2228,Z5703,Z2228,Z2228⟩,⟨(R u121 Z2958 121),(R Z6787 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4224,(R Z7763 u28 28),(R u76 Z580 76)⟩,⟨Z1637,(R (R (R Z5144 u20 20) u84 84) u102 102),Z1637,Z1637⟩,⟨(R u126 Z2380 126),Z5984,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3322,Z6926,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),Z4478,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1832 52),Z5298,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2616 52),Z6264,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3524,(R Z7153 u99 99),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R Z7262 u31 31),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4544 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5445,Z1894,Z1894⟩,⟨(R u52 Z2674 52),Z6352,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R (R Z7456 u31 31) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,Z4931,Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z5608,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2857,(R Z6644 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7673,(R u65 Z422 65)⟩,⟨Z1386,(R (R Z5090 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2271,(R Z5747 u102 102),Z2271,Z2271⟩,⟨(R u57 Z3034 57),Z6833,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z618,Z4352,Z7808,Z618⟩,⟨(R Z1706 u99 99),(R (R Z5178 u20 20) u84 84),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6060,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3378,(R Z6983 u31 31),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7333 u28 28),(R u65 Z30 65)⟩,⟨Z917,Z4598,Z917,Z917⟩,⟨Z1937,Z5496,Z1937,Z1937⟩,⟨(R Z2743 u61 61),Z6428,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R Z298 u102 102),Z3873,(R Z7525 u28 28),(R Z298 u102 102)⟩,⟨Z1198,Z4989,Z1198,Z1198⟩,⟨Z2157,Z5650,Z2157,Z2157⟩,⟨(R u52 Z2897 52),Z6726,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4160 u20 20) u84 84),Z7718,(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2318 u61 61),Z5793,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6857,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z654,(R Z4391 u93 93),Z654,Z654⟩,⟨(R Z1761 u102 102),(R Z5229 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2509 57),Z6128,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3428,(R Z7021 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R Z7364 u31 31),(R u65 Z63 65)⟩,⟨Z1041,Z4639,Z1041,Z1041⟩,⟨(R u7 Z1997 7),(R (R Z5537 u93 93) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2774 62),(R Z6497 u31 31),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z327 71),Z3966,(R Z7593 u28 28),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),Z5015,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z5676,Z2196,Z2196⟩,⟨(R u57 Z2937 57),Z6760,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4195,(R Z7744 u28 28),(R u76 Z520 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5129 u20 20) u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6892 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4447,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1819,(R Z5262 u102 102),Z1819,Z1819⟩,⟨(R u52 Z2572 52),Z6216,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3489,(R Z7097 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3776,(R Z7417 u80 80),Z141⟩,⟨Z1084,(R (R (R Z4907 u20 20) u84 84) u93 93),Z1084,Z1084⟩,⟨(R u48 Z2047 48),(R Z5577 u93 93),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2825,(R Z6568 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4092,Z7622,(R u71 Z363 71)⟩,⟨Z1361,Z5052,Z1361,Z1361⟩,⟨Z2238,(R Z5711 u102 102),Z2238,Z2238⟩,⟨(R u121 Z2962 121),(R Z6808 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4244,(R Z7770 u31 31),(R u76 Z587 76)⟩,⟨(R Z1654 u94 94),(R (R Z5149 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3328,Z6931,Z3328,Z3328⟩⟩,⟨⟨Z761,Z4494,Z761,Z761⟩,⟨Z1836,Z5303,Z1836,Z1836⟩,⟨Z2625,Z6280,Z2625,Z2625⟩,⟨Z3530,Z7182,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7279,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4556,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z5452,Z1914,Z1914⟩,⟨(R u52 Z2683 52),(R Z6368 u31 31),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z267,Z3835,(R (R Z7468 u80 80) u99 99),Z267⟩,⟨(R Z1127 u94 94),Z4954,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),Z5617,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6661,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4142 u20 20) u84 84),(R Z7691 u28 28),(R u65 Z430 65)⟩,⟨Z1390,(R (R Z5094 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u76 Z2278 76),Z5756,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3058 121),(R (R Z6841 u28 28) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z625,Z4362,(R Z7820 u99 99),Z625⟩,⟨Z1726,(R (R Z5183 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u48 Z2458 48),(R Z6076 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3385,(R Z6996 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7339,(R u65 Z34 65)⟩,⟨(R Z942 u20 20),Z4604,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1949,(R Z5509 u93 93),Z1949,Z1949⟩,⟨Z2749,Z6452,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z306 7),Z3877,(R Z7571 u99 99),(R u7 Z306 7)⟩,⟨(R Z1207 u20 20),Z4994,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2164,(R Z5659 u102 102),Z2164,Z2164⟩,⟨Z2913,(R Z6741 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4168 u20 20) u84 84),Z7727,(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2323,Z5812,Z2323,Z2323⟩,⟨(R u62 Z3192 62),(R Z6863 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z661,(R Z4404 u93 93),Z661,Z661⟩,⟨Z1770,Z5237,Z1770,Z1770⟩,⟨(R u121 Z2535 121),Z6160,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3445,Z7026,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z7371,(R u65 Z67 65)⟩,⟨Z1049,Z4680,Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z5545 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2783 62),Z6516,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z334,Z4056,(R Z7599 u31 31),Z334⟩,⟨(R u121 Z1276 121),Z5021,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z5684,Z2207,Z2207⟩,⟨(R u57 Z2945 57),Z6767,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4203,(R (R Z7751 u28 28) u99 99),(R u76 Z529 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5134 u20 20) u84 84),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2356 62),Z5869,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3303 126),Z6911,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4456,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,(R Z5266 u102 102),Z1823,Z1823⟩,⟨Z2596,(R Z6236 u80 80),Z2596,Z2596⟩,⟨Z3501,(R (R Z7130 u28 28) u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3799,(R Z7438 u80 80),(R (R Z165 u12 12) u20 20)⟩,⟨Z1092,(R (R Z4911 u20 20) u84 84),Z1092,Z1092⟩,⟨Z2075,Z5588,Z2075,Z2075⟩,⟨Z2831,(R Z6580 u31 31),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z370 71),Z4107,(R Z7634 u31 31),(R u71 Z370 71)⟩,⟨Z1368,(R (R Z5061 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2242,(R Z5715 u102 102),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6812,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4320,(R (R Z7779 u31 31) u99 99),(R (R u76 Z594 76) u80 80)⟩,⟨Z1659,(R (R Z5154 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6016,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3339,(R Z6940 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u48 Z774 48),Z4508,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1857,(R Z5418 u93 93),Z1857,Z1857⟩,⟨Z2657,(R Z6300 u80 80),Z2657,Z2657⟩,⟨Z3547,Z7221,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z7251 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4523 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5431,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z6324 u80 80) u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨Z194,Z3806,(R (R (R Z7446 u28 28) u80 80) u99 99),Z194⟩,⟨Z1103,(R (R Z4917 u20 20) u84 84),Z1103,Z1103⟩,⟨(R Z2081 u112 112),Z5596,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2837,(R Z6600 u31 31),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z395 1),Z4116,(R Z7654 u31 31),(R u1 Z395 1)⟩,⟨Z1376,(R (R Z5067 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u48 Z2248 48),(R Z5730 u102 102),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3021 57),(R Z6820 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4334,(R Z7787 u31 31),Z599⟩,⟨(R u1 Z1677 1),(R (R Z5162 u20 20) u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2415 63),Z6036,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3355,(R Z6964 u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3642,(R Z7301 u80 80),(R u65 Z23 65)⟩,⟨Z897,Z4576,Z897,Z897⟩,⟨Z1923,Z5468,Z1923,Z1923⟩,⟨Z2723,Z6404,Z2723,Z2723⟩⟩,⟨⟨Z284,Z3859,(R Z7478 u80 80),Z284⟩,⟨(R u7 Z1141 7),(R Z4973 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5638,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2881,Z6685,Z2881,Z2881⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4150 u20 20) u84 84),(R Z7702 u31 31),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5100 u20 20) u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2289 u112 112),Z5766,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6849 u31 31) u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4375 u93 93),(R Z7831 u99 99),(R Z646 u93 93)⟩,⟨Z1746,(R (R Z5190 u20 20) u84 84),Z1746,Z1746⟩,⟨(R u48 Z2469 48),Z6089,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3413,(R Z7004 u31 31),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,Z7349,(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z4627,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5522 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2764,(R Z6468 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),Z3882,Z7582,(R u7 Z317 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5002 u102 102),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2183 u122 122),Z5667,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2926 u116 116),Z6752,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4175 u20 20) u84 84),(R (R Z7736 u28 28) u31 31),(R u90 Z485 90)⟩,⟨(R u62 Z1504 62),(R (R Z5121 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2334,Z5826,Z2334,Z2334⟩,⟨(R u126 Z3198 126),Z6869,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z677,(R Z4416 u93 93),Z677,Z677⟩,⟨Z1779,Z5248,Z1779,Z1779⟩,⟨(R u121 Z2547 121),Z6188,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3456,(R Z7059 u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,Z7385,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u87 87) u93 93),Z4700,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u48 Z2032 48),(R Z5557 u93 93),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u62 Z2792 62),(R (R Z6536 u28 28) u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4072,(R Z7612 u99 99),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5033,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2216,Z5698,Z2216,Z2216⟩,⟨(R u121 Z2955 121),Z6774,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4216,(R Z7759 u28 28),(R u76 Z574 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z5140 u20 20) u84 84) u102 102),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2365 62),Z5968,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3319,(R Z6922 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),(R Z4471 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u52 Z1828 52),Z5286,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2611 u122 122),(R Z6256 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3519,(R Z7145 u99 99),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R Z7259 u31 31),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R Z4539 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,Z5441,Z1876,Z1876⟩,⟨(R u52 Z2669 52),(R Z6337 u80 80),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R (R Z7450 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z4924,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z5603 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2848,(R Z6636 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4132 u20 20) u84 84),Z7661,(R u65 Z415 65)⟩,⟨Z1381,(R (R Z5071 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2256,(R Z5741 u102 102),Z2256,Z2256⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6826,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z609,Z4340,(R Z7798 u99 99),Z609⟩,⟨(R u65 Z1695 65),(R (R Z5168 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6048,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3373,(R Z6973 u31 31),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7325 u99 99),(R u65 Z27 65)⟩,⟨Z909,Z4584,Z909,Z909⟩,⟨Z1931,Z5479,Z1931,Z1931⟩,⟨Z2735,(R Z6416 u31 31),Z2735,Z2735⟩⟩,⟨⟨(R Z295 u102 102),Z3864,Z7495,(R Z295 u102 102)⟩,⟨Z1184,Z4981,Z1184,Z1184⟩,⟨Z2136,Z5644,Z2136,Z2136⟩,⟨Z2888,Z6715,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4155 u20 20) u84 84),(R Z7712 u99 99),(R u76 Z470 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2310,Z5784,Z2310,Z2310⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6853 u31 31),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4384 u93 93),Z7843,(R Z651 u93 93)⟩,⟨Z1758,Z5220,Z1758,Z1758⟩,⟨(R (R u48 Z2478 48) u64 64),Z6108,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3424,Z7010,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R Z7357 u28 28),(R u1 Z43 1)⟩,⟨Z1027,Z4633,Z1027,Z1027⟩,⟨(R u7 Z1993 7),(R Z5530 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2770,Z6484,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z322 71),Z3886,(R (R Z7590 u28 28) u99 99),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5009 u102 102),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2188 u122 122),Z5672,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2930 u116 116),(R Z6757 u99 99),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4182 u20 20) u84 84),(R (R Z7741 u28 28) u99 99),(R Z515 u12 12)⟩,⟨(R u62 Z1516 62),(R (R Z5125 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2344,Z5853,Z2344,Z2344⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6875,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4435,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1790,Z5256,Z1790,Z1790⟩,⟨Z2560,Z6204,Z2560,Z2560⟩,⟨Z3471,(R (R Z7073 u31 31) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,Z7396,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z4716,Z1079,Z1079⟩,⟨(R u48 Z2041 48),(R Z5572 u93 93),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 Z2809 126),(R Z6549 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4086,Z7618,(R u7 Z343 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5045,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2234,Z5705,Z2234,Z2234⟩,⟨(R u121 Z2959 121),(R Z6788 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4232,(R Z7765 u28 28),(R u76 Z581 76)⟩,⟨Z1641,(R (R (R Z5145 u20 20) u84 84) u102 102),Z1641,Z1641⟩,⟨(R u126 Z2384 126),Z5988,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,Z6927,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z749 71),Z4480,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z5299,Z1833,Z1833⟩,⟨(R u52 Z2619 52),(R Z6268 u99 99),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3525,Z7158,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7267,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z4546 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z5446,Z1895,Z1895⟩,⟨(R u52 Z2677 52),Z6356,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,(R (R Z7457 u31 31) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z4932,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2099 57),Z5613,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2863,(R Z6652 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4138 u20 20) u84 84),Z7674,(R u65 Z424 65)⟩,⟨Z1387,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1387,Z1387⟩,⟨(R u76 Z2272 76),(R Z5748 u102 102),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3046 121),Z6834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,Z4356,Z7812,Z620⟩,⟨Z1712,(R (R Z5179 u20 20) u84 84),Z1712,Z1712⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6064 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3380,Z6986,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7334 u31 31),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z4599,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1940,Z5497,Z1940,Z1940⟩,⟨(R Z2744 u61 61),Z6432,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z3874,(R Z7533 u31 31),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),(R Z4991 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2159,(R Z5653 u102 102),Z2159,Z2159⟩,⟨(R Z2902 u64 64),Z6731,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4165 u20 20) u84 84),Z7719,(R u76 Z477 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2319 u61 61),Z5794,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6858,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z656,(R Z4392 u93 93),Z656,Z656⟩,⟨Z1762,(R Z5233 u93 93),Z1762,Z1762⟩,⟨(R u57 Z2512 57),(R Z6133 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3430,Z7022,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R Z7365 u31 31),(R u65 Z64 65)⟩,⟨Z1044,Z4640,Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R (R Z5538 u93 93) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2777 62),(R Z6500 u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4050 u20 20) u84 84),(R Z7594 u28 28),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5016,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2198,Z5677,Z2198,Z2198⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4196,(R (R Z7748 u28 28) u99 99),(R u76 Z522 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5130 u20 20) u84 84),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2348,Z5863,Z2348,Z2348⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6895,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4448,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1820,(R Z5263 u102 102),Z1820,Z1820⟩,⟨(R u52 Z2573 52),Z6220,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3491,Z7101,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3778,(R Z7418 u80 80),(R (R Z162 u12 12) u20 20)⟩,⟨Z1086,(R (R Z4908 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u48 Z2048 48),(R Z5578 u93 93),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2826,(R Z6572 u31 31),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z364 71),Z4099,Z7626,(R u71 Z364 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5058 u20 20) u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2239 u99 99),(R Z5712 u102 102),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z2963 121),(R Z6809 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4248,(R (R Z7776 u31 31) u99 99),(R u76 Z588 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5151 u20 20) u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u48 Z2402 48),(R Z6004 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3333,(R Z6934 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u48 Z762 48),Z4496,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u52 Z1837 52),Z5307,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2630,Z6284,Z2630,Z2630⟩,⟨Z3531,(R (R Z7192 u28 28) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7280,(R u65 Z19 65)⟩,⟨Z864,Z4559,Z864,Z864⟩,⟨(R Z1919 u102 102),(R Z5456 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6376 u99 99),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨Z268,Z3837,(R (R Z7469 u80 80) u99 99),Z268⟩,⟨(R Z1128 u94 94),Z4963,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z5619,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6664,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4144 u20 20) u84 84),(R Z7692 u28 28),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5096 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2282,Z5757,Z2282,Z2282⟩,⟨(R u121 Z3059 121),(R Z6842 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z626,Z4364,(R Z7822 u99 99),Z626⟩,⟨Z1729,(R (R Z5184 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u48 Z2459 48),Z6077,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3386,(R Z6997 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z7340,Z35⟩,⟨Z943,Z4608,Z943,Z943⟩,⟨Z1950,(R Z5511 u93 93),Z1950,Z1950⟩,⟨Z2755,(R Z6456 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z309 7),Z3878,Z7572,(R u7 Z309 7)⟩,⟨(R Z1208 u20 20),Z4996,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2171,(R Z5660 u102 102),Z2171,Z2171⟩,⟨Z2914,Z6742,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4170 u20 20) u84 84),Z7729,(R u76 Z481 76)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5115 u20 20) u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2325,Z5814,Z2325,Z2325⟩,⟨(R u62 Z3193 62),(R Z6864 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z663,(R Z4407 u93 93),Z663,Z663⟩,⟨Z1771,Z5241,Z1771,Z1771⟩,⟨(R u121 Z2538 121),Z6172,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3446,Z7030,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R Z7377 u99 99),(R u65 Z68 65)⟩,⟨Z1056,Z4683,Z1056,Z1056⟩,⟨(R u71 Z2019 71),(R Z5548 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2786 62),Z6520,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4064,(R Z7601 u31 31),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5023,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2208,Z5685,Z2208,Z2208⟩,⟨(R u57 Z2946 57),(R Z6770 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z532,Z4204,(R (R Z7753 u28 28) u99 99),Z532⟩,⟨Z1606,(R (R Z5135 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u62 Z2358 62),Z5886,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3305 126),(R Z6917 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4459,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1824 52),Z5271,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2605,Z6240,Z2605,Z2605⟩,⟨Z3503,(R Z7131 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3800,(R Z7439 u80 80),(R (R Z166 u12 12) u20 20)⟩,⟨Z1098,(R (R Z4912 u20 20) u84 84),Z1098,Z1098⟩,⟨(R (R Z2077 u102 102) u112 112),Z5589,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2832,(R Z6581 u31 31),Z2832,Z2832⟩⟩,⟨⟨(R Z386 u80 80),Z4108,Z7637,(R Z386 u80 80)⟩,⟨Z1369,(R (R (R Z5062 u20 20) u84 84) u102 102),Z1369,Z1369⟩,⟨(R u48 Z2243 48),(R Z5717 u102 102),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6813,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4324,(R (R Z7781 u31 31) u99 99),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1663 1),(R (R Z5155 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6017,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3341,(R Z6945 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u48 Z778 48),(R Z4516 u102 102),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1859,(R Z5419 u93 93),Z1859,Z1859⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6304 u80 80),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3548,Z7232,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7252 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z4524 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5432 u102 102),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R Z2665 u99 99),(R Z6325 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3808,(R (R Z7447 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z4918 u20 20) u84 84),Z1105,Z1105⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5598 u102 102),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2838,Z6620,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4122 u20 20) u84 84),(R Z7656 u31 31),(R u1 Z396 1)⟩,⟨Z1377,(R (R Z5068 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2250,(R Z5738 u102 102),Z2250,Z2250⟩,⟨(R u57 Z3022 57),Z6821,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z603,Z4335,(R Z7788 u31 31),Z603⟩,⟨(R u1 Z1678 1),(R (R Z5163 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2417 63),Z6040,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3357,Z6965,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7303 u80 80),(R u65 Z24 65)⟩,⟨(R u90 Z899 90),Z4579,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1925,Z5471,Z1925,Z1925⟩,⟨Z2726,Z6408,Z2726,Z2726⟩⟩,⟨⟨Z287,Z3860,(R Z7479 u80 80),Z287⟩,⟨(R u7 Z1145 7),(R Z4976 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5639,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2882,Z6705,Z2882,Z2882⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4151 u20 20) u84 84),(R Z7704 u31 31),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 Z1424 90),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,Z5776,Z2295,Z2295⟩,⟨Z3103,(R Z6850 u31 31),Z3103,Z3103⟩⟩,⟨⟨Z647,(R (R Z4379 u93 93) u102 102),Z7834,Z647⟩,⟨Z1752,(R Z5208 u93 93),Z1752,Z1752⟩,⟨(R u48 Z2472 48),Z6092,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3415,(R Z7005 u31 31),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,Z7350,(R u1 Z40 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z4628,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1987 7),(R Z5523 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2766,Z6469,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z318 71),Z3883,Z7587,(R u71 Z318 71)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5004 u102 102),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R Z2185 u122 122),Z5668,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2927 u116 116),Z6753,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4176 u20 20) u84 84),(R (R Z7737 u28 28) u31 31),(R u90 Z486 90)⟩,⟨(R u62 Z1509 62),(R (R Z5122 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2336,Z5828,Z2336,Z2336⟩,⟨(R u126 Z3201 126),Z6871,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z683,(R Z4427 u102 102),Z683,Z683⟩,⟨Z1782,Z5249,Z1782,Z1782⟩,⟨(R u121 Z2548 121),Z6192,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3458,Z7062,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,Z7387,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z4704,Z1076,Z1076⟩,⟨(R u48 Z2035 48),(R Z5561 u93 93),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 Z2800 126),(R (R Z6544 u28 28) u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4080 u102 102),(R Z7613 u99 99),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5034,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2221,Z5700,Z2221,Z2221⟩,⟨(R u121 Z2956 121),Z6778,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4219,(R Z7760 u28 28),(R u76 Z575 76)⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R (R Z5142 u20 20) u84 84) u102 102),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u62 Z2367 62),(R Z5972 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3320,(R Z6923 u31 31),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z745 71),(R Z4472 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1830 52),Z5288,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6257 u31 31),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3521,Z7146,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z7260 u31 31),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4540 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5443 u102 102),Z1879,Z1879⟩,⟨(R u52 Z2671 52),(R Z6340 u80 80),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R (R Z7452 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,Z4925,Z1115,Z1115⟩,⟨(R u57 Z2091 57),(R Z5604 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2852,(R Z6640 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z7667 u99 99),(R u65 Z418 65)⟩,⟨Z1384,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1384,Z1384⟩,⟨(R u48 Z2259 48),(R Z5743 u102 102),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3032 57),(R Z6830 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z612,Z4347,(R Z7799 u99 99),Z612⟩,⟨(R u65 Z1703 65),(R (R Z5169 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u112 112),Z6052,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3375,(R Z6975 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7326,(R u65 Z28 65)⟩,⟨(R u90 Z910 90),Z4591,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1933,Z5482,Z1933,Z1933⟩,⟨(R Z2740 u61 61),(R Z6424 u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z296 u102 102),Z3866,Z7506,(R Z296 u102 102)⟩,⟨Z1191,Z4982,Z1191,Z1191⟩,⟨Z2145,Z5647,Z2145,Z2145⟩,⟨(R u52 Z2890 52),(R Z6722 u31 31),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4156 u20 20) u84 84),(R Z7714 u99 99),(R u90 Z472 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2313,Z5790,Z2313,Z2313⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6855 u31 31),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z652,(R Z4386 u93 93),Z7845,Z652⟩,⟨(R Z1759 u102 102),(R Z5222 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6112 u80 80),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3425,Z7012,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z7358 u28 28),(R u1 Z44 1)⟩,⟨Z1032,Z4635,Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R (R Z5534 u93 93) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2771,Z6492,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z324 71),Z3898,(R Z7591 u28 28),(R u71 Z324 71)⟩,⟨Z1235,(R Z5010 u102 102),Z1235,Z1235⟩,⟨Z2189,Z5674,Z2189,Z2189⟩,⟨(R u57 Z2935 57),Z6758,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4183 u20 20) u84 84),(R Z7742 u28 28),(R Z518 u12 12)⟩,⟨(R u62 Z1520 62),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨(R u63 Z3228 63),Z6882,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4439,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1791,(R Z5258 u102 102),Z1791,Z1791⟩,⟨(R u52 Z2561 52),(R Z6208 u99 99),(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3472,(R Z7076 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R Z7405 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R (R Z4904 u20 20) u84 84),Z1080,Z1080⟩,⟨Z2042,(R Z5574 u93 93),Z2042,Z2042⟩,⟨(R u126 Z2813 126),(R Z6552 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4088,Z7619,(R u7 Z344 7)⟩,⟨Z1341,Z5047,Z1341,Z1341⟩,⟨(R Z2236 u99 99),(R Z5708 u102 102),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2960 121),Z6800,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4236,(R Z7767 u28 28),(R u76 Z582 76)⟩,⟨Z1650,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1650,Z1650⟩,⟨(R u126 Z2393 126),(R Z5992 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3325,Z6928,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z751 71),Z4482,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1834 52),Z5300,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2620 52),Z6272,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3527,Z7159,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z7272 u99 99),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z4548 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5448,Z1897,Z1897⟩,⟨(R u52 Z2678 52),Z6360,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z247,Z3830,(R (R Z7458 u31 31) u80 80),Z247⟩,⟨(R Z1124 u94 94),Z4933,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2100 57),Z5614,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6653,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4139 u20 20) u84 84),Z7675,(R u65 Z427 65)⟩,⟨Z1388,(R (R Z5092 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2276,(R Z5750 u102 102),Z2276,Z2276⟩,⟨(R u121 Z3047 121),(R (R Z6839 u28 28) u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,Z4359,(R Z7818 u99 99),Z621⟩,⟨Z1723,(R (R Z5180 u20 20) u84 84),Z1723,Z1723⟩,⟨(R Z2453 u127 127),(R Z6065 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3382,(R (R Z6992 u28 28) u31 31),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,Z7337,(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z4600,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1943,Z5503,Z1943,Z1943⟩,⟨(R Z2745 u61 61),Z6440,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R Z7546 u99 99),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),Z4992,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2161,(R Z5655 u102 102),Z2161,Z2161⟩,⟨Z2908,(R Z6738 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4166 u20 20) u84 84),Z7720,(R u90 (R u76 Z478 76) 90)⟩,⟨Z1455,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1455,Z1455⟩,⟨(R Z2320 u61 61),Z5804,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6860,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z657,(R Z4399 u93 93),Z657,Z657⟩,⟨(R Z1763 u102 102),Z5235,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2518 57),(R Z6136 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3441,Z7023,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7366 u31 31),(R u65 Z65 65)⟩,⟨Z1046,Z4644,Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R (R Z5539 u93 93) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2780 62),(R Z6508 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4051 u20 20) u84 84),(R Z7596 u28 28),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5018,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2202,Z5678,Z2202,Z2202⟩,⟨(R u57 Z2940 57),Z6763,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4199 u93 93),(R (R Z7749 u28 28) u99 99),(R u76 Z523 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5132 u20 20) u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z5864,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6901,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z705,Z4452,Z705,Z705⟩,⟨(R u52 Z1821 52),(R Z5264 u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2576 52),Z6224,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3498,Z7112,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,(R Z7422 u80 80),(R Z163 u12 12)⟩,⟨Z1088,(R (R Z4909 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2053,(R Z5581 u93 93),Z2053,Z2053⟩,⟨(R u63 Z2827 63),(R (R Z6576 u31 31) u99 99),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4100,Z7631,(R u71 Z366 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5059 u20 20) u84 84) u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2240 u99 99),(R Z5713 u102 102),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6810,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4315 u93 93),(R (R Z7777 u31 31) u99 99),(R u76 Z592 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5152 u20 20) u84 84),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u48 Z2403 48),Z6008,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3335,(R (R Z6936 u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z772,Z4499,Z772,Z772⟩,⟨(R u52 Z1838 52),Z5308,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2632,Z6292,Z2632,Z2632⟩,⟨Z3545,(R Z7196 u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7295 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4560,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1920 u102 102),(R Z5458 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6380,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨Z269,Z3840,(R Z7474 u80 80),Z269⟩,⟨(R u7 Z1132 7),(R Z4966 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5623,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6672,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z436,(R (R (R Z4146 u20 20) u84 84) u102 102),(R Z7693 u28 28),Z436⟩,⟨Z1392,(R (R Z5097 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u76 Z2283 76),Z5758,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3060 121),(R Z6843 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z629,(R Z4371 u93 93),(R Z7823 u99 99),Z629⟩,⟨Z1735,(R (R Z5185 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u48 Z2461 48),Z6080,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3388,(R Z6998 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,Z7342,(R u1 Z36 1)⟩,⟨Z958,Z4611,Z958,Z958⟩,⟨Z1977,(R Z5515 u93 93),Z1977,Z1977⟩,⟨Z2757,(R Z6457 u31 31),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z310 7),Z3879,Z7577,(R u7 Z310 7)⟩,⟨Z1223,Z4997,Z1223,Z1223⟩,⟨Z2173,(R Z5661 u102 102),Z2173,Z2173⟩,⟨Z2920,Z6743,Z2920,Z2920⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4171 u20 20) u84 84),Z7731,(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5117 u20 20) u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2326,Z5823,Z2326,Z2326⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6865 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z666,(R Z4408 u93 93),Z666,Z666⟩,⟨Z1773,Z5243,Z1773,Z1773⟩,⟨(R u121 Z2541 121),(R Z6176 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3447,Z7033,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R Z7378 u99 99),(R u65 Z69 65)⟩,⟨(R (R Z1070 u87 87) u93 93),Z4684,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2023 71),(R Z5549 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2787 62),Z6521,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4067 u93 93),(R Z7602 u31 31),(R u7 Z336 7)⟩,⟨(R u90 Z1316 90),Z5026,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2209,Z5693,Z2209,Z2209⟩,⟨(R u57 Z2947 57),Z6771,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z535,Z4206,(R Z7754 u28 28),Z535⟩,⟨Z1620,(R (R Z5136 u20 20) u84 84),Z1620,Z1620⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z5918 u31 31),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨(R (R Z3315 u112 112) u127 127),Z6919,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4460,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z5273,Z1825,Z1825⟩,⟨(R (R Z2607 u116 116) u122 122),Z6244,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3505,(R Z7132 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3801,(R Z7440 u80 80),(R u76 Z182 76)⟩,⟨Z1100,(R (R Z4913 u20 20) u84 84),Z1100,Z1100⟩,⟨(R (R Z2078 u102 102) u112 112),Z5590,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u63 Z2833 63),(R Z6584 u31 31),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z387,Z4112,(R (R Z7643 u28 28) u31 31),Z387⟩,⟨Z1372,(R (R Z5063 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2244,(R Z5723 u102 102),Z2244,Z2244⟩,⟨Z3018,Z6814,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z596 76),(R Z4327 u102 102),(R Z7782 u31 31),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),(R (R Z5157 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6020,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3351,Z6953,Z3351,Z3351⟩⟩,⟨⟨(R Z779 u12 12),(R Z4518 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1862,(R Z5425 u93 93),Z1862,Z1862⟩,⟨(R Z2661 u116 116),(R Z6308 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3550,(R Z7239 u31 31),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R Z7254 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z4532 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1870 u116 116),Z5433,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2667 52),(R Z6328 u80 80),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3809,(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z4919 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2083,(R Z5600 u102 102),Z2083,Z2083⟩,⟨(R u63 Z2839 63),(R Z6632 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4124 u20 20) u84 84),(R Z7657 u31 31),(R u1 Z398 1)⟩,⟨Z1378,(R (R Z5069 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u48 Z2253 48),(R Z5739 u102 102),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6822 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z605,Z4336,(R Z7791 u31 31),Z605⟩,⟨(R u65 Z1692 65),(R (R Z5166 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,(R Z6041 u80 80),Z2438,Z2438⟩,⟨Z3359,Z6970,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7314,(R u65 Z25 65)⟩,⟨(R u90 Z907 90),Z4580,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1927,Z5475,Z1927,Z1927⟩,⟨Z2731,(R Z6409 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z290,Z3861,(R Z7482 u80 80),Z290⟩,⟨(R u7 Z1148 7),(R Z4977 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5640,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u52 Z2884 52),Z6708,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4152 u20 20) u84 84),Z7706,(R (R Z466 u12 12) u26 26)⟩,⟨(R u76 Z1426 76),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2304,Z5777,Z2304,Z2304⟩,⟨Z3104,(R Z6851 u31 31),Z3104,Z3104⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4380 u93 93) u102 102),Z7837,(R Z649 u93 93)⟩,⟨Z1753,Z5209,Z1753,Z1753⟩,⟨(R (R u48 Z2475 48) u64 64),Z6097,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3417,(R Z7006 u31 31),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R (R Z7353 u28 28) u31 31),(R u1 Z41 1)⟩,⟨Z1023,Z4630,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5526 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2767,Z6472,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z319 71),Z3884,(R (R Z7588 u28 28) u31 31),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5006 u102 102),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2186 u122 122),Z5669,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2928,(R Z6755 u31 31),Z2928,Z2928⟩⟩,⟨⟨Z493,(R (R Z4178 u20 20) u84 84),(R (R Z7738 u28 28) u31 31),Z493⟩,⟨(R u62 Z1510 62),(R (R Z5123 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2339,Z5829,Z2339,Z2339⟩,⟨(R u126 Z3202 126),Z6873,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z687,(R Z4428 u102 102),Z687,Z687⟩,⟨Z1787,Z5254,Z1787,Z1787⟩,⟨(R u121 Z2550 121),(R Z6196 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3469,Z7064,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,Z7389,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z4711,Z1077,Z1077⟩,⟨Z2036,(R Z5562 u93 93),Z2036,Z2036⟩,⟨(R u126 Z2803 126),(R Z6545 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4082,(R Z7615 u99 99),(R u7 Z341 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5043,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2222,Z5702,Z2222,Z2222⟩,⟨(R u121 Z2957 121),(R (R Z6786 u80 80) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4220,(R Z7762 u28 28),(R u76 Z576 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5143 u20 20) u84 84) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z5980,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3321,(R Z6925 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),Z4476,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z5290,Z1831,Z1831⟩,⟨Z2613,(R Z6260 u31 31),Z2613,Z2613⟩,⟨Z3522,(R Z7152 u99 99),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R Z7261 u31 31),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z4543 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5444,Z1893,Z1893⟩,⟨(R u52 Z2672 52),(R Z6348 u80 80),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3826,(R (R Z7455 u31 31) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z4929,Z1118,Z1118⟩,⟨(R u57 Z2093 57),(R Z5606 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2854,(R Z6641 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7672 u99 99),(R u65 Z421 65)⟩,⟨Z1385,(R (R Z5089 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2270,(R Z5744 u102 102),Z2270,Z2270⟩,⟨(R u57 Z3033 57),(R Z6832 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,Z4348,Z7804,Z615⟩,⟨(R u65 Z1704 65),(R (R Z5170 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6056,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3376,Z6976,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7332,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z4592,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1936,Z5494,Z1936,Z1936⟩,⟨(R Z2741 u61 61),Z6425,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z297 u102 102),Z3868,Z7516,(R Z297 u102 102)⟩,⟨Z1197,Z4985,Z1197,Z1197⟩,⟨Z2151,Z5648,Z2151,Z2151⟩,⟨(R u52 Z2891 52),Z6725,(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨Z473,(R (R Z4159 u20 20) u84 84),(R Z7717 u99 99),Z473⟩,⟨(R u90 Z1433 90),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2316 u61 61),Z5792,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3120 u122 122),(R Z6856 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z653,(R Z4388 u93 93),Z653,Z653⟩,⟨(R Z1760 u102 102),(R Z5223 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2507,Z6120,Z2507,Z2507⟩,⟨Z3427,(R Z7016 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R Z7359 u28 28),(R u65 Z62 65)⟩,⟨Z1038,Z4636,Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R (R Z5536 u93 93) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,(R Z6496 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z326 71),Z3939,(R Z7592 u28 28),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z5013,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z5675,Z2194,Z2194⟩,⟨(R u57 Z2936 57),Z6759,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z519,(R (R Z4184 u20 20) u84 84),(R Z7743 u28 28),Z519⟩,⟨Z1585,(R (R Z5128 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2346,Z5858,Z2346,Z2346⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6891 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4440,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1818,(R Z5260 u102 102),Z1818,Z1818⟩,⟨(R u52 Z2563 52),Z6212,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3488,Z7089,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R (R Z7413 u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z4906 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u48 Z2044 48),(R Z5575 u93 93),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u126 Z2816 126),(R Z6560 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4091,Z7620,(R u71 Z361 71)⟩,⟨Z1355,Z5048,Z1355,Z1355⟩,⟨(R Z2237 u99 99),(R Z5709 u102 102),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z2961 121),Z6806,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4240,(R (R Z7769 u31 31) u99 99),(R u76 Z586 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5148 u20 20) u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5996 u31 31),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨(R Z754 u80 80),Z4490,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u52 Z1835 52),Z5301,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2623 52),Z6273,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3528,Z7160,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R Z7273 u99 99),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4554,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,Z5451,Z1911,Z1911⟩,⟨(R u52 Z2680 52),(R Z6364 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z265,Z3833,(R (R Z7460 u31 31) u80 80),Z265⟩,⟨(R Z1126 u94 94),Z4935,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),Z5615,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2874 u87 87),Z6656,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4140 u20 20) u84 84),(R (R Z7688 u28 28) u31 31),(R u65 Z428 65)⟩,⟨Z1389,(R (R Z5093 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u76 Z2277 76),Z5755,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z3048 121),(R Z6840 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z623,Z4360,(R Z7819 u99 99),Z623⟩,⟨Z1724,(R (R Z5181 u20 20) u84 84),Z1724,Z1724⟩,⟨(R u48 Z2455 48),(R Z6068 u31 31),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,Z7338,(R u65 Z33 65)⟩,⟨(R Z941 u20 20),Z4602,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1948,Z5504,Z1948,Z1948⟩,⟨Z2746,Z6448,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z305 7),Z3876,(R Z7568 u28 28),(R u7 Z305 7)⟩,⟨Z1206,Z4993,Z1206,Z1206⟩,⟨Z2162,(R Z5658 u102 102),Z2162,Z2162⟩,⟨Z2912,Z6740,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4167 u20 20) u84 84),Z7723,(R u76 Z479 76)⟩,⟨Z1464,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1464,Z1464⟩,⟨(R Z2321 u61 61),Z5811,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6862,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z660,(R Z4400 u93 93),Z660,Z660⟩,⟨(R Z1764 u102 102),(R Z5236 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2521 57),Z6149,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3443,Z7024,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R Z7367 u31 31),(R u65 Z66 65)⟩,⟨Z1047,Z4676,Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R (R Z5540 u93 93) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2781 62),Z6512,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4052 u20 20) u84 84),(R (R Z7598 u31 31) u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5019,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2204,Z5681,Z2204,Z2204⟩,⟨(R u57 Z2941 57),Z6766,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4200 u93 93),(R (R Z7750 u28 28) u99 99),(R u76 Z526 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5133 u20 20) u84 84),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u62 Z2354 62),Z5866,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3301 126),(R Z6908 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4455,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R Z5265 u102 102),Z1822,Z1822⟩,⟨Z2585,Z6232,Z2585,Z2585⟩,⟨Z3500,Z7122,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3782,(R Z7428 u80 80),(R Z164 u20 20)⟩,⟨Z1090,(R (R (R Z4910 u20 20) u84 84) u102 102),Z1090,Z1090⟩,⟨Z2062,(R Z5587 u102 102),Z2062,Z2062⟩,⟨(R u63 Z2830 63),(R Z6577 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4104,(R Z7633 u28 28),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),(R (R Z5060 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2241 u99 99),(R Z5714 u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6811 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4319,(R (R Z7778 u31 31) u99 99),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5153 u20 20) u84 84),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6012,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3337,(R (R Z6937 u31 31) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u48 Z773 48),Z4502,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1855,Z5310,Z1855,Z1855⟩,⟨Z2652,(R Z6296 u80 80),Z2652,Z2652⟩,⟨Z3546,(R Z7217 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R Z7297 u28 28) u80 80),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z4568,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1921 u102 102),(R Z5459 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2719,Z6392,Z2719,Z2719⟩⟩,⟨⟨Z270,Z3854,(R Z7475 u80 80),Z270⟩,⟨(R u7 Z1135 7),(R Z4967 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z5626,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z6677,Z2878,Z2878⟩⟩,⟨⟨Z440,(R (R (R Z4147 u20 20) u84 84) u102 102),(R Z7699 u31 31),Z440⟩,⟨Z1393,(R (R Z5098 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u76 Z2284 76),Z5759,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3069 u127 127),(R Z6844 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z632,(R Z4372 u93 93),(R Z7826 u99 99),Z632⟩,⟨Z1740,(R (R Z5187 u20 20) u84 84),Z1740,Z1740⟩,⟨(R u48 Z2463 48),Z6081,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3390,(R (R Z7002 u31 31) u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,Z7347,(R u1 Z37 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z4614,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),(R Z5519 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2758,(R Z6460 u31 31),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),Z3880,(R Z7578 u28 28),(R u7 Z314 7)⟩,⟨Z1224,Z4999,Z1224,Z1224⟩,⟨Z2177,Z5663,Z2177,Z2177⟩,⟨Z2924,Z6748,Z2924,Z2924⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4172 u20 20) u84 84),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u90 Z483 90)⟩,⟨(R Z1472 u61 61),(R (R Z5118 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2330,Z5824,Z2330,Z2330⟩,⟨(R u126 Z3195 126),(R Z6866 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z675,(R Z4411 u93 93),Z675,Z675⟩,⟨Z1776,Z5245,Z1776,Z1776⟩,⟨(R u121 Z2542 121),Z6180,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3451,Z7047,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7383,(R u65 Z70 65)⟩,⟨(R (R Z1073 u87 87) u93 93),Z4688,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R Z2024 u99 99),(R Z5551 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u62 Z2789 62),Z6524,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4068 u93 93),(R Z7604 u31 31),(R u7 Z337 7)⟩,⟨(R u90 Z1322 90),Z5027,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2210,Z5694,Z2210,Z2210⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6772 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z538,(R Z4211 u102 102),(R Z7755 u28 28),Z538⟩,⟨(R (R Z1627 u28 28) u31 31),(R (R (R Z5138 u20 20) u84 84) u102 102),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z5956,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),Z4462,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1826 52),Z5275,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6248,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3506,(R Z7133 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3803,(R Z7443 u80 80),(R u76 Z185 76)⟩,⟨Z1101,(R (R Z4915 u20 20) u84 84),Z1101,Z1101⟩,⟨(R Z2079 u102 102),Z5592,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u63 Z2834 63),(R Z6588 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4113,(R Z7646 u28 28),(R u1 Z389 1)⟩,⟨Z1373,(R (R Z5064 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2245,(R Z5726 u102 102),Z2245,Z2245⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6815,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4328 u102 102),(R Z7783 u31 31),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5159 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2412,Z6028,Z2412,Z2412⟩,⟨Z3352,(R Z6961 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z4519 u102 102),Z811,Z811⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5428 u93 93),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6312 u28 28) u80 80),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3572,Z7242,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38465 ok38465)
