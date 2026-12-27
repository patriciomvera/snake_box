import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28868 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879282806915083) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 1035922479141011500) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 134702925938750) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099008066820260004) (lf 936849888300892192) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1138699) (lf 1035930175722176523) (lf 1138699) (lf 1138699)) (node (lf 10846928735012479320070) (lf 105558217064502) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 7453340364479616499720) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058031) (lf 7969786166841337839658) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879587985) (lf 116557561380948) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 8412697184591615311930) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 7231889365801174908940) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941725) (lf 7674737351848366751806) (lf 1941725) (lf 1941725))) (node (node (lf 14563942537) (lf 8264979100320919928860) (lf 14563942537) (lf 14563942537)) (node (lf 9002857884217955877012) (lf 1080980466318344268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 50033349713947) (lf 7674566193072293806102) (lf 50033349713947) (lf 50033349713947)) (lf 3178801))) (node (node (node (lf 1138823) (lf 98965106786356) (lf 1138823) (lf 1138823)) (node (lf 12953329823) (lf 1008905279020384308) (lf 12953329823) (lf 12953329823)) (node (lf 3615931174303144902723) (lf 828743704423596040) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 1108012517094375590) (lf 8781559994178788212768) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95117487743109) (lf 1026926277485690944) (lf 95117487743109) (lf 95117487743109)) (node (lf 828759099600830600) (lf 5771984950) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333810761) (lf 7969930263337716285448) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129789796432) (lf 8781559999676346351658) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14161240211) (lf 126450683002891) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 8486457142587358347328) (lf 12819226791) (lf 12819226791)) (node (lf 131956429430928) (lf 7453367388276404027404) (lf 131956429430928) (lf 131956429430928)) (node (lf 3211529) (lf 7674755370644922777670) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 8855392004271011168284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34088820293674) (lf 8265123246295321624660) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101304989) (lf 891795196571336726) (lf 15101304989) (lf 15101304989)) (lf 3277145))) (node (node (node (lf 1409392645) (lf 1080962874132037643) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 1080962874132201524) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 7969687068957837836296) (lf 55530505183301) (lf 55530505183301)) (node (lf 60480320978986) (lf 7674737337554715590692) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187975) (lf 119856096297032) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 126450683002934) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173398212746) (lf 7453160222693544607756) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 811059) (lf 8781560002974881234992) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 1053965465221333003) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 131948912148552) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 828747003763834900) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 17594132414476) (lf 94562832269356) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953559227) (lf 1080990361923141718) (lf 12953559227) (lf 12953559227)) (node (lf 15101272273) (lf 7231889373497756303386) (lf 15101272273) (lf 15101272273)) (lf 810733704162213916))) (node (node (node (lf 73735) (lf 126453166161974) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 8265123228703135580212) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 7453250292487068925960) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177901) (lf 7674728331454972461094) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 116557561364556) (lf 2214731789) (lf 2214731789)) (node (lf 26391299260428) (lf 102259682246714) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731143) (lf 7453205258689818394636) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 108864000032838) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 1080992560946429963) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 1035947767908483144) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 7453367392674450538516) (lf 48934106488855) (lf 48934106488855)) (lf 3293473)) (node (node (lf 8117288054694580748428) (lf 1008900880974020652) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 34638576148511) (lf 134700241584150) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789603) (lf 7969903251635556663322) (lf 15369789603) (lf 15369789603)) (lf 1080949681804935196)))) (node (node (node (node (lf 155659) (lf 1026915279751708683) (lf 155659) (lf 155659)) (node (lf 1302679) (lf 8412724198492798189612) (lf 1302679) (lf 1302679)) (node (lf 106115557171377) (lf 1103500669249847366) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 7305766425083811184672) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 1080966174479351866) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 1026926274868150326) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852103) (lf 7674728314962298044424) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411994831) (lf 101166479114282) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 1008922874092453972) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 8855473085556978401338) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418129) (lf 765688909446594572) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577847487) (lf 909831585313407038) (lf 16577847487) (lf 16577847487))) (node (node (lf 972865490509791368) (lf 8412580074508629049372) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 65424633159703) (lf 1026943867054456908) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033282596890) (lf 7453250300183650320406) (lf 50033282596890) (lf 50033282596890)) (lf 3211583))) (node (node (node (lf 1204363) (lf 98965375254580) (lf 1204363) (lf 1204363)) (node (lf 15100813469) (lf 1080962874132054068) (lf 15100813469) (lf 15100813469)) (node (lf 15235326147) (lf 7969660047360073564168) (lf 15235326147) (lf 15235326147)) (node (lf 7047274597) (lf 7453232293481722200100) (lf 7047274597) (lf 7047274597))) (node (node (lf 702640716170477700) (lf 1080969471201902603) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101166882275464) (lf 126450682921014) (lf 101166882275464) (lf 101166882275464)) (node (lf 1663051) (lf 1071931485487693832) (lf 1663051) (lf 1663051)) (node (lf 132507192107185) (lf 972878686393663536) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46731190509587) (lf 1008926172627337306) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446959) (lf 8412724209487914467392) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933443) (lf 891789699013197836) (lf 5704933443) (lf 5704933443)) (node (lf 3178765) (lf 7969930297422576746566) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 8412724189696705167388) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559979) (lf 8855446078252865290324) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843407) (lf 972859989864153110) (lf 1843407) (lf 1843407)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 105557411676171) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 1035926877187440692) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 7674566185375712411656) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307900137643) (lf 909817291662245924) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302667) (lf 125351037042699) (lf 1302667) (lf 1302667)) (node (lf 8633859947400709554314) (lf 1035947767908483126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 6125012663782550487052) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 8781623053369664536624) (lf 2007267) (lf 2007267))) (node (node (lf 14295474325) (lf 1080987065200279648) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607917) (lf 1026937269984591944) (lf 132504104607917) (lf 132504104607917)) (node (lf 48384216432660) (lf 6272613642368306118676) (lf 48384216432660) (lf 48384216432660)) (lf 3227927)) (node (node (lf 88521223397517) (lf 1026915279751790636) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559221) (lf 8486529217773582450784) (lf 12953559221) (lf 12953559221)) (node (lf 123709890896033) (lf 828759098794573850) (lf 123709890896033) (lf 123709890896033)) (lf 85771235688476))) (node (node (node (lf 1122439) (lf 864793387331960843) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 8412724202890844700724) (lf 12148121765) (lf 12148121765)) (node (lf 56630151012419) (lf 7453277314084833198088) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856929895) (lf 7674737338654227218470) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 123154631229516) (lf 3288473609) (lf 3288473609)) (node (lf 103915460059301) (lf 1008908577555415098) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 8781370831999322030092) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 111063023288394) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376981) (lf 8855211860285916020764) (lf 12416376981) (lf 12416376981)) (node (lf 837768498751226002) (lf 1035951066443415624) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348821) (lf 7969885233938512265236) (lf 53332287348821) (lf 53332287348821)) (lf 3309861)) (node (node (lf 8117414157133615890572) (lf 94563771973676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575611) (lf 134700510019610) (lf 12953575611) (lf 12953575611)) (node (lf 15772442787) (lf 7305649331493499338784) (lf 15772442787) (lf 15772442787)) (lf 94567328563244)))) (node (node (node (node (lf 548883) (lf 1053936880133685292) (lf 548883) (lf 548883)) (node (lf 10625612834976808796176) (lf 8486529189186280128556) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194305118368) (lf 7231754255613330292744) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273252903) (lf 7969876233336327274528) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 105562445021248) (lf 1663115) (lf 1663115)) (node (lf 11208532105) (lf 5771952182) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964745) (lf 7674737322161552801800) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 882798992432857130) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 1035944471856726100) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 1008911876090298432) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 882806691430170636) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320413320) (lf 1008892084880998428) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953526453) (lf 1080989262411497548) (lf 12953526453) (lf 12953526453)) (node (lf 14698569931) (lf 936849887629803542) (lf 14698569931) (lf 14698569931)) (lf 3227975))) (node (node (node (lf 1597587) (lf 1008905281906409524) (lf 1597587) (lf 1597587)) (node (lf 12953329809) (lf 98961147363380) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 7453160220494521352200) (lf 14161633475) (lf 14161633475)) (node (lf 7047274569) (lf 7969786163542802956324) (lf 7047274569) (lf 7047274569))) (node (node (lf 139275) (lf 116553870278663) (lf 139275) (lf 139275)) (node (lf 32438613270563) (lf 1008922871206674486) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829040083011) (lf 7453151215494289850380) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507124990128) (lf 7453367408067613327408) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46732801187861) (lf 1035947770391609434) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 8855473088855513284672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102157552558725185994768402) (lf 909804097522712588) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3162383) (lf 1071965570348154950) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 8855464061865049227292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 8855473099850629562452) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159933730974) (lf 7453205266386399789082) (lf 123159933730974) (lf 123159933730974)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 9328754742) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 8412670159695316156468) (lf 1351717) (lf 1351717)) (node (lf 125357547602052) (lf 7453223270889304653832) (lf 125357547602052) (lf 125357547602052)) (node (lf 1071986469458690218) (lf 7453277330577507614758) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433735) (lf 128651921014856) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 1053965465221333046) (lf 1417261) (lf 1417261)) (node (lf 42336164282380) (lf 7305604284502109274124) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023603) (lf 891820490707484740) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626117) (lf 1080989263955099748) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686353) (lf 119852807929928) (lf 16174686353) (lf 16174686353)) (node (lf 119311307415701) (lf 8781370836397368541204) (lf 119311307415701) (lf 119311307415701)) (lf 3195163)) (node (node (lf 88521223348365) (lf 8264979109117012951084) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 8855473108646722584676) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 909828290133966874) (lf 6913040483) (lf 6913040483)) (lf 85771235803164))) (node (node (node (lf 1122313) (lf 102259682131979) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 8486529193584326639668) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 882806691161735176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503521126143666798638) (lf 7969903258232626429990) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5436219409) (lf 126452897726540) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577741) (lf 1080966172667084858) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695943) (lf 6272640659568023879692) (lf 1695943) (lf 1695943)) (node (lf 7986815065) (lf 1071971072872398928) (lf 7986815065) (lf 7986815065))) (node (node (lf 14563860617) (lf 85766739247132) (lf 14563860617) (lf 14563860617)) (node (lf 29140413874196) (lf 1053967664244621384) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287332425) (lf 909808495569223700) (lf 53332287332425) (lf 53332287332425)) (lf 3260711)) (node (node (lf 4228128799) (lf 1080958476085723180) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 134701181108260) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 828755800662294560) (lf 57731139018789) (lf 57731139018789)) (lf 864785695783780396)))) (node (node (node (node (lf 1138821) (lf 837768490630152203) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516209168) (lf 98961147215924) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1597507) (lf 7969624018563054534664) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 891800694129475616) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 981890281211904064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 126450682888246) (lf 12416589989) (lf 12416589989)) (node (lf 44535120437257) (lf 7674755336560062316552) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913489) (lf 891806191687614506) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 123154362794070) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 1080969471201968192) (lf 16040468655) (lf 16040468655)) (node (lf 123159329751184) (lf 972878683977744396) (lf 123159329751184) (lf 123159329751184)) (node (lf 3293443) (lf 936856481612562500) (lf 3293443) (lf 3293443))) (node (node (lf 32437673615379) (lf 1080949679992700956) (lf 32437673615379) (lf 32437673615379)) (node (lf 1531963) (lf 1026937269984608340) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 7969876227838769135638) (lf 15101305051) (lf 15101305051)) (lf 3195211))) (node (node (node (lf 872488965) (lf 1035926877187244043) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624773776) (lf 1008905279020531764) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 42336097181763) (lf 6272586614173472079880) (lf 42336097181763) (lf 42336097181763)) (node (lf 7584161865) (lf 101166076461092) (lf 7584161865) (lf 7584161865))) (node (node (lf 647179) (lf 9060401224) (lf 647179) (lf 647179)) (node (lf 90068884532267570048622602) (lf 1080980466318344246) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314800843) (lf 5682272791614206427148) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 7969885249331675054128) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 1026943869671735392) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783085) (lf 123151745384520) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 972854492306014220) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 972891875701358672) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 810742496698466348) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221082) (lf 1080987063388209238) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510280736) (lf 7453223280784909303834) (lf 6510280736) (lf 6510280736)) (lf 123154362793995))) (node (node (node (lf 11074183301) (lf 9328836662) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 1026919677798563892) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 7674593206973476683784) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 972878685722574886) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695919) (lf 131950455947336) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 1053968763756265526) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8781343810401557757964) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 107764488405060) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 1053968765970890854) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 128649974693960) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 7453277320681902964756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178785)) (node (node (lf 121506840682637) (lf 94563100852268) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244535) (lf 1103500665089097736) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024035) (lf 882790196339834906) (lf 6913024035) (lf 6913024035)) (lf 1035913685262712860))) (node (node (node (lf 1188989884648439812) (lf 981886982677020730) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 125906229436549) (lf 102259413696566) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 972878683709308936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 972868785957175334) (lf 16175194347) (lf 16175194347))) (node (node (lf 14026940557) (lf 128652189450316) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486564) (lf 8265096210403906191418) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 747674510937079820) (lf 53331750412365) (lf 53331750412365)) (node (lf 852056) (lf 7453367415764194721854) (lf 852056) (lf 852056))) (node (node (lf 12416360585) (lf 1026906483658768412) (lf 12416360585) (lf 12416360585)) (node (lf 103916265447573) (lf 1080992560946430024) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438565960) (lf 828747003898052630) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3195179)) (node (node (lf 10805829787) (lf 8855392013067104190508) (lf 10805829787) (lf 10805829787)) (node (lf 4362584112) (lf 134701986414640) (lf 4362584112) (lf 4362584112)) (node (lf 57181383196708) (lf 7305703374689027883040) (lf 57181383196708) (lf 57181383196708)) (lf 94563100622859))))) (node (node (node (node (node (lf 155653) (lf 981879286095626284) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 1053936877918928940) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 1103496271069052996) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099004218327990436) (lf 972878685319921696) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 1035930178205564986) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 954868679756480566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 855758702970912776) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194319) (lf 891813892698193962) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 981901276328181844) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 8412724206189379584058) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 7305676342096147333132) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 7969885257028256448574) (lf 1941693) (lf 1941693))) (node (node (lf 14564139169) (lf 8412553052910864777244) (lf 14564139169) (lf 14564139169)) (node (lf 9002857885867424645268) (lf 123151745466444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107578442) (lf 7453223278585886048278) (lf 6107578442) (lf 6107578442)) (lf 3211569))) (node (node (node (lf 1204359) (lf 98960878764043) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 1026919677798301748) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 7305577260705321746440) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 936836690403262496) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293082253) (lf 1035933474257109003) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882275492) (lf 119852807847990) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933703852041) (lf 936823496263729160) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129789796400) (lf 972870984980430890) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 7748434236364146507923) (lf 131950455947350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 1008911876090413120) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 882782499758440460) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 7969903275824812474438) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 1008892084881113116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293658) (lf 8412724220483030745172) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832803997) (lf 7674755344256643710998) (lf 14832803997) (lf 14832803997)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1080962875944468532) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 98961818484788) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 693629116385280008) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320782378) (lf 7969885242734605287460) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1302673) (lf 123154362794056) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 128649974693942) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478159274122) (lf 675616916899020812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 7969930285327948841008) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 1053965467436007520) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 116554004594760) (lf 12953460909) (lf 12953460909)) (node (lf 48384216547396) (lf 7453178241490100633620) (lf 48384216547396) (lf 48384216547396)) (lf 3293461)) (node (node (lf 15944663597068) (lf 94563100704812) (lf 15944663597068) (lf 15944663597068)) (node (lf 12685107381) (lf 8412724223781565628506) (lf 12685107381) (lf 12685107381)) (node (lf 15101272225) (lf 7305676349792728727578) (lf 15101272225) (lf 15101272225)) (lf 85771235541020))) (node (node (node (lf 188423) (lf 128652189450294) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 8412697181293080428596) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 7969759126551875895304) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 7969876236634862157862) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 9328836684) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 954865381221662778) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 7674566187574735667212) (lf 14027448523) (lf 14027448523)) (node (lf 974951) (lf 1071965575314260038) (lf 974951) (lf 974951))) (node (node (lf 86871553228934) (lf 1080992562758418538) (lf 86871553228934) (lf 86871553228934)) (node (lf 12148170899) (lf 1053962166686400584) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 7674728321559367811092) (lf 65426780905495) (lf 65426780905495)) (lf 3326241)) (node (node (lf 8117414157133615939732) (lf 1026915279751938092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732417495893935505438) (lf 1103475377529241626) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772475619) (lf 909811794104107034) (lf 15772475619) (lf 15772475619)) (lf 810742500255236140)))) (node (node (node (node (lf 286731) (lf 1026915282369413164) (lf 286731) (lf 286731)) (node (lf 1564831) (lf 8486511174787770613804) (lf 1564831) (lf 1564831)) (node (lf 106115557105825) (lf 134703462809670) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273482279) (lf 7453340377673756033056) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1155211) (lf 105562176553024) (lf 1155211) (lf 1155211)) (node (lf 1035923583015338118) (lf 1053947873035026486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 7969876220142187741192) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411994799) (lf 7453340383171314171946) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570207763) (lf 1026937272333533268) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 954868679756546112) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 7453277316283856453644) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023615) (lf 8781560010671462629438) (lf 2023615) (lf 2023615))) (node (node (lf 972878685320429716) (lf 85767007830044) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 531458844581576742) (lf 1035951066443415628) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14832853195) (lf 7453277321781414592534) (lf 14832853195) (lf 14832853195)) (lf 3350935))) (node (node (node (lf 1335435) (lf 954862086377865268) (lf 1335435) (lf 1335435)) (node (lf 106113677893777) (lf 837768491569725492) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 666607518621007880) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 7453250307880231714852) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 774698310208405636) (lf 1080969473014235200) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101166882259080) (lf 131948912148534) (lf 101166882259080) (lf 101166882259080)) (node (lf 50033081294923) (lf 6272559594774731063308) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507191877809) (lf 101166881767472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122323) (lf 1026940568519524363) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 8855446067257749012544) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 8781541968785162420236) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 936857581124190278) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 8486511165991677591580) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 8486529211176512684116) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843359) (lf 6272613645666841002010) (lf 1843359) (lf 1843359)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 105562444922934) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 1080962874132234292) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 7969714090555602108424) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962027) (lf 936838889426518052) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 125353654517832) (lf 1433739) (lf 1433739)) (node (lf 8633913991695816810634) (lf 1053962166686400566) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 6272586616372495335436) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 891817192172601406) (lf 2007219) (lf 2007219))) (node (node (lf 12147925125) (lf 1035953265466703883) (lf 12147925125) (lf 12147925125)) (node (lf 132503030833297) (lf 1035944469373550664) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530437) (lf 828750302298767380) (lf 119311307530437) (lf 119311307530437)) (lf 3277079)) (node (node (lf 86322065875085) (lf 1035922479140749356) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 8634103170363527299168) (lf 12953559213) (lf 12953559213)) (node (lf 123709622460577) (lf 7453277323980437848090) (lf 123709622460577) (lf 123709622460577)) (lf 85771235721244))) (node (node (node (lf 1237127) (lf 864793392365174842) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 8486511179185817124916) (lf 11611185285) (lf 11611185285)) (node (lf 56630687883331) (lf 7969786148149640167432) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856897103) (lf 7969885243834116915238) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5435957257) (lf 125353386082380) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511141) (lf 1026922976333332538) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 7453223273088327909388) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 1071967774337515594) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764233) (lf 810733699665920028) (lf 10805764233) (lf 10805764233)) (node (lf 29140480991253) (lf 1053965465221333064) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401685) (lf 891794097059708948) (lf 5973401685) (lf 5973401685)) (lf 3162407)) (node (node (lf 1302559) (lf 1008900880974053420) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1103490771094913056) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 7453223284083444187168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 837764092583575563)))) (node (node (node (node (lf 548899) (lf 1080958476085461003) (lf 548899) (lf 548899)) (node (lf 10625756950164884652048) (lf 8855464070661142249516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 869299194305052832) (lf 7305541231908302716936) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029808136231) (lf 7453376406470775062560) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 954868679756480523) (lf 1155085) (lf 1155085)) (node (lf 12416589991) (lf 119852807815222) (lf 12416589991) (lf 12416589991)) (node (lf 57729259986953) (lf 7969885227341442498568) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 7453376411968333201450) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 1053958870366240852) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 1026926274868215872) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 891813890684928012) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195139) (lf 891820485338775620) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1026906483658915868) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1080990361923141708) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 101165136936982) (lf 14698569883) (lf 14698569883)) (lf 3260743))) (node (node (node (lf 1597603) (lf 1026919677798285323) (lf 1597603) (lf 1597603)) (node (lf 15100813457) (lf 954862082686779444) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 7674521149379438624776) (lf 15235375299) (lf 15235375299)) (node (lf 7584161893) (lf 909828290805055524) (lf 7584161893) (lf 7584161893))) (node (node (lf 253969) (lf 116557292929096) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 1026937269984591926) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 7674512144379207122956) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919390896) (lf 7969876242132420296752) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46732801122309) (lf 1053962168901124186) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124826914795126800) (lf 116553870311496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 8781559983183671934988) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 7969930299621600002122) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539944263818) (lf 8855473069064303984668) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 1026940568519524438) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 7674566195271317061658) (lf 1843297) (lf 1843297)) (lf 9328574471))) (node (node (node (lf 10000375941) (lf 116557561364534) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338083) (lf 8486457135990288580660) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026937276495052932) (lf 7969732104954111623176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071986469458493610) (lf 891813892429758502) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695879) (lf 128649974579211) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 1080987063388209206) (lf 26941055131685) (lf 26941055131685)) (node (lf 43985633050636) (lf 7453178237092054122508) (lf 43985633050636) (lf 43985633050636)) (node (lf 1859795) (lf 909834889216999492) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 1080989262411497483) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607889) (lf 123151745466440) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330671253) (lf 7453223277486374420500) (lf 121510330671253) (lf 121510330671253)) (lf 3244315)) (node (node (lf 103914654638229) (lf 8412553061706957799468) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 8855491123045232099428) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 972878684917268506) (lf 7181475939) (lf 7181475939)) (lf 981870490002604060))) (node (node (node (lf 1188959098322862084) (lf 102263910137914) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 8855464075059188760628) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768159698950) (lf 891813890416492552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503521126143398363182) (lf 909818391173873702) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9731940489) (lf 126450682920971) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 102260353368122) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 7305658327697637818380) (lf 16040714439) (lf 16040714439)) (node (lf 7919698008) (lf 118759604682840) (lf 7919698008) (lf 7919698008))) (node (node (lf 10805747849) (lf 85767007682588) (lf 10805747849) (lf 10805747849)) (node (lf 3557064724) (lf 1080989262411497544) (lf 3557064724) (lf 3557064724)) (node (lf 6510288981) (lf 8781559987581718446100) (lf 6510288981) (lf 6510288981)) (lf 3309863)) (node (node (lf 2080595991) (lf 954857684774584364) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299262110) (lf 1103492970520854566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383442500) (lf 7305676353091263610912) (lf 57181383442500) (lf 57181383442500)) (lf 94567060275244)))) (node (node (node (node (lf 1204357) (lf 837768496066019380) (lf 1204357) (lf 1204357)) (node (lf 10805829789) (lf 954862082686631988) (lf 10805829789) (lf 10805829789)) (node (lf 4765294659) (lf 630578721601978376) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 7674755349754201849888) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 1008911876090232843) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 128649974579254) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745221) (lf 7969903241739952013320) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913457) (lf 7674755355251759988778) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 123154631229526) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 954868679890862144) (lf 11745452199) (lf 11745452199)) (node (lf 131955422773392) (lf 101164465848332) (lf 131955422773392) (lf 131955422773392)) (node (lf 3318163) (lf 972885278631592004) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 954848888681562140) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 1035944469373567060) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 7453376400973216923670) (lf 14832853205) (lf 14832853205)) (lf 3244369))) (node (node (node (lf 1409359877) (lf 1035926879670681652) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 1026919677798449204) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 7305604282303086018568) (lf 46734412128323) (lf 46734412128323)) (node (lf 1925227) (lf 7453340379872779288612) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 5771952139) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 119852807929910) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 5903633720499123699724) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 7674755358550294872112) (lf 974931) (lf 974931))) (node (node (lf 12147925139) (lf 1035951068658057312) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849709) (lf 125351037075528) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 1071933684510949388) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 8781623070961850581072) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 8043591158634331406380) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844155546) (lf 1035953265466703958) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510215200) (lf 828753601236353050) (lf 6510215200) (lf 6510215200)) (lf 126452897726475))) (node (node (node (lf 13221666949) (lf 119856096297014) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 1035926877187522612) (lf 55528894275589) (lf 55528894275589)) (node (lf 43435608825923) (lf 7969741112153366380552) (lf 43435608825923) (lf 43435608825923)) (node (lf 15906726117) (lf 101166210678822) (lf 15906726117) (lf 15906726117))) (node (node (lf 7600842271574581133446) (lf 131948912115723) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26391299309604) (lf 1080990361923141686) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449747535) (lf 6272613637970259607564) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 909835988728627270) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856606773254) (lf 1080990363466727526) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 131948912230472) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 891813891221798932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211553)) (node (node (lf 103914386137229) (lf 954857684640268332) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244527) (lf 134699302060040) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504023779) (lf 7453376403172240179226) (lf 15504023779) (lf 15504023779)) (lf 1035913683047514123))) (node (node (node (lf 1188989885118226438) (lf 1008908580441292858) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8412526040113556504708) (lf 102260353220662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 101164197412872) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192090799) (lf 7010555475006696325162) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715081) (lf 131948912148491) (lf 10805715081) (lf 10805715081)) (node (lf 8707655931444491223180) (lf 8486457139288823463994) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 8781397853597086302220) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007277) (lf 7969876249829001691198) (lf 2007277) (lf 2007277))) (node (node (lf 14563844233) (lf 1035913683047727132) (lf 14563844233) (lf 14563844233)) (node (lf 9002857885867424759972) (lf 116554004594764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272277) (lf 7453178242589612261398) (lf 15101272277) (lf 15101272277)) (lf 3244331)) (node (node (lf 10805829783) (lf 981879282807259180) (lf 10805829783) (lf 10805829783)) (node (lf 4362584096) (lf 134703731900490) (lf 4362584096) (lf 4362584096)) (node (lf 125909316706469) (lf 7453277327278972731424) (lf 125909316706469) (lf 125909316706469)) (lf 954857688331354156))))) (node (node (node (node (node (lf 286725) (lf 1008900880973791243) (lf 286725) (lf 286725)) (node (lf 1302683) (lf 1080958476085805100) (lf 1302683) (lf 1302683)) (node (lf 106115691389089) (lf 1103500669115629636) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074083391570215076) (lf 101165808025632) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 1053944576715079738) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 105558888153142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 7305793433487435923464) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 909828291207708714) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027202705) (lf 1008922871206674439) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 8486529196882861523002) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 7453250294686092181516) (lf 62127843418185) (lf 62127843418185)) (node (lf 1810621) (lf 891817186803892286) (lf 1810621) (lf 1810621))) (node (node (lf 14564139145) (lf 8855274910680699322396) (lf 14564139145) (lf 14564139145)) (node (lf 30239992635415) (lf 125351037157452) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107578394) (lf 7453232285785140805654) (lf 6107578394) (lf 6107578394)) (lf 3244337))) (node (node (node (lf 1335431) (lf 98965375221812) (lf 1335431) (lf 1335431)) (node (lf 10805813393) (lf 1035926877187260468) (lf 10805813393) (lf 10805813393)) (node (lf 13624713411) (lf 7453151213295266594824) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 8781587015776552484896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 1035933476740448320) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768164659336) (lf 123151745384502) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874249) (lf 972852293282758664) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129789599792) (lf 891813893100847152) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1220629) (lf 131948912230411) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 1026926274868330560) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 7453376395475658784780) (lf 5839167571) (lf 5839167571)) (node (lf 3260681) (lf 909835983359918150) (lf 3260681) (lf 3260681))) (node (node (lf 102815008792731) (lf 1026906483659030556) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088820228122) (lf 8486511196778003169364) (lf 34088820228122) (lf 34088820228122)) (node (lf 1008927827197329564) (lf 909809595080851478) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3244399))) (node (node (node (lf 4630618117) (lf 102258474139659) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 1008905279020564532) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 7305631303900850290696) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830449360938) (lf 7674755351953225105444) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1433745) (lf 123154631229512) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 131948912230454) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 8781325796003048243212) (lf 44535388921925) (lf 44535388921925)) (node (lf 64877763379250) (lf 936845486496284720) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10537312389) (lf 1080987064931844192) (lf 10537312389) (lf 10537312389)) (node (lf 11879686289) (lf 981901273039798344) (lf 11879686289) (lf 11879686289)) (node (lf 48384216547348) (lf 7969687075554907602964) (lf 48384216547348) (lf 48384216547348)) (lf 3162391)) (node (node (lf 17594132365324) (lf 954857684640120876) (lf 17594132365324) (lf 17594132365324)) (node (lf 12685107373) (lf 8855464095949909688410) (lf 12685107373) (lf 12685107373)) (node (lf 15101206689) (lf 7453250302382673575962) (lf 15101206689) (lf 15101206689)) (lf 864776894657298443))) (node (node (node (lf 319495) (lf 131948911968267) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 8486484157588052852788) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 765686710423339016) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080994218402152620) (lf 882796793409601574) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5435957261) (lf 119856096297036) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511147) (lf 102260353335354) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448519) (lf 7969714092754625363980) (lf 14027448519) (lf 14027448519)) (node (lf 974935) (lf 936859785516154954) (lf 974935) (lf 974935))) (node (node (lf 10805764245) (lf 774704902646890524) (lf 10805764245) (lf 10805764245)) (node (lf 12550824099) (lf 1080983764853276744) (lf 12550824099) (lf 12550824099)) (node (lf 531473140380483654) (lf 7453376399873705295892) (lf 531473140380483654) (lf 531473140380483654)) (lf 3195173)) (node (node (lf 8117414157133615939724) (lf 1035922479140896812) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691405487) (lf 134702523695130) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 936833391868379162) (lf 15504007363) (lf 15504007363)) (lf 94567060127788)))) (node (node (node (node (lf 548875) (lf 1035922481355735084) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 8634085127377715462188) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 134703731245130) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 7305793446681575456800) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1269899) (lf 105562444988480) (lf 1269899) (lf 1269899)) (node (lf 11879637157) (lf 5100863542) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 882780300735184904) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 7453367404769078444074) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812127763) (lf 1026937272601968724) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 105558888218688) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 7969786150348663422988) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958079) (lf 972881980096708670) (lf 1958079) (lf 1958079))) (node (node (lf 972878684649324680) (lf 954848888547246108) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 531458844581576726) (lf 1080987063388209228) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14832853147) (lf 891813891356016662) (lf 14832853147) (lf 14832853147)) (lf 3195205))) (node (node (node (lf 1597579) (lf 98965375336500) (lf 1597579) (lf 1597579)) (node (lf 123705863938193) (lf 864790089333997620) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (node (lf 7584161895) (lf 7969759141945038684196) (lf 7584161895) (lf 7584161895))) (node (node (lf 774704907479523466) (lf 9060319304) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1400875) (lf 116554004594742) (lf 1400875) (lf 1400875)) (node (lf 58829174317131) (lf 828743704692031500) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057660081) (lf 7305766433879904206896) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29139004465157) (lf 1026940571136852058) (lf 29139004465157) (lf 29139004465157)) (node (lf 62125695672337) (lf 8486529200181396406336) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151171) (lf 7674755338759085572108) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 972886378143219782) (lf 3244301) (lf 3244301))) (node (node (lf 102815008776339) (lf 8855446047466539712540) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399583387) (lf 8855464092651374805076) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794255) (lf 828750302701420570) (lf 1794255) (lf 1794255)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 9060286518) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 954862082821095476) (lf 15235113123) (lf 15235113123)) (node (lf 125358554259650) (lf 720650714149552136) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407411765419) (lf 972867686445547556) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 126452897726536) (lf 1695883) (lf 1695883)) (node (lf 8633913990596238000266) (lf 1026943867054456886) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43985633099844) (lf 828747003226963980) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023651) (lf 909831590682116158) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 1035953267949748324) (lf 14295408773) (lf 14295408773)) (node (lf 12953460881) (lf 1053958868151468104) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 7453205263087864905748) (lf 117112149942421) (lf 117112149942421)) (lf 3293463)) (node (node (lf 103914386186389) (lf 1053936877918666796) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559197) (lf 8855464099248444571744) (lf 12953559197) (lf 12953559197)) (node (lf 1013430876934635680) (lf 882806692369694746) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 954848892238331932))) (node (node (node (lf 1368199) (lf 102263641669690) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 8634085131775761973300) (lf 15369347237) (lf 15369347237)) (node (lf 56630687948871) (lf 792708308187611144) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 891803992664358950) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288604689) (lf 125351037075467) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 1035930175722291258) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 7674584201973245181964) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 972891881070067792) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458903) (lf 8412526031313100505116) (lf 12416458903) (lf 12416458903)) (node (lf 3557179428) (lf 1080987063388209224) (lf 3557179428) (lf 3557179428)) (node (lf 6510288983) (lf 7674755343157132083220) (lf 6510288983) (lf 6510288983)) (lf 3211559)) (node (node (lf 2214846491) (lf 1026915279751970860) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 1103492970118201376) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 7305658338692754096160) (lf 1876069) (lf 1876069)) (lf 837764098019508268)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958477897957420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225564) (lf 8855473077860397006892) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 869299194036617376) (lf 7453115184498247565320) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 7674737335355692335136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217707533) (lf 954868683447631936) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879637129) (lf 123151745351734) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852101) (lf 891787499989942280) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855513644349823500462) (lf 7674737340853250474026) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 1080980468130512980) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 1035933474257174592) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 909828289194442764) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227907) (lf 909834883848290372) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 1035913683047874588) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515701) (lf 981901273039814740) (lf 1515701) (lf 1515701)) (node (lf 14698504347) (lf 1071957876451164182) (lf 14698504347) (lf 14698504347)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 1026919680415924276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 98961818452020) (lf 15101075617) (lf 15101075617)) (node (lf 8338874188302428700867) (lf 7969669054559328321544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 936849888569327652) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385041) (lf 116553870278667) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 1035944469373550646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 7969660049559096819724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124760752) (lf 7453376415266868084784) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10182836931262867980292) (lf 1080983766665396314) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11216124835161333678096) (lf 5771984968) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916739) (lf 936825695286984716) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 936859780147445834) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 810742494550982700) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 1026943867054456918) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 7969714100451206758426) (lf 53332287299617) (lf 53332287299617)) (lf 9060319243))) (node (node (node (lf 11074117765) (lf 9060401206) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 981883680853770292) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276495052932) (lf 7305658325498614562824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1062978719843958954) (lf 909828290939273254) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433759) (lf 128652189450312) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 1035953265466703926) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 7969687071156861091852) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 936856486981271620) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283269) (lf 1080989264223535204) (lf 117110136283269) (lf 117110136283269)) (node (lf 8855301943827497320592) (lf 125351037157448) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834406084) (lf 7453232284685629177876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277083)) (node (node (lf 121506840682645) (lf 864785691287486508) (lf 121506840682645) (lf 121506840682645)) (node (lf 7084401006900703232156) (lf 1103489669972656136) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7181492323) (lf 7453340374375221149722) (lf 7181492323) (lf 7181492323)) (lf 1008892087766876188))) (node (node (node (lf 9740205138888510980100) (lf 954865384912748602) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517413499013) (lf 8855473082258443518004) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486173379) (lf 909828288926007304) (lf 127007486173379) (lf 127007486173379)) (node (lf 13503516619794991923246) (lf 8781559997477323096102) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715085) (lf 126453166161996) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 1008908577555447866) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958095) (lf 7453232280287582666764) (lf 1958095) (lf 1958095)) (node (lf 966760) (lf 1071975470918910040) (lf 966760) (lf 966760))) (node (node (lf 12416458901) (lf 954848888547098652) (lf 12416458901) (lf 12416458901)) (node (lf 101716973740181) (lf 1053968763756265544) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385289) (lf 936830093333495828) (lf 5973385289) (lf 5973385289)) (lf 3326247)) (node (node (lf 4228112411) (lf 8265096202707324796972) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 134701315325990) (lf 1581121) (lf 1581121)) (node (lf 57181383442468) (lf 7453250305681208459296) (lf 57181383442468) (lf 57181383442468)) (lf 94562832187403)))) (node (node (node (node (lf 1335429) (lf 864790088797028363) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 98961818304564) (lf 106113677910173) (lf 106113677910173)) (node (lf 5570601027) (lf 5534689829625983565832) (lf 5570601027) (lf 5570601027)) (node (lf 1108016365720846502) (lf 7969903254934091546656) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 1008911878976176192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416491657) (lf 131948912115766) (lf 12416491657) (lf 12416491657)) (node (lf 48933166948361) (lf 909801898499457032) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856716849) (lf 7969903260431649685546) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 125351037157387) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 8265096213702441074752) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 7453340366678639755276) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326211) (lf 8781623064364780814404) (lf 3326211) (lf 3326211))) (node (node (lf 85231410240267290920763402) (lf 8265096193911231774748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 1053958868151484500) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 7674737329858134196246) (lf 14832853149) (lf 14832853149)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 1053941275965161483) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 1035926877187407924) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 7453178234893030866952) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076604459) (lf 7453367401470543560740) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 9328836680) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 123151745466422) (lf 129204361732267) (lf 129204361732267)) (node (lf 981897982089117834) (lf 7231799293808627335180) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 7969903263730184568880) (lf 974899) (lf 974899))) (node (node (lf 14295408787) (lf 1035951066443415563) (lf 14295408787) (lf 14295408787)) (node (lf 12953460911) (lf 126450682921032) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 7453160227091591118868) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 1071975465952804952) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 8412526040109193527340) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 1053967664244621398) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332220182560) (lf 7453232287984164061210) (lf 53332220182560) (lf 53332220182560)) (lf 131950455947275))) (node (node (node (lf 13221798021) (lf 123154631229494) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 1053941275965440052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47833655337027) (lf 747672311913824264) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906726061) (lf 1071957877524906022) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 131950724382792) (lf 1187857) (lf 1187857)) (node (lf 26391299309580) (lf 864793387868880954) (lf 26391299309580) (lf 26391299309580)) (node (lf 5302214727) (lf 828750301761896460) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 936857586492899398) (lf 2007253) (lf 2007253))) (node (node (lf 10256777031044682629126) (lf 1080990361923141643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959873587) (lf 1008926169741606984) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 909828289731313684) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244321)) (node (node (lf 121506572181645) (lf 94563771940908) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356211759) (lf 1103466580496564236) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 7674737332057157451802) (lf 15772459235) (lf 15772459235)) (lf 1035913685531148316))) (node (node (node (lf 1122437) (lf 1026922976333217803) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 1053944574500094006) (lf 1368103) (lf 1368103)) (node (lf 126457663250566) (lf 1071957875511640072) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175194343) (lf 7305703380186586021930) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456905) (lf 131950724382796) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486540) (lf 8855392020763685584954) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 6494019602851450667020) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 882809987549134910) (lf 2007261) (lf 2007261))) (node (node (lf 14564139157) (lf 1053928081825644572) (lf 14564139157) (lf 14564139157)) (node (lf 9002857885867424759956) (lf 1008922871206674508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15034163412) (lf 7305631311597431685142) (lf 15034163412) (lf 15034163412)) (lf 3260715)) (node (node (lf 12819112095) (lf 1008900880974135340) (lf 12819112095) (lf 12819112095)) (node (lf 35738289045536) (lf 16443179112) (lf 35738289045536) (lf 35738289045536)) (node (lf 130307497435301) (lf 891813892027105312) (lf 130307497435301) (lf 130307497435301)) (lf 94567060389932))))) (node (node (node (node (node (lf 548869) (lf 1008900883859898412) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 8265123224305089069100) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 134703328591940) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820014244) (lf 1071957877122252832) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 352267) (lf 1080966172666970123) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 981890277923356726) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 7453367386077380771848) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943847) (lf 972878685991010346) (lf 16040943847) (lf 16040943847))) (node (node (lf 1543675923) (lf 1008922871206674443) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 8855464078357723643962) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 7969759128750899150860) (lf 62128917192781) (lf 62128917192781)) (node (lf 134156258083004) (lf 7674755366246876266558) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 828750302433935496) (lf 864776895194464284) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638307581975) (lf 131948912230476) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107512858) (lf 6494019608349008805910) (lf 6107512858) (lf 6107512858)) (lf 3309873))) (node (node (node (lf 1597575) (lf 98961147199499) (lf 1597575) (lf 1597575)) (node (lf 12953329821) (lf 1053941275965177908) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 7674512142180183867400) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 972865487422292000) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6346382602072256233604) (lf 1053947875249963072) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166211170440) (lf 125351037075510) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745161) (lf 8781623031379431981064) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192107217) (lf 909828291610361904) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139004465171) (lf 131950724382806) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 1080969471202082880) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7674737324360576057356) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 8781560015069509140550) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 1080949679992782876) (lf 102814874558611) (lf 102814874558611)) (node (lf 32438948806682) (lf 8634085149367948017748) (lf 32438948806682) (lf 32438948806682)) (node (lf 1843419) (lf 936831192845123606) (lf 1843419) (lf 1843419)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 102263909990454) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 1026919677798481972) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 7453205256490795139080) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407546245291) (lf 7969903257133114802212) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695889) (lf 125353386082376) (lf 1695889) (lf 1695889)) (node (lf 6862972516324592599178) (lf 1008926169741606966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 5903651734897633214476) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 972874283515314224) (lf 2023669) (lf 2023669))) (node (node (lf 12147990677) (lf 1080987063388209163) (lf 12147990677) (lf 12147990677)) (node (lf 16174686381) (lf 1008922871206674504) (lf 16174686381) (lf 16174686381)) (node (lf 46734747664404) (lf 8781343814799604269076) (lf 46734747664404) (lf 46734747664404)) (lf 3211543)) (node (node (lf 88521223397525) (lf 94563771793452) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107357) (lf 8855473103149164445786) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961617) (lf 7674611231267590848538) (lf 123709890961617) (lf 123709890961617)) (lf 864776899690758172))) (node (node (node (lf 581639) (lf 131950724382774) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 8855419039062914973748) (lf 125906229436579) (lf 125906229436579)) (node (lf 47834057990211) (lf 7305703361494888349704) (lf 47834057990211) (lf 47834057990211)) (node (lf 1957999) (lf 7453376409769309945894) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 123154362794060) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 981886979388538938) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 720652913172807692) (lf 1712335) (lf 1712335)) (node (lf 974903) (lf 972888582535184458) (lf 974903) (lf 974903))) (node (node (lf 10134659209) (lf 8412490002516081475612) (lf 10134659209) (lf 10134659209)) (node (lf 12550824083) (lf 1026943867054456904) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 7674737328758622568468) (lf 1777753) (lf 1777753)) (lf 3227941)) (node (node (lf 8117414155484147122316) (lf 1080958476085690412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405471) (lf 1103500666297057306) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442819) (lf 972862188887408666) (lf 15772442819) (lf 15772442819)) (lf 94561624227851)))) (node (node (node (node (lf 286739) (lf 1053936877918584843) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 8855446056262632734764) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118384) (lf 134704133898320) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029942616103) (lf 7453367399271520305184) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 105558217064459) (lf 1400971) (lf 1400971)) (node (lf 12416508069) (lf 116553870278710) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745223) (lf 7453376393276635529224) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943791) (lf 7969876238833885413418) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570256915) (lf 1035944469373550603) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 981890277923422272) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 855785093665898508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16510730430) (lf 7674737355146901635140) (lf 16510730430) (lf 16510730430))) (node (node (lf 972878685320429704) (lf 85767678918684) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 531454995955236886) (lf 1035953265466703948) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 121510733373595) (lf 909828289865531414) (lf 121510733373595) (lf 121510733373595)) (lf 3162439))) (node (node (node (lf 1335443) (lf 981883684142137396) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 8412580087702768582708) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 7305586267904576503816) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243913) (lf 7453277329477995986980) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 774704907278172292) (lf 9328754760) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 32438747504683) (lf 981901273039798326) (lf 32438747504683) (lf 32438747504683)) (node (lf 50032947060803) (lf 7231790286609372577804) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124990160) (lf 7453340386469849055280) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 46731190509573) (lf 1035947767908483083) (lf 46731190509573) (lf 46731190509573)) (node (lf 62126769446929) (lf 8855464081656258527296) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107586627) (lf 7969903243938975268876) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 8781623065464292442182) (lf 3293453) (lf 3293453))) (node (node (lf 6862900449933387776138) (lf 8486529180390187106332) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 8634112170965712289876) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794207) (lf 7305631313796454940698) (lf 1794207) (lf 1794207)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 9328721974) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 8265096207105371308084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561454579844) (lf 7305649318299359805448) (lf 116561454579844) (lf 116561454579844)) (node (lf 1071986469458690250) (lf 7453250308979743342630) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302663) (lf 126453166161992) (lf 1302663) (lf 1302663)) (node (lf 8633913991695749628042) (lf 1035951066443415606) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43985633099788) (lf 7231817308207136849932) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023635) (lf 104465953521726) (lf 2023635) (lf 2023635))) (node (node (lf 14295670933) (lf 1053967664244621323) (lf 14295670933) (lf 14295670933)) (node (lf 16174817457) (lf 1080980466318344264) (lf 16174817457) (lf 16174817457)) (node (lf 121510599237829) (lf 7969714097152671875092) (lf 121510599237829) (lf 121510599237829)) (lf 3162395)) (node (node (lf 103914386186381) (lf 837764093523214380) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 8855473106447699329120) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 891813891624452122) (lf 1859683) (lf 1859683)) (lf 85770967367708))) (node (node (node (lf 1630343) (lf 102263910105146) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 8855446060660679245876) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 855785093397463048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 7674755353052736733222) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 125353654517836) (lf 5436088337) (lf 5436088337)) (node (lf 103915728511117) (lf 1053944574500208698) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 7969732107153134878732) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 114361558171728) (lf 2023655) (lf 2023655))) (node (node (lf 12416376969) (lf 8486313007608072929308) (lf 12416376969) (lf 12416376969)) (node (lf 3557179412) (lf 1035953265466703944) (lf 3557179412) (lf 3557179412)) (node (lf 5973401673) (lf 7969903248337021779988) (lf 5973401673) (lf 5973401673)) (lf 3227943)) (node (node (lf 2214846487) (lf 1035922479140929580) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 134700912672800) (lf 12819325103) (lf 12819325103)) (node (lf 57731139264549) (lf 7453232291282698944544) (lf 57731139264549) (lf 57731139264549)) (lf 864785690750451723)))) (node (node (node (node (lf 1106053) (lf 98959670804491) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225552) (lf 98960878780468) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 869298094524989600) (lf 7674476113383164837896) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 135805726941383) (lf 7969885240535582031904) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 981890277923356683) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416508041) (lf 125351037042742) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 8781541966586139164680) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 7969885246033140170794) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 119856096297046) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 1053947873035092032) (lf 12819243183) (lf 12819243183)) (node (lf 131956429430990) (lf 936849886958714892) (lf 131956429430990) (lf 131956429430990)) (node (lf 3260675) (lf 7969930296323065118788) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 1080949679992668188) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581241) (lf 1008922871206690900) (lf 1581241) (lf 1581241)) (node (lf 990912328639266970) (lf 7453340372176197894166) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342663))) (node (node (node (lf 1089541) (lf 1035926879402246196) (lf 1089541) (lf 1089541)) (node (lf 123708011454609) (lf 981883680853655604) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 675614717875765256) (lf 1613893) (lf 1613893)) (node (lf 7047258185) (lf 972878685588357156) (lf 7047258185) (lf 7047258185))) (node (node (lf 385035) (lf 116557561364552) (lf 385035) (lf 385035)) (node (lf 90068884478223274941366282) (lf 1053958868151468086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 8781316788803793485836) (lf 129206509461699) (lf 129206509461699)) (node (lf 132506990543024) (lf 7674737344151785357360) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10182981046450943836164) (lf 1026943867054456843) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702701) (lf 119852807848008) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 8781587004781436207116) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 972888577166475338) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 810742495758942252) (lf 1286173) (lf 1286173)) (node (lf 855787295844221098) (lf 1053965465221333078) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510280784) (lf 828752501724708890) (lf 6510280784) (lf 6510280784)) (lf 9060401163))) (node (node (node (lf 13221601413) (lf 5771804683) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 1008905279020646452) (lf 29140078338053) (lf 29140078338053)) (node (lf 125358554259588) (lf 7453232278088559411208) (lf 125358554259588) (lf 125358554259588)) (node (lf 1071985919098699946) (lf 936849888703545382) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695903) (lf 131948912115719) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 1080989262411497526) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 693631315408535564) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 972885284000301124) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957683957892) (lf 1053968763756265483) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 126450683002952) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 7453250299084138692628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293467)) (node (node (lf 103914654638221) (lf 8412580083304722071596) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 1103490769484300296) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 7969876230037792391194) (lf 6913024067) (lf 6913024067)) (lf 1026906486276390940))) (node (node (node (lf 9740205138888510980100) (lf 102263910219834) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 8855491096656953032756) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263053914246) (lf 936849886690279432) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192090855) (lf 936839988938145830) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 128649974611979) (lf 11879456909) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 1026922976333365306) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 7674593209172499939340) (lf 1712209) (lf 1712209)) (node (lf 966744) (lf 130854232637544) (lf 966744) (lf 966744))) (node (node (lf 14563942549) (lf 85767678771228) (lf 14563942549) (lf 14563942549)) (node (lf 99517816152213) (lf 1080990361923141704) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 972858890352525332) (lf 6510288969) (lf 6510288969)) (lf 3162411)) (node (node (lf 4228112407) (lf 8486457131592242069548) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1103492970789290026) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531914428452) (lf 7674611234566125731872) (lf 55531914428452) (lf 55531914428452)) (lf 94567328710700)))) (node (node (node (node (lf 1597573) (lf 864790093830291508) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 981883680853508148) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 5903624711100845686792) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 909815092638990368) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017453136398098442) (lf 1026926274868150283) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589961) (lf 116553870311478) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 8781559980984648679432) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454063665) (lf 909820590197129258) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 125353654517846) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 8412670166292385923136) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 7674701295563557027852) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3178761) (lf 1071964470836527172) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 8486457122796149047324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 1080980466318360660) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 7969885235038023893014) (lf 15101305045) (lf 15101305045)) (lf 3342675))) (node (node (node (lf 4630585349) (lf 1053941278180196404) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 1053941275965325364) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 7674539163777948139528) (lf 46734412161093) (lf 46734412161093)) (node (lf 60480320979018) (lf 7453376408669798318116) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1187979) (lf 119855827861576) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 125351037157430) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053955576127045770) (lf 7305586270103599759372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 811091) (lf 909823888732012592) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 1035951068926492768) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 128649974612040) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 6272586620770541846548) (lf 48933972369429) (lf 48933972369429)) (lf 3195157)) (node (node (lf 18143888187405) (lf 8486313016404165951532) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 1080989262411497558) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305041) (lf 6494019610548032061466) (lf 15101305041) (lf 15101305041)) (lf 774704907143184412))) (node (node (node (lf 1105927) (lf 125351036895243) (lf 1105927) (lf 1105927)) (node (lf 10773348923200854310916) (lf 1080962874132316212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56629748359235) (lf 7305676339897124077576) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177957) (lf 7453340380972290916390) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 116557292929100) (lf 1140957193) (lf 1140957193)) (node (lf 24741830492172) (lf 8412580091001303466042) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449731147) (lf 7305631306099873546252) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 972886383511928902) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279781031942) (lf 1080990363735162982) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 1026940568519524424) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587159) (lf 7453340371076686266388) (lf 48934106587159) (lf 48934106587159)) (lf 3277089)) (node (node (lf 6936696433977169445004) (lf 981879282807144492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356211743) (lf 134699570495500) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 7674755346455666966554) (lf 15369789635) (lf 15369789635)) (lf 1053928084040663068))) (node (node (node (lf 1187977) (lf 1026922978950807610) (lf 1187977) (lf 1187977)) (node (lf 30239724199971) (lf 105557948629046) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 7305766411889671651336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192058063) (lf 7453277332776530870314) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940553) (lf 116557292945492) (lf 14026940553) (lf 14026940553)) (node (lf 8707709974640019669132) (lf 1026922976333447226) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 828755799320117260) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007229) (lf 7453376422963449479230) (lf 2007229) (lf 2007229))) (node (node (lf 12416458889) (lf 837755297430192156) (lf 12416458889) (lf 12416458889)) (node (lf 9002839869819446395028) (lf 1035944469373550668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 7453205264187376533526) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 1319071) (lf 1026915279752052780) (lf 1319071) (lf 1319071)) (node (lf 4362469408) (lf 1103492972131467326) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820260036) (lf 909828290536620064) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 94567328825388))))))
set_option maxRecDepth 524288 in
private def p28868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec3bc87ad0f621c8c3c490211afe41461fb83e2a04303a40ba90071a79116e187845b187a372c6bd80e903ee3f5222dc30f00ca021485181f5061e414473f428588b60a1484990211ca2393c62b8dbd19ea0c1c043839d01d200e416a82b90efe1e8c3978099037606f46f7902382ea3552810c387204235ea142c45b2046116c04281f5050a39447278c571b0a33d4183839d00c20b5415c877b0f5a1d2481c428583ea0214032830f213e31a473f8d8b1a160e7411f810d01be00e415d877b0ef21eb43d887150ede1ccc00a8285017a42a620c84690c121354853ceb5214b01bc23f509f861e0194042909f21470e7411f90a185761dec3d6876f1f89427e18781f520a341446c4445b9cbe3abc6ea8e8b1902365c68e8065060a021411f80e903e6043401c82d5056e40043bd87790efe18243d687b10f461c5439187330f061cbc00a8077017a0ccc04e843908b6427627f909b9df23bfc7b58f06a04736f46e58cd31b8a0194187808305aa408a84cc1a3212f40dc15d5051a0a2318281bd0370ea940860428065061e0e1c6c58c311b123304074839d047e00e415d90210ef54256382840ea1273954848c3871b1d423e3d7874ea11b1eb43d887670ede1e0c12f82832117189c199502b802a40ac3b95089820e056a0fdc1fb01b5404e80982ba9ebf023c7af50878b021b12842c06505051cde39b80bca08301948205083820a139406d50818a563d8283fc10520fb139c06d507b84760a0283cc33d01b541de19f80daa0eb0e1c7e2507380c201ca838c3091f891e663d88798a0df023c18980da89830244260434b8696036a7f4c0bd1fd20572836c06d062a036a835c07b2016085a834c00500e5419e1c38fd4a0cb0aec007819ca0c700e404e5061a0121dea82fc0f9060140b6030803d047a40b415d473b8e7602f282ec06102b9416e06180c901510e6e1cd86c4a0b30f64108505785a60cc282ac39f0d89414e39880bc9f8f3f1c1415045870e4112828c0e91fa9413e2a8844ea09301848244477884611da826c06100f5412e2b48212a09300f4039504781ce0c147ea433587ee0cd2822c30f1fab01847f787a30ee60a0400780051fa93fbe03087270e9a3fba821c1b70425410608681f3010e0e741c3819d20723fac3a94fdd802a02f47ee8712a07f1e8c3bf47978f161e5a81ec733017940ee8058210a07304340ad42b5810e0ad281bc7a70ef940d604c90338efe1e8c3975031811603dc1769002a05f08d42e6502d8efe0054815c7a30e3140a67f5877aa04f1ce405e502586b60dba7c5c7771f160cc2811c23f1fff3ffc7e250218f5a1c8c039501f872e103a80ec6290de93efe07a8fbea03713a406d501981e63fda80bc35b06d9405615b9013817a3f743bc50118f5e1dda807c3f5066940363d6876ea0171d74804c7ad0e45401e03290069fdb1de47f68332a00f00ec039472b8f621caa7e1cfc30665066e3988777017a066c15d500581f2400e02a80a6a003021c032823f1fe23ffe15b876d1ffb1ec43bc4ffb845e105a7fcc0651fe13fde045804b014d1cd639a80bc8f231eb43c84ff58ed63fc27f9c7730f461e527f8c23f05053fbe039800302b53fb63d887828f0f1e1c05e4feb8f5a1d227f4c7490f5a1cd23c3c7371efa056a38dc71b0f0d3efe04581d11f7d3f9e3d787449fcb018c01e80e700e63f0605e8fc10e3d3f8e3d387549fa33f443b54fe183e6056a7efc7af0ed51e3e3d7878e9fbb1ec43994fdb8eb2084a7ecc211017a3f043ac41b3811a06ca7ebc74b0f4e1dc27eac15b00e63f4e3a28fd18f5e1c7a7e7c75b0e7f1ec439f44c38122130a7e6c71b0ee53f2e2e9863e9f9303bc1084fc78ee602f438d87389f8b08fc1404fc3817a1e047e0c7af0e613efe02980a69f7b09c47c941b5811a06d27ddc67d0e1d3ee631c86f29f6f142c2db4fb58dc618c43794fb3864e0fe27d8c56d0ded1ba608182388acb1ba423285649f5f091c01a4fad844a05240f14fab8a5616127d3c3c31f4d3ea610783fa9f4f0e547d2c6dd06be053c1be4fa3845e17321a9c3b907760d94164434186a60d0406d4fa1849a0c7c1644f9f879a1c1a7cec31d058d148618d82c88a2f145c06385209f3714942a14f99803600c42274245848a090c1de4f9787720ef40478243063a0b227cac3e907713dc62158f709f271b7c1c883c906f53e467c886330c522e4a7c8cb910c5a2e3a7c7cf8f1942122c6494f8f9f02328c2478c909f1b0ccc3b58f8b8f5e1e027c4c3c507793e1e06385b09f0b13c410485b09f070f2c3834f818942122464a4f7f80de11da7bec7a70e953dee1e1835f06f53de606680d30069091e12282470db13dde03784eb08ed130e27684c29eeb13d406d4f7389ce07fc2d8440b881604041aa4f71812213ac25e4f6f8b7e1c1a7b6c6df04e2181a7b2c091084a3d927b5c4e51ed301bc21184789ecf01a427284789ecb138c25e4f6389ca11da7b0c4b30b053d7e18f82ca9ebb09241634f5b8966190a7acc6910c353d5e25985889eab04840d84f519ea22ea47a9c56b17713d462b68573173d3d3e37386f69e9b14d429b80349e971bdc7a4c6bd06d93d1e1ae83d907413d16124831b05153d0e29585829e833d042b6856f16213d06586857716453cfe79f8a910aee2af279fc56d0ade2a5216dc32b05b5) (ReplayFast.packedGroup 6 0x1b1203bc07b034602f439883070e6601dc6de8cd31b8a36c404182d5047e1d2203bc1f5013a019403b8c611a0a37d4074803907ee06ec039d03b00e5027604283071c9e315c6f78cf5073a03a40dd803905aa0272399c1e102ca0c1c04387331a8636f461e8cd3047e0b5415b87238ef61eb4391874a8e67021c0b2830703ea0e74399823f05761dec3d6816d0f011d5e61281bd18291cce0438cf51aaa0b5408481bd057240dc0ce40bd80f602f4398cdcb1ca239fc04281f5073a0c3c11f82bb0efe1e8c3ab8ea702da37ec19a81691ab10cd604281090372067205ec1a300f602f46e28e4f18c207d40f08df507ee0cd46ab81691d0914062da84a320d511e62f38034866b03a40dc903b200d07860b68e84817b068c03d81e1066a01dc61e8db1017a350c0b48dd080ef08fc043830700d607d41ce807705761de43d8878908f205a48288dfe88f30e740fa830720a2353219ac30718ae36f46f780e903ea0e741fb8f731aaa05a472a40bd87ee07c4074823f00ca021c183808b200e1c7c39187af0f5a1cc43bb875d0f0a02f415b821704220cd416882d30a0206dc6dc90051bbd01de1838087047e0e7415d87790f621ccc3bd87ad0ede1c8c38a81f500ca042439c81b9188e03a401d80bd1fe2005403b84d50c12106422f84791c253dce0dc84fb042107860438307034601ec0f0823f02da05943c087ad0ef60aec1ce8dd08f031c8c63a8d5d0e9703a480341e180f605b472a41a380f6068c0b78ea6834701ec0d1874b0f01077e0f0870503bd1e060b78e848eab01943bd908d0ef11d2e1838087047e05ac3a5875519a636c416a8749856e1de43d887830e911d5611f830702de34546ff80e305aa06ec3aa47738ee606ec0dc8cb08ee733840de8d4c8ee30a746754755810e0e7415d877f0f461cbc39c800301311d2618387488e971d2c0b78dd08e9708fc0438307073a0aec3a58739021205bc3a9c1671ab91d2e07981b71fee0b440b7874a8ea337fc0dc8d5c8e971de43d88783060e37fc3a4c0ed07ee0cc239cc08703ea0e7484b819c8347393c6de816b1bde0fdc076839d060e068c72a44fb810e1d7c3ad87a70f621df43a890648347021c14e8e29047a0b4c7c582ba813b40d415c407b80f6027472f8eaf1d16365c7668dd50346382c08681f3010a1ce407684fa8e730b4c14e8e3a89f708fc182806500d20adc800877b0ef218243d687b10e921ccc0ae80bd08da135423e8efe88ff38ec14e8ecc834705fc766409d813a372c7288e7f1b1602141ce830f047e0aec3bd815f8f5a1d2423b409d860e068c23f874b1b8a3624682808503ea04341c3809d1c560a74742409d81c60194034823b05b2010c14087730ed61e8c3d787390e321cbc3a68781017a005404e815f0666106423384fb1d263d8c74d474b860e021c11f874b1af633041ce82bb0ef61de43d687b10ece1dbc3c18d8f05aa038c11f8065053a360c0218ff10666097c3138da48e970e1c11f808700ca0c1c3a58cd305aa3ffa3a5c387047e021c0328307073a428223fc3071c9e36f46c28cf5010e07d41ce810d05aa0ae43bf87a30eae06740dd81bd1bde05cc6aa41a3834611fc6e28d89070e11dc3a587a70ee20c1c7428065053a41ec715447f860e11fc6bd8387047e021c0328fc50ede1eb43bd82b705a636e414e8dd088ff08fc0438065060e0e7415d877b0ef21eb43d8876f0f0611fc07690751b1e05fc6bf447f80ca0c1c7e29093070e05fc14e8d7f1b060fdc82b447783ea01941c390388347068c6de43e38b8a3dca142c29d1ca9068e6c2810d00c607d4727839d010e03cc1838285036e400c3bd877f0f5a1e8c3a4875702ba3d0c0d142859b0a043403181f5073a021c183819d0ea61d543d687a70e921df481c82bb212608f40cdc29d1c5101ee14283e31cbe3abc6ea8e8b1902365c7668ff503e603a411f8085060a019423f819b1abe014c0f980e9047e02141828065036e0744705874500f611dc07c8f07094a3c223a2c10d03e61c7c3d787451e86417223bc0e900f60a0c15b87790f621ccc3ad8783017a084c19984d50b6613f434b851f1e0d0a0e04582d10155066e08680e9047e021418280650076401c38f87af0e221dac0cd80150506135420c84691dfe01bc23b4ff583e603a411f8085060a01948108e0b20d206dc23fc47f20020adc304877b0ef21eb43d887230e661e0c039807b017a0ccc01f8463213911fe04582d105a638ec02a80ae88ef019423b847f0e3e18243d78ff488ef01cc01f84771df141a608681f3010a01940cf87530ea21eb43d887230e921dbc399875b00e601ec82e8283017a084c01f84610c1213f484d5021821a07cc074823f010a0c1481082b70ef61eb4391900702ea357a810c0f501d2021404582d105a63efc71d8d5f00aa401c053871f036e1ebc3a7819e88b7021484c43e3850a116c7288e4f18ae36f46c28307010e0e740fa810d2042068c0ce81b720d237bc1fb909f0ef21ec43c483e2a13f03a40308087060e0aec801800501f239bc0398e730e461a7c3d68785066941a60db8061060e03d4801877b0f5a1d247a1815ca007021c04582bb057208f416890031c5140860748061073a021c18387530eaa1eb43d387230efa41a415d445b861e116c84983871af6362c6188d89010a07d41ce823f0576)) (q (ReplayFast.packedGroup 6 0x1c7c39090110e7e3fbe15d8fd3a02e04d2391c0e9047e0c0c80282b70e46354a3c1cf370c223c8a183cee90c223b6a022c04501c60c1c670878318293e9620d80668f07038c0bf8d14860f011407880b303360c1c6238e1b0f0608fc181808705a60adc3bd8dff1fd601940bc816f030a35346bf8e1d0212011c0ae87150ac210643a78e12860f037418382a500aa0a0c03b819b060e03c464c80b301ba08fc18187a7056e18243bd8feb18ea07f42028175184a04240b681831862326c0ae8561191e171427383e3047242942ce8fa4860f05cc02580dd0506012c06e819b060e0a7481a8c8703b23f4c5fdcbfb0e0d321e02580a8860f08fc18182b70ef63fac3d3860901e202cc032808702d606040bf8d5d1b1e3b947198ee70212011c0ae85610e2a3b6c20c82b989ce4292022c19b047e021c03b83d70572011417dcce105aa3fba022c23f00ca0c0c0438307182a0b543d382b70c121dec81f8feb0e5e0bec0b28c3103e604340ae902708da135464790a50832108c38c8045190d0bee60a875705f63092183c3d7060e0a7468a82d5047e021c7f74fad864a13cc06d430787ae08fc1fd80871f5a0c1c16a8cea85f7010404c42f785f61c0c17b42b9857240e462381791bfd40e60b9817518e90ae60cd82b92072311a7f6c3031fda0ada81ccd4d021240e23c1c7831bd540e602580f30f0637ac7f0843c8f070a746ff443d847e0c0c16987a7087a0ada15cc19b00ee0ae43c18c74a06b015407a82f303ae029a3c1c0f50f060b441698c5100aa02aa819c4db200d1e0e11f80650606021c3d382b71ffa40fc3c1833302da30c40f99027205b19ac803c70d193d10f611f83030ef61d9c3a0903f00ca021c023875508790ae615c82d100963fde07a80aa8f031e247eb8780857301dc0cd823f06060adc7fe8783066605fc03480f503fa022c15c8ee8887b011c38c825f026e175c21e85f285731a7c34d8ee500f63baa142c39907ea0fca0cdc2851bde03b403b819b18ae0ae467a82d5037600e404c87450e590ae615c8e549f8f40248264745a01241ca376c1ed037200ec03942b981da0c0c1eb8ff71aaa014c0b48d8502fa39c415c86ed05a21d140db80ae857307b47e382b90e3e1bb6803904c857304347f390110f5a0ae4376839f0715408e07c80aaa043108c2294745821a07b438f908f0e8a067a803c4a71ce5401611e803d20030adc7ffd06120e53fde07681ed0372042401d90730e3e1c84847873f033e04dc293858283370a140cd4ff58cba0bf27f9c043047a3fc604c9033056d066e6f78e5503da05bc0bc81851b0a3554738810d0372066c076830305a608f402382b70ef61df43a08feb0ebe04dc825815c9f5b021c169823d060d0a1603b8fad19ea038c16a83d71fe238a47ae8d55037a010404c872d20120a148398c569fe3038c16a820d010e08f47f7c3fb060d109e21484270db13f9602a8fd385ea02aa7e3cfef0f0240fc7be82b70e4a00148394fc1a0e63f4c3c04fad9caa3eb462b80e91f82408c714805501ea05b46c28fc71fc306dc0544fc7807604240f990730e3e1c847f3873f02b604d47e2c35906d93f060748303007a0b4c11e82b70ef63ff480487670f0601d412f83330c6a39ca7d6c17f1ca93e9629c85969f4306f47b94f9d820614627c5cfc10e953e0628284cc9ef7149c21f85429eef05d46ab4f7382121ce27b1cff300cd3d760ba8e548a030184280430786060c1a7aac0651f8d3d16043902c9d5f07bc7f2473986161ce23d8c1ef21111ebe03790828f5b07bc82e47ab83de411a3d4c08320c51e9e184900088e3128c7c0407980c201e203ac06100e90676042819c8503019414042b7810e0ada0cfc085033d019e03384708133020c04c446f80ce11ba239c06708e5068604281a082bb018c0ae415b80c6056a25ac0890969026e041809a813f020c04f47a38a0e133215dc08705750ae604382b88e2b1eb438a47678f5a1d9a3a0c7ad0e811e2e3d790528e231ebc38845318f1614c23d0c78b0f551e763c5879c8f3f1e8c3d447698f461da23c6c7a70f411d7e3d3875e8e271ec438947658f621e3238ec7b10ec914c63cf8530802b1c7400a47198e32005238bc71700291c5638a80148e271c4c00a47118e220052039c0e700c201ca3c4c06520e11e0608680631fc11dfe2d18fac866b07b419a477980ae416a3bbc3c31f491dbe0478fa08a43023c290476b811e3e723a7c06f1ec512f604884bc815f022c05740ab811602aa300c6db0c010dfe36f837e87031b7c1c044bf812212fa145c06d05150b3e04782ce858f023c16342c9811e0b22165c08f05951d260478f5c859b023c16645578dba155a0b1c06b02c502a604580a8814f022c05340ad811602b22ffc6db0bfd181e36d86068c071b6c30146058db618122aec6dd0ab9156636e85588aab1b742aa455b8dba156a1bec6df06f90e0e36f838286f71b7c1bd4733811a3d520d8c08d036106be04681ae88f701bc23d447d80de11f2398c6df1ef5068e2158f76817b01b47a2407b864a406a03bc07b00ee397c75780bd1c16375474581a3190202746af81691d990c1e7c582b6813b03b40f6823f010a0c140328109037200ec803871f0f5e1c443a7876b002a027419a41a382de3b3205ec16d1d9902760cf8ff11f8a175c297839f0dd6) (ReplayFast.packedGroup 6 0x1c3475042f581d23714042830500ca022c07a82f502da36240f98f8a85eb1d6426c806f1d250bce17a82f30e0d140607c81dd0151085e28080f90ec210f403b83d71fb6085c61e8fad1a86014c0b48d7b03de0c0e1418302842f140407c8fdb0ec2085c317866a860703b407c823f00ca0c0c04382b71fda3ff434b903d09aa146a317c16900a603e414181ed01da08fc0328303010e0adc31787a70ef63ff46d286091fd640f408687ad09aa11b423e8f248cd71c8c02a80f90cd60a0c31745019ae21d8421e80770a0230f46ef82fb1bc514066b880f51bc203743b0830300ee085c0f68fef02d205f479a82fb01ba030c0628f37205a418c2804f358606368c799810d0f560e241c28f350abf129c826871f1fce3f7c3d68ff90abe182c3624fefa0663fba831c3f5209a410e82d871ea077108c7bf50398846113a81ac03308a140ce33582fb81ba030c0628303094a1a7c826871f05f61c9a6f0c0451b6135c63b0823f00ca10f403b83d71fb603b48198c3d1bbe3eb46a1805302d205f46bd8de103de128c2da8d71209a0b4439280a70ebe410a819cfdb0ec2085c807805300aa1c8a807c283201d40b625284a31e6d403e0f680ed047e01941818087056e1e9c6b8877b1ffa1824804903d209a1354231847d1e413fbe04e8d6c9fb71d8411f8303087a011461e8db1207205d40b681831b72350c6bd903b00aa00ec3a5810705a21c7c39080a720221cfc0db8fee9f5b08fc181874b0e3e3f7c808828105763e361ae83a29ae30c0c04382b71fda1dec7fe9009207a13fc8264723a07240d40dc8d528cd702746b8443d80ee10f47288e7f1d7e012c079806901160a0c3d3820b193510f6335804b01e601a40458077087a393c0bf8df501da0a74715823b1d3e082c27380db064a3a8414183050c1e1a6c7c690848e3305747f3873c887b19ac04383030ec2019411f843d02fe36c40bc818502de350c3918de11af6041c15b81ef0ef640fc7f5815d0ac2376c3a7829d083236e402387188ec3066c6de466b81e601a404580770cd639446e58e7f1d76019418480851d8205fc0bc81851bf6356475e81ed01de1d82760c20b09aa136c06d83251d81326e30786111d823eb475a466b81e601a404580770cd6393c6e28e9b00ca0c1404280f10eb205fc0bc81851bea355c74e81ed0ec306e42da878b1fb51d6610584d509b6036c1928ea08cd710f46de8ddf047e19aa391c2d3053a36e2335c0f1053a378c6dc869f0e4510f60388216850b012c022819b00ee0a0c07681ed047e019418180870f4e0adc7f68ffd207a19ac3868eea842f011407681ed033608fc0328303010e01dc21e8761018a030c07980f9193205f464d85b52066409c3c5903f0eb20aec14282168ec301dc0cd8045087a014c07681ed047e0194181808702f21d84803d027207e412a3b0c053050608fc3d3902d1fd91c8e1698fec887b07b411f8303087a03cc07c8c25193206e408490630e4510f6076823f00ca0c0c0438761184a06e4084843d18a201548258fc783da1df47fe8fe30ebe40f40cf821309aa3f1a3b0c23f0606012c0b78185209603b40f680650606021c3bd877d1ffa3fac8068fe30ebe40f47fc84d50c121d840dc81090426067c7e3c5b30afe082c2d847619ade34f4086815d0ac211f46b247238186031407681ed07e60fd410887230d3a401a391c0c3018a0c0c3b0875905f71c6c807905a808b066c11f808700ee0f5c02280e90e463f1c17d506b82ea3452832d0730072345282dc23f2022415e15d900187320fca7e3c723008a03a40cd823f0606415c0ba8d1505aa00e4800462f81d208fc18187a7056e3fb43bd862f1f8d415e39180450336415c074823f00ca0c0c043816d030640ec16a8cb1198234bc084803b0e9607cc38f878b1fce3f7c38884d502ba3fe420c85610c124294692503b847e0c0c3d382b70c121dec804903aa0af08fc1818d151aba0b543a59061056d38762bf81b7033d1c8e3918045033601dc82d8dff207237ac02a80e900ca0c0c04381691afe07cc0be8e1d20ca0b4405580f920ae386a834ce130c12429282bc1f30946413438f90570f15419611f8065010e1e9c15b86090ef63ff4804903d209a1354248847d1c25418e1cc9037833a40dc15d505d8732067282dc723008a40e46f5805501d2066c11f80650606021c03b8d4d02121d2c01d871f0e42404439f82b705760b447e981b7032a029c3c580f91c36415e26d870d1c411c8e022819b0e4601da829c24704f5411e2798f688e471c8c02a904720a3074407a80a8a08f411c3918055207203d411f83031aba04243a5803b0e3e1c84808873f056e0aec16880a7036e3f4a823c72300aa03d411f8303080a05d40b68183208e1db47fe904b85060ada823d03901ea07f4074823f00ca0c0c0438ff90c1240ec38f872120221cfc15b82bb05a20e6405383f3036e0c94823810900763f4a823d08f1a7a35cc0f9810d0f16067c26d857f07c635b281dc0e90e96413481d8d6f094612446b68f6b1ac91c8e81c8e33207203d4074823f00ca0c0c043817502da40d43918d531b0606dc16881090e9600ec0f980a70e3e1c443c5801f00ae3f7c26a8e3d1ff2106c30490a51c7d40ee074874b20e600fc6b0503981d20c0c1699004a06b08fc181872305a6354c084874b0076))) (q (q (ReplayFast.packedGroup 6 0x1c7c390908f0e560264157819d0342043c2c14761808a36f4727817918ae01cc67a823d01be00e43b08755017641cc38f8721211e1cac04c82af033a04340b28d848eab0114727817900e61d5467a47619b7a315c11e80df00723554084875501761d8483947559b7a1d5462b47618e3e1c84847872b033a0abc04c4755847a037c2368e290532395211ec1bb037a37bc7ae8d5483bb171411c4073808a03dc045817918ae36f47278bf3047a37bc0738761000a397c18b8073007a00ec7148d5520623f940ee81db83b61c1a039c0e703da0184042807320e60fd438f9009211e1d546c2810d0f5706743b8c3990ecf082c1f9475580d6081c06d84d50e6a0c3404f8e74800b0c2c38f90730006001439c430b873a0c2c84790110eaa003c15d476181ee06dc0dc8d550eb3014c054423d847a3952397c0f700aa1c5e17680aa847b1cbc045817918ae393c6de80450e2e07446aa810900761d6438f907300f203ac737823d0e72397c18b81fd0f5e399c2498e72847b08f414c8e288eb336f4084840d1c9e423c3aa8e5f062e07f40b68d8507e607cc82e4755873a07d40ce472f836e395438bc0451b7a393c0bc872f1cbe101c0fe831718ae40c4714803d047a022c0b681831b0a39c40f9810d0eaa03ac73787170f5e01e4733871f0ac23f9c0ae4755a0e61c7c80883f307320aec186870d1ce91cbe62b90311c5200f407b830b073a400c3bd900900f2395438bce73094e060c73846ed87a6198417f466b8ca629f20bcc1791ca90f9e1f380da8abf0c5c105907e87c7082c04f4179853e01160bc80451d4d0c0e088816280f7081c035807a842f0c243d38ff905a23f340538727006e01e20cdc72b0eb501160bc80451d09038e01c81bb00e5027e1928f74813b13c423e40778bba1952022c1791ba2066c11f830500ee0b5415b903f0e5e1df43af80e3010e01940bc804503da06ec109902707c6027c2d984d509f231d477280ff0a3101de0bc8dd102f23454022819b02f201dc10b809d18e90bee8058212813b027407c8ee505f63ba204ec09d00a607b4181900e887b108c179c4f11efd027604e8d5c850b012c07980aa842f03cc1428179842e05e47288dcb1cfe342c042843d1bf607b4070855f18d200e41798d5902d219ac6c5462f81c21c943af83f90421157e6858e510612372c6fd81bb01c211b414e8e2e88db0b5c7f9443d9cfe372c685817f18d20bcc0ba8d5887c700e406f8ff085e706f4084803901be08fc18490730e3e1c84808873f056e0aec16b8fd282f3085c03b819b060a0bcc07681791b8a334c11f82d5056e1dec804843d01da371411f830519a60b5415b829d1b72010c3aa8de282f305e42368d05007206ec0f680ed07ae01cc839871f0e42423c39f83e31aae05a46c4810d0f563d1c0ce43e382120f8a236c305047e157c01c846c8abf0274658816902fa34bc18280ed198204343d583850712157c698417981da05e46828c6103760a7431780431c5518be182829d1d3e38ac11d82d901321cb43978767201a1c6c12f908b210905e6076820d0dda18bc0bc8c15186201040b48c248ddb08fc076820d060a0194317871702f305e437647239a4a184469846ed860a1dcc376877100820a746a94717821a02140768c1505aa06ec7e382b68ddb0b4c7f98047196118be11f80ed060a11b460a8771047e0c1416982b70eaa34c2236c0ed03760b547f842f383360c1410b82f31b8a334c6d8823f05aa038c15b877b201205fc21ecc3d05eb00e483942f38336085c03b80451a0a37d40bf8c6101c60c14179816d1b110bce01c90730e421cfc38f8fe7010a01940f9810d1f8205743c583850c5e3a6c236823b1eee06f41b68134833736f40cd8e4e842f01dc21e82171ca2372c73f8c6905ea37ec1798ebb01ce07b40428309047e0f5c37690730e3e3f7c80887891ff20aec1ae86eb071a0214335c10d0cd51bb607c8309047e019401b803f1d6202ac16882b70f4e1dec7fe8609201240f47b5904d08c63ad2335c309047e0194839871f1fbe1e2c38890a91ff10bce07381ed011619ac6c5820702d2356401d80e703da021418486ed20e60fd438f82f3018a416a335c10d010a19ac01f8eb10e2e1c7c82684a51d7d1c5e18480651fbe1e2c7fc84d509b218247b48eb48cd70c2411f806520e61c7c7ef878b0e223fe426a84d908321c8a17acdcb1cfe05b40ba8d8b1ab200ec17a44059efa1c5a17ac08503e60bd4202866b1d7d1c8e30490a68cd703d40fe8309011619ac03c871f1fbe416c7fc80d1193519ae07a84a709263af475a85cb09ca146217ac40501ea07f40458ebb05e703ac184806520e61c7c82d878b01a23b0210bc43d00ee085c7278dc518c20194182808501d20bd46ab81691b1207cc08681751bea19ac74d87231c56014c280902317ee0bca236c4d51fbe0194842860908da3a4c8528f6b08323a3401f87108e47019411d9049007a3abc38f87210e2613547f38fdf08320574842846b0c124294749466b82d236246e281f3010a18bc3c5871f209a129474f42f59b8a0f5c084803b05ea37d40dc874b0e3e1c84847873f07c70cd409a835b07410bd617a8e9b01f2371408481fd080a05b46c481f30e961c7c84785c507c6387411c42f581d23714042830500ca0bd46fa81ed0e961c7c3c5862f89b6) (ReplayFast.packedGroup 6 0xc5c206904d09aa036c03781dd853238fc2498e48800b000c0398045000a37540ee839f05ea08f438f42f585ea334a1cfc003000a011403981dd19a60c2411f8463056e0b5c6dc82991ba107766ea81dd03e236c411e871f209241cc6dc803b206207446a1423d861208fc7ef90110f120f8415d41dd9baa07746d88dd1061208fc11e839f0e3e1c947ef90110ebe1e2482c82ba873f412414c8db8847b03dc18481b7206236e480282d1015907766e88dd50612419c0b68d7a800b000c0398045000a03dc08081dd1a3a382c0dd830908da38ec14c8ecc83bb0774184823f073a118c15d415988ce345204fccc11f4234f2002c00300e60c2411f808700ca011411e8159000a07d40ee809f1a3a00e4839871f0e423f7c808872b0e7e3fe415d81950332059404d87111abe175c09b8529087610843088f08813f07d40ee8309047e027c7df8d5f00760e7c8394005808a01cc001823d061208fc0438065000a118c15d839d1a3a00e4839871f0e421c947ef878b0e561cfc3af8ff909aa11a46af81651c1606ec04d82130b6613e4783851d0d563c2c3078f0888d3423c23444638612021c032877b1ffa4024806903d20e641347fc84d5007e00e423186091a423da46924005808a01cc001823d000a3b34002815914fa0c2411f9049073f1c7c7ef90110f123fe415d86eb073e0e3226dc23f010e0194084803b037241cc38f908f0e22067c2978582800b0c2411f808700ca0e7400282bb036e1dec7fe90312012403481e904920e641347fc84d5007e118c3048e3d1ed238fa234c109037a1c440cf809b026e175c234852f08761082233cfa11ab908f6184823f047a365c1ce8005057606dc3bd9009209241cc6c1803909b508f6184823d1faa0e1c766810d08ce29f614c8e3a88cf0c247ea8387047e021c032803d20921c7c7f38fdf0f161c440ae8ff909aa10642338609214a3bfa26dd0311981027e16882ed200a38ea001c073008a000c0bc8309047e027c06180fd01ee040460a8c47037607b426d8c3118ea05a439c8c250732042481b44db83da0c5c184823f021a40dc1cc84da8e530c5c26dc72918e9027e184823f013e136c3b8cc3118ea05a439c8c2507320aec3be8fe3066a05b462344db98ea0c2426d8c150ec2311c0dd846d053231423b0c30b02ea1d5a26dc403021a07cc18b8309047e136c3a9c771206d136e20184db188e06dc0dc87591849136e0f9831703fa0c2c0db840d03fa022c18b84d501b607ee00b80a8813f027c0fd8309053e1d4c26d47558bba17fa3a9c1bb1bfd07ee14f816b03f5136e236829b1c6507ee184810f08da0c2c26d410f837a05cc6ae409f821e027c0fd4739840e0c5c394c40307e5027e087809f0ea913ee32c847f8cf2194a04fc069040e0c5c04580db09aa0c2423f81ed013e157c2788e211c36384c3098ff90eea1e8433786991c3d11fe0348207062e022c06d84d500960c2411f808700ca401a0fdc75503f60a7c045847f00d20c5c6ff820b0612021c03280db09aa10341fa8fd888ff07b40f98d7e821f05ac087440d861208fc0438065204e40fc82b410f821e06dc3b0830b83fa101c18b8309047e07cc08681a1a00240da087c1fd062e05fc6c78309047e01940f98d1500d2021c045901901b60b4426a9014800701cc184823f010e0194022810f01fa03dc0808105187a32046238c1503ba32641ce81bb09f640dc15d830b0426000c7fe8729207a13e404d410f808a043c0bccc3d053e3742087c073061208fc0228179081a077423f875319020e7439c82bb021e1df47f1858303411d4e184846d05360a7c71944db8536360a23fc093061208fc0dd8773188e382c1ce82bb0ef63fac23b81671afd103611f866b081a32047d0904109b51036184846d081a11fa335c093061208fc3358c810eae0e7415d877b1fd611dc0b28c308cd719ac206c309047e0e7415d877b201a05ac14f90930f1105e60398309047e021c032804502f210340ee875319023054623839d2082022c27d82bb1862084c3be8ffd00d616cc7f1903d034213542bf82091f0a036c647831909c2327a3a9c073008a19ac11f8739208204243b0829f0ea51d8614f8d8e881b05e4039823f081a320439c90410212136e6188165184910360bc8073081a347482084da881b05e40398045053e10340e883399d9a08fc39c81091ab905e60228073061208fc0bc833903f61d5614f8d148cd70a7c76641fb836e321a0bcc179036e01cc184823f010e01942068c81182a0e740fa808b05761dec7fe8feb207a11dc26a8c3100d607ea206c073061208fc022840d1a3a0e7415d877b1fd611dc26dc16b19811036184823f20320b4415b877b1fd605ac14f8ecd08ee363a11ec1f503e6365a0bcc1b700e60c2411f804502f208f419ccc81188e0e740dc82bb184a1dec7f58477186205a463a423d861208fc11e8d1d0ee60e7415d877b1fd611dc0b38cc0847b06dc20641dd83ea07b47054179808a0c2411f8065067205e406a81dc82f3011418c808702f2136c2068c81047a327a206c337203105e60228f07193234b40bc839d02d605fc17782f121260eec33543398672103468a901918e9136e0438d1d1a6608f61ce81f509b6404a0bccc99203234b2039cdbd1c9e05e462b807319ea08f43b08def0eaa07b406f803920e6)) (q (ReplayFast.packedGroup 6 0xa646bf8deb021a00f40ed810e8213014c82840e3806e000c03d80e700e608fc05a80e31c160e7415d877b1fd611dc6bf81691bfd038e11f8fbf05a20adc3bd900d0f1205940ba90931d9900de001807b00e6011401b80eb01ce02c405980b501ba038c6a68e1b1bfe00ec0848317047e100c70f810f036e40dc1cc87391afe0fcc06b815f0e3e1cf403c8137093e124c29e8e0f1c26015c81c415f847e01947f38fdf0e2205747fc841908d641a2087c3170806387c0af8079021e1c7c6bf820720b5057e045849f0926383c70987790f5d043e11f806500f2085c38f86091fce1c4482d815d0832035c23590a51c25038e07580b501c63574772831703fa02d42038109047e02cc08781b70341043e0fe840701ba08e42e4815f0159038e203831703fa416c38f808b0532038c084803b00f2043c3d7816b0306391c2488e3e82d70c5c0fe87af030607f42038317047e0fcc1cc82bb1e8a1dec8068ff90f06117c2538f24821f07f42038317047e08f41f9839903060aec7a28f330ef61064248900d1e423fe4304847a81c707f418b8d6d1aa61ebc01e8d6500f212440c18d6e806f000c03d80eb01ce01cc11f80b1016a019401b8e0b1a9a386c1ce810900760aec3bd9009201a1c5420c80791ff2117c30482b91c2500de001807b01d602c405a8073008a038c01b8d5d021200ec766823f00ca0e7415d877b2012403438a80791ff2106422f860905723b6a01bc16d016a03ac07180b1006e042401d810f047e02c405a80651e1205ac00f80571df2127c03c871f1fbe1c447fc841b0c120ae477f416b97fe03740cc816b02f307640eb870682d70374054410f847e01941ce82bb0ef640247f5900d0e2a01e423b8ff90832117c30482b91b3500de6af80371a79038e11f8f07073a0aec3bd8feb08ee368c0b68ee480f701140bc800300e60114071807b021e05ac60a80e1188e31d40b48761186105ae14f817302d5043e03d810f18ea014c0b48c31021a0c5c201823f016602d406e8fe10ea5066617880aa821f01a4045829f01ba043c6ff80ef0abe3b92087c1d1190d01ee11f80b500f6043c3ab8c1501c2311c1858770821f0a7c087816b9a2a03846ff410f853e05ac68a810f0616363a03dc0b1016602d403d8c250332077463a80b50166042411f8421206d066663a872f18a2011c0fe810902da30c411f80650f021ca41c4838507320aec22d877b201a1c547fc85d70a5e1b1203dc0dd016a066414f808b062e08fc0fa82071bfe03bc772807b0f5e0bd416882b70f4e1df47f1834307e60e6419a825c85eb012c055425d9ae6184c6b241f5816202d406e8dff01de3b9414d8e331b1e012c11f810d1aba011c0fa877b209507d611f8065201a1c547fc84190c123d9c1834199990e06dc185829f02d6363a0afc2f105de2fea071c0e300e6000c05a80450332057c63a4199853e3b3411f80b5073a0aec3bd900d0f12059c848415f82d2057a071c073008a000c05a80e3067201cc11f8045000602d4071829f19023dcc612415f847e3204618839d08ee40a415d40e383321d440cc8c75036e19ac0b5823f01c6345480c82d1056e1dec766815f1b1d06660cc829f03bb30940dc8c46833305b414f80e3990230c401bc3870f01000e0398045000600dc0718e8508060c5c1eb8dc5064e06646ab81691b1207cc08681dd1a0a00e4839871f211e07d40ce83990c5e0fcc0fe8df483eb06ec0ba8df483bb355c0b48d89021a07cc201831701ee0a640298e2b047600f48248fc10e3e1c841c2908f0e3a1eac0db80a705a20dbc12e41999b8a00ec839871f211e066468281bd03ea36247e0838503b9066601d90730e421cfc38f908f1b8a042414c8e2b033204d41b581dd1b1207d60b687391bea0e6419a41dd807641cc38f908f02120f5c0f983a10339066607b808b007641cc38f8fe70212100c18b81b703ba06e46c48df503e605740fe823903063a742b08e930b5201bc06d40e380063a140018073006e01146e28e8b01c6341401c90730e421cfc39581f500ca0214187871f0f163f7c8338d89053238ac11d908508d20662071ce8b01c637120eec16d1bea06e40ccc1691aad038e07b808b061e07d48338d8900d6021403282991c563a7c11d90490e3e3f7c3c5908509aa183c75083190412036a01bc003008a3184002c29f1d09000e03980450006001401b8dd108060a646dc8317061210ec824403781c607b4184823f010e01940ee803719c200e4839871f1fbe40447fc82bb0c120664388870d08323884309847b1c2500de0ee803701c607ac18b8309080e118a0eec03701c6077417a423d8e5e39120eec1ed03d60c5c18490490e3e416c2038dfe806f038c0f583170612100c82d871f209241cc8268037007e00ec0ee40e3847a119c1cf83d7064e34546ff83f901c5119e11e839f062e0c2420381fd08c7416c38f9064873f0c5c201829906120e7c21dc71f0416416a1cfd04920e600e4675423d847a0c241cf871f047e404415b82d1087637fc23184db1ab9118e07b83e088770e7c38f8309047e404415d842187320c5c201876687c3014c055439fa09241cc8268037007e00ec0ee80f70e2e38ca0eec29903ba38f46a98e490846129c8278e46847b0c5c184840703fa410c824823d05eb1cbc719423da09207f420380f70116) (ReplayFast.packedGroup 6 0x374471488531bbe216c0cb8fab10b138a66e88e291e9e15b44804e299bbe16cc06680c90b61387e84a8097064e0b7270ec097199937462b98f4f0ae61bdc37288589a9711fc048808f12be35062f186870cad11fe32c847e995b352c6a081bb19593736048808b005a00640468ccd1ba213242278dcc9c371fa437386f70ffe15bc3fb4e138dce1bd2707c3cb0116023c1a48dbc9c170d641b74dfb879a022c0468dfa9c07096480b4d8590c63694373859b0b32361437b4d498f96065c4724d3f8ba617d2655c08f1a7e32ac0dd81bd1a9132ae69f808b011e32ac0dc8cda9b4b36943ef4dfb8b4208bc0f24def8ae611b26b7c831105635bc4174deb896618fa6f0c5450a4e216a6efc091011a166c6e94ddb8ba60acc25986449ba714cc2cb4dcb86860bda6d1c3cf1b4536f633082fc9b570acc1d34d3f8116023c0468ccb1b5606fc69f4db987b221426d2c197126511fe048808f08fd368e13482fe9b3700a400c86df0dba055a6cbc5730a89362e1ae836e9b13240c2b989289b0b244c2b989429b07214c2b9885c9aff022c04685a1045207926bdc3d907f535ce01480c902c535c62b98f4e9adf15cc29385449acb022c0468dd31a3206ec7014ce5837a33926afc5cf0d89357602b80aa9ab30acc1d0424b8496093436c4d558db209341de4d53a0460f4c0544d4d80ca08ec3884d3d821a2f8a692c14b0705330610183b3035d07f60fe80da995f04040ff80da993f13cc23e42e386260b8c64dc243058d320631b863316ed31a631686310c522dca62bc5d30bed314605e82a491d73144456844311d53146222843f118d311e26384c5195d30f619583f8986312f432b4c2580722ffe263809a833b07cc086819c97f7149c7b04bf78b8a14625f9c08f063a036a5f6c59d03cd2f9e08f81b497cb1c4c3904be380c63fa25eed061056929f616a895d847e0ad24abc05d0069252e270860d00cd0806100811902c51dc62758770927b080c1d9831d07e524be1d9876a9243025c26942f185e2243e07b80aa9147228c20b48f3898a16da3b0c2350b3e1d82451c55f0b9915a629285690a8922061a184169073051c1be47db84d20dea3d5c14f07260df23c4c59f0e0d1e0e2cf85548f03044c0d7477d8a6615523bcc6590e0d1dc621590a48ec3173420b855f08211d5e04180870ea7096416f44578cbe1ada226c44d003e115a3a8c425089d1ce636a86048e5f166c29985568e530d7c1de47178a66156a0eec083010e0772335c34f0d6118be2b986f68c2b0f2413883828b930b047c445298c661bd2280c56b0a8913e62ee864e89b708bc20844d586ae0dba23cc34f082d11b62a286bb0ded11ae35c85f288d317842ef803488cf0e5c20a434b86760d2a231c3c50e0d116e34280da88771b9437b421f845a087c06d442f8ace1bda210c15307010e7e2b383898292155a0eec32b05b905b60b6893d03ba169c497425d87920972185c56b0ded0976138837a83c3199c32141dd810a02242c4852b12410766160865082db05b44ab825d010a022404381d90c86191433386bf0e1e1624217892f1146167422d41d982da255c0ec825d010a022404386430c8a0aec33386c112961c3c1d386db085e220438381e1114505b60ec87bb010a020c043839f084224bc18588a3071222040f087070dba1b2c487857303ba1f6c0d58bdd17c60ee45f28be70b5e16b418e816d02fa078a1c4c38908761c1a22dc1dd0fb510ee0428087074e07741ad87db07a220e21c4c085010e1b7c1c4442f810a021c1eb83a507d22202210c0850112161a201c2c1076d0e7e0428089073e100c3ed439f86160774451430b84ba0e7c44083e90615100e2d1859d121e0744497439f84ba021404383a507ae0c2e3878679061625721c4c83906730d6c1d341d9861607644ae433584860b22185c8f3060f022404181f48577022404381d6856f0e441c1425d924215b411ec6e10ded085e1a1840e83eb141c26741dd810a020c0ee41e1810a020c1e387db03bb083c0e041db89ce145406d41d98112021c32f86591296255c0ebc5d30c8907462938588834301943ca87911f9a066e39a800b2109066604484df0f1505b604580f501b505ae02b80a882d307fc081907c807f00fc074849f00e905962f1864e82bf16840f4415b890e124475941598b261cca087c6990c1a19ba071c0990336084a06ec1f7070e056a03bc65b00ed02d6815908480f717a423c40738c2a185c36c40458b461c1a01bc42f085a1b62002c3d106f5000e02280730006037405a8037000a318407380eb01be37d474d8d0501c6371403d8e2b05323a1203dcd570076022c11d807b062e07f43d78e931d3e124c3088079013f3f44842407b84763a2c03d81e11b1101ee1c384771fae0a02002c045000a00de00180b3016a0374039804500f6039c07580df006e36c46ef8cd3013e350c071c05303a202a204fc08b0076027c18b840703fa1ebc82d8ddb0e3e01e42498de2813f375404f8d7b02da374204fc387020e1e247eb815a806f000c03d80df01ce02d40398045006e33848358cb1013e34740fe8407062e00ec82d871f00f2345469884a7030634ba04fc23f073a0aec3bd8feb08ee027c0b68158806f000c03d80eb01ce02c405980b501ba01cc022803701c6042470d8dff00a606642808bed02d2)))) (q (q (q (ReplayFast.packedGroup 6 0x373c49781011d060b54752467180d201bc639803b20e512d625a84a509461be22b2c5651b5e06f466f4565837e06e4668452d8b9e17ca25ac5770a16140c3db806900de1ed40368c5500d630bc27e850d01a6033c02f8027192605f40c18c23188a041c0f78c2b0b6215fc4918787207a1cec1c387990f4231fc3868c970ce219cc31d85650a5a12d425f8c8e924701b4037806912463152615c06900de01ac61781ef020e01b462a8be312470c441878c970f7b1c3463f47b78a161edc2458489091a13f4286806918f6329474e817d1856041c034848b00da123462e8e9d091232943de806f0306248c749846503de256c75886ef0c460c3c64147b7891a122c27e85030a1a01a43db8c7a99071c3464147bb804e005c32f84508f6f01a4245806d091a317474e8489194a05f40c18c2b1d26041c0f78e6f0f6e320c3868ca90c2623c23dbc05f070e0c3c3c387b708ca1eea737c6ef1cdd3ac6034806d18ba017c3c3873b070e1e8464186730e1a32a2757c5270a851ede3db8be29d5701bc0348c73091631ea750c06f00d230ac2458c229d3b01bc0358069186e122c6174e9380de01a4626848b18893a2624684991da13a163318f829ce7198c3834e7181a6030428c4e6f80de01b433e86229cbf0fa41e084129ca3167438347398cc609dc39c837a9c9f01bc0368e498bb61882237c3c50771106e20d848308dd391e11d8e3f8622421271ecf79214938ee34485e30c35170e21284bc8203040420382390b8606322c9c59303691e9e21986d88cdf04740b1432d8c26022431e823f1eaa42143d38775065a1e843374781839a1e02714c3d303ca057c08981b49c3f1b943738ac49c3b01ac03482350311386e0cb8584838b025c0e24df187821c1a6e6c6e30de5372e2218dc98ba617ca6ddc4410c6e17ca6dbc6331b4b17d46c2c6b90de90f86381870103ca0f840f14d838bb617fa6b7c5d10be51d4630085ff00ba1d426b2c36302860e026afc6690baa18fa6a5c057015d35260018d4b1a92383c444826d0c6621fa6a5c0030796022c0478d4904a20d0c13682fd10fe197469f88849a93000c045808f1b95346e67f80029a03022c047866304ee0bfa67fc08b011e0d0c65ec26905ed09761348382825f022c046822703bd000e001812f11120e5c42386e7197a1bd43168633110621fc12e85db07ae1b9c67f838a84bb0d5c1ac825d103533fe377827d0e1a187265ec003025e222442386e7197a220c667c62d0de932f637386ef0e1e1a1c4428cbd10f61bdc2b68876997b169c43b88790a563d84439412f8056032c65e828b025e1c0c33e866a825f04bc1a78397019a02fc5fb8416997b0d3c1cb8003108e0a8c1288cbd04e23f1440d4cbd869e0e5c15180030fda033405f8019005609ec1e48417197a220c5fb812e997b21fc1a7808b011e18a47448d1b05aa3aaa65cc6eb0baa1b123e1c3d70f671bbc7dd45818dc20ac61eb870e83830f241bd412f869e19f435a41298a0e16da001c3971ae6386c6c18d6f00061f0c42e85810252169c42d412990a61ecc0458081011e02340cb81d110a2025c2578ccb1972070c0e082b1025e04a420287b08b03377c42d819701160234666809710a1000e70d8d831ae60e5c6b780030b020d74045808d197a065c1d38ccd1af20b5416b83a31b9236dc1c3828d1b7532f670d8d83000635bc2c08ddf125208d46ef83970af635943efc9170f9715bc46045819bbe1f4c37383970122023c3e586f50b021f5c03b8e3b0fbd16063198ddb0c52352c3ef4195846a105a001ce1b1b060e5c6b78d490006160448482b306ba06541d3458185660d74045808f074e160467f81bb046a37c22c0c6e70616246a001ce1b1b060e5c6b78d49000623a44848091011e250c03b8939011600b400c80971c79000e70d8d83072e35bc6a4808b011a000c4708097199a06560cb85a71205000e70d8d83072e35bc6a4808b011a000c47c8097199a169c6d240039c36360c1cb8d6f0b0235243738091011e01dc0018659032a23f429488ee832b00b400c8091011e01dc22a83970116023404b8ccd032e169c0ca42af846a10420cac0970122023c03b8d73011602040468935125a11147a78d01197a134c6908ccf0ad60abc08684d70a1206545f140038122023c04686530caa1b4c2cb8679000535263e686e706161f422c0c3971c36360c6b78091011e36142cc8581056635243e98e290f9535261ae82b31ab20e9c1eb8e1f1a91160670d8d83072e35bc6c285990e020d743738581000611fc47c8da51b991606048808f0f9a1f4c3ef85271abd000e1ae808b011a000c47c8da51c39000e37380cb0122022c047802b011a01dc32a85cf0bc60a2c0018e3f012e1b146668581120624d449686331c8b11142f94e3f91c21b1429388e49abf357c32a4d85872e1f54474809712120244045802d0032023c0468cff199a0acc6c28077127238f622a84451a2135be6fd885d1c6635ba71dc2b31c5312cc7424de1888a150a6e8c65f0e0d360e045808d1ba237846c183cd1c51360e6e88d831e9e15dc3e44de19b0637842d98d6e9bc3360c6b887cc9adf0d74045808d079a089c0f281df0b3a04940a3836f1add360e2d9808b011a1f0c1e68e331b06214c11381e503be16740928de09c670f34045808d1c53168c11381e49ba3) (ReplayFast.packedGroup 6 0x184c72342ef878a0bbc3c08d390376379a0bac5530b7e3c5a0adc00905ca1244246873505061cec0ad8eed02ea17320adc2830e76002417284df0922121c06880cf00da01ac2e2832d1c223b5c6cc8e6302b6039c0f7830520ce3bec20083f30e1a0eac1d48f1d1bae3a3c2708613010a08fc7aa432d85061cec00482e50922137c2e2849301a2033c037806d00d619c47138e791b523b1c07381ef060a419c786840107e6169c38683a91eca3cf47518f3709c20cb2315c25906e5137e24384910ac2137c23b45618f42301226fc4910926121c38383ad1e3511de248840d8926123479c42e58e7600240378c1f05061cec004806f00da01ac2df85c5081a3b7c6cf8e6b1c2e302407381ef1e5a127c78883ad0e0e0b9475c830520ce3c0c38686b10c463cbc307869b12b50b9603784090532390c01e806f00da39ac06880c120e61c7c3908fdf0e3a0b941aa86ab1e5e183c72342e584760b44172825f1d2e18ac239c3091ff1103639d800900de19c400484a7093a0a0c2e285bf00de01ac70c8da11e26302c07381ef075a1c1c2398f05081a169c7b28f2488e701ac0378da103de039c03690451cd91036036806f1cda0344067840107e61c341d48f311d32137c31e840c875b034c06087bb0a3507360378c1e80131cec037806900123e3c64a806f00d2038e7c78ca500de01a47c7848919450026141873b00d601a42e2818f05061cd439d85c50b7e1edc06980cf018201bc0368069004e008c00b851b01c60024247849b17ae31546228c8518d6113c22887bb18263dbc0e686ab0c46325c30788f102921f6404b81bb101a30ec1bcc3c5035d0736034806f17ae3dbc2e28c4500da31540358c2f019e008c358890b002209b41bc8c3b039a06bc1d683ab18be31fc16a83870fc90de6070806900de01ac61781ef00da31540dd82130eba3fac23b87bc802301b43d4400981c60304069851b0b7e01bc034800900222f546358c1309063042008c0c101a6146c03487a118d6306a004c06d00d23174071806f00d2004464a87a10182034c28d87bb1ede020c2e2806b00d2017c61b8c4d0ac207bc07083790d5632a418884e10c2600221bcc0690b8a3134070806b186e15843dd86b118da0de42398c6505aa1ff2239c0d1004a0b1c16483ad0c9a30821bcc0690b8a31340358c370ac2033c1e283d30f02310c0dd87ce802301bc0348c9509063232004cbe30012004423940e380de01a46498c2700d216fc06080d30a362f646358c19004e005c2288ca50b7e31c41bc85c500d2312c070806b186a07bc067883705a20f143c08c410376038c021826d18a520de036806918b601bc64986110b7e31c42e28c4b01c2020c0358c3503de23ac48586ab0c46329c14c880d106e0c442708c5304a63d52475c06d00d2316c0378c930c221c0c070808300d630d40f780d1004a0c9c18286b111d60b5463182c705920eb41e38677188206ec3ec48eb8d2e017c4758fc298e301a45ec806f19261c1c65287bb090a322a635c0c1002e354c8118c2b8cc21c1a614cc93184f322c2428ca497ab01bc0348bd917ae120c5ea490b80de01a44854c2180da01ac034848f186e31746268c9d1886158418281ef0112137469e490b98da319c2478c6a8f43009c00b86dd0db6114a2a9c027002e154c227473b8506170439a873b18421e84034817d18f523ae23087fc91bf23ac46f844112151e86034848b0f41308639d8c290e691cee141873500de17040be873b1dba124c777473b80de12342528ee08a1b129478944b5804e005c22742838e6a12d439d850d00d20a0c0be8c7b090a31c2286c06f02fa143239dc4b50f6e30842468493184e1cec49d4c218f6e01a4615893b0c6230846524c2b81a603040378069123215bc6528e6f0a3e3e3a613c4651231154624f8f2c896b30ac39a8c270aa201bc0be84b498571cd46138c2980de01a40be8c72984f01bc0348c271842324a613c55101a603040378c211e22126428c8f288aa3154439a4c238d7a0dba610c7b71841154606980c100de01a401380170a32113c2a88c271846307c6484c2781a6030428c8027002e113c2a8806f00d2307c6494c2380de01a42384c1f983e128c2528f2c983f3ca42538f2a8e6b01bc03487351846307c6b384a51ad5307e39a87b7183d30862b78918983f01a40378c2301a603046b584a71ad2170428f8c1d8c6239bc49d473581a6030439a848d092612446bb8d75125f170428c473580d201ac60e8c210f6e1cd460f8183185212242b08c270b8a246239ac06900d608340c4892f0b821cd2497c0691ce21cd67508c2680131e4c3c88f7d0e6a00240ae47b78b6615dc3db4923890a32223dbc1010b6d1ed62ed86008f5301a415247a182fa31da39dc0d30182124479c8e6f0a3d188e31186cd0c3d19c633884a709223b82338cedf09263bca286c57d0aa212d625a849f090e3b8225aced109263b62080c06f00d21edc25a8c7309463a2476f81011ab60a0e2a8857c820312d403787b700d231cc2518edf00d636340368e530a06143428580cf024a00ec08386710e3e1c843938fe70e561cfc38d80dd1d961cec6898283030e04040db8799826e14f42be428380de01b472980c1002e3a94182828306651cee034806f18e600ec09280cf00d6009404d87a9036e06fc0de82d11bfa)) (q (ReplayFast.packedGroup 6 0x121c01d81071e32392c11d81c88337017c0cd848d09260a64762419b83de039c083874b060a1c7c8048fe71fbe1eb42328461033504d62468493047e34d4249848d00da39dc12880e7007604d211fc0e70926123401d810700da017c1848e77047e392a184c0e7091a01b467b8ced20921c7c7f38fdf0f5a03742328d1f1c8e1c3469b4135a0e606fc01d810700be1c7c3908fe70e7e1ec409a838506d908fe041823e85f712342498e22847f08ec11f904908ba2f9211fc23b0106037c824871f1fce3f7c6a6815d08be02ec84241fb837e06e466a40e3801204940358069031200f40fd80e2809301a4024823f1d5631da11fc009024a034c060806b00d214641bc85cb031907260608027002e114405580990bda0b443a1876904bd012601e8493091a034c060806f0ce23bbc17d8378807b08fc024806f039200f406980c11dc2129476e82fb8b9614620e4c1c9047f00f411f80488133030401380170152113c0db8098847f01bc60f81fb81a603045fb41c9830600f20bcc32b07fd03a62068499093e3caa053c2990c0100f6024800900de00f46fe80a71bf203a470c806f17d6034c06084a7094a385c70a81790a3103a6037806b1afa041c0368ded0076017c013801719be020c06f80e903921cb404d82991bd2412411d87210e261cfc21c81371c1a14f422741c980de337c06f81c881d301bc66f80df00d635f40368ded007606dc2b280e91c1207dc82240e98046033c0d7839900de33046f980e905ae0a646f440e980da01bc6f6823f0612037c7ff82b4814f0024037806b007a35f4083806d1bda012406780230e960c1438f90111fce037470481fb036e029c66f8565198206bc6f9839914f9029e0048049007a01bc0fd81b700d635f4083806d1bda1d2c38f8fe701ba1c9c38d830501d2030400b80a705a20fec19841fb80de01ac6be810700da37b43a587210e7e00ec09b853d096a383424f8e18813314f409b403d807a0b9c02484a501320024073803b09fa07ea173c5b3020107ee037806b1b4100f604c81fb00920024035806f1b3a07bc08380e7007600f483982fb0e4216cc39f8798813307ec024800901ce033c060806f00da01ac0118017036e06fc0dc80991cd236746938ddd03de029c0d782d1073213fc81882e71c823a54824823b06122f7227fc023019e06bc1cc806b00de36740368e691d6e13fc3a590670e3e3c048088cc112ba3a5204cc009036e012425281bf00de026469444ff80de008c182830f06123ab46608e7c89fb07bc17d4379801204940358069030d073e06780c10046005c0e78379014d07ee035800900d2049473885c10311072601d874482f3171c2a84099818207ea024c06f00d200240358bd718e630bc08380490132324c0bc8c4503de05747f5875d039213f464885c70a1a038427f450d8b8e16cc034806f00d630bc0f78bd7042606fc27fc551182513f62d9806900de01ac61781ef020e05747f5875d0182005c0778213036e06fc0548c12839301a4037806b185e0024639804902f231140f7810702ba3fac3ae8e71192203bc0808213036e06fc60980ef00d201bc0358c2f03de041c0ae874d0e363df40368c550182017c00b80a705a213f462f81c905ce142c27f8c670f720c1439b44fd81de01a4037806b185e07bc083815d1fd61d743a38ffd00da31540678023010e0c2411f8be3056a13f41cc8213035e06e461d41c98182005c05382d100da01bc0348c5505ce319c18280ed066505e603780690132060c649409980d201bc0138017013214f42a0844f19090266034806f00d6159c09280cf0046143404c8c1302f230ec0d881c9031105e6034806f024a143404c8c130182005c054806900de01ac617810703e605743a3873f0132304c2b38125036e04dc0238c4f031203047f2806900de2f5c0bc409980d201bc0358c2f020e026461d81f30e3216fa04cc04100d201bc0358c2f020e01b462a80cf004606c40da81b7026e1cf43a08fe70e5a03740ae8c7f01660ecc04c855318bd14362b3872f11fd0126034806f009232442868471192516fe02081bd026d14362df857b0092009c00b844f0ac101262df85b300d201bc0358c2f17ae002409280d3004e005c2e28c4503de1cd42e3857b0e76113c6358c851826012428688df037e03842ff82130bba1d6c25f872b191e132404d473b80de01a464a86370c6218e44a8895b0dde393a39ac5c500d201ac0c445bf9ce201a40378c910ade04043728fb9128a3074379456180de01a42df8561190916fe26f8c8d0902328a2b0cc91092e32522a9c2d505ae319c14c8c4e8aa3034c0608c6b0a35143606980c10a36197c46f44df8916248a17dc2fb20e510362868f0e8813197c6c1440185663d1a1d6ce710757009c00b832d8af6113a177c3c703610b9631b86f88507009c00b854f089d073610785bc81c701bc034847701c505d60ba8f11094e3c4a0bac49d0aa1056e243849309223c6a01ec06f00d200f4238815b039a32420adc48f0922328a01ec03d081a073201ec06f00d23e3c65240098f6e1cd4141873b00120b942468487092612440ba815b1e721234243849102ea1584249806f1e360eb438385c50ce2034406780c100da01ac20482991c9a389c73c8da9007a039c0f790730e3e1c947ef875f04260bbc1aa86ab1e7a) (ReplayFast.packedGroup 6 0x11c238cc6390de91c4e2b78b9e8e2315ac2ba8b588d7f15cc2b58bb68d5b18b46e646a98ae63d4a338c4250bfd192e31986f88c93308c37a46438ba2189c2f942838ada15dc5a1427f84fe0a0a30fc20f0b71159629285648c2b1b1c38345cb8a4a14021d6c3ad031d171e3728fb08b7f04c46f745938ad610ea2b2c1310a01158e0988e0a8ac304c42a2455384a20dca2a8c13106dd153e3188bc88a9704c41b9452184da1812286c00910411416319899689ff09b430044f98d7e191226fc3970551127e107850b0b7911c618f86b08493092418d82ce88cb0d0c1e5901e88bf1b0c1b744478b4238a21fbc20902c50c263148098821f1384087430789ee0c22069c65d01a505d624984de82b7056c0ba42f18c52320215dc3d1107108fe1e487aa83c303e46a94183872218520acc3c11f2904d632d84f881f7081411f40b9879e340205bc20502b102c6325876e815b0c6c3a44001800219640c1865b12a6117c32e881304b2020c04382df1025027e311816c80eb130425f8533084a156a025c00b10f900fe00e801f0592036425f400b810a021c19c40018306117c041808700022584183865f0ea6253a000c45f0306020c043847100ea002c000825105be0aea000c089010e020c682865f08ca38ac00086ad01ee0bc474f8e9b1aba012c7468c61093217c44644001810e022471580831a0a197c232800101f2078435a40018106021c0448d05010a3714058800d000202b40558d5d0396012c7468d5718c241cc3908e9f0eca17c424f844710be15047a7400b80ea117c0c1847108ca067c00580c505920b2c12183510cbe1c0c0428089010600fc6698ceb07660fdc07d82a4807f03cc152400b88be060c232819f00ea11c432f800b016e022404180b9026a141468584ff048609ec1648d31009e017418f8c151a4234cc01f860f013d141604280830112334c102819f026a1aa41898d311a660b243078025049a05b483784f10c3d13fe041808919d6021466982050cbe1c0c04082a500d212d435a84e717e62fdc1fb44b589ea11de18f80da87ef02240418d1d1a16338420983f709fe1fba05cc19f01560074025805505920c4c15240758306119438180b1001a000405c80850112020c04384ed097e1304019801f084a10cc215859508ee332c6e08dc30156408c0798dc71872120403a871f0f1e019c253c5d50c8911de0428083033e0b3416480c5063a0c7c05583b919b2334466486d10c2618940b6447188e2119440986650112020c04382df09a2191412884370b9e180a15dc4651026197c15d880888cb198c33082bb12a511860a4855a860f2584330880e8307117c253845f08e2196c041808909a2133c2828183096a22d20c1c089010611c426784f709a210dc230830708ee19743808085010e11942e6855d0f0607fc7df85330306334c3248cca894f11842538470896b111425a44ff84b2227a232c56708c211c40448083094e196c25a84650c6622ec27ec6e50de512d6044808308ca2322253c0890106119446944778106021c4a0865d0cb620143a9893688c311c42308089010e0aec32286bf08ee3d8449583070b4e24da23bc6631ec2200418385a71009118604480870c860224041808708c20b72238c0890106021c23b865b0cc6197c47b88fb0ff2190c6af86450cce05b436086ef0e1e0b741eb832b111e3564238447791da1d5c3fc865d057623da238c3e910e1117e41380890106208c22f884108cb141426744618d3a133a22fc6590cbe20f415d883288bb0fa438744398daa1882206c5dd0cb618021d6c30303210eae07c80ac870b13bc18f864d0d290de6319862d16090cc62228c5683f707ec6728db4865b167c2ab4309891a03a2173c5db0c3509fe13f8f8e850709fc6518471194909fe23b8c1e848331a45b7423f8242164a0e7c0f3190d07262b986f2833f09242904183838e1cca080c3cf0e71038e2d083d318550386120828a81a70b0417c40c1844e0f3420840998dc61bd2024c3590d8900f63098e3e801301ac01e80090092026424884931b5102660358069186a123c61b4049809201ac0348009007a034c060809901c2146461940e180123a7204cc06b091a124c7388da68093170403580690012012474e8c32809300f4004806b091a124c6d340418a46150a004c23f004e005c071832d001200f402480e3013208fc080804105ce24642b1803d001201240718099047e0404020848b00bf159c3794041804e005c2288183020e01b4034805f004e005c0cf808300820eb464c8c591892137420f81ef037e0384227853d0af604dc0e4873d1fce1c4413f87b0833f0eb40348c1707560a0c3d080d3019e030400b85b10afa152c2cb80ab039e39ca080c23f0132038c02481830012049406980c100d2009c00b83ad089e12f425f853d0a9e15ec080819f182e02ac05483d30b2a078a080c03d06120404473430980de01b4281850512322514232893b0cee188a0cfc0410afe041c62481ef037e04dc39e908f033e165461f423f81c6034c060892f047d0bee0f780ed17c508fe04c85608393041c3c5873d0f31066e06880c1072e0d5204cc09901c6034c060892e826b020c0448cf4813300f4004803b01c601240c182fb01ce04d40cd9073091a121c0368e610076041c390873f0131066e0cd8493091a))) (q (q (ReplayFast.packedGroup 6 0x2ab458d878113e50d4e1e38a1f0b3a2f4c0d5872d17b20d4c37b856b1ea22c8c55e89fd0f030d64195899a86a70f1c50f81ab0b3a1cb45e9890913ea2c745d4832b0f020eec1dc8beb06a5312601f8f4f150500fe0d5859d078e230c0928c3503c6007410688ed07f61b5c1eb8597007e0eea514cf4f145131167a78a269887293c620c59314ad30fe32f87b4970715ac5c14c378cbe181a5bdc56d16f5287e50f872d16a630dc3a38c391ef623aa61ccf4f143130de50f872d16a63d3c50d4c21872e030250fca1f184215cc61b8c391e9e15cc5498c3b887e30ba61ccc370a4e15cc7578f4f087e3d8454d4c378ae630dc7a78aa2986f15cc7a78eaf151a10dc7da8aa908123edc5554c21986e15d435f8b3917f62d7250fc72d143e2e846108aaf0e722d12610cc390aee2a3c4ed8b4d06b212cc1b6825109f210dc30386030cbe176c5a78d5f184113e625984d105ae13e42c14c399e9e239c5474ba1953e1ce45994a1f96fa2ac45a38ba1174e1b9c25986f7143e1bd261bcf4f154a2a547bd8ac6943f126c50f4c3583c63fdc0f34c33803a00cc2274c2f8dee1aec2a14c2384e6181a610cb4b183715dc5d24c138dce1b8c55a4be584fa2ede1ac86e70715299e5338b1c96a72d4c5cbc5730aee28ca5a9ca390aea293a533c57716152016558857515290a0e40285730505291660483b6900b20145cb856f168d234606c8f7f0c4522fe046802b11d922b62b98c2090ab10ec7a788548e5b308c5db844b0892168c1e3872d06be054c5fb838104ce2f9400488ad11a222fc2598f4311711cb661183c70b462edc5e9872d086e29146158a67183a304c3794a4594c229145368a6f16a628e25dbc5a3176d304e60986391835142e283850b14611dfe2d181490efe35740f34c2b8aee309e2b68a3494ef15b452a4a6794be292c533908114ed308e1e38c2306be054c1388380984725043968c21983a1bda60fc5d50cd2190260ec6e70dca287260dca31146a420451b4c1988220a642094c1794c229147ab8a6c982b18e451e4c1394ee18e451f48df947218e4537472d8b46237c3968bb78a6606ac2d68bb70b2d30461dc83bb011e3022540c08d011e0eea396c72d0b46237c0a48c111e822a04608c3c707d2089c0f4841301ee35725f2c3c7181200d4565c1a711d91cb62d181490e5a2f942b385570a462b2c47d856d0aee3d845a84be591be168c0a48be5041a16e43964be5878e07a40f18d5d034a3e1a396c3c70b4605245fb88df089611243a28c09150e06942d884f50e5a2f942b385570d9e1c3a604c36506ce00d25fbc08d0116079a5f2cbd90ded1cb646f83c70b4605241eb83f117b21bdc2b385570a6e058c0798d5d0e5a07a2079c22503d203cc0c448df878e168c5f288de97af1bdc542c6e70dca2a1246fcbd70b46237a5f1c3bb0772023c3688be297af0f1c2d18bd317ae0f5c1f48bf71e822a025fbc1490b4615742b38f4f17ed30161f4841095033d3c5404a878292168c1e381e711da1dfc00e80aa95032a1c5408a8521022a2a5fbc6f707f21b94562832b138d2fae3688bdc97cb14cc0d5855b0b5a165c09284bf006613544764be387d20d4c1dd8bdd863e1c3a5ecc6e50dce2af25ebc6d70d9e0ee410285b117ab13d4387421381b216c2058c3b701621b6209bc1371f9e084a5e9c6db1ba12ede21284be96a712cc7c0475789661d5a582c6390df125062d18940959715b42bb8b3494fb052441e48218dca2082512c6210c3a13cc7bf4a1f894213324cdc36f07fe049410681e292c3199c351495d8c5a02624adc507012e133a352c32b0d4925462ed8602929f141c0e64945928a18cc31c8b70928b2f4c31b8b789283159c48c493b84b236da49bc5670df124be37286f4925728345e589238f7a2b4248cc1490ab9242e330846291f715b42bb8b5891ef0a54311437184b20dc2478c6290de511862d1846091db0ef41dc831d059123ae7a78a1691cf140c2db48df8aaa156c2b381251185123e250849b091e3c3a45dc56f17690dc61b888bb0bed234e2208dc89193178413186009187308c37b42658bc2099430048bb886e04942ad488f9c163d3c09285670aad222e2cd853300ba01642ad48718cbe10ca3cfc79f0f2920f611381e8907309647a54837888a151a419c5731599209e36886d50c35208e3618370904315bc37b480f87ae3eca393c727174520361a7840e901315cc4c848058ad615d45a942fb820e0bea1a8c35101b5200612c854a8be30dcc1b786c30d7a151c2f886f48ffb3d3c51247f986a241da3f2c6371b951f6612c836c8f9f1bac80e47bd84b23f123dcc54118ad1ede22281d709a20b5c19847a788621e9a238c47105911ec604b82de8f5b025c26847ab8ada266a3d4c3590edd1e8619382f88f331b8c37b478b85f20bf435b826b01f202a23c0c3d707f11dbe128836c8ed30aac0e783008ecb351c6a881bb196d117e22f85468eb704c423647578a0613323a9c5030b791d2e2928de08a43109429045878326161a3a4c56b13451d1e7a78a1e8e8b002446147438ade1bca3a0cf4f15951cfe3198637132d1cf62bb856f176d1cee2b68f4e8e7315dc7a747378012222a39ac56b0ae62ed2396c20d07f51c9e2b68b988437086c06d434b86961aca38dc197067119c60989024886710cc33844718626) (ReplayFast.packedGroup 6 0x180436a837a8cf7195433d82c6827f04fc01a491993c215cc4ed48ed86c20d8c01a474787a211243a348bf80ae408a104c209031d1eee27485188e8f054c388cd6507020d8401a45218b463d3401a81410aad13fe2d08706844b051c1c1411794ce15d42b98b10822b045408b86d88437089410d44478bba197427f421f843e036c051844687cf0f4c2ee865d058219441f381ab0e1a0eea1f3c2c10bba197432a865109de148425e43e587ca0f9a353ca5f0ade2902332c6650aea15ac4ee466593e615bc4ed462b8e222d342b78b9c86e30dc42ba856b16a10dc65ca856f16890bd6314863314e9071e0d5859681e70dc436e803f0b420f1c38386650c5603cc0e386d70da20d942ab89bb0e1e0b2435387470775071e01f85a10dba0f1c38380f3038e1b3c1c441c7878e0edc45f803f0b4226ec38782c90b521a9c01289b881e700fc2d083c701e61b5c1d8877f0aa903ce1f883ef007e168436e83c70e0e22fc48c80f30aae0bd40e385cd0f76076a17ac3c711d903ce48c803f0b420fc45658163078e1534114818901e60bd40f449418452173248cc03f0b4224623a3c1c70b991d062e685a9043d199601f857b06e111ee211847a8c570dc41e3803f0dba16843324587872211e21b8c58706be0dc41ab89b518890dc6315858706be0dc2315c58706be29b47a788391435161e3a085870c5627347a78839144d18ae3a0837186e21d1c62989411e9e18ac50c47478e8e27ea3a0c3710b0e280c52187409407280c521cc531e9e1bdc3728aa094070f1c7a78c411545161e1b88a03078e161c52143518f660d441f781da94db3d3c4e245879e9e2a7c25981d7055a161c1de4a439e9e2aba1a8c67d0f6616a435a83ef06a1287663286f2941b321c1bd4a079c3e1bda501cf4f156d1996332870693d70f1c1f881a50771110e222844293770fbc342870e9373087c2e6444388862cda495c5d3009119a6313866917c50e7e1f78bdd076d0dc62d3803f9256159c1b8803f073e26e436b835706be29a41b781250e6a2e8c2d1855693730dc41cf803f0e76325c5e18bcb137629a456685a3111e148c7b08b8892570dc401f839f12473d3c566439f86e200fc1cf89230ada2ef2491c39f06e200fc21d8bbc89f33d3c559439f873e1cec01f837106be1b5c2d184f90b8e223c55f45f7824a155a1cfc5f7007e0dc41cf873b0b46248c2e38abf19020d642b3836f024a155c5438b971709248e5d9856d190117de1b8803f140613e65118f4f0ada29621cfc73b0a6624aa1b8c3710bee0d7c1cf8a6d124628321cfc5f70dae1cec2d1839f09f2290c39d85d306e217dc1ab86d7140e27aa27cc5f706be2c8c1b8c5f70dae1cec2d1839f0bee0dc427c8357136b0db412c89cc89f30dc42fb835f18890dc639d85a30ba617dc1ab86d709f20dc44a0856d0aee277227cc5f706be13e44dc856d136913e639d8a430bee0d7c53b84f9143929862b38f4e948717dc39d86d7125706ac2d6859d0b2e05244954a078b460dc2495c5a300e917de52185f7140e00fc4954a078bee1cec64b8a6113d727f4503908113d5298639d8c9714c2290c2fb87bd157a14ac7b08aa494c3290c2fb8ac6948717dc39d8bd7192e295c530852b150e064c60b49bb878e26ea501c3c70e7626ee0a9839506f917de52189bb0ada17dc50187bd1585290e4dd85770ada17dc39d85a3148627725cbc1930a463d5a521c56704b20dcc62b8125193127367a789cc937717dc41c894188763d3c4e345f797ae30e42b689b914ba30e44dd8bd7172e13e62e9856d128210dc52184f90bed2e5e61c8bd7172d30e65eb8c4513762f5c50e49b59e9e26d250ecf4f143a14ac7b08c3893f710ec4fd4c9d8ada15cc4f949bb93761cec5eb8c97191e32747d889fa993b1d1c2b687bd157526ee39d8bd7192e26ec53bca770e8d317e12c837306da04943608c5f0ab5326621b855c992f06ac1e383b90dba14cc476c70b11d9323e37286e71575321e130826f0069312e1cb8478915b0d7c1e38c4a8e7722b401f873b1746164c5da4c838dca1b9c55f473b807e22b439d857319033d3c63fc43b157d1cee5cc873b15651ee610685b88c57096431587b91e951d1e41c874698cf19f4358855f0d5d319635c85f4988311141988c650a912f8e69f86a305a6316a456cbe3115a319c620859313fa1ef455e4c4197c622b46208c6696473d3c51048ad964615cc4568f4b04b23d3c2c989c6915b2f8c4568b2298e3096462b854106e52c8e5f18b2318e209644f9873b138931c67a5856d1f8a2ab2636c44508862d02635c44508862ce2565c3c7005e2b2a563c7bd158d319e52789f50f7a2ac2632c12504a20e02631c5070b7931861eb8c3c98bf10dc2fb4c5d8ba61b12476cd5511d9316e2e9864098b313b42d84c558b4606ac6e94c53888a3aba627c4451b91313606b8518807f2f8c01f4c4b828e0e02624c3950e61310e377870e97d7002446c4be386be2f5e1ca82ba963710dc50fc2710c051e062838503169d1cb661a81e780ae079a268c2d709a100fe3968a1f0f0200fc58d8b230ae628a40948c389647286c39d8a4c96371cb4621803f943e06ac1e3803f13370fa45f147818b3a0f1c5e9435389da12fa01fca1f0b3a1cb41e38bd306a61e042b9803f0ae62f5a3c0c1ab0b3a0f1c624856d1ea2)) (q (ReplayFast.packedGroup 6 0x139640a89630566222226ec6ef0bc636ba20dc6cd0da23552182c03300620da217dc26904490be6047809100ed02a616083c501a60bfc07b80a885eb0f3c13482f8853f383c0014297846a15f20bfc2f514e218b4539416f8d820db203cc4e30a3500ee5cd803b00fa01e46f486dd0db6114c2128bfd053e05fc14b816f181630345fc8bef17ea2f8404484dd060a0bea03cc03b173601e46f9829f02fe0a5c14e816f180e2fe45f78bf517e22f842418305047627ec605874d1f9a4214304809c80f32e6c60386dd0a822d0a01dcb9b0dba2c8c65b803b00f2301c2a0815b9c262a3a03cc49d0946300a01dcb23196e2e6c01d849d180d00ee27b815b09ca2c8c65b88bd00762e6c36d86ff0dba1bec36f80790e4a1e34603854114662d242bc85b31b4a36dc28f825113b6041482f415b964632dc45e803b02b601e438f878f17361b746038c0b0a82106c5a784e10d41056e2b3815a996f1b7436d844c96472e6c5ed403b973600ec5ed48d39c262ab245ec6ff1bda22f411a8c4a917b2c8c6f68b9b1bde1b6c3638d0f0e1e16ac33c845b196e247c47188d3117937ce5cd8bfc996f1b743154b2384162c8c6878cb696471b2c37f80cb16460fca65bcdef0df60f8c35786fb196d37be2b38ded0dfa375e28a8dd69bdb1b741414de98db61b748104de78c5a18cc5d54ddd975a32a63148bb0867f0cfc34286b09737159c09286fd0dfe1b7436f8b9b0a8215d41418a350262263c11481e90b9a024c27b84d316692e6e36d86dd173218cc3148b9f17361b7448088ff0df632a26ebc2330b991cf639e8b6a9ba719746e8c5e30ca1373e72d8d93070e3b3a6e6c5e30d0e19423d0c3d91e8e0fe415687a09b8f028c18040458dba0f4c0224dc5822a00d26e1c6870bc61bbc30e4dc187d2103a158c667056136de12c8da49b6b199c3504daf8d0e186a6d6c01d206936a613686630c01320627a8c80957b081455e4da78e021c0c0f24da18c6626ba09bc6dd0b361c1a083c10703de04da6c6c055204533562b98eae999b198c66a4b898bc62e220decd8d037a33326cfc5a30ab5367633b81649b33023c18f8c969b1b06fc6664d4f89ea1a526a2c31f059d11f6272847c99bb18cc6e44cb5996a399c3068e74996b18443078f26837732d46a281bb1a9d333666e81b9199906f60de8dac9b0700b4228415d821a0572557c5dd0cb62abc83f4d7d879a07926bbc24b058d35d627685c29ad710a42284d6984961daa6b3c41f09ba019a699c6e70dca2a425e4c0c301ae146a202c01b080927be02e8035089227ba202c03108a10686019803106d2109a009cbc90ae62eaa006c1a100ce00340098f54871f197c33540658cb634ca031c06300ca0e3a10bc3cb042d07de1c781f700c610126b2c14f0705357e19180e093e3089c1e68c4a93df017413d49ed8cb219aa4ecc9ed13de18c44ec438b872a0e2a4f6c9f113da18dc4ec4d5b91da00d409d837c9aaf0f0c1c049f184e230fc4f8863913b135561bd87030c0128763198a1c8717197c13888c91eda18041bf842900b604ec01a41f787160e3c0fb815c9aa713b425e4d5182a61cba4cec5670c951d263a4899c83f30f041dd841303f2325a6a6c34f203d316e2e98c5b0be9351e1e58349082534f602e8a1a95970ab416b8aca9a6f184c3078ee09a6b03fc034820b20f90c6e047831b01b5093616582c7049a193a699c5dd0ca1349e33c86b09a4319e43284d1f8cc23e0a68ec5e303b133ae270823b19d50e262d183889a2708f43a2856d1a1f002445c4d0d890e3c62683c59b111d34061cb818e99ef0d741ec838a98b7316c12882ad05f133be33c813499db19841a486b088070f1420141d98cba07625c4c659171108961e882248b0f0f242c341c78b3a071a069c3c501a50996331826494cf0f0c533477d8b361df23c3c0630f0d33ae3098f63007927ee0f789fa99cb013c7d74ce1972e00fa16ac3f905aa343a66cc5e51efd335613687b48fb70f3c3ed4cd18dde1a4c3874cc18a56386a65bc55f0d6132be32f8ca998ce1eca653c3cf0e0d326602d844e992f040c80d439f95861b9464b411f8e1e0c7c1cf83bb023e06c264bc6f70ade2a6a341c57b0659116e341845a99030c646574c7387da0fac06d4c65846e104a602c3c118091afe35f8b4d0aee2e9a312c651015a1892614c15b1851315e1ec83f898a715244154681867e1a0435a4c4d8bbe11242ff4c45830207a2620c6070c02177c2274c238cbe112c6114c3983be08040c34c17879a08bc0af474788961d1a5eec5a302922fda5e5c1f903692f0e17182cf018a036418f8bbd8a321ad25d9c035034e30425cec149045215ec0ef80fb0aad2e5e1e384fe972b112429a855a971319dc3284b23811a023c1de4acb99d638bc16a8e2a958f197c3004a1b8122286a55ec20b07712ade55b8e811a1a0b5c7184ab7956e0b4c16c8d06956f33bc16a8e2c955f0c4c18c865095470b8c3284a8786260b1a53bc0c3189929b602e85fe94cf0d7c1be4a43840606d2513c2b30671286e2128034937326e4574857515f126e62b989b893f7041c0ae4431886212f2402c8050aee27ea16fc2b305bd06a62ce853b03520d4c2cb4a038da2393c60449fb951e15cc54a47bb8d6e1eec35849cd884623b21fbc3f7030d26e62bb8ae2894b122c2528c72936b) (ReplayFast.packedGroup 6 0x23943e9809708fe22f416e44ad87a2051c6bf883b10b636247a742df838a0b7c2a984ad0b6f169c40145538b4e2262256c2df0b4e06ec2bc887903a611fc45e8f4710b50b7e2a981d3037615e40e284ad05be22744a1887b05663d1c42e42df8376074c0e282df04a212b406480bf0472022c04785b7041e22544528573156e05f40bd82aa895b1fec4ec87f1100e15cc10787530fed0b7e0dd81d3038a11fc16f88110ff627643f887bf100e15cc198820f0b7a202c27b845685bf06ec0e981c5019202fc11c857905be154c25685b7903616e22a9cd430fa50b7e474894310f61f5404b82de895b083c448886b0f61074e0dd86950af2032c06480bf03a60be405c8b2306aa0fcc6b985010c7204341ed888d0fee0256159809101160204047808d065602546dc8e7a87b715e4437410d85f2235204ac2b31cfe36fc6c38cfd1cf612b40f9810d012a0f6c1ec87868a0322ac444886712c6100440a446387b235620e9cda31a362c8c68785a70f9a15cc0e9859d0c3e16dc28387e083a7024404685970a4616dc2a18507088a25520e2cb23037702440458029003202340dd8125038a074c0ab8da708c616740f28597078e1b4c28085530dda409443a856b10ed1bb63b2882a8aa7230c4218c530c6610dc2ff88348a03023404880190052055c2ce85970da6022c0f283c71afa369c06580c90aa614042e5c3f30f65154e0168c988a0317fc65b88cb0c622532231c1bb024a20bc2a9882f037604941b98019005206ec0e98157011a07140458da708c6355449a87b50c5a24c2231c1d3105e02340e2808b003200a40dd81571b4e0494376880304b224b436d82f919c21f2a0e9c1bb024a074a0eacddf187e172c49841c5837604940148019038a055c0e9cddf0e9a20ba0e2c1c503760494048808d045207540a488a70b2e148c40d820d10a620b42e38501121107160dd820d024a071411481d5044e05240e98463103611fc5e9873b0b7221fc40348a79b1211b448144638dda27ec5e98c02838b06ec09280c9017e00a400c81571b36377c41781c51c1e198411c859f08c61f2e8128878838b1f4c472820d038a200a0ddc1bb0f96169c6ef820d103616e421d891a90a725242e389269077022c0468bec905b246c63188e29037206c2b585731235206e480856d12111f7e31b863912a91f4646e863311951f364a4863312711f2e48b86e50f961bda3a6ce0b10b515a61288f4a837715a40dd8695926a18e446041bb8ad206ec31ec92d0c6e23020ddc569105e18f43ef808b011a077c3e981bb0af624a42e389168c7b022c04681df0fa61a5448145cb8c6223022b4c08b011a077c6ef85690b960be431e87c1105620fc65587730e9a1d962b5882c8e9b377c41585a7106220b4292874d103e07342a184c510511d3670787e3056637b440d463d811602340ef863d0e9a1f743cc8ddf0f9a15ac3e8474d9bbe1d344888631116d1d366ef8695826236ba31ecc3f04a2022c04681df1bbe350c6d781311f8a214a2e5c08b011a077c6ef88a71bbe15a42e5863d0262243431b88b68c7b1a5431e881e8d2b1d34625463d9bbe20ac2d388310ae6187a2e5c63d1bbe20ac2e5882c8c7b377c31e8e0b10a518f62e585f1123d15a66ef808b011a077c31e8da30d2a18cc41a87d70262169c49c8569123d1a56045808d03be210c34a87e08c7b377c045808d03be18f442187e1122a1a5609885a7129215a4493463d85f2377c045808d03be0334065862d12261a543ee8959122220ec65587730c7a04c43b249139bbe18e4045808d03be244c6a18de91bde37d444a81311c16212a6facded10dd37ce0b181869bdf206c40f8ded87d236c26f4c5db122636a46ef8de90fff1fec2c987fe9bd318e461e83d710de36c6048808f011a0eec1df87050dae165a489c639011602340ef87c90bb632ac6d8835b19560be46ef8da91bd20acc2a889129bd3377c2a887fa9b630be441f8da905661f8a0fdc81509ca07ec47e4da3922a18cc4864d439bbe229e3e685930fa1229659187c7195621ae2bc886b114a0be405c88a705661fc2452c57910d6023c66988a51a862e2415988a699971f1c45388991122332c4354d438b0e1fc2669c08b011e19846d14ccb856607ea452c8a10c52229247cc08b011e368a442c873056623e20fdc0910116023c04680971a0a332c2598197110906ee0fd81ba9287023c4a182f9171224e4314893e8ee70244045808d0ee6350c6d881bf19a536f6045808d0b4635f26d7c65f06de1b0c1ac837304a2181c21b854710a5350e048808b011a1dcc6a14d55926a18cc4964d1b91fa18cc47746ed8116023c3764c03803200ac601487f90fe207c41a83fb0c520f5c3d9883a90ff0dbc1ad837304b221fa687c8a10c6622aa65bc6370c52233a601c34704f5102621e840897fb1b4c32a4bf9826232c25fac66117e30d1c3584bef819a00b47bf4be18122023c0468df5073a36c25cdc08b011e0234663839d19b52c8e2bc8d1a93f7022c0478dbc8e9b0f2c1e080028dff0e5c37f83cd044e1d3420b40e9892603a245ec879056624ca3c6c74d0dfd1356047808d10f615e41df84d510610a7614e86008dff0e5c37f474d87d20d0c00147298196032400183f288731b4421c46ff8d42085c00146a1811e02341e083ba8af3023c04683c30e51))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ba3e9c0371efd1d9e19087668fa328ec51884451465138e27184bc8f9b079402981e283f70e542cf814f0aae1b5c29a853703f51f2e1e58661026d1f1e08981b08f8313bc2e14241848218e431b863117a11efe1ca82248f0f197416083c505fd1dce13c858e8edf19e438747658cc20d2435b474d879e23b41c0474b8c06181c36a870307010ade1e482b68e77167c2e646ed8aea1be2177c2ef076d1b066ac89de8d571c0c2074695840a316226dc3cd09b518fe1fe8499192518f6330851a8c3f196409a8d6b0c9d18162d48dd701b517c636f8ca688430f4421045ef86b21dbc20645cb8ad61d2a2dbc0ab03bd16c631b85f8864b1974160865483fb0c940fe42f1879a104a120c2f10481163e1af8d5686670b44199457f89b212047d245538bba181228fc65d06011406249894a89cb0c54145446f8b8216c20cfc46f033e0efa26ac61300cd1306355851e859f092c16744bf840e058a256c06901fa036a140c42712ad003e0078280870b0c7c277864d070a12fc26080330b1e0b3c48582c887530ea41e9876a88130f4c05181e887fb0ff4645848d1e2d0ff6240848719410f6e330834705e906f60de8cac81c30384155437381ce084216ac3c505a90b7e6238d6285b30b646b684c919650b6626584c51961058660182fe8247058409142d59f12080c1db42d3888224820fdcc8706fd06ee24684811919032e24b8f288193098c206402183f606ec01080c905f223540658091005a00a400c802b115e12cc1698e3d119e175431f8667051632d20fdc021019207ec169c5db0cfa1bbc5f7861a83f707ec31880c905f206ec048802d005200640158e3d12b223d425982d5099a12842458eaf05a50b560dd863101920be44ac84b30122126c242843f05a73c8c2bd891083f718c401080c905f206ec06680bf012200b40148019005614640fd8e3d12b224fc47a84b30a0613342428f2083f7176c33e86ef0812186a0e2cf4f09422482086cc3f05160a92064c10d0c6e07143fb80c9021a096431b8fc5109d0326064810d0c6e2234591882483ab0d3c15540c9838a032408686370fee20943de884e819315e4010810d0c52075444183f5019603242e541d5872a15e41fa81c5021a00840dd80cb0192024423f83f303aa174c0fd87e90dce0d741ec8f8d210e3b320fdcddb05661a520eac08b1022218c1ec82d51e8d07160868637004207146698824839b054c0e641c58042043431486610116023c1a389fb05ee0f1412886b10cfa405c441410d9196208448f402180421f7c3e840b9826217c204ac5ef0d8900860dd80cb017e0244045808f05f2025416f80b9004224544b188150a4e12cc08681fb09ca1f8468281d51086071416c8e7f06aa04bc6fd81251b2e25220eac147025e14020e2c2df00420be404a80b90376258c259810d202e2222086c815122a02440458029003215e4169884302ae1f8404b8bf8804302e417c82df012a032c05f810d06e607541aa81bb05f215e416981c507b612cc31684ad0bb600841fe44ad922221842b187dc87fb12cc01680190dde1874333863f0d820db4128844f0c0507163f1881f06560712169c3c705a500862bc8091011600843f1881f0656342c753828f1595008613e8021005a006404683fd0e0630441eb8bb7109630f43f443fd81221ed42ff828f086e3a9c34f84cc86e70b7c001809505be02e40868373019602fc1aa83db05661ffa1edc1bb096602440478f5b0d3639fa1b9c8750b2621da169cd7f007d075604681d38782266a05cc09511c2164c471409585be074c04a888d03a60e5c71982f911aa06ec45784b30fee02e43e441d3812a0be40dd863903aa22ac1cb81d31c661f820e9c96311fa12cc40a80b98122022c04b8d14812b025417c81bb019a02fc048808b017204940a482df03a618e428d884311fa258c40a87e10966025c46184a11a59074e05c8149024a0fd404a82f90376032c05f80910116023c1aa81d3108623f44b188150fc212cc04b8d0b1a0a0b4c1b941d383761fdc17c832b038a023c046836f204a30f41ab83d7077e21ba0e2c091011620fc41487c10966025c68540b98116023416f80b9038a077c10681d302f223720e2c2df038a1f8431c87c885bf075446e862d199a233a0eac6310c7233344af41c583760be405c81c503a718e44108926838b237419588af11aa0ffc259820d0ee502e640a86390fed025617c81bb0afe032c06480bf012202342bc80b9029e2c8c1aa83f31ae604340e281cd03a602544ec87e90f7e12cc1ec81971ba9074e66587f0839b0f442d18bf6838b15e4444863907b5043617c89630c72043204ac091011e0acc04a88fd10ce12cc1ec8e8a8377032c06480bf037615e40e28ddf10f22c8c44c81cd1aaa24d417c80b91266200c1aa83f31ae602520e6c1c51bbe18f40e281bb04e207520e2c1bb03a6334c0dd8579019202fc0e284ad05be0c9c26a87fb13b21fc43f687bf0b6e08e44038573041e07341fe8b9b098e2f8226ac0bf038a06ec0e984ad05be0c9c064861f09aa22443e38553012e08e443582dc89ab11fc3768d43012e1352376c57910e6221434acf4710a1135623f83950b4e0b742bc80c9017e08e406580c9011602341f9869507f20ffc0de83d9041e135234ac8630566211a30fc1bb0af2074c25682df064e) (ReplayFast.packedGroup 6 0x34f401a844902020c1c12e8517086e094436a86d10dae0b3c1ab840f05360a3413f862116ce09042fc43578daa1b441ab83d702360634148862104823bcc39e8d5909fb27f42b789e0860f0e4c1e482b70dae1b441b1870100ba1f5408085171a7a10dc36a835704ba0b3c18385bb07ae186c27e45bb84a2103c208829b041a186c13f82410bf216ec59d850716e50c1e36a86d1060e19a414686211a9d19a61ab90950e3a0f5c34884fd84823bcc2bb856d11f60c644ee8b570cd22d6a18ccb711ab2278a183c0d906321c72167c64f0caa0c7c6bb4275863a0b3a080c34f01cb312c11887ba80ab0f240a783930eee352402a80e50af6387202ac14f056e09c41c9825d047e1b5c080855b0b3615642b38d9f00aa1ddc1e4825104ea0c1c27e867f15d618cc57885b9041a312a33fc6370a06260c57f89d31e8623cc49044fd95c218dc57b43078eee094436b814f0ab2159c13883070dae15642b384fd15c909d65738b010c6e09d2183c27509fa2bfa13ac4fd04ea2bca0ddc30703763252080c393029e09740a782b700ba01541c987771a9208fc1b18829020219fc01a80090fd919fe0a782b700ba10dc1c9877708922bdc2d889d315d6140c4908982820301540a782b700ba0e4c3bb8d49047e0d8c41481010fda19fc2b68ae48fdb21b401a467f87261ddc0a783c9056e08fc6a4810100ba1f54128802714f21b9c50e86f315e218a4625880d15da08c4413867f03f916c61e4814f0726168c61a822703d209e610087ec820310dc12885b080ab0e4c3bb814f1a9208fc15b825106c620a43a2805500ba2ba401a8449160618dc21b85f880ab0e4c3bb814f056e2ba457a825100aa04045818275888216c202ac3930eee1d140a782b7047e1b5c6a48ae900aa1e5c1b18d9f13021c0401a8af513a202bc04b8275189a2c0a13ac6370882348a02ac27904ea017402a8af5160627446cf84411302025c688482986c208fa408c5a30ab90c5614580c501b20c8c18a8bbc901732744fe856b13e91a7e34c869f1d911e962be82831de512160ef803f0369032e24280ca8b233c6c79684811e7110c62c884ed08611e6e0438083011234123cbcf4d0ab51e1621685588eeb1b6429dc53b0a7200d23b6c39308291ab62b586ac89df0c9427781d88ec3145435947559632265c1078b6c8e7f19742f482bf0ca117062e08516877f0f141608ff484bb0f3c12e42ef85de0efa25ac08f09691c763829095082e08c40fe469b8bce17a4216404d80d201346e244a38506128a34bc7e117211a5677b8d371cb519ee2f384bb0cad19ce79d869b1d8518fe0ef81e90b3a290a003cef51c6e3bb476f80071cb118d638089408b2b021c0418d028aff0fa417844218dae14d429b8c87084115c63818bf0854301fc150449d832e12720d9c20503651446343816489e718dc42344e18032360a260c4ef097909961368347186e1ac4132840d08ae05ac40544a384823bca24ec3d91f1906fe21f85030ae215242de81bf09a511ce05e828b06460192167c6d10d961b5c167424b8e7e26c201ecf8d074200f47eb84728237046c25f42498daa1b4436b824b0492351430e44778d0e30c20d7c1af0b2d10b609e814d00690dce2f188108207040c41441bb891606ea199c1ef06e503ce2f680f281bb03743d9421381aa084a18dc10509810bee1ca82fa8623196469042d780da0c6a12fc65b0ea908ee32c8d9c82d703e40b5411f87de047a0f5c06919c905761218bc2821f0f1c5d940f18cb219ea072c57b0ec103862d08b9c81bb39bc63340bb884610b42ad409f8c9e1954279847680f3038415440598b2a1a52021c0591f5d00f60f9815c801f088420a400d9fd6403400780dc800f00340038d18801b027c11d803d0eea1e5c8068613062213840728f55021e3bca003c23b007a1dd43cb86130afe3b5c80687850eda1c74188825104fa02ec77380430bda03c407b8079001a001c168825e81e33aa415080f10d3a0ccc14240bb883e01e204fc6130cce09f422c809e8087015c2128450801b184c72387750f2e403418884e10afe3b5c6ae8d191de60394021848b001901e6675848b1de5010e3d2810f1dda041405d86970086019c20f80791dcd010e0f580210012124c31a8c79052a0a6c72c8e370476010c723876d0e3a097c16b8e87062641fa05dc0bb0ce5043e05980bb0f4a1e6c34c848b021e1444033863b098e10641a98ee689230c7c326833487fb12741fe84910912120c644449d8c7e128c24e84951921128e78784a3190918fe31f8f1090a315ac7cd484b8ece1eca336c5730cd9211e37986b91b75210e3148b748cdb149c75788f30b050e8e36183a286530ca433686a2808b1984022480799da201c3b2483f8326165a337c66f0606155a41dc5a1079a228c26d48358af60e22417ca5d0dca1bdc2b78a3e905b16847d1482b8db639ca414c4e903f91e2636e87888c7f18fc79444c189d2130240fc5ad01b520562d685af01b50b8604b82e090231a1c0b286570cba02b2405c30105ee0f146a2480789d20f2c4068479020607f2401c2a10fff0c8414547fb851a1ac23f8c5d11c891fb614281868fd30fa43ee47e384621f7a2a9c65b0aa517d61e08dc082df05bc2fa47e198da2d3c2208b808fbf0d3420b47dd8822103c640870e8fab01bc4e641af840a)) (q (ReplayFast.packedGroup 6 0xc9c62b8a9683af15ac5aa405d95d62b9c571844500ba3aba04cc50d0132075c5a28b4d09663d0c5a141d781320e6c1d2845316ca2de42e984b30a4e11142a18dc91eae075c378905488a702641d2844508a633745b1445381320e9422284d5128a12cc7e5869909990e965b88bfb16bd0e6e5778aeb15e218cc627409981320e941cd43a98b962d421d2c6870bc61bbc387820b01f6290c5f380310db2354c37d864e873709041cd8b33167a1b8c1d4439b848216c4120839b074a114a26acd851c89114e22285bc874b11143218b610a4e114a1b9c3d91531026604c82bf89ba370c7b883728133090404c82410b620afc1208523074a11142de864308a7150c2b58b56857f0afc37e870108a61bbc2f186870a221b647b8882688a7090404c8241057e16c4120844d08a611146ec84d50b762d9226ac5f1088a13540cb86430a5917c65788b77032e1b8c4cb81c90b422db22ddc64316c114b64ca85a10a2e2da42838f188a1b2d045998b3b0c660ea426fc6e715190ea61d486f2857f0afc7b884dd057e16ec12085b10a4e12a42c1439d90a22d6a15fc2bf1a82090404c8d41089a09041d285b1088a3a446ec84d5073a3bf4386852d0cad1356222885115c9026604c8b3c8737090404c8b6e857f0afc257839b166612ae59d8b3d0dc623c41d4c56b16690e6e15f839b095e16ec2578241089a12ac1d281b707522b8c4ed8197012e37646f18cd7098a0eac6f243a9888a37640cb83a8895f1bbc343870e8957113412083a50b6202b431d84451dfa3c5473284ab095e0c3c2de850d09be191c78f809d1e26184c26a879f0ce916f66b78b768a1b190c2fc89e5132a09641e88a3c875335bc57643a588a62d221cdc2ad0cba1444120839b074a2cdc570819706722fa46538a30874b0e6c32e85110b7619742888241055a11341d2850d079e0ea21d2c24115d6065c19c8be9194e28ea1cdc65d0a2209041d28b3715c22ccc59d898b167a149c1e986e30ba21c1c5f4839b180116ee5af8b4516ca2d842218642874b197428885bb0482113428683a48b770f4c4c7898d132e1ab44ca450d8cba144428685b181322d2a286c65d088a137e6038706874b09045b9899307a61c1c3638c0d180e1c3c2628db4857f0afc15683a5063a0b1c2f4870d0c9e1bec26f43a587ae0e9432e850d079e14441d48b5f168a2d945b084450c850ea61d485b10e362b8a2d8c527026220dc229c24116de1b8c22943a5966e2b840cb83a48a1b197422680270d92193c343868d0482303460384c9098a2f7c60780f90a350afe18e82bf0df6197426fc70b1aed114e5aa856b0de50ea651987d110a228d215fc31d057e1c3412642bf857e1b24386864e857f0afc38383a9131a101e2c9898e83770f140dd43ef801219e432c806b0d5e144c3fc435792d609644c942ef96ee1e8c59e407b801201ea152ca91146a263c2b18b42849704ec0cd423f8d0e34720cdc009141904fe02c864e820b0fbc037c68f0e1d01b62f38d5280d7196469340698cf227b202ecae50ad62b8a013c65d0e0d00965e581e8802f00240a8813e802304148364009802201bc0348027002e0a940048025072601740cd8745047e114c61482ee804b0024125801100da01a400b802506860e5c13d82a680130a94125801100de01b40358069069e0e5c680819b080e344c724800917d62134466862d1b9d09de13b866313690bbe125801100da01a41a782a711b209441388a1d118d0abe1c983c9055d0a962b3885484970044036806909bd08fe2bb8573116508661e68ffa842b1de401f41e18cba1942059c219016608520cdc01100d601a411a818e821b1b5c196410182a6367a068c59b0e2d033e128840c8047078c0f081de8023040411f819b001221340688069004a092c008826d068e0432008c009109a00440808009109a066c125873701a2033c0118025064e0a642068ac705921b541fc8f4f07ae0f6443682ef1172169c2b6874484970024463800900da01a47e2825104b20a941a387f28337002442686e711b2066c29488c6847f0e54286419b8202002442683950a1a1ea40808009109a1b9c37a800911b201b4034862d054a2334666819a80231ea400841018202002445c823f08750406004884d04962984080424b824a053c705850c847f08fc2ba856f11fd08fe45c856b116507ae33085f083cf016c0f341bb8cba1724365870681770f041f48a810fd101561cb86dd047e0adc02e8b230dae1b441b185670af6015464381eb00d61d143dc818680bf0d3c120405580ba15ec2b38055056e094411f86d1072e09741e4826f164620a401385b100be06ec05d824b0c6618e44c98b3b16ce278c28382e10b7616f2125c39704960d5c5098b73179a2e4417087530b770c9c106841686af0e5c31b8b5b0fba0fac1f68cc1060e036c2d68b64817708fc013805d0af61b54368839707922c8c1a78479060e08840c087bb05521c0414480bb1eb2036a169c701059d017e15b826f072e09742d8805d0af6017c37286e717b22afc5488aa1138e25dc28182d280bf017c02e431598e61f72183c3970fc506ee1208315069e312c0c082a8831b06ec6518d0d1e5501760a7839302022c8c02e410180d201ac0c6405d829e0adc11f86d70ab201743ea85570e020e4c3bb83630d0601541e488290dba) (ReplayFast.packedGroup 6 0x1d402e80fb078e056c2d1814917ee1b740dd856707121cbc40886cf0dae14dc6d6877f0502064c1c087b90c6613f20ddc64b0695056e0a485a3045215ec0f485cd117e204203ac0fb00ea01745ad86e5078e056c7d88b6c80eb017407d83c702b6168c0a48bf70dba01d40dd85670712204436786d70a6e14d421b8dad08a2079c140805703261e1c3dc8cdd0a5a1cf20ddc05d078e056c32585ba80eb168c0d58c550b5a06ec03a415b8292168c36e82290e0e15ec2e684090b5218f207dc05d01f600844658bdd039a20941e9815a81f7038407d85bb0c6610f65b683f78b8e2d6a07dc3f700ba10e421e80fb01c201742d181490a6a1be42b3881109fa0f4c0f3c1e708a110f649b8388887303842dd43f780ba168c0a987ed048210842ad843d17ae0e543df83630872209c14482910d22086c1fb47ed80ba108402e81530b4624dc2ab44fd8fd236dc27e856d13b91fa66138a388fc715b45aa42ef85de2da23f0ce13152d1f76203828714491d063108a25060a1f4a0adcdb70fed038602e80238b46038441a81490af608a440885cd00ae03ec01140b98b561d04632845a80bb017405c815b0fa30f041f48d4c8f732d547d58b5e8e8316a41a04581869a1d02058c0b703620d9c058446d88da16023cbc3e909b70e5c26d446d8b5611b22c0c5a10c4902e605c8b0b1692056c02e8581168e22dc1848b4b0f6603741eb86590cc23ea401f898c8b0322dc2c083518b560d42004c0090f2d12d600484b4862b002418a477580121dd229dc0090a7502ee00480ba8f0b00243c2469b80121a6a021c009008510860048420885b0024216409f8012027a3dbc009103d040e00481028f47002441d479f801220523a9c0090fb91d3600488068e8f00243fc41fb801207ea3a2c0090e99181600486048503002414041fd801207f2234c00908d11d0600490788e6f0024657471d80122aba38dc00913dd1c5e0048d988e23002452246cb801231ca361c009192d0e2e004838a8d8300246ad445b8012116a0fcc00903f1043e004810e8437002410d46ad8012286a1f2c00907c91486004852086a300241a8467f801223b2334c0090e8d17c60048710843f002410f45bd8012321a2c1c0091811157e0048bf283b700240ed4169801205a21f1c00907c513ee004855e88db002483f434180120d0206dc00901b500d60048034880f00247a643a18f9e160a1cdc62903d703744ca40f38cf2076416086d509f601647c440b981720a0c07940e38cc2037205cc39b01c607ac20380b90b2628d20f5c39b02b607ac02e43318cb203720f5c0f30b262cd422281eb0b322d442938547024a19a20f5c3c30dbe2cd43bc862b0662094462440f38b263d3c54840e38736002402e815b078e35fc0f585a70b4208a41d080e30d961b1c4f589bb0b52181406d856708da049420485930b79038e2d083c701c61de407985930c5631c44ee43a1946e1f4451a856b1d5d07ae11485a1078e1b7c0a385f103d613fc2c7815f01e636342b3863482b70e840ad467586be0e543ed466d80f60762334c39514cd172e5b38993129e2cea1d0c3a10b960e6a312c0090e810e861cd859316b62cd43198445189e2d6431283a1146918965ad863300ba18946b78b568c4b0d7c36f86ef0b521f4c26e45bd93ba20e451a452d8b8e2d6202ec05d0a5a169c5a385c7168514b62de852d05061894617452d8a5a0d2a323c9e10b8e2772312c44518d617e62e38b348be31b7c1e887788b97172c3f086a9185d172e141864a8b7b169c02e45bb96ce171c5aa45b18da21b541b085858ede1dac188458381ba2da22c0c30916950e8e0cb87b307ae0e8c2c245418ae63d2a296c57316cd143606e8b6089bf178c31244d583461892266cfc5153912ae575863315e111ae1eb82ae88a7174c5f18d590d8a199c2c0415b969e2d24319815a88871b9458643a1874210ee23586f4874319242a0864a8737075c1a5c43b16a900f61ae83d90dce33dc2c9803d07190c763198a9c863318cc58c41e5801216a40ed834a83930c7412684311ad103de3338bf4813303dc0f2406d89f601b4188405d80ba2ccc59b852716762b8425582bf167e174c26f86c506ba2a3202ec09900ba0e6c18c84430dde19f43d983d7074207245b18a9306ba33b436041c983922d3454785d306ba1b9c26686c48393149c3d983eb07da19f40e480211ec200241a786b50cda076c5b541c980121ecc1f583ed0cfa313c46a8a9b0dce07245b585a903b60d0435a44438632114c5a2844310a22d42229c31900d2114c5a68b4b0dc62a3c1ae8c5d099b14ac5a14453899a18a45ba84b308a6199c67687b713c91336627844510a22d621d4c009046a11fc32c8679069e1abc1cb87610a2631cc20a431996be01a45b883a916de19f43d983d7152e0d746768318875312cc2ea8deb0cce19141598ced13c50e862f1823b1ee2186a1cdc39b16be0ea45a2439b80ba02641cd83a1099a2d3445b84b30ba6191415989db0612198406e8b4a899b149c2228f610c563aba229c4b31f950e861cd805d0132114c1848b4b04761ecc5c484a907ae0ab42c186c30741114e1cd84450132196433c86af09ee114c25484cc88a7002432c86790d5e01ac23f864f0abe1b343b7439b80ba02645a48b130a4e0e6c7b08b70874b0d1c035439b80d6))) (q (q (ReplayFast.packedGroup 6 0x18742788cd88087010c2ad43578a660d5a1c0c5770c6e22ea1b9ca6f0b8e297a1b6cb2b0b8e2c9a0a1c14300690d5e36e888b20a50d2e5b3863917990c76380855485ef08dc3ef4281872e04fa13ec397032908ee1a78f9d0d69085633b866a83f708d423341eb901226320ebc1d7169107360e6842082d708bc178413f845e37ec3d1412d8ace2014427822f0f450396226843481c31a2434580da816f1a2471d84eb02c902d653c897115262a4454681eb153501d633c8659016e1dba02ec6790cb21dbc36886cd027e0ee2012c07502d61f4401280b5025a05ac03a805d01ca07ec10a827d06ba03843de8a370a66166c11d882f0ba60acc32283a7095220fa11dc7bd0dce08ec3f488f1042d03864ef859b01c109f65498a17138214cc2cd8c5e842b2b9c53c8a2b0a66341a072c075053e01743e5866106121432070c9b713be14cc447402581c204b403a81fb01ca00940cb82151f1a0f5c3d987cf042f28f43de89e4842b285c70189c0804b07ec07080e5025a05ac03a805d042a00944b287bd12d5009602e807502d60f3409680e101ca085437381490049085636e89711382168c1e687791536376c54640e580ea05ac05a866106920f2c07240e190de04b40b5807514f207ec51587bd139e0e5c3a640b5825a05ac05a81fb01c2017403a82151c06085a11dc6590cf21bbc2f184d50475085e2d38a36842b1b742cf8d1f0b4e277a070c12d01c202d40fd805d0dba01d40b5859f1a3e085410b827d0502065c1ae8dab0fb220ba140c96b06ae3f1213ec16b075201d210bc97119822a4210ac9651982277205ac16b016a017436e807502d6167c68f8373025b2bac0b5805d03f604b451d41fb816a05aa0f5c4b30a56065c2c4419f8b3e15ec34186cf039105ae0cf816b063a2c4c03a805d0dba167c48589d503f628b412c8fc514fd07262d58216833f05ac0e4821504fa01d402e81eb033e0c24140838113c21ef454a419f80ba01d40f5819f12d625943de897083d71984022830903d60e041b6428194720d2c51e41eb8f9207aa13ec4b502d508560e485ba833f1b742d1819e839305ac03a805d039207ec10a83090b3e15ec2d582810dde26ec302802104f90a062cf857b0b561b7448589e5119e317c3678216842b209451a86e50dea18a41a88a3c83f715ec2bc81fa839301d402e816b0b3e232c2d3857b039216ac10a8b6f0dde085e4dd8604842b2d7c51d8b550a561b94465807507de2dc42ea8049152d05ae03a821702d62c4c5168add06b622341848b150f660f5c06e86590cc22c5c6ac89d482d70a0410b816b042a0dcc1d0901704b2191a10ac16b0502085c02e80750046169c17b830906e6085480b825913be0e8c4f243739456273c3de8a7885ef25ac4b2897f06ae405a0b5c28100ba01d40b582f70cc20dca1d0ca390b8e28d21cdcb690b8e2d5a1a5c7c31f510bde02286610f920e6c262416b8502085c02e85a70dba01d4330859f0e0e011418483a1069605ac0929025042b28dc1d18a3c82d701742bd85a70b3e01d402286dd0d06157429186cf0dae14dc2d4821507ae0fec1fc820d064e17342d5851502d636b4270855f05ed0d2e1a58aec874326541a5c67d0ae10a0610b8a3b0872264c2dd8aeb06b601d45aa85a70dca2d7c0cb83a30a560ce45b786c5055a173c2ea831116e1085e10b8281063b2c442e38b0c85030d2c10b828106390e062e38fa90f862d5a140c05d029e01d436e83730e021c0c13e8d3300421bdc2b385570aba1b3c36b85371b5a0a041c0437386120db47d483d70f660dcc576436d918a0e8454a434b842e13f402e814f07a234cc012c6f70ace009218ec2170b750a8e2bd81fa842f01740a7857b0b3e157427081fa842b1ecc5768e1b16c1072602e857b119607ea0cfc3c7042902de0e4806c80eb02dc03a805d00aa067c5208a9d06b21ef41b689e7072e094410b834305460c661eb8be4833f141405bc0750fc202dc12084ab072e1bbc05d40b7816e28ec03a805d025b409409285bb072e167c2bd82350b5619bc0c540b780ea02d602e8055829e015203ac07516260c6422186f480eb13240cf8a4100ea265c5b988d711b610f41a5805d0c7a0904634831d0f7a1b9c1ac89e7047e2de41b7892b024a049c09680b71f8a1cbc3aa8b6d04aa2d941fd85c70a5e0f7405a81f68c7b384c54e45cb9c3e1bd20cfc19f0a0b18cc13ecd330de9067e2648a3b00ea10f402e87e104822a5c2dd80b78b52167c37786dd111e1b4c36b8535144a1f4c13e84dd176e0f5c05b819e899310f425acfa700b910f621e8b19162612d47a0864a896b10f456e8075130e169c5868cc1161d10f6264834b00ea12d402e84fd087a18cc37a86b90d761b942f98ae5086e1df470d8b5089fb26442e3898e899301d425a8b7316ce1f8c2e544b580ea169c25a8af1132e2d6c6608b64896b169c03a84b5099218cc37a86bb0dca323c70d8ae489931414262c92f131d12d62d3807515d6264c5aa8cc116bd0d2e02e857b087a26742b3834a85ef0a0417b4337866e0d1406d4409896a1c3a1c4c3890812131c2628d1088133b4c2658d148713345c77284c91da9079e39486ca804b168c39785570aba14dc29a845103ce015c01241bb836a35f20adc5a90b560fac10f40fb886e204203ac05d01f60f1c03a815b087a) (ReplayFast.packedGroup 6 0x70c54d89c1153a25c45468193152908164e08a9d187a29fa0fac0210cd22542008c03d002205d61cb8174816b2db47a7856d16b5004601e8041004a060c0fa803d0b3e010405a86e7004a176c36e80210dde16a410287410dee159c1b484490b563dfc30d86930e1a036c11b85cd00221054209828f0e061ed21b4c59f0639070e020803d01260da401285db12a21ed421b844b08921c040e188df1482142c2ae41f5816a1b9c37b81f500820da6128836883eb010401e80250bb625443da844b08921c043f481c384f2223a05ac03d0082024c36e8a9b13822a744b88a8d03262a5410285a70169064e04b850703ea248425484b3086e2a4c06885330b36165c09281930385024e04980e286d33f141d042a580420a8a071c025008318dc31c804101c60a942b78ccd177d038e07180410c7218dc01e82a50ade2efc16580410c720a942b784a109362e1c5028921134d0b2e12b8835189a14dc2dd424f8bb6008413885710f6a112c22487030be219fc0a18287049e3d7c46882ca854b18e40208a0684f3008436787dc84af15ec0a4843f102108161e086ef07d2074c2d3870f0163081405841e984e21efa0f1c5c71589060e010857103063ef422483610285038e020863901c615bc2bb8bb8835b09c46b240e3808218e407141758b460f340a4822703d209e40f140e39e9e2b4c4738aaa8083038c02040e981d205d46428497192104b62528c7709263b72093c02108ad048e626802111921662049c0210e6d010601087370081016e0d68122808300f4020805b00460e0202dc637008212842b7849b13fe18dc5c28921134901067a7863718fd00f61d18ccd0e9a0e8c2ed803d00b62a3c5a689db0082287c138843701262c2c09388ad08022b8a093c9db16662d3c4c689210f5a3d3c28384b3054a2d1a049c3a3008209c43df8041007a016c3a683910746176c50f8271166610dc4ed812d131a2d1c3c08920808300f402d8a8f14661ea401e805b13b628cc54783590e9a2d3c3738b4d074625443da84370e021c0c0498b0b0082049c7a7856706de049421f412786562ccc1ac88b51162263449082e1187a1eb41b784d70a12094c12b83df07ba12c40938fdc80832ccc4ed8a8f0dce2d1c3c086f7124201040f54093886e28cc4ed809306d21bdc2b3828086d32ccc4c689210dee13dc2b3902e81272ccc5a387810dee0dbc49084d303d60494049883c80b71d3401e863915721c4c7a7403d874600f4138805b0f7e00f202dc03d074609c401e8395074625443da8f9918661c0c38084370e620dec1c186d7024a016c2a485470d5a149c21c8370825b25441e485db00420dec1c1841b00b61f54157870d0c3500f61b4812d0ad600f451a42a58b4e0dc2020c8050d7e045c48c803f080226e201ec12d0ad6159c1d1804106d20a94304803d15220d647e2836f04a204944a887b5087f1c0c1148635117e057a01ec805022e00fc01e89b8825b0da409688ea854b0a942b0436986d21d3431c857514510da62ba812d87461d547a54041874601042ba856b06d204b43c28a3486d315d4152c56b0549010621f88eb0f460e8c02085690dde1e5c1b44041807e15a437785db0db6254421b8c331f3201023d1c43f0746158647585610eab09443aa43698db625440d0844f1932015c60b404186d2010436c47858f5225443da8701086e0f342ba856708be049439681930f461e1448c47a3905a22fc60b47858d7e00fc51389b8825b0e5c096477f8a963f144b845619e9e25c409888230ac110fe3a68639185e10fc7a78aaa8eab1cf44a8474d80421cdc1d1473d886e30ba27cca8f1f8a28ca1d1c0250c7218dc1d18bad0b262efa1d1c0250e7a18dc377802101ba19f43d980e30df60e8c22683210e9a212c1a8803f09f218dc7a78aa7159a06fc4bc474d87d2082c010834f0d6a076c0b484e71a6a15f42c38c290fa60c143a7473d8c6e0f6e2b785751731038e01080e284931b7c1348675072a0f6c124837a8e7710fc5c847299e9e2b5a374c17d0f7a276c2b1896482fb285c4b88a97151e20044e0417782ee05f420846b7961218c457846898c6218b44f3467787a620aa335c6e50dc6296a325c9db0c6227da22bc45701b5191603f82aa8c7b019403b868d097918162ed8e490846289222bc7470a2a115a301c6030c5a3052301ca410c6229d22b8c2710ae10c76010831d0aaa14d42fbc5370ba5177e2d08f9e8ba709cc13180348b7700843da88c904e600d22ccc40708d1162620884fb0b990c7630186070da60c722b8c0210c061d2c2ef85e1028511a621686828087006c225804308d115764db8a31124225aa021cc4d0db600842ff86d30d9a010a2abc5731705153e5b48995169616fc51e452f8aea306a189ca770dd10b261648313018a1eea295cc4d004217fc36985e10f0911a601086070c02112c234450d869e115a282cbbb0ade14942a1843f171d135626a8b6e8047167c36e8149045215ec01188110b9a0f1c48588bf03d113f62ea835b0dc61e64362836f0ace148c2fb44e18c6e153a26ac821177513261a380d2898b166438344b5803602aa255c3cd14f9119e3e680ab1af9110e1268652887b15ec11a873a887306bc089859688431b7436c43ef8dba14cc36c43b98e061ada1d4c7030d61055627d86ae828705540a143a38c46)) (q (ReplayFast.packedGroup 6 0x3134611867f071500560048021002a00d61388ac70daa0e2a00ac6310c6e00442828baa8013004400a86030126002401280350cc609b430384371b521b4c13c803d0c5a0fdc0be8b6c807b2dd459e888f0b3e166c17784b316c100d60498009002a00f40088603006a168c13c80250042223c36985350a6e174c12b8600807b024c01a859f0022002400a860304f200f4316806316f100f604980350b3e00240088015032e180c13c86e7004a2dd44f28b3d0dee223c2b38533063a010c5b040358012004400a8279073618b405a4015802a00240498011147a18a451d8c230042197c4648407189a11a400a8009074100560048093002a168c01a83d3038900d60048015012600f42d186dd0cbe3384008803515362a6427e8a78807b024c00a85a30012004401e81f50c522a5c031c3591972148c4474015802a049c04b403d8022210c5b84015812e024c00a859f007a00d644786d31f8a09445634015801200542968b6a802b002401e83590126025c32f8c4d006a1b8c29e8f4f06de32e42b381250216148c0318fc50e5e15641288047098610dc6a58ac70bc20b243cd81230c8e094c00a84d1094d005625984b116ba00542e38530824717e459c403d8126025c32f8c4d0042308c464840708d2002401e40978012009201ac0090126004454c8b7513ca26541ac81f50cbe2cf401a856706de04943978b610a56010e25984370f5900d600480111e9e2a62004c6310c7200440048adb0dce1bdc2b78bc08013024c04b80230126025c2d180110042038c32f8c4d008600242b388c90a4100262d18043189a18c401088c9006a05040d48009086e3d3c5678ad915521d5c56440e38c6218dc0088122812f025c09380e282472b5439c84e0812f024c0718123012d05f62cf888e8247197c2cf80430245025e3188011012e126c25085771356282c4908b8a812f024c07180111e9e197c6268631004225ec5678ad91396308c4648035027a2aa428180971242133c21b84b301a22b22071c0110c6e18c426a40938022038c049817d0c06099c00880250cc6064c0cb83d30db613fc13c86e7050e1bda0c9c0110ac609e20bec09301c6064c0be83d303d505f601283d30cc205f20c9c09301c60094093c66104c9024e07180110c6e18e4318809317a22ec4331826d0aea181c21b8bb10a8614945e0409381c60044049819307a616840e18bd3024d064e33086310c6e08140c982651755081633086310c6e099453841938cc209942ba86310c6e1d6c4d7409381c60044049819303870f4c33086310c6e2eac1a3826d06020294620419387a61984093817d868e09b46e387ba824f15d431886370022070a049c0e30cc20044132809281c7064c0718011024e099c2b58b570c5a2d6a093c12702fa00fc2d083c717a6038c01241f59532085c5b7417d8326038c12480e3002205f413c82670ac6065a0bec1f501c6064c378801102fa2d2c4ed898d169a2ccc27c862904a22d2461b84370f5a12cc102417d85ba05f43748563132507d6141819381c600440c987991479064e071801103263d3c13c419381c6049c0c9803f078e07ae2d081c597a600920c9c0e300221e6454c8b4b0ac62652071c127002218dc31c863101c615d424d8bab0c962ad45d886db0cbe33845bf81c5133d038e31880110ffa004407186390c623d3c56d40e38c6218dc093801101c6064c2d083c717a6070a071c631024e00440718f4f1569038e7a7803f01c5049e0f581f5049e049c124ca330ad628d2093c5670022049c13c82cb06b2099c2a8819705020cfc316868916f2092458c433f96ea27941248b14832f26543168996824f1bc42b380250042197c0cb85a1067e189428985ab024d065e16e89db15c626345a68197144d0b763bf8251186e2b1c21b85cf08be14fc1b586c4849f07d412742cb8d6e18b45764279953218b454e4197832e08162d38b4483eb004431c863103ea15d424d84a114a6192c57d8ab517622ebc5bf8921133e09244f88b20832700447a78631032507ae0088205004a09e448c8b53100a26e435f81eb0492045c4f88267050f1aa42b9862d16d109261ac846283d70acc5a9880506b207ac2a78d590aa218b42ea83d9169e1904124811684f30814127cf4f049d099e5a5862d169d093e008879915310926333838e840b0044318852f03eb18c400881f50ffa18c431c80111e9e2ad456d8f4b185e094421b8c3683eb18c431b81c39e9e2b520c9cab501c71d6c4bd40938c6218dc4d78bab09c216fc5384041879e0922008c011199a038a01eca950b8e2a42008c041007a0094008809304e207d2049c093008200f400882cb0049024e020803d0022168c01285db1a660e8437b85671e7e223c0a485351022112c13c40118022010401e80250bb600840a786ef01260d7c2c787730842099c203409380820094127803c802300440208021007a00940c98d330bb61b7437b856706d2112c2248a030dde181436c8287080d00460498041004200f40128011032634cc2cf86f70ace0da437785a90c0a16ac3b3866f19a2036c21b859f0466173427b80ff0aba06242a6888e81270104010803d0126009400881931a662a6c4e08a9d14fe25c4546820506561bdc04b83d705c2159c128836905ba1ed42258449055a0acc381871114f1064e020803d0126) (ReplayFast.packedGroup 6 0xaa40e68b23046208840cd803100f61aac0708079017a0c8c0c740e181c20a240b284b701b501ee2f383210ffe036c0708475096e186c36780e480e709c40cb83c900e601ec11a822105062c8c0cd8517004a0d3413f82fd08f6090413e407b8722038c039c271067a0a341a68261032e00441e486df0afa0a5c157811b089a04ec1bb8b230336009403985c1013a03a2039c07b05f61b3c12b80e9034601cc23a865707ca0b8a12bc51b17921ebc274862284773bb476f84811dad075618f82c681c70f24071418f8ca2194c048807a831b08dc22d401180220f241c9818d031e040e1c983c90536065420b840f00fe0884591810308b61ad2081c10309ce08ea0c6c39300220754008839307920d3c13080150319046e1c983c9023610420c7c38302e611e2008c25707220bdc157818f1f260a9c1b080110ffd063e0c7862b04e2251437c42f787220bdc7c982ab054e0d8419e801105150bde0c786bf0afa09c44a282f681c7038c20842f787223bca13ecf1b194a30a424c847d1e71063e0c7825787260f2412b838302f60024779827d0505095e1c9800907920a6c0ca87a4839b0e4c1e481950eda15f4071418f8012063c11a828304ad063e17b818f0352159c0e6418f87260f240e086d10afa063c0718d730ea50bde13882510726002417b8ef31a7e075a17bc26907920e4c2be82af05ee16a40f340fd879203f217ec33d051a036c23a8623063609fa17dc2fb0c4103f607e841685f700dc7bc87d282370df408d8186831b0aa43ff840e81d303a40c642ef9006103a096c12d05dd081e1038f3d1d8e1a7479c42ef98f63bbc2468ee084fb0f241c98195055e0c5c1f681a9164616a4256425384fa094c1cf42ed8db6198c1e984fe84fb094c13e80090dea1aec37285a715423d8455d42b784a23692152c03d0de90a1e5ec86f484fb00241298f3f0df109d64198ab282c31984047808b02c20bf2124c2490aea15bc526426596f62df20ebc3db03ad095e0088256839b004404b4101839a040212bc03d0de506fe1af81be80b70d9c02d41e787d2079a02ac3c900a907e635081f8823f035408f40a98cba02a2127c2f90e3906b676c8ee109023bba084c7490ae61eaa02ac391035a0152020c6610f11004600883950fb61b4412e8675079e010467f83430ea6105c13a8109197901060088041199a0e541e782691aca0bec12782b7004a0a0c12b424f802233340048025050e15d42b78e1304f908ce21a86cf0c41004600885db04e2287c3da84370e060e546b2841b07063264016842305ce08cc1838691062908ce724828905ce199c0928c3f0012093c333812500121a44119856702f60aac19386a3054908ce2d580db00fe08cc1d6424f85ba152437982a50dce1a8c1328a828023093c008801596460d3c2c38395079205a44064011872a00542bc835f037e2f5c2f2801f006200cc1af86df0dde004200ac015049d0b76709880485971b5c29b85350b7a0dfa164ce131e7d05a633e83eb02d21ad2127c24f056f387c10b42a58de61aec37385451571093e37786df049e15e41e1835f157a0e540df8bd70e6200cc00f85e51f2e1b643ba8732802300dc008428780121bcc37286e7073e2afc3f2827d90b20a8c55642658656271212bc0090de61b9c12b82651b962ac4541849f12e909de0a185bd07050996568897d093e2a2a12bcacd12f2127c544401187860d7c3988f970af21b7c37787750c3606c434983f10021066e1ca867f0335094e0048e128497159c125424f80121bd435d86bd0dca1b9c4e38ac3157e114c53d424b80121be210bc0090de9081e34f8672822708bc2d08c17022635f2102cb090c522c1a0fac227079a30e418380aa83371b04017819a83d7164c654811083c7078c56941e98b26070a0e7c2ed121d071659786291661070e5df86291781038e0c780e3097d06fe1ca83c30496299a0d4c395046a0abc1d682071a01065e137814b056d05460a8862d1b41064e6b88a228307073c628417d979a18a45e74151936618a44d8414195ae18a456d41279f8a2ae2091c3cb068609f2088cbad0ad62efa071c1910222063a05ccab90c662aca05ac6e70dc62b52021c6f70d761b9c3718c1300862aa204bc03d0ded024e39a872680c71c3405c40439bc22b5201ec6e3007900d64d48ba3159a158c5344017959e15cc55a4005800a09bc1308016800b0f44002838302a219fa00bc3d1002e19fc1be40158f66082c33e86ef10960fcc30e86230d0217943a7401186be0f0c3988335076d00260088009002a09040218011002a002412081e9002a018c3168689002a00d4008800916f209e4120827101262c642008c490595024e01a8009002200541208fbd03061b541338b1b0739018e0088035002a065c120800916ee2dd44f28b3d00c609e41208271072a1cc4165835d080235642358b1480c709c45b4850712b60e5449084a909661cc421b8b611eda287c3a587010da610e201ac011002a0904004803500870f3c1ca8276806b004400a8009048207a431c80150c62004450a8241001200844d98035179e010c1518bb0808718e400a863100222e4c2ba8c3a806b18e43188b930a0606fc4908bb1086e15c200ac009002a008401a4015802a009201ec6e50dce2b0200ac03d002a0a94004403d802a002407180210cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x27e347868d01b5023e1598d590562190203dcad7159a04a45534017802e1be203cc3eb19a1005e00b86f480eb010c129406f84be002202ec2131935010e3438dd318860af402140538caa193c3478c9a80a318f42128076808716ac1f94037858e1dac037400f8ca2194c2f384bc800b00141e78269006e094c32e800f0a221bbc11f88f91b86137405b82bf032a1da41a285af20d900de00282530cba003c28886ef047e23e41348dc309ba02dc15f842b006e0a4c0d740378d0e1cfc2f186ef0dbe00dc1ba80530ee900de3438dd30e8a02842d782d6801f00141348395044a001400782530cba09a41e7839504ba01441a2875905fe0ab4398803700ba053c0218805022e3d1c4dc405d800a01441e78269072a0dec36a825d04a6197447c814b033601742d5833680bb12dc346864e80ab02a4029878680a30014129865d079e09a4180818303810016002803784e200762068252800b0014129847f0cb219e41ca801d0eee053c16585b105760df41bf870504de1abc2ad80371eca187a01bc26f08fe101401b401d803a001412986590cf20e5436f86af00a20f0c7b7805c80a319e432c86af04c21b7c028807900ea015436680e103fa0c4203cc26100f212ec07040798b4e19e432c86af08fe16f409d85ad02e5014633c86590d5e014403a80550d9a038418884b719360354237405580ea138c08640518b4e15f200ec00504a6196433c83950e62014400e802f006617a40c7864f015a0b0c6a9847f097216bc3a382a101b5014639886590cf201441bf814b0276063c543806a80a31b4436a8584806f098429d809f0b790016028835f17ae0e54028877704a61b7c028835f0af206fc1ca8731006e00f403c83c3000a169c53381cf055a094437a8f9102a201ec3d88055022101e602883950eee0144129857906be1b7c0df803700850146002800f04a60e54080805107a2051c112822902ca01e2028c253000a0e5402880e30546053c381808f01222ff4341407b8c6607ac0e14051801e094c0808051016a01ea028c00f000a094c08085a70236054402880f10c6618a40a0849d178d046e70986f50d721b8c60985f3088a2aa2080c6ef0d0e178c0804005800a1bbc00782530d0e178c02e81018c3a1a1c37787670e1d0016002810082072b5c3168ad4820300f437b80930a523d4200bc6e30dce005a078c1c50c6618b4596400584a6017400282bf007a01ee12086f480a30de410240058a66166c6ef825300ba0e5436f805107a2054c0028d5102020df439686d1032208042d6818704361a3c33d8d690e1d01462998ddf04a601741ca80bd00f6053c0688dad080a114402885bd023501ee29980bd1bbe003c36f86ef0bc60fbc1b08363028603c408185bd00f507f632c867900d61abc543803309c503f6319820480bb07f41ca8777078601741f8873106be003c5eb86790cb21abc189857d01fa0eb2103c29900d507f61af8bd703f900de2f386ef0d0e00dc30d41fd872a081c007835f0e6209441e183d7076e0ab43bb823303fa08640498f4f05b627220fec117143a07f2103c395040e1ddc398825104120864119cf51140d086650e863305b90826049872907f60fe41958a09041e259a103c395001e1ddc542811703fa1bcc101c637004907f65428b2f0de618e401241cf877a1f1c1db8203077907363b890470c9d070632e82f4835f0f3c28f40fd853603f20afc209075901ee0d1870309be1a2c382855b0d5a0144155840b00f637ca03cc15f039e02ac1428078835306ac2ce85390976165a03cc0c500f1065e7098274832b0244215800483230a1462240e18bce03820b9c5191f3a01fc0c840cb8196123c0b98f1909123c4a065c59101963c5c2458f1082e712542418f2a81c715ec0a780e282cb09bc692411b85561394153410d8d9a0382081c2d3035d03f603f87ba81e3377c05e827681cb2ec44fb82db1641038e086837c81c31964078864e817b00c42cd809f897606ba03dc0d501860d5202ac62d1421013639d8bac802b139c28d401185b20b7c6b0400f87220044007801504320a6c1124015801e00540a383910022003c1e4838306fa0a6c1b18227082a12fc0c540118022003a00ac0550af9004611381470235003e02a83c90dbe00441c88015001e0704398838316461b5c36886d506c205cc0268c4b01fa05ec03d809f01c202f416740e18e02196c20b85890945027e00a83910792003c1c186df03821b5400886d102e603f45918361009a027c05ec4b70629027e03d8391001e1b7c0e086d500221b4439883630dae0b3c38081af057d01ee1c883c9001e0e0c00a81731101003e00a8269203209c4008802507920a6c1c88195050615f40818271001e090469c8517089a3ce478d84cb09023cb464f82070d2d003e1e4829b07220654141857d020601fc134826104e20a440278b230336145c226800f034608ea007c5e3046611d403d800f0d56027a03dc3e50ed6195c0fe841680e701cc30786111dc501ce729860d1cb900561c883c900e63e4c1b0807b069e0054177407b80e60e44155819700e62c8c7c9867f06c20d8c36a83910e6200441a68343067a2a1c05e844d054e0a2c012807b0352145c1fe81a30c32195a03dc57d055e082c03d40bd8aa61ab403b4073802201a41308271032e0e4400883c900e6) (ReplayFast.packedGroup 6 0x26c6d3870d03da066403081ea833336cc6128cc680c3079c847806103e606740cc8399061a09346fb8c2519b507b611383971bfd026e113839700e2061c0a28343069a02aa01cd04d0e4a1d7c1cb81b707ea084419981ed1af24134392875f036e0fd41998c210e421cac38f878f044e0e5c03881870392078c1a6808d039616041f184f11b1e00e46628cbf083e140466140398072026c2638d9083d736046128cba83cf3884674803917fe38920f1c09109da16040e4c3970307082c060416782ce060a0e0cd9302e23bca066c0cd0a3906fe09a8f7105cd0646012801d000a0644520419f845e30620cbcf490de9064612884cc80af0f9c02b8552831f17b4012417d885a1cba0bcc2e30d6105d632f81750cf213b412f86af0d62170c2d7824e82eb21c41a940a18876028437c41738486001413d416b8b921b5419240c3818a030c1f9416987622f9a0b2c02f003609ea0afc6e50e85056e2cf857b0b32101c2248554829f196c2ef414d8a2613d4359414b8aae099209ec6371b6d03f600285ed040603f409e804681fb03f402386f91b6e05d42b382811015046e1a1811a81fb011c07e813d868603c208dc22f1bf605ac2d3857f02b503f602386f90ace045c117882d0b4e16a42d581bf02d615fc0cb811281e30f341cb81648153052c0a781b480ab33e43098d28808f17b410182b7002b00140238015003a015441085c716cd005600e8055002a094c0238bb5134a2afc1078fa907fe0f641938aff01a601ac4ff8179177d005600a801d00aa011c59285c71651011e02380f10152007407e8821004903f600e8055190600541298abf01fa2efc08d862d1776010c2578c6113fd046e00e805503d503f61ac86590cf202ec37b8e0b0aa2159c092832d173103c600e80551906296437b856f1475011e00e8055015225b402a801d12f22694641801504a616cc02389831c2603c44d88151008612bc630896681e31f5c1a889af0c620092023c359202e0f641fc85931c16011c1fd80ed020e0e32054c015003a01541298a890152275c0218e13074a03c205dc6d302e502a600a801d00aa094c59282d1015203f405d8b2f0c722c4a05dca89145e262405d8563163d03f600e801500aa24bc59240bb8b3e228432c86790af6067c0e4814d027a1a6c367818f0c9e1e0c16286ac8153094c3728989145e2b7c1ea8671163e1b742cf87790dea0404078409589520ab432a40758806203c0694043847e010a02ac0750152015404a8633171a171c5c3409580aa01d470980ba80ab01d4054800504a600740af8633023605a40c8817d03821ef40f181e700aa1b9c7d4809507b2166c15f80fc83cf171c50241e38dce18cc4b4865d00aa26143d0870501290706129801d0c66046c0be86e70f7a07042b1820f1bba27e411f8d7b15f9070631789a082fb1b9c319801d02fa26b42b18ba90f7a283c02a82bf0b3602520c8c63303c505a600a863306d9046e319837281772a942e38aa080eb02a400280bb00ea18cc52586331556266408d8b810b3e387c04a411b8aca2e1a03ac0bb023605a40c88db71c2601d44e14191817605a43248e1312e604c454f4169817600147098a1880eb005403a8252817702ec0af407580aa01d20afc01d032210ea08dc005003a0a94319814102fe054470f85631bba167c04ac359111e148c04a8fc4815302a405dc01d040502a6129865901520a9203dc57709e500560b48015003a07941cb801d02d2005403d83cb0686105c10685b9124501ee08d86ef072e02ec00e8169002a057c001807b0dde0e5c05d8079001207043cf82be80f71bcc373807a8237079c08d41eb9c262afa0f3c169002a00740f2c0250aee22ea08dc01d02d202d408d86f31e9e040a08dc01d02d2005408d81cf816a1bca0e2c069001105a60b48015003a009431b82c8837715dc0124169803a080c37c415f872e1bbc05d834f0cfa0a7c1d481691895048e32c821482370e5c1a78009038219643dd4015800a06ec08d83970382005421e411b8376007408d80250c6e18e45398bad1362158c56b411b8376046c1cb82350af610f427380ff02bd046e091811b0df1048e1528397024616a425783ed03ce06fc32241c38cd61bd20e0c07f069a0aaa07fc0ff0a3506fe1a6833d0f1a036a0ddc123069e06ec38681fa83770d3c0d8c3a90d6a145428981e70b8a104a086c6ef021902f629980bc801b0e1c00641af872e07d20b4c1690f6506b66fd846c8337178c23b400d861e00320cbc0f92046052c00d8a42832b065c37c40fb99061bd2054c47f01b902862b380fa80ab0b04054805700aa006c00f80d1032a1b5405085c8832b0c9427784bc832311040124185860a1e9a074c0e9030a06b20c6c3cd1ca1060e14281de82e710c43274165844e105a0a9c5a30955053e25a8112829708bc2d083cd08cd051e0bd8190822708bc2d081130375050e2d18bd2827716a428885a70b8504a6111818c8237169c08d8e13153e15d4546411b8236384c1cf8a9317f62a3a08dc5750ade234a08bcc2b022d0386110823101c1029e1f483c10cb6177460280a70825015e05480570f0d045e52b856f14710446206800881b3019409a82c701b2170a086c5e3021a1b6201bc037059904362188d4081c71a1c03240e185f2027a056c6610e1a0792050c2d50361)) (q (ReplayFast.packedGroup 6 0x14341c78031003a0154004806f02463d947b588bf02da357c0af4055808a1434018801d071e022404180871b1a34242488d308097012c37a8639004a012c37a862d02da33340a1404b8dca1b9c42b4001808a03f402a804b078200044a988650db61b9c04284c5128e171c4924001800225740b64001808a03f4000891d01d20092000c045009600142d38000810b196c10b4001810a00041e08136810b0074131808104e614ec2ed8ccd00020a0c2be808901061d440e380af1a5d012e0028085010e012c40b881906ba0e9a025c04501fa012c02a8031019e1b9c0a1800b110d050e02286f5001218b4019816c819f021404383391089015602280cf0cbe1b6c0c68083010e00c428688c900aa050c23883ab1a11050e034804480ab0e3c28680310cbe1b6c004811100de17740918d5f039a22fc0b6805502bd033e02280fd004a217c37386f5001218c432c821502d901160b38849008a035c44f404590921b9c022852911510116042808902de1f1406785b30156227c002881d10921ef43f78045112607440a940cf8286094c06781708287050c0b8c07b113d050e0b3889b02de1f140428087067221a41e381430a82224a0b7c1b70156011c44f41698b920b041b383bb07e2019a0b3c005103901560b680850106021c02a8167199233c467983850c1a33ea02ac16d02be0214041808719ae34241c2805482cf020c30786111a5619342ca415f8112020c3918cf482a7225c2d3889a80f717b40af802500f617b40a9802482bf17b401281530aee20847a78aa082a718dc143414f82a600bc2f6814f0049054e2f6802502a615cc1724153974201ec0c7414f8c6e1bb2090c6f50242051e7e2817e828b1944260865482830874178403983fe00e209fca23026225e209cc6f5032e3072097c009032e20ba090c1410c66040a085cde71bb9041e1e9802681ef15a400e40ef886e3352074c63902bd02c605881b2819703a406540ad8b5602b2076c065055a0b6a073cfc504a2039a075c2510039039e08886f480fb01f420640df81be257453540df84a620c419880df14d22884373852914dd037e07388df01bd00ce34386ef08ba00ca073c8310e6d02563d880950f59037e37a86e514ad036636d8e8481af1ea400e405580aa34ea069c62d0c620642066c1d501b103065368600816716a42d583408157094c04dc17519dd01f632c817900c901ce0398694806701e4019405784da015a03ac6a7140d01c632d813b04bd00ce2ed865b01c6326c300401f8066007c13d402f800a293c558807513ea01f4017823f174a01c45d187a900ad01c607e8070805f01f431d8ab1000a293c03a8af901362c7470983d9202e00bc1fd83f9174603b47a3863304aa3fb204dcaf9000a293c55880fd174600be709802f202d01f60048e13156101d60028a4f04a62ac43de85ef174501c60388ba90c5205bc128825913ea132433083c5068e2e9c07b8c5a80e32c74558862702de096c12a825904a2190c2e88905120e0d6437580491c16107408587150ef601c457c83d91f1a0fe41fd838d065e06e40834071865227d41cc82b5183e2e9c03a80d30daa0c9c4b081d880cf027c33640618f82036201cc4f501b500c6136801c805f0944088401b8abe1022006c6db029d001e1cb8071000e0d3c1a68397003600e403e800d05360d0c03080d700ce00bc09f80cb050a054c7cc844d081a00fc2d681b4805f00e419e8007069e0d341cb801b00fa003414d834303c623dc03080d700ce05ec11383cd028e0a1438086fd0b4616842c68c41082205a404d802f0062069c09084430bd61c2c36c409b8c7e12141d9865280cf0a6c113816700ce05ec2db4067844e062c0658139029230cc7bc842907c218042264061800e0d3c1a68397003601f40068061044e00b46de812f089e05ec0654039801a0e5c1a7834d000e006c0964007872e0d341a780070037030427d8dfb0199001e0038227072e0d3c70081911c0a1a640388e06801b1bfc0334007800e0e5c1a7819100e20e5c00684f10182082c37f8580801b3b7477086991dc5001e0068039072e06dc1a783f508b2107c038809b1ace006c3c987950ebe3f3405980ab1f9207c40f7800718dd026e22c809b052a0a6c0398e391cb633ac77b409b98fa183463d401b84160d3c1cb800d00e2116401c81b706860fd46b387930f2a1d7c7e680b301563f240f78007003630b2003c5b5052a0a6c0c88007013605c46ca40ab98ee3bc414a829b1cae391c71a409b8b6a1a640e040718e1a0302033c227072e0f34278858104161042006c00d03c60e5c76d84f11dd20084030c1830b01003601c81e3001a0fd40db80b30ec61e743ae8791072e0d0c63a8ee500fa0a5407784d90a1e3ba472a8611050a019c0a983890832113a006c03903c60e5c0db834d069e0fd40308d8f18ea3b940f7829501de08440c88ee91caa1d740108699001a3bac1f18ecc80c300e40f1839718ea3b940b885b51dcd00e60e48039068601c400dc1630606006c0d7403980e2089c1cb8343069a061c0a2803901ce037c07580ab19c500e6113839700e2061c0e481e3036e0d34826871f0e421e3c3958c210072018404681cb0b020f8c0f384f11bfe026c6128e008137337c20f850119cd018601c8c21209a1c84395871f03c6089c0db8343067a) (ReplayFast.packedGroup 6 0x15944bc4027808e005412880271f8a2aca013c00304a6005412880070b4e02ac010819700de1bc40388051055a039c072862d15710066015801905f209ea010c5690029001e2d3800104a6001c3b785a908fe16ac056806d018a157a003c031000a000c1298043000e004408581510ac605fa008c0470041001e018804700060014129804314462acc09f81030c910006000800500661bbc3708029015601d46678593004d000601980110b4e1bbc3708059047a15d42b58055004e149c00380010c5236dc3f889e8800315ac55f804906b2384c70585d70bb2182c099812b0001001e019823d0ad6016412980110d8e001c0168047134a2afc57f81311b150166008805905da1b1c129865b172e0074366805304a2169c6ba806f032d016601986e101ee15ac01fc01d04a2039c01dc54b12ed00ce0198011005202ac2d380050dde1b840018253003a094437a806f00a20ab4072862d024e01d201cc26701a618e45d8403380521b346d4402d8b42041a014c6e10dee094c00886c7000a075c02385a1020e1994012813d04910046141823c8017097c12940078d9a1b44201870903b1000e00180310016000c36d8007000a007400880290cb617740298431030a091c01b863c8053000c008801d04a2021c10b40118006007400583e90d421c3c0088029007e0414053822b007100a6001801d0022002c1f4870f0d421b6c1e08007000a02c40ac81d3048a0d9c32d8df10b4a1c6c12f401180160fa43878bd50d42000c36d83c1000e020c2d5811f0162036c0e98237014d002e001801d002200a412980070d9e002c001801d0cb61b3402987510af635d43c1402987820fa460c4011846a002e008800304a6196c366800700160072008c00304a60be4368815900b200ec09a400b80a60174219863c8007000c2e3800b03763d3a005c0fd157d000e07e8003159a1b9c37a81c50695002604986f68007000c08d800301fa002406a83ed028206b4641842e801303f4001800709b60fa4054811301f2320c217882c80070044014800307960014330876502c20d24676808509d201ac004800b1a8e1b2c28a801502ba1e2a005c0030cc2021400283cb02c20884063400987d207e472f80890e2d000e004802d00060f041f486a1002a0d3c60c81290361000e0168009000616a42d580b30016018c34281db077100b60088029848203f4010c0b50de90026008800900be03f400881e5039d002607e8011016a1bd4004806b04810046008868704a5004607e86ef000e1c3c1f482bf0179002e1a081b0800f01a42d380070042377c40d86f8800f16b40148011024a00cc00385ad0b5e16041cb807f046203640c340078b5e002c00280070066034400a4011800e16b40578033000a005412880110052094c03c80ce80530e5c1e58465060e1c2c18a4011800e16b401985a7000a0064014802d0116024405f8ddf02ae147422a801101fa23ba06cc00502c605941554007800e03c2068c251019f03f405a8120817b002407d403b8d1a0e5c01d81ff180902be1f48db10b5a16bc01dc3970b0217d2019c033022201bc2fd8009017a02bc018803b019d00ce2d380af04a600c4019801680771b6c1e0803b014d033e3a88052817b196c1294087800a1ae437086e50dce30740978a7b010e271a057c01d015e166c36d83c107d237c42fe80d102ee1df2057c253003a033c12f80bd003a377c131817d0db6166c00e85fd1be217ec06c8ddf072e098c2d7824b0066014c23980af0972160415481810829033e29986db031a17f4230407b8d6205543874045982a070a01dc0e10089009e01380cf1775009e03d8047000a296c06e83d30b422b041ac80dd007a1bdc129836f0076009a06ec0cf1776001452d8a0104b23f1456040cf800a296c06b8ac0805f15dc01740c78eca1b0c67640af84c61dac386806480f300cc03c86ef0d0e178c00f8c9b0e1e195c6e8820b1aa61c0c183800a800300040fb408187a619742d085a709fe185404086c903c216a400d408f8a0e1a94206866704a203b203ecdcd0df6043202ac05500f902260ff8e5e810f0d6c04740858d0a0cec358406980d2094a041c3c107d2067a03ec07d0321020606280c7043d01862e1825e80ab015401280d71525015e131865b0bba097c030805280ab015c00280090c6618b402a8a6314ca1bbc0df4057800a1bd43728a5480ab0014004862d0d0e2992025c26302b5011632d81350b161c1a005c0790f6d0006129800b008a012c37386f50c5a18e40b68001047e1fd2000c00103ba0112025c0450016094c000804b10be015c0ee87e68097001440b804504a600041fa807b061218cc0b68db700861f9a022c2530102012c432865900aa217c184804480ab012c055886480971b9c37a804b02da18c402a807d8156009202ac04b02da0c24002895301ae01d2025c00b04a6012c002823f00ea204c3de80d712a5012e12980810661002e000800b108a1b9c37a825300960fe41eb8055110e19e43d9807d02da0c2443e40558002002c42286e70dea094c1fa862d020205b2025c25300020c9c0358887065618cc3f5844710f9002e04380011e8e00140058816808b03740b640018002011407e885f0dce012c0e286f48097012c022800101fa254a000c0eb000a012c00088411f8a2192000c001008a))) (q (q (ReplayFast.packedGroup 5 0x19403b868d018210cc2c1877500c1005e004803d00260b04003865b0bba007412885ff086e1bdc405814b012a0422004c0010012094c343813503460b9a009c013000e00a40178033078e094c00080050056094400c824500121b6c2ee8273006e00e401d842309ba005c00d803f960a008201dc25304be002201cc00104a600bc00280330056006400983c7048a002436d85dd04e6041432d810f0ba6160c1f881150db2047421880bb0a221a3404f803d00720a1407a842f031100e610d81de806f06a42c1877480570074004c007029e0022009c013005609cc00e402b805e06ac0038029006d004e01d8253011a00bc0d381ab0002004c2e9825f0db6109c1da8050802f001c01480550322005c316806f007203bc5b44013800e053c014802f0066094c002817304f600ac1b2807d002500ee01781ab000e00a400e8037805600dc0124013816a004c37b4037829e18e45e28bcd175a013466a403384a60b041e3865d006e0bfc1df834504d600cc0b5809102d100ce16083c70cba00dc17f826b077e0d140468032806f0f1c04580a3014a05a4019c1a7034a019a017c007029e00bc004cc83001100be0008031003a098c017803704a6038c04b402f84a200b600380051372405c5a940138026042c3168573179900ae003814f032900a61298001004f19e423f865900f500867a58074803715d40174007800e00841e98d7f04a600a43468003000e006c01080270b42094c08380430cee009404e8c0b089a301c065848701fe2f6a014c5a1020e1b240ec85ab0101009e2d082530006010c33b82408043008401480270036172a013c0270036000c129810103d2094c2d380570221009e00d800500ea009c06b8ab8805300a4010802b004e094c32d85dd0db600142d380010dea044403780530342354a015c02900420c2c37a8253000618b408080dc8053094c00186e50dce2a1401e89c718c212ba010c2530036001c0028021004e00a401585290dca1b9c60e893b138d00ae00280750b262b143de8a048053001c12980211906075c37b402784a6006c00280270dca00a45598a510dea006c0858dc3063212ba014c01b000a1bd405c863300ea1ef44fc402793e62e7c526893b1731008636d865b172d006e00380010b5216842d3800304a619e43b78659001e16ac49e801b045a030c3b083c70131001e00a8251000a001c0108253004e04e400280ab00ea177432d801504a201bc3168071086e26fc524809512dd009e0238253002a09440028003137a28bc4b68a4705c20c9c195806b00e9008600a8251004e00a4010856b00761b9c01f4029802a09447e28047157e) (ReplayFast.packedGroup 4 0x260008009001e0524023400f800e00240238637014100260038011001e000c004800100461b9c00387191e9e15bc5df401190422afa007c1e51e9d00360a280cd0586326a004c00104a60054006865d001219e423f800f01e601ec03586cd1545003e33c865d0b4e010417582e9029a003a004c0090dce034c37a400d802a094400280090c1200340a38e12801b0054002801f0012182412986590cf2081c3fd86af057201ca004c00904a6003400280010dde1a1c26e80110cba1c3c00a810109e2007c1ab819b075e1f4a008c253001a14440d184dc801b011c0028a710f520052004c6dd0001001e12980250136001432d8191000e002437386f500de034c09d80d70089002669986f50cb601bc09d8278800f001c0c88009152a00c44e0808f151900260038191000a007413680090bde26da004c00501ae037c0478a30800f002400280070dce1bd4088825100de10dc32d86f70bba003406b8a31012a25aa006c0070022003406b8a2c8023035c08b4009800a001c2ee8da901ae26da003c00314fd00061298013002e00240038001000a009c00880470069004600c801102a216fc0854019808e064c5284017803a094400c801700590066004801918261bda00cc73d04bd005e00b801304c6005200bc5dd0002196c17c86db002e)) (q (ReplayFast.packedGroup 3 0xa740278407002e001c00785670aee15bc397800d00b608e40c58119037a268a006c65b0bba0032007c00f00220944002803f000d002e00780170a2e0024008800b000e00642b3823d0ace1124179812d051e392404b40198012094c00780170a2e004400584490bf617f4003827f039a006405b903a80333dfc30b84eb0269005e0048011002e094c17c804a8017002c0044017802209cc0044015802200242d1825305f205245ca80150bee118200ac0090022094c225801305f2168c0a48b950a42159c0078251000a001c00a86390041005617c85a302922e5449b852080270024064825280230074004400f8156) (ReplayFast.packedGroup 1 0x80030026002412982f90cb6002c0088c4d085a09b400285dd04be1c6c00a901900fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28868 : (runProg 6 (evenMask 217) (s28868,get4 s28868 0) p28868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h60 h61 h64 h76 h84 h91 h100 h102 h107 h111 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u60 Z3071 60)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28868 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4223,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z5280 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,(R Z6594 u116 116),Z1633,Z1633⟩,⟨(R Z2608 u116 116),(R Z7448 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z194,Z4403,Z194,Z194⟩,⟨(R Z938 u20 20),(R (R Z5432 u91 91) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1819,Z6850,Z1819,Z1819⟩,⟨Z2858,Z7639,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z368 71),(R Z4556 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1128,Z5560,Z1128,Z1128⟩,⟨Z2038,Z6974,Z2038,Z2038⟩,⟨(R u126 Z3207 126),Z7777,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4972,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1339,(R Z5714 u102 102),Z1339,Z1339⟩,⟨Z2313,Z7197,Z2313,Z2313⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4266 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z790 76),(R Z5320 u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1680 u161 161),(R Z6738 u28 28),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R Z2663 u116 116),Z7478,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z285,Z4448,Z285,Z285⟩,⟨(R u84 Z1017 84),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1835,Z6874,Z1835,Z1835⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7677,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4603 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5612,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u102 102),Z7010,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3352,Z7818,Z3352,Z3352⟩⟩,⟨⟨Z623,Z5018,Z623,Z623⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5761,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2390 126),(R Z7276 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4303,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R Z5360 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z6775,Z1724,Z1724⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7547,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4484 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R (R Z5476 u91 91) u107 107),Z1058,Z1058⟩,⟨(R Z1921 u102 102),Z6911,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2946 57),Z7722,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,Z4659,Z473,Z473⟩,⟨Z1217,(R (R Z5660 u100 100) u102 102),Z1217,Z1217⟩,⟨Z2151,(R Z7058 u28 28),Z2151,Z2151⟩,Z3415⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5210 u91 91) u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1530 126),(R Z5808 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u111 Z2485 111),Z7335,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4352 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z5390,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1770,Z6823,Z1770,Z1770⟩,⟨(R u126 Z2813 126),Z7607,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4516 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5521 u100 100) u102 102),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z6940,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R (R Z7752 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z520 76),Z4711,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1270 121),(R Z5682 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z7146,Z2198,Z2198⟩,Z3473⟩,⟨⟨Z700,(R Z5251 u100 100),Z700,Z700⟩,⟨Z1565,(R Z6226 u116 116),Z1565,Z1565⟩,⟨(R u121 Z2542 121),Z7384,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4231,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u111 (R u71 Z749 71) 111),Z5292,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1643,Z6638,Z1643,Z1643⟩,⟨Z2613,Z7454,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4412,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),(R Z5437 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1823,Z6858,Z1823,Z1823⟩,⟨Z2863,(R (R Z7650 u28 28) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),Z4564,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),Z5578,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2046,(R Z6980 u116 116),Z2046,Z2046⟩,⟨(R u127 Z3255 127),(R Z7785 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4985,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1361,(R Z5732 u102 102),Z1361,Z1361⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7232,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4272 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z797 76),(R Z5324 u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1695 65),Z6744,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u60 Z2668 60),Z7495,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R Z295 u102 102),Z4459,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5459 u91 91) u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1871,(R Z6883 u116 116),Z1871,Z1871⟩,⟨Z2908,(R Z7693 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z447,Z4624,Z447,Z447⟩,⟨Z1191,Z5632,Z1191,Z1191⟩,⟨(R u57 Z2091 57),(R Z7020 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3372,Z7823,Z3372,Z3372⟩⟩,⟨⟨Z632,Z5036,Z632,Z632⟩,⟨Z1475,Z5771,Z1475,Z1475⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z7288 u116 116),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4319 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R Z5368 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6788,Z1746,Z1746⟩,⟨Z2755,(R Z7555 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z324 71),(R Z4491 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1072,(R Z5483 u91 91),Z1072,Z1072⟩,⟨Z1931,Z6919,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z7729,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4664,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1223,(R Z5666 u100 100),Z1223,Z1223⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7070,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨Z680,(R Z5216 u91 91),Z680,Z680⟩,⟨(R u126 Z1539 126),Z5838,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2495,(R Z7343 u28 28),Z2495,Z2495⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4371,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),Z5397,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1777,Z6833,Z1777,Z1777⟩,⟨Z2826,Z7613,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),(R Z4528 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1107,(R Z5525 u100 100),Z1107,Z1107⟩,⟨(R u71 Z2013 71),Z6945,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),(R (R Z7757 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4934,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1282 u91 91),(R Z5688 u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2243,Z7154,Z2243,Z2243⟩,Z3495⟩,⟨⟨Z704,(R (R Z5259 u102 102) u107 107),Z704,Z704⟩,⟨(R u127 Z1583 127),(R Z6286 u116 116),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2551 121),Z7404,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4240,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z5298,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1655 u128 128),Z6723,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2623,Z7464,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4428 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1827,Z6864,Z1827,Z1827⟩,⟨(R u127 Z2868 127),(R Z7665 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4572,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R Z5591 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,(R Z6993 u28 28),Z2053,Z2053⟩,⟨Z3317,Z7799,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z598 76),(R Z4995 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u84 Z1431 84),(R Z5740 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u111 Z2332 111),(R Z7252 u28 28),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z801 76),(R (R Z5352 u100 100) u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1703 65),Z6758,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u60 Z2674 60),Z7518,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4473 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1028,(R Z5466 u91 91),Z1028,Z1028⟩,⟨Z1877,Z6895,Z1877,Z1877⟩,⟨(R (R Z2926 u116 116) u128 128),Z7706,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z459,Z4632,Z459,Z459⟩,⟨(R Z1203 u20 20),Z5644,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2105,(R Z7025 u116 116),Z2105,Z2105⟩,⟨Z3382,(R Z7832 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z647,Z5044,Z647,Z647⟩,⟨Z1485,Z5780,Z1485,Z1485⟩,⟨(R u111 (R Z2449 u107 107) 111),Z7301,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4328 u91 91) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,Z5376,Z864,Z864⟩,⟨(R (R Z1761 u100 100) u102 102),Z6800,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2767 u125 125),Z7582,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4498 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,(R Z5490 u91 91),Z1076,Z1076⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6925,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),(R Z7741 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z483,Z4682,Z483,Z483⟩,⟨(R u84 Z1227 84),(R (R Z5672 u100 100) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2177,Z7081,Z2177,Z2177⟩,Z3443⟩,⟨⟨Z689,Z5228,Z689,Z689⟩,⟨(R u126 Z1545 126),Z5854,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),(R Z7356 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4379 u102 102),Z141,Z141⟩,⟨(R u84 Z905 84),Z5403,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,(R Z6840 u28 28),Z1788,Z1788⟩,⟨(R Z2849 u63 63),Z7619,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4534 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1118,(R Z5529 u100 100),Z1118,Z1118⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6959,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u60 Z3079 60),(R Z7762 u28 28),(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4954 u91 91) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5694 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2253,(R Z7161 u116 116),Z2253,Z2253⟩,Z3503⟩,⟨⟨(R u7 Z713 7),(R Z5265 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1595 127),(R Z6394 u116 116),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2576,(R Z7424 u28 28),Z2576,Z2576⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4259,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z784 u12 12),(R (R Z5316 u91 91) u102 102),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1659,Z6727,Z1659,Z1659⟩,⟨Z2658,(R Z7472 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z268,Z4440,Z268,Z268⟩,⟨(R u84 Z1007 84),(R (R Z5449 u91 91) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1831,Z6869,Z1831,Z1831⟩,⟨Z2884,(R Z7671 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z424 65),(R Z4594 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5595 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6997 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3325,(R Z7810 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z611,(R Z5009 u102 102),Z611,Z611⟩,⟨Z1447,(R Z5755 u107 107),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z7268,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4295,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,(R Z5356 u100 100),Z808,Z808⟩,⟨Z1713,Z6767,Z1713,Z1713⟩,⟨(R u60 Z2683 60),(R (R Z7529 u28 28) u116 116),(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4478 u100 100) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1047,(R Z5470 u91 91),Z1047,Z1047⟩,⟨Z1911,Z6901,Z1911,Z1911⟩,⟨(R u57 Z2939 57),Z7714,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4652,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1210,(R (R Z5656 u100 100) u102 102),Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R Z7032 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,(R Z7844 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z653,(R Z5199 u107 107),Z653,Z653⟩,⟨(R Z1496 u125 125),(R Z5799 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z7314,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4336 u91 91) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,(R Z5384 u107 107),Z882,Z882⟩,⟨Z1765,Z6813,Z1765,Z1765⟩,⟨(R u126 Z2800 126),(R Z7593 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4502 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R Z5499 u91 91),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6931,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7746 u28 28) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,Z4696,Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5676 u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z7122,Z2186,Z2186⟩,Z3469⟩,⟨⟨Z693,(R (R Z5247 u100 100) u102 102),Z693,Z693⟩,⟨Z1554,Z6014,Z1554,Z1554⟩,⟨(R u57 Z2522 57),(R Z7375 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4102⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4392,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z910,(R (R Z5419 u91 91) u100 100),Z910,Z910⟩,⟨(R Z1814 u100 100),(R Z6844 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2853 127),(R Z7628 u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4540 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1124,Z5544,Z1124,Z1124⟩,⟨Z2032,(R Z6969 u116 116),Z2032,Z2032⟩,⟨(R (R (R u60 (R (R Z3097 u28 28) u58 58) 60) u64 64) u188 188),Z7770,(R (R (R u60 (R (R Z3097 u28 28) u58 58) 60) u64 64) u188 188),(R (R (R u60 (R (R Z3097 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4960 u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1326,(R Z5702 u100 100),Z1326,Z1326⟩,⟨(R Z2264 u12 12),(R Z7178 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3519⟩,⟨⟨(R u71 Z733 71),Z5274,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6526 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7437,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4211 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z5281 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z6610,Z1637,Z1637⟩,⟨(R Z2610 u116 116),(R Z7449 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4404,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R Z5433 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1820,(R Z6854 u116 116),Z1820,Z1820⟩,⟨(R u127 Z2859 127),(R Z7645 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4560,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z5566,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z6975,Z2041,Z2041⟩,⟨(R u126 Z3208 126),Z7778,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4973,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1340,(R (R Z5718 u102 102) u107 107),Z1340,Z1340⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z7209,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4267 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z794,(R Z5321 u91 91),Z794,Z794⟩,⟨(R u65 Z1689 65),Z6741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u116 116),(R Z7481 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z287,Z4451,Z287,Z287⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5456 u91 91) u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1836,(R Z6876 u116 116),Z1836,Z1836⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7683 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,(R Z4610 u107 107),Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5618 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z7014 u116 116),Z2083,Z2083⟩,⟨Z3353,Z7819,Z3353,Z3353⟩⟩,⟨⟨Z625,(R Z5022 u107 107),Z625,Z625⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5768,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2393 126),Z7278,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4304,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R (R Z5364 u102 102) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,(R Z6777 u116 116),Z1726,Z1726⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7548,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4486 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1062,(R (R Z5477 u91 91) u107 107),Z1062,Z1062⟩,⟨Z1923,(R Z6915 u116 116),Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z7723,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,Z4660,Z476,Z476⟩,⟨(R u84 Z1219 84),(R (R Z5663 u100 100) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7062,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3418⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5211 u91 91) u102 102),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1533 126),Z5817,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u111 Z2487 111),Z7336,(R u111 Z2487 111),(R u111 Z2487 111)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4356 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),Z5391,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1771,Z6825,Z1771,Z1771⟩,⟨(R u126 Z2816 126),Z7608,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4520 u102 102) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R Z5522 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6941,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u60 (R u57 Z3020 57) 60),(R Z7753 u28 28),(R u60 (R u57 Z3020 57) 60),(R u60 (R u57 Z3020 57) 60)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4712,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u121 Z1271 121),(R Z5683 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2209,Z7147,Z2209,Z2209⟩,Z3475⟩,⟨⟨Z701,(R Z5252 u100 100),Z701,Z701⟩,⟨(R Z1577 u63 63),Z6246,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2544 121),(R Z7386 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4232,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u111 (R u71 Z751 71) 111),Z5293,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1646,(R Z6646 u116 116),Z1646,Z1646⟩,⟨Z2617,Z7455,Z2617,Z2617⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z969 u91 91),(R Z5439 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1824,Z6859,Z1824,Z1824⟩,⟨Z2864,Z7654,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z396 1),Z4566,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1143 7),(R Z5588 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,Z6986,Z2047,Z2047⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7786,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4991 u100 100) u102 102),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5733 u102 102),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u111 Z2323 111),Z7242,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4276,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z798,(R Z5328 u100 100),Z798,Z798⟩,⟨(R u65 Z1698 65),(R Z6746 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z7506,Z2669,Z2669⟩⟩,⟨⟨(R Z296 u102 102),Z4460,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5461 u91 91) u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1873,Z6889,Z1873,Z1873⟩,⟨Z2914,(R (R Z7695 u28 28) u116 116),Z2914,Z2914⟩⟩,⟨⟨Z450,Z4627,Z450,Z450⟩,⟨Z1197,Z5635,Z1197,Z1197⟩,⟨(R u57 Z2095 57),Z7021,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,(R Z7825 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z635,Z5037,Z635,Z635⟩,⟨Z1476,Z5774,Z1476,Z1476⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7295,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4320 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z5370 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z6789,Z1758,Z1758⟩,⟨Z2758,(R Z7559 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),(R Z4492 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1073,(R Z5484 u91 91),Z1073,Z1073⟩,⟨Z1937,Z6920,Z1937,Z1937⟩,⟨(R u121 Z2953 121),(R Z7734 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4675,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1224,(R Z5667 u100 100),Z1224,Z1224⟩,⟨Z2164,(R Z7072 u28 28),Z2164,Z2164⟩,Z3427⟩,⟨⟨Z683,(R Z5217 u91 91),Z683,Z683⟩,⟨(R u126 Z1541 126),Z5839,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2498,Z7347,Z2498,Z2498⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),Z5398,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1779,Z6835,Z1779,Z1779⟩,⟨Z2831,Z7614,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z341 7),(R Z4530 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1113,(R Z5526 u100 100),Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z6953,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z7758 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4940 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1296,(R Z5689 u100 100),Z1296,Z1296⟩,⟨(R u60 Z2245 60),(R Z7156 u116 116),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3498⟩,⟨⟨Z705,(R Z5261 u102 102),Z705,Z705⟩,⟨(R u127 Z1588 127),Z6322,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2556,Z7405,Z2556,Z2556⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4243,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),Z5300,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1656 u128 128),Z6724,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2632,Z7468,Z2632,Z2632⟩⟩,⟨⟨Z247,Z4431,Z247,Z247⟩,⟨(R u84 Z1001 84),(R (R Z5446 u91 91) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1828,Z6865,Z1828,Z1828⟩,⟨(R u127 Z2869 127),Z7667,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4576,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R Z5592 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,(R Z6994 u28 28),Z2064,Z2064⟩,⟨Z3319,(R Z7801 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4996 u100 100),Z599,Z599⟩,⟨(R u76 Z1432 76),(R Z5744 u102 102),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u111 Z2334 111),(R (R Z7255 u28 28) u116 116),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4291,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z802 76),(R Z5353 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1704 65),Z6759,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u60 Z2677 60),(R Z7525 u28 28),(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4474 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R Z5467 u91 91),Z1032,Z1032⟩,⟨Z1879,Z6896,Z1879,Z1879⟩,⟨(R Z2928 u128 128),Z7708,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z460,Z4636,Z460,Z460⟩,⟨(R Z1205 u20 20),(R (R Z5653 u100 100) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2115 121),Z7026,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,Z7833,Z3384,Z3384⟩⟩,⟨⟨Z649,Z5048,Z649,Z649⟩,⟨Z1487,(R Z5790 u107 107),Z1487,Z1487⟩,⟨Z2454,Z7302,Z2454,Z2454⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4332 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z869,Z5377,Z869,Z869⟩,⟨(R Z1762 u100 100),Z6802,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2769 u125 125),(R Z7590 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4499 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R Z5491 u91 91),Z1077,Z1077⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6926,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z7742 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z485,Z4683,Z485,Z485⟩,⟨Z1228,(R (R Z5673 u100 100) u107 107),Z1228,Z1228⟩,⟨Z2180,Z7089,Z2180,Z2180⟩,Z3445⟩,⟨⟨Z690,Z5229,Z690,Z690⟩,⟨(R u126 Z1546 126),Z5857,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R Z7358 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4092⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4380 u102 102),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z906 84),Z5405,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1791,(R Z6841 u28 28),Z1791,Z1791⟩,⟨(R Z2850 u63 63),(R Z7621 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4535 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,(R (R Z5533 u102 102) u107 107),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6964,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u60 (R Z3092 u58 58) 60) u64 64) u188 188),(R (R Z7764 u28 28) u116 116),(R (R (R u60 (R Z3092 u58 58) 60) u64 64) u188 188),(R (R (R u60 (R Z3092 u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4955 u91 91) u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5695 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u60 Z2254 60),Z7162,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3505⟩,⟨⟨(R u7 Z716 7),(R Z5268 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u91 91),Z6426,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7427,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4260,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R Z5317 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1663 1),(R Z6729 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z7474,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,Z4443,Z269,Z269⟩,⟨(R u84 Z1008 84),(R (R Z5450 u91 91) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1832,Z6870,Z1832,Z1832⟩,⟨Z2885,Z7673,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z427 65),(R Z4596 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z5608 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6999 u28 28) u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3326,(R Z7813 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z5012 u107 107),Z615,Z615⟩,⟨Z1459,(R Z5756 u107 107),Z1459,Z1459⟩,⟨(R u126 Z2380 126),Z7272,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4296,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R Z5357 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,Z6772,Z1717,Z1717⟩,⟨Z2719,Z7533,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4479 u100 100) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,(R (R Z5473 u91 91) u107 107),Z1049,Z1049⟩,⟨Z1914,Z6902,Z1914,Z1914⟩,⟨(R u57 Z2940 57),Z7718,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4654,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1212,(R (R Z5657 u100 100) u102 102),Z1212,Z1212⟩,⟨(R u121 Z2128 121),(R Z7036 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z7845,Z3390,Z3390⟩⟩,⟨⟨Z654,Z5200,Z654,Z654⟩,⟨(R Z1497 u125 125),(R Z5802 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z7322 u28 28),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4340 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z884,(R Z5385 u107 107),Z884,Z884⟩,⟨Z1766,Z6814,Z1766,Z1766⟩,⟨(R u126 Z2803 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4503 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5500 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z6934,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7748 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4698,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1242 57),(R (R Z5677 u100 100) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,(R Z7130 u28 28),Z2187,Z2187⟩,Z3470⟩,⟨⟨Z695,(R Z5248 u100 100),Z695,Z695⟩,⟨Z1555,(R Z6022 u116 116),Z1555,Z1555⟩,⟨(R u121 Z2535 121),Z7377,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4103⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4396,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z915,(R (R Z5422 u91 91) u107 107),Z915,Z915⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6846 u28 28) u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2855,Z7634,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z365 71),(R Z4543 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1125,Z5546,Z1125,Z1125⟩,⟨Z2033,Z6970,Z2033,Z2033⟩,⟨(R u126 Z3204 126),Z7772,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4961 u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1336,(R (R Z5708 u102 102) u107 107),Z1336,Z1336⟩,⟨(R u76 Z2281 76),Z7182,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3521⟩,⟨⟨(R u71 Z736 71),(R Z5277 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6546 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,Z7438,Z2596,Z2596⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4227,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u111 (R u71 Z746 71) 111),(R Z5282 u107 107),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1638,Z6614,Z1638,Z1638⟩,⟨Z2611,(R (R Z7451 u28 28) u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4408,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R (R Z5434 u91 91) u107 107),Z943,Z943⟩,⟨Z1821,Z6856,Z1821,Z1821⟩,⟨(R u127 Z2860 127),(R Z7646 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4561,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z5572,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z6976,Z2042,Z2042⟩,⟨(R u126 Z3209 126),(R Z7780 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4976,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1355,(R (R Z5719 u102 102) u107 107),Z1355,Z1355⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z7221,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4268 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z795 76),(R Z5322 u91 91),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1692 65),Z6742,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7482,Z2665,Z2665⟩⟩,⟨⟨Z290,Z4452,Z290,Z290⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5457 u91 91) u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1837,(R Z6879 u116 116),Z1837,Z1837⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7690 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z440,(R Z4611 u107 107),Z440,Z440⟩,⟨(R u71 Z1175 71),(R Z5619 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z7016,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3355,(R Z7821 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z628,(R Z5023 u107 107),Z628,Z628⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5769,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2396 u102 102),(R Z7281 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4315 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R Z5366 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z6786,Z1729,Z1729⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7552,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4488 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,(R (R Z5478 u91 91) u107 107),Z1067,Z1067⟩,⟨Z1925,Z6916,Z1925,Z1925⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7725 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z477 76),Z4662,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1220 84),(R Z5664 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7064,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5212 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1535 126),Z5825,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u111 Z2489 111),Z7337,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4359 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z5392,Z897,Z897⟩,⟨Z1773,(R Z6827 u116 116),Z1773,Z1773⟩,⟨(R Z2821 u102 102),(R Z7610 u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4524 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1104,(R (R Z5523 u100 100) u107 107),Z1104,Z1104⟩,⟨(R u71 Z2010 71),Z6942,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u60 (R u57 Z3021 57) 60),(R Z7754 u28 28),(R u60 (R u57 Z3021 57) 60),(R u60 (R u57 Z3021 57) 60)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4925 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1279 121),(R Z5684 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2210 u47 47) u171 171),Z7152,(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,Z3489⟩,⟨⟨Z702,(R Z5253 u100 100),Z702,Z702⟩,⟨Z1581,(R Z6254 u28 28),Z1581,Z1581⟩,⟨(R u121 Z2547 121),(R Z7390 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4234,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,Z5294,Z758,Z758⟩,⟨Z1649,(R Z6666 u116 116),Z1649,Z1649⟩,⟨Z2619,Z7461,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4424 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),(R (R (R Z5443 u91 91) u100 100) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1825,(R Z6861 u116 116),Z1825,Z1825⟩,⟨(R u127 Z2865 127),Z7661,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4568,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R (R Z5589 u100 100) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,Z6988,Z2048,Z2048⟩,⟨(R u127 (R u111 Z3257 111) 127),(R Z7792 u116 116),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4992 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5735 u102 102),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u111 Z2325 111),(R Z7250 u28 28),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4280 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z799,(R Z5340 u100 100),Z799,Z799⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2671 60),Z7508,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4470 u100 100) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1023,(R (R Z5464 u91 91) u107 107),Z1023,Z1023⟩,⟨Z1874,(R Z6891 u28 28),Z1874,Z1874⟩,⟨Z2920,Z7698,Z2920,Z2920⟩⟩,⟨⟨Z457,Z4628,Z457,Z457⟩,⟨Z1198,Z5638,Z1198,Z1198⟩,⟨(R u57 Z2097 57),Z7022,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,(R Z7828 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z637,Z5039,Z637,Z637⟩,⟨Z1481,Z5776,Z1481,Z1481⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z7297 u28 28),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4322 u91 91) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z5373 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6791 u116 116),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2761,(R Z7562 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),(R Z4494 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1074,(R Z5488 u91 91),Z1074,Z1074⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6922 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),(R Z7735 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4676,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1225 84),(R Z5668 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2171,Z7076,Z2171,Z2171⟩,Z3428⟩,⟨⟨Z684,(R Z5218 u91 91),Z684,Z684⟩,⟨(R u126 Z1542 126),Z5840,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2506 u128 128),(R Z7354 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4374 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z5399,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1782,(R Z6837 u116 116),Z1782,Z1782⟩,⟨Z2832,(R Z7616 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z342 7),(R Z4531 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,(R Z5527 u100 100),Z1114,Z1114⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6954,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z3034 57),(R Z7759 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4946,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5690 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u60 Z2248 60),Z7158,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3500⟩,⟨⟨(R u7 Z707 7),(R Z5262 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1589 127),Z6326,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2560,Z7416,Z2560,Z2560⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4244,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z781 u12 12),Z5304,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1657 u128 128),Z6725,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2651,Z7469,Z2651,Z2651⟩⟩,⟨⟨Z263,Z4432,Z263,Z263⟩,⟨(R u84 Z1002 84),(R (R Z5447 u91 91) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1829,(R Z6867 u116 116),Z1829,Z1829⟩,⟨Z2874,Z7668,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z421 65),Z4580,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R Z5593 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R Z6995 u28 28),Z2076,Z2076⟩,⟨Z3321,(R Z7806 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z602,(R Z4997 u100 100),Z602,Z602⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5753 u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u111 Z2336 111),(R Z7256 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4292,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z803 76),(R (R Z5354 u100 100) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1706,Z6760,Z1706,Z1706⟩,⟨Z2678,(R Z7526 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z305 7),(R Z4475 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R Z5468 u91 91),Z1044,Z1044⟩,⟨Z1893,Z6897,Z1893,Z1893⟩,⟨(R (R Z2929 u116 116) u128 128),Z7712,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4640,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1207 u20 20),(R (R (R Z5654 u100 100) u102 102) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2117 121),(R Z7029 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,(R Z7835 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z651,(R Z5193 u91 91),Z651,Z651⟩,⟨Z1490,(R Z5796 u107 107),Z1490,Z1490⟩,⟨Z2472,Z7303,Z2472,Z2472⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4334 u91 91) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,(R Z5382 u107 107),Z873,Z873⟩,⟨(R Z1763 u102 102),Z6811,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2770 u125 125),(R Z7591 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R Z5494 u91 91),Z1079,Z1079⟩,⟨Z1977,Z6928,Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z7743 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z486,Z4684,Z486,Z486⟩,⟨Z1232,(R (R Z5674 u100 100) u107 107),Z1232,Z1232⟩,⟨Z2183,Z7101,Z2183,Z2183⟩,Z3446⟩,⟨⟨Z691,(R Z5235 u100 100),Z691,Z691⟩,⟨Z1547,Z5998,Z1547,Z1547⟩,⟨(R u57 Z2518 57),Z7364,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4096⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4384,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z907,Z5409,Z907,Z907⟩,⟨Z1803,(R Z6842 u28 28),Z1803,Z1803⟩,⟨(R Z2851 u63 63),Z7622,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4536 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,(R Z5535 u102 102),Z1121,Z1121⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6965,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R (R u60 (R (R Z3093 u28 28) u58 58) 60) u64 64) u188 188),(R Z7765 u28 28),(R (R (R u60 (R (R Z3093 u28 28) u58 58) 60) u64 64) u188 188),(R (R (R u60 (R (R Z3093 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4956 u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1317,(R Z5698 u100 100),Z1317,Z1317⟩,⟨(R u60 Z2256 60),(R Z7165 u116 116),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3506⟩,⟨⟨(R u7 Z719 7),Z5270,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z6442 u116 116),Z1606,Z1606⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7428,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4263,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,(R (R Z5318 u91 91) u107 107),Z787,Z787⟩,⟨(R u1 Z1668 1),Z6731,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2661 u116 116),Z7475,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,Z4444,Z270,Z270⟩,⟨(R u84 Z1010 84),(R (R Z5451 u91 91) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1833,(R Z6872 u116 116),Z1833,Z1833⟩,⟨Z2888,Z7674,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),(R Z4599 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z5610,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u102 102),Z7003,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3327,Z7814,Z3327,Z3327⟩⟩,⟨⟨Z620,Z5014,Z620,Z620⟩,⟨Z1461,(R Z5757 u107 107),Z1461,Z1461⟩,⟨(R u126 Z2384 126),Z7273,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4299,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R Z5358 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,Z6773,Z1720,Z1720⟩,⟨Z2735,Z7540,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4480 u100 100) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,(R (R Z5474 u91 91) u107 107),Z1053,Z1053⟩,⟨(R Z1919 u102 102),Z6909,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2941 57),Z7719,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4655,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1213 84),(R (R Z5658 u100 100) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,Z7047,Z2136,Z2136⟩,⟨Z3412,(R Z7851 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z657,Z5202,Z657,Z657⟩,⟨(R Z1498 u125 125),(R Z5803 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7326,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3963⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4344 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R Z5386 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1767,(R Z6816 u116 116),Z1767,Z1767⟩,⟨(R u126 Z2807 126),(R Z7596 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z334,(R Z4504 u100 100),Z334,Z334⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5509 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R Z6936 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7749 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4699,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5680 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,(R Z7131 u28 28),Z2188,Z2188⟩,Z3471⟩,⟨⟨Z696,(R (R Z5249 u100 100) u107 107),Z696,Z696⟩,⟨Z1558,Z6038,Z1558,Z1558⟩,⟨(R u121 Z2538 121),Z7378,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4104⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4399,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z917,(R Z5427 u91 91),Z917,Z917⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6847 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u127 Z2856 127),Z7636,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4544 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1126,Z5548,Z1126,Z1126⟩,⟨Z2035,Z6971,Z2035,Z2035⟩,⟨(R u126 Z3205 126),(R Z7774 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4962 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1337,(R Z5710 u102 102),Z1337,Z1337⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7195,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3522⟩,⟨⟨(R u71 Z739 71),(R Z5278 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z6562 u28 28) u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2605,(R Z7446 u28 28),Z2605,Z2605⟩,(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4228,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z5285,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z6622 u116 116),Z1640,Z1640⟩,⟨(R Z2612 u116 116),(R Z7452 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4411,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R Z5435 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,Z6857,Z1822,Z1822⟩,⟨(R u127 Z2862 127),(R Z7648 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4563,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z5574,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z6978,Z2044,Z2044⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7782,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4979 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1358,(R (R Z5722 u102 102) u107 107),Z1358,Z1358⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z7227,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4271 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z796 76),(R Z5323 u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1694 65),Z6743,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,(R Z7484 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z294,Z4456,Z294,Z294⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5458 u91 91) u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1838,Z6880,Z1838,Z1838⟩,⟨Z2907,(R Z7691 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z446,(R Z4612 u107 107),Z446,Z446⟩,⟨Z1182,(R Z5622 u107 107),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z7017,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,Z7822,Z3357,Z3357⟩⟩,⟨⟨Z631,(R Z5026 u107 107),Z631,Z631⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5770,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z7285 u116 116),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4316 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R Z5367 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,Z6787,Z1736,Z1736⟩,⟨Z2749,Z7553,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z322 71),(R Z4490 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1070,(R Z5481 u91 91),Z1070,Z1070⟩,⟨Z1928,Z6917,Z1928,Z1928⟩,⟨(R u121 Z2949 121),(R Z7728 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4663,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1221 84),(R Z5665 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7067,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨Z679,(R (R Z5213 u91 91) u107 107),Z679,Z679⟩,⟨(R u126 Z1536 126),Z5829,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2491,Z7338,Z2491,Z2491⟩,Z4072⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4360 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z5394,Z899,Z899⟩,⟨Z1776,Z6832,Z1776,Z1776⟩,⟨Z2825,Z7612,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4526 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R Z5524 u100 100),Z1105,Z1105⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6944 u116 116),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u60 (R u57 Z3022 57) 60),(R Z7755 u28 28),(R u60 (R u57 Z3022 57) 60),(R u60 (R u57 Z3022 57) 60)⟩⟩,⟨⟨(R u76 Z574 76),Z4931,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1280 121),(R Z5687 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z7153,Z2242,Z2242⟩,Z3491⟩,⟨⟨Z703,(R Z5255 u100 100),Z703,Z703⟩,⟨Z1582,Z6278,Z1582,Z1582⟩,⟨(R u121 Z2550 121),(R Z7393 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4239,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,Z5295,Z774,Z774⟩,⟨(R Z1654 u128 128),(R Z6682 u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2620,Z7462,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4427 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5444 u91 91) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1826,Z6863,Z1826,Z1826⟩,⟨(R u127 Z2866 127),Z7663,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4571,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1146 7),(R Z5590 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R Z6992 u28 28),Z2052,Z2052⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7798,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4993 u100 100) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5738 u102 102),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2330,(R Z7251 u28 28),Z2330,Z2330⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4284,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,Z5346,Z800,Z800⟩,⟨(R u65 Z1701 65),Z6757,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2672,Z7516,Z2672,Z2672⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4472 u100 100) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1025,(R Z5465 u91 91),Z1025,Z1025⟩,⟨Z1876,Z6893,Z1876,Z1876⟩,⟨(R (R Z2925 u116 116) u128 128),Z7699,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z458,Z4631,Z458,Z458⟩,⟨Z1202,Z5640,Z1202,Z1202⟩,⟨(R u57 Z2100 57),Z7023,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,Z7829,Z3378,Z3378⟩⟩,⟨⟨Z646,Z5042,Z646,Z646⟩,⟨Z1484,Z5779,Z1484,Z1484⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7300,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4324 u91 91) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,Z5375,Z859,Z859⟩,⟨(R (R Z1760 u100 100) u102 102),Z6799,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2766 u125 125),Z7572,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4496 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1075,(R Z5489 u91 91),Z1075,Z1075⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6924,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4679,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1226 84),(R Z5669 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2173,Z7078,Z2173,Z2173⟩,Z3441⟩,⟨⟨Z686,(R Z5223 u100 100),Z686,Z686⟩,⟨(R u126 Z1544 126),Z5844,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,(R Z7355 u28 28),Z2507,Z2507⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4376 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z5400,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,(R Z6839 u28 28),Z1787,Z1787⟩,⟨Z2848,Z7618,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),(R Z4532 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1116,(R Z5528 u100 100),Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6955,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7761 u28 28) u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4947,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5693 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u60 Z2250 60),Z7159,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3501⟩,⟨⟨(R u7 Z710 7),(R Z5263 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),(R Z6342 u116 116),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2564,Z7417,Z2564,Z2564⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4255 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u12 12),(R (R Z5315 u91 91) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1658 u128 128),Z6726,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2656,Z7470,Z2656,Z2656⟩⟩,⟨⟨Z267,Z4439,Z267,Z267⟩,⟨(R u84 Z1004 84),(R (R Z5448 u91 91) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1830,Z6868,Z1830,Z1830⟩,⟨Z2878,Z7669,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),(R Z4592 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R Z5594 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6996 u28 28),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3323,Z7808,Z3323,Z3323⟩⟩,⟨⟨Z609,(R Z4999 u100 100),Z609,Z609⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5754 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2346 u125 125),Z7259,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3651⟩⟩,⟨⟨⟨Z35,Z4294,Z35,Z35⟩,⟨Z804,(R Z5355 u100 100),Z804,Z804⟩,⟨Z1712,(R Z6762 u116 116),Z1712,Z1712⟩,⟨(R u60 Z2680 60),(R Z7527 u28 28),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4476 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1046,(R Z5469 u91 91),Z1046,Z1046⟩,⟨Z1909,Z6900,Z1909,Z1909⟩,⟨(R (R Z2930 u116 116) u128 128),Z7713,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4651,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1209 84),(R (R Z5655 u100 100) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),Z7030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,(R Z7838 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z652,(R Z5196 u100 100),Z652,Z652⟩,⟨(R Z1495 u125 125),(R Z5798 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R Z7310 u28 28),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4335 u91 91) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z881,(R Z5383 u107 107),Z881,Z881⟩,⟨(R (R Z1764 u100 100) u102 102),Z6812,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2771 u125 125),(R Z7592 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4501 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R Z5496 u91 91),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z6930 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z7744 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z491,Z4695,Z491,Z491⟩,⟨Z1235,(R (R Z5675 u100 100) u107 107),Z1235,Z1235⟩,⟨Z2185,Z7112,Z2185,Z2185⟩,Z3447⟩,⟨⟨Z692,Z5241,Z692,Z692⟩,⟨Z1553,Z6002,Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z7373,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4100⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4388 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z908,Z5412,Z908,Z908⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6843 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2852,(R Z7625 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),(R Z4539 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1123,(R Z5536 u102 102),Z1123,Z1123⟩,⟨Z2030,Z6966,Z2030,Z2030⟩,⟨(R (R (R u60 (R (R Z3094 u28 28) u58 58) 60) u64 64) u188 188),(R (R Z7768 u28 28) u116 116),(R (R (R u60 (R (R Z3094 u28 28) u58 58) 60) u64 64) u188 188),(R (R (R u60 (R (R Z3094 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4957 u91 91) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1322,(R Z5699 u100 100),Z1322,Z1322⟩,⟨(R u60 Z2259 60),(R Z7168 u116 116),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3517⟩,⟨⟨(R u7 Z722 7),Z5272,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z6470,Z1614,Z1614⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7429,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4264,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,(R Z5319 u91 91),Z788,Z788⟩,⟨(R u1 Z1672 1),Z6733,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u116 116),(R Z7477 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z271,Z4447,Z271,Z271⟩,⟨(R u84 Z1013 84),(R (R Z5454 u91 91) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1834,Z6873,Z1834,Z1834⟩,⟨Z2897,(R Z7676 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R Z4600 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),Z5611,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),Z7004,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3351,(R Z7817 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z621,Z5016,Z621,Z621⟩,⟨Z1464,(R Z5758 u107 107),Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z7274,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4300,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z5359 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,Z6774,Z1723,Z1723⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7546,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4482 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,(R (R Z5475 u91 91) u107 107),Z1056,Z1056⟩,⟨(R Z1920 u102 102),Z6910,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2945 57),(R Z7721 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,Z4656,Z472,Z472⟩,⟨(R u84 Z1215 84),(R (R Z5659 u100 100) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2140,Z7056,Z2140,Z2140⟩,Z3413⟩,⟨⟨Z663,Z5203,Z663,Z663⟩,⟨(R Z1499 u125 125),(R Z5804 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2482 111),Z7332,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z4056⟩⟩,⟨⟨⟨Z88,(R Z4347 u91 91),Z88,Z88⟩,⟨(R Z887 u20 20),(R Z5387 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1768,Z6822,Z1768,Z1768⟩,⟨(R u126 Z2809 126),Z7599,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4514 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5515,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6939,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7750 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z519,Z4700,Z519,Z519⟩,⟨(R u121 Z1268 121),(R Z5681 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2193,Z7139,Z2193,Z2193⟩,Z3472⟩,⟨⟨Z699,(R Z5250 u100 100),Z699,Z699⟩,⟨Z1559,(R Z6094 u116 116),Z1559,Z1559⟩,⟨(R u121 Z2541 121),Z7383,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4108⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4400,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z928,(R (R Z5431 u91 91) u100 100),Z928,Z928⟩,⟨(R Z1817 u107 107),Z6849,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2857,Z7637,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z367 71),(R Z4554 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1127,(R Z5553 u107 107),Z1127,Z1127⟩,⟨Z2036,(R Z6972 u28 28),Z2036,Z2036⟩,⟨(R u126 Z3206 126),Z7776,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4967 u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1338,(R Z5712 u102 102),Z1338,Z1338⟩,⟨Z2295,Z7196,Z2295,Z2295⟩,Z3524⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5279 u107 107),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6578,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),(R Z7447 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4220 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28868 ok28868)
