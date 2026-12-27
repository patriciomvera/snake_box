import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33159 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10470088732) (lf 891806190613872682) (lf 57349)) (node (lf 8264866511433774596240) (lf 98967589650476) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125357748953282) (lf 8855464099248444571744) (lf 125357748953282) (lf 125357748953282)) (node (lf 135805189808295) (lf 6493947543058389352456) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139275) (lf 126450682986503) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 1008926175378800692) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 1103469879031496716) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 7305631306099873546252) (lf 2007219) (lf 2007219))) (node (node (lf 98966248267922) (lf 9150395792063801491480) (lf 98966248267922) (lf 98966248267922)) (node (lf 12953460909) (lf 136355146842232) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353737) (lf 1103486373048336416) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293463) (lf 909808494495481876) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 774704903452196892) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1117004865827668044) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321435) (lf 111063425695806) (lf 15101321435) (lf 15101321435)) (node (lf 3391829) (lf 6272631663363885400096) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 102266661404683) (lf 891817185730150462) (lf 1597603)) (node (lf 12013887651) (lf 1026915279752036396) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1080992568731107428) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 738665111585325064) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354318982) (lf 1080987063388209163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351106279510458404) (lf 1117021362528911412) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 990906280989769868) (lf 9395961868) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023607) (lf 7453250294686092181516) (lf 2023607) (lf 2023607))) (node (node (lf 12282224791) (lf 8855301930079440338968) (lf 12282224791) (lf 12282224791)) (node (lf 12282388643) (lf 8486511185782886891584) (lf 12282388643) (lf 12282388643)) (node (lf 186922882998340) (lf 1103478676735262756) (lf 186922882998340) (lf 186922882998340)) (node (lf 3162407) (lf 738672808166719510) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 12483526684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015911309471) (lf 9150621000632472748108) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401054597152) (lf 1103496271203270726) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3539301) (lf 855771896036704288) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 109963646132296) (lf 7674755370644922777670) (lf 1237127)) (node (lf 125906229502117) (lf 131952938975276) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 16443031590) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090799) (lf 7453367386077380771848) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456905) (lf 1916939) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 134700107235348) (lf 14966989007) (lf 14966989007)) (node (lf 17248952513) (lf 891789699013197836) (lf 17248952513) (lf 17248952513))) (node (node (lf 84122774184073) (lf 9150503878454858579992) (lf 84122774184073) (lf 84122774184073)) (node (lf 1396149973036613654) (lf 8265060189303468556360) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1108007568218308758) (lf 1103490771497566246) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260721) (lf 7674737329858134196246) (lf 3260721) (lf 3260721))) (node (node (lf 10671579287) (lf 1035913683047972892) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 1035953265466703956) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 130855843250256) (lf 15369789603) (lf 15369789603)) (node (lf 3506553) (lf 7453250307880231714852) (lf 3506553) (lf 3506553)))) (node (node (node (lf 352267) (lf 128656283328584) (lf 114356189331536) (lf 352267)) (node (lf 1368229) (lf 9150485879449511854132) (lf 1368229) (lf 1368229)) (node (lf 120410416455883) (lf 1103475376321282056) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662138960) (lf 7231790286609372577804) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013756563) (lf 85772107743256) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 15704997972) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 1103503964563554326) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326217) (lf 7674566191972782178324) (lf 3326217) (lf 3326217))) (node (node (lf 120407194837147) (lf 8486529178191163850776) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581239) (lf 8486529204579442917448) (lf 1581239) (lf 1581239)) (node (lf 122610245001371) (lf 134701583761450) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506497) (lf 7231862351899992031258) (lf 3506497) (lf 3506497))) (node (node (lf 87046201075363972919787536) (lf 8855464061865049227292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 15034171488) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 7010429355525432049672) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 128653062103064) (lf 936838888352776228) (lf 128653062103064) (lf 128653062103064))))) (node (node (node (node (lf 548869) (lf 102266124468235) (lf 8191291210914331230250) (lf 548869)) (node (lf 8265006124671490523280) (lf 864785692092792876) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027628456416746422278) (lf 8855473106447699329120) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108012517094375590) (lf 6051252706886319079432) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647215) (lf 136348502523988) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 8412724202890844700724) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495237412451287052) (lf 1103473177566429196) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 7231862344203410636812) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 9150404799263056248856) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 1053952276852965440) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906966728) (lf 108862389141536) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3522841) (lf 1071938082557329428) (lf 3522841) (lf 3522841))) (node (node (lf 1279038238836817932) (lf 9150359765465805717532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816283967642) (lf 8486511192379956658252) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321375) (lf 134702925938750) (lf 15101321375) (lf 15101321375)) (node (lf 3539285) (lf 738678305724858400) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 98965106884660) (lf 104460584681534) (lf 2483101701)) (node (lf 55528894341157) (lf 128657491591212) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 136354743648356) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 7231889363602151653384) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 128658162089995) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 136351522422836) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1103469879568367636) (lf 5436465227) (lf 5436465227)) (node (lf 25233924184) (lf 7305703363693911605260) (lf 25233924184) (lf 25233924184))) (node (node (lf 13745439023113) (lf 8412616101106624823320) (lf 13745439023113) (lf 13745439023113)) (node (lf 6863008549520194945170) (lf 8486529200181396406336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522401300) (lf 1103492970386636836) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326247) (lf 7010528442413815775254) (lf 3326247) (lf 3326247))) (node (node (lf 2214846487) (lf 8855301932278463594524) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299262110) (lf 15705145420) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490593) (lf 1103512763877933126) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309929) (lf 7674737335355692335136) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40133852209157) (lf 125356808634379) (lf 936857580050448454) (lf 40133852209157)) (node (lf 56628540137507) (lf 918836590645182516) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745161) (lf 16443277380) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411994799) (lf 7674737322161552801800) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027202705) (lf 16644104312) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 105565599203392) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1103512760522489876) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 909804097522712588) (lf 3227907) (lf 3227907))) (node (node (lf 10268893321) (lf 1035911484024717336) (lf 10268893321) (lf 10268893321)) (node (lf 12282388631) (lf 112163608428616) (lf 12282388631) (lf 12282388631)) (node (lf 66526426865737) (lf 134701315194918) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424565) (lf 8781541974282720559126) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 10469670940) (lf 14966579351) (lf 14966579351)) (node (lf 17248559265) (lf 15301640276) (lf 17248559265) (lf 17248559265)) (node (lf 15772442819) (lf 134706147213400) (lf 15772442819) (lf 15772442819)) (node (lf 3416479) (lf 7010555471708161441828) (lf 3416479) (lf 3416479)))) (node (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368201) (lf 8486421107193269551156) (lf 1368201) (lf 1368201)) (node (lf 129207314784459) (lf 1103490769484300296) (lf 129207314784459) (lf 129207314784459)) (node (lf 141303419363505) (lf 6051207673089068548108) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 29139004497941) (lf 774702704428941336) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605713) (lf 131956026589296) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858317001) (lf 1103469879971020826) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453))) (node (node (lf 102815008776339) (lf 125354526933016) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581237) (lf 8855473093253559795784) (lf 1581237) (lf 1581237)) (node (lf 999920078253801626) (lf 1103490772168654896) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211591) (lf 765696604954247194) (lf 3211591) (lf 3211591))) (node (node (lf 123705863954585) (lf 8855473069064303984668) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 15302606948) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 5903633718300100444168) (lf 61029942616103) (lf 61029942616103)) (node (lf 810733703893778460) (lf 882796792335859750) (lf 810733703893778460) (lf 810733703893778460))))) (node (node (node (node (lf 286739) (lf 94563637493771) (lf 882802289893998640) (lf 286739)) (node (lf 2886000675) (lf 900814489111822380) (lf 2886000675) (lf 2886000675)) (node (lf 13490512067) (lf 15705309280) (lf 13490512067) (lf 13490512067)) (node (lf 66527500755045) (lf 7453205256490795139080) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 125358956118027) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 123157382692916) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912724082829) (lf 1103486371706159116) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 7305658327697637818380) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856673923078) (lf 128655343943704) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16174686353) (lf 1008911876090396736) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906933904) (lf 134700912541728) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3391773) (lf 720658409657204758) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 1053941279320604700) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211743) (lf 123158993305676) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 1103496271069052996) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 7453250305681208459296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 1080962875676033076) (lf 891820484265033796) (lf 4630683653)) (node (lf 12148056227) (lf 123156845821996) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745223) (lf 131956831289446) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857656139946) (lf 765686710423339016) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3288604689) (lf 15301640203) (lf 3288604689) (lf 3288604689)) (node (lf 96768634470564) (lf 1008906378532257846) (lf 96768634470564) (lf 96768634470564)) (node (lf 5302214727) (lf 1103475377126588436) (lf 5302214727) (lf 5302214727)) (node (lf 2105589) (lf 792710507210866700) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346057) (lf 9150485864056349065240) (lf 48929945346057) (lf 48929945346057)) (node (lf 169328347742228) (lf 125357211287616) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966907031) (lf 1103503965503078436) (lf 14966907031) (lf 14966907031)) (node (lf 3309867) (lf 765694405930991638) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 9150485866255372320796) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 15705260116) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714698912) (lf 1103512764146368586) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457393) (lf 936836689329520672) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205143286557491204) (lf 1523723) (lf 1071965570348023878) (lf 9740205143286557491204)) (node (lf 12282290339) (lf 8486367063997741006900) (lf 12282290339) (lf 12282290339)) (node (lf 114912455598217) (lf 1103458883646619656) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080995317913600174) (lf 909801897425715208) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1812111379) (lf 702645110390882328) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 13423296584) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1103475377260806166) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 1071933684510949388) (lf 3449251) (lf 3449251))) (node (node (lf 10805780617) (lf 10201235480) (lf 10805780617) (lf 10805780617)) (node (lf 12282290327) (lf 128656282910792) (lf 12282290327) (lf 12282290327)) (node (lf 53332287234073) (lf 1103512761730449446) (lf 53332287234073) (lf 53332287234073)) (node (lf 3359031) (lf 6051252716781923729434) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293663) (lf 8412724189696705167388) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 15435874388) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 5903588682303826657288) (lf 57731139018789) (lf 57731139018789)) (node (lf 810731504870522904) (lf 792723700276658212) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 112710479126669) (lf 1026932871938015243) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450121) (lf 119858847711284) (lf 1450121) (lf 1450121)) (node (lf 981897982156300482) (lf 134699301928968) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140753663541424) (lf 675616915825278988) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 46732801187861) (lf 9150359763266782461976) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 128657894359136) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595529) (lf 1103492969715548186) (lf 132505178595529) (lf 132505178595529)) (node (lf 3260687) (lf 792714904183635988) (lf 3260687) (lf 3260687))) (node (node (lf 837756402579759250) (lf 1080992563630833688) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1581209) (lf 15705112648) (lf 1581209) (lf 1581209)) (node (lf 14832853197) (lf 11811881008) (lf 14832853197) (lf 14832853197)) (node (lf 3162443) (lf 882790195266093082) (lf 3162443) (lf 3162443))) (node (node (lf 123705863938201) (lf 1117021360918298652) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042086981) (lf 131957100593264) (lf 55531042086981) (lf 55531042086981)) (node (lf 1612345848116068390) (lf 6493929528659879837704) (lf 1612345848116068390) (lf 1612345848116068390)) (node (lf 918820090991050763) (lf 91266445148198) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 1335431) (lf 1080958476085461003) (lf 909823887658270768) (lf 1335431)) (node (lf 15235063971) (lf 918828887621337132) (lf 15235063971) (lf 15235063971)) (node (lf 15503794375) (lf 1053968771943546980) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 6493992579054663139336) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695879) (lf 136354072682616) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 125356405981236) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1103492968776024076) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040055) (lf 8781397853597086302220) (lf 2040055) (lf 2040055))) (node (node (lf 10671562903) (lf 8265006119719660945432) (lf 10671562903) (lf 10671562903)) (node (lf 12550840499) (lf 12885590080) (lf 12550840499) (lf 12550840499)) (node (lf 1728659) (lf 10738270240) (lf 1728659) (lf 1728659)) (node (lf 3277089) (lf 7010501420816051503126) (lf 3277089) (lf 3277089))) (node (node (lf 121506572181645) (lf 8412535038512355262492) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691405495) (lf 9150611993433217990732) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287299617) (lf 134703328591940) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 7453277327278972731424) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 12080021515) (lf 936856481612562500) (lf 188423)) (node (lf 125906229436579) (lf 9150620983040286703660) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874309) (lf 136355548954736) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 792708307113869320) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 15435874315) (lf 10805715085) (lf 10805715085)) (node (lf 96768634421388) (lf 12214501430) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449731143) (lf 1103490770289606676) (lf 7449731143) (lf 7449731143)) (node (lf 17249018097) (lf 7453367388276404027404) (lf 17249018097) (lf 17249018097))) (node (node (lf 48930482233353) (lf 8412634115505134338072) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148056213) (lf 9150666030031676768320) (lf 12148056213) (lf 12148056213)) (node (lf 122059885166742) (lf 1103478676869480486) (lf 122059885166742) (lf 122059885166742)) (node (lf 3506477) (lf 792716004769005590) (lf 3506477) (lf 3506477))) (node (node (lf 10805829787) (lf 8855355975473992138780) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 128657893621844) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214430625952) (lf 122059750096976) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3408249) (lf 1071944679627227168) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490135177) (lf 119860190306376) (lf 8191291228506517274698) (lf 13490135177)) (node (lf 15503646887) (lf 7527172400960118521908) (lf 15503646887) (lf 15503646887)) (node (lf 114362699792520) (lf 1103466580228128776) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129856913489) (lf 1071931485487562760) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 8486204919017992585240) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 1080976073238118476) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 1103490770423824406) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 675621314945531924) (lf 3211529) (lf 3211529))) (node (node (lf 10404098780955983101962) (lf 1053965468308340760) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653868811560468630) (lf 14631370824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 1103489672254357546) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309887) (lf 7305631313796454940698) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293657) (lf 9150593952646429409308) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 1117024657037197396) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 7453115184498247565320) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 1008889888475185176) (lf 7674701308757696561188) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 112160656195725) (lf 14630838356) (lf 112160656195725) (lf 112160656195725)) (node (lf 1342097980609806346) (lf 128654940733492) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1053962173398212802) (lf 1103512759717183496) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663295664) (lf 7453178237092054122508) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 99516339626131) (lf 8412526029114077249560) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 15302344804) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724066449) (lf 1103472079396962336) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162391) (lf 882786896731209748) (lf 3162391) (lf 3162391))) (node (node (lf 981886983952621714) (lf 136349643374616) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1116998272919437464) (lf 1008918473160163404) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 14832738461) (lf 1103512762401538096) (lf 14832738461) (lf 14832738461)) (node (lf 3457357) (lf 936833390794637338) (lf 3457357) (lf 3457357))) (node (node (lf 123705863905425) (lf 136349911810076) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311491) (lf 16107913328) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 7674521149379438624776) (lf 127008828350631) (lf 127008828350631)) (node (lf 1026906486007955484) (lf 792726998811541546) (lf 1026906486007955484) (lf 1026906486007955484)))))) (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 909820589123387434) (lf 90117)) (node (lf 8265006124671624773784) (lf 119859251085356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125358017388738) (lf 9150612004428334268512) (lf 125358017388738) (lf 125358017388738)) (node (lf 1108016365720846534) (lf 7305604282303086018568) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647185) (lf 126452897726548) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 1026940573888315444) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 87970325725196) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 7453205258689818394636) (lf 2023651) (lf 2023651))) (node (node (lf 98966516703378) (lf 98966247473176) (lf 98966516703378) (lf 98966516703378)) (node (lf 11879686289) (lf 1917114) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 1103489671583268896) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326231) (lf 936830092259754004) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 8264916049926136627228) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454634) (lf 13690896460) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025195727) (lf 1103496270666399806) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424597) (lf 6493992592248802672672) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106663500726406) (lf 900818890580885556) (lf 891817186803892286) (lf 106663500726406)) (node (lf 15235113123) (lf 1116987273641623596) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 15705342052) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 747672310840082440) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458380) (lf 15704948788) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 990904631520952460) (lf 134699570495500) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 765688908372852748) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 105563317338136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 1053965470992695360) (lf 12282388627) (lf 12282388627)) (node (lf 186922882998292) (lf 1103486373316771876) (lf 186922882998292) (lf 186922882998292)) (node (lf 3227943) (lf 7305658333195195957270) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489035404) (lf 8412580074508629049372) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7084410014100092207262) (lf 126457528238156) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212113) (lf 134703462678598) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457383) (lf 855771897110446112) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 112162668904459) (lf 909835982286176326) (lf 1368199)) (node (lf 1026919682631049378) (lf 136350985551916) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333810761) (lf 16443064362) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192058063) (lf 7674728314962298044424) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940553) (lf 1117024657037197319) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 1117021362663129142) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 9932832788) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 8781541968785162420236) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893333) (lf 112160387203096) (lf 10268893333) (lf 10268893333)) (node (lf 170428463505446) (lf 1053954476413124680) (lf 170428463505446) (lf 170428463505446)) (node (lf 53332287332425) (lf 1103492970520854566) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309873) (lf 891795195497594902) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 128653330120732) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 128658162090068) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772475619) (lf 134705073340504) (lf 15772475619) (lf 15772475619)) (node (lf 3539321) (lf 7674611236765148987428) (lf 3539321) (lf 3539321)))) (node (node (node (lf 614411) (lf 1080973870792310856) (lf 1071971067906162768) (lf 614411)) (node (lf 11208532105) (lf 109963242962996) (lf 11208532105) (lf 11208532105)) (node (lf 129206509478091) (lf 1103478674856214536) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792662138928) (lf 7453151215494289850380) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161240211) (lf 6641602569237720039448) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 1523796) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 134700241584150) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 720657310145576980) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 1053967667331629080) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953510041) (lf 8855464086054305038408) (lf 12953510041) (lf 12953510041)) (node (lf 120410684874907) (lf 130853293113386) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522881) (lf 7453223280784909303834) (lf 3522881) (lf 3522881))) (node (node (lf 88521357631641) (lf 9150611967044938924060) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235375299) (lf 1035953273251348580) (lf 15235375299) (lf 15235375299)) (node (lf 134155788124324) (lf 7674512142180183867400) (lf 134155788124324) (lf 134155788124324)) (node (lf 1116976279532273688) (lf 90166933520420) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 155659) (lf 900814492534374444) (lf 93465468403754) (lf 155659)) (node (lf 1335331) (lf 8265006130714777223212) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 9150621011627589025888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 6272613635771236352008) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81605370723245044590002182) (lf 688135) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167022243) (lf 8486511179185817124916) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920055308) (lf 91268860657676) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859763) (lf 738667310608580620) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 864793393237590040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833297) (lf 109964048269376) (lf 132503030833297) (lf 132503030833297)) (node (lf 8265082710607389065360) (lf 1103492970118201376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162395) (lf 6051252714582900473878) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305586188) (lf 94568469331996) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 1053965471798001740) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 12751536190) (lf 14967070927) (lf 14967070927)) (node (lf 3277145) (lf 747685504979615776) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 98961684070411) (lf 1071961172301512766) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 14631141420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852103) (lf 1080992568865325158) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 7453250292487068925960) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 1080989263955099748) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 12483739702) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 87970862596116) (lf 5436465223) (lf 5436465223)) (node (lf 206716307046488) (lf 7453277316283856453644) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48929945346069) (lf 8486403077401597247512) (lf 48929945346069) (lf 48929945346069)) (node (lf 1482805) (lf 1053967670015983680) (lf 1482805) (lf 1482805)) (node (lf 14967005383) (lf 1103496268921569316) (lf 14967005383) (lf 14967005383)) (node (lf 3162411) (lf 7231889371298733047830) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 9150449837458353291292) (lf 4228128799) (lf 4228128799)) (node (lf 864796144030826654) (lf 9150666036628746534988) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890896033) (lf 1103496271471706186) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342697) (lf 891800693055733792) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9739988966106397196292) (lf 15704997899) (lf 936857581124190278) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 119859251150900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614661) (lf 16443375696) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317913796814) (lf 891787498916200456) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7674638256168252833928) (lf 16643981323) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 12886425664) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1103469879702585366) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 936825694213242892) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 128653061685272) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819292327) (lf 1008916274136907848) (lf 12819292327) (lf 12819292327)) (node (lf 48933972287513) (lf 1103503965637296166) (lf 48933972287513) (lf 48933972287513)) (node (lf 3473717) (lf 909809594007109654) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 1026940572277702684) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231053472) (lf 128658296324180) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772442787) (lf 134705073422430) (lf 15772442787) (lf 15772442787)) (node (lf 3383707) (lf 7231916400593078714404) (lf 3383707) (lf 3383707)))) (node (node (node (lf 81000833945388945089052676) (lf 13422362635) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450149) (lf 8855355988668131672116) (lf 1450149) (lf 1450149)) (node (lf 120410416439491) (lf 108860778528776) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507191877809) (lf 6272568601973985820684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46731190542357) (lf 8264916047727113371672) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 1786042) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 1103475377529241626) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162383) (lf 738671708655091732) (lf 3162383) (lf 3162383))) (node (node (lf 120407194820755) (lf 8855473066865280729112) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953493657) (lf 9150620998433449492552) (lf 12953493657) (lf 12953493657)) (node (lf 990912328639266970) (lf 1103492971191943216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227975) (lf 7674638252865355120666) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454623) (lf 9150620974244193681436) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505183301) (lf 128658297274470) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 6051207670890045292552) (lf 57731273252903) (lf 57731273252903)) (node (lf 819740903148535836) (lf 891803991590617126) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 548899) (lf 119858310512651) (lf 891809489148756016) (lf 548899)) (node (lf 11208532131) (lf 8486403088396713525292) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 9150666047623862812768) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498697) (lf 720650713075810312) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695889) (lf 15705260043) (lf 1695889) (lf 1695889)) (node (lf 1053944578930204834) (lf 8486529193584326639668) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 1103489670241091596) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 7453232280287582666764) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856606773254) (lf 12483493912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607889) (lf 1035933474257272896) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609772716176) (lf 10738139168) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3440925) (lf 720658410730946582) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230797) (lf 8855247889082935050268) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732417495893667069982) (lf 8486529206778466173004) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018385) (lf 114362363281476) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408225) (lf 765699903489130528) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 1080962874132037643) (lf 891820485338775620) (lf 4630814725)) (node (lf 15369281699) (lf 9150611975841031946284) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 136354877866086) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857655943338) (lf 7010555456314998652936) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5436088337) (lf 1117019160485757030) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 1026920777310175286) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 1103478675661520916) (lf 6375989323) (lf 6375989323)) (node (lf 2105565) (lf 7453340366678639755276) (lf 2105565) (lf 2105565))) (node (node (lf 18143619751945) (lf 109961363914776) (lf 18143619751945) (lf 18143619751945)) (node (lf 169328347742228) (lf 126456722931776) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577716375) (lf 134701181108260) (lf 16577716375) (lf 16577716375)) (node (lf 3391789) (lf 7231916392896497319958) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 109961632350236) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 1785940) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564941984) (lf 134704133767248) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3482023) (lf 999887084515426336) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 12886007872) (lf 999907975907491910) (lf 9740205143287027277830)) (node (lf 15503515811) (lf 8855301945472603127860) (lf 15503515811) (lf 15503515811)) (node (lf 114362699792580) (lf 76974940848136) (lf 114362699792580) (lf 114362699792580)) (node (lf 1080995317645164718) (lf 936823495189987336) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 981870490874511384) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 112162668970060) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412365) (lf 1103478675795738646) (lf 53331750412365) (lf 53331750412365)) (node (lf 3482023) (lf 5903633724897170210836) (lf 3482023) (lf 3482023))) (node (node (lf 720660063086346376) (lf 14630977560) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16577388695) (lf 1080973869248577608) (lf 16577388695) (lf 16577388695)) (node (lf 66526963769369) (lf 130853024677926) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424567) (lf 6272613645666841002010) (lf 3424567) (lf 3424567))) (node (node (lf 35736342732825) (lf 8486511165991677591580) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 131957099724884) (lf 13356277955) (lf 13356277955)) (node (lf 195720049893444) (lf 6051162634893771505672) (lf 195720049893444) (lf 195720049893444)) (node (lf 900803497418096664) (lf 792723701350400036) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 112711552868493) (lf 128656551280647) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768164659336) (lf 1008905279020630068) (lf 96768164659336) (lf 96768164659336)) (node (lf 1053955576194228418) (lf 1103503963624030216) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 132507124760752) (lf 6272586616372495335436) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 46732801122309) (lf 94568200896536) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333661712) (lf 15033909344) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132506252353743) (lf 111061009776666) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293455) (lf 855765298966937620) (lf 3293455) (lf 3293455))) (node (node (lf 981871590655615122) (lf 15704719384) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2040001) (lf 9150666034429723279432) (lf 2040001) (lf 2040001)) (node (lf 14832853149) (lf 1103503966308384816) (lf 14832853149) (lf 14832853149)) (node (lf 3195211) (lf 891797394520850458) (lf 3195211) (lf 3195211))) (node (node (lf 106113677893777) (lf 15704752156) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505150469) (lf 136355147104376) (lf 55530505150469) (lf 55530505150469)) (node (lf 1612349146650951718) (lf 7010438362724686807048) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 85770967351324) (lf 1071947978161979430) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 1597575) (lf 11543830572) (lf 936845485422542896) (lf 1597575)) (node (lf 11476983971) (lf 112161729380396) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 8855473108646722584676) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 7010501413119470108680) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433759) (lf 1785867) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 8855473082258443518004) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 1103496267310956556) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130743) (lf 6494019602851450667020) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 8412580072309605793816) (lf 12282175639) (lf 12282175639)) (node (lf 12148170915) (lf 128657491755072) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1103512761327796256) (lf 14698569923) (lf 14698569923)) (node (lf 3326241) (lf 7231862349700968775702) (lf 3326241) (lf 3326241))) (node (node (lf 720662262378037388) (lf 1053942378832248860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405487) (lf 125358016593996) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315920) (lf 13154189380) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391845) (lf 7674638256163890004000) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 100064618512438) (lf 999906875724726340) (lf 319495)) (node (lf 12148121765) (lf 126455380754476) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 16442785800) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 792708308187611144) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 131957099724811) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 108861583835156) (lf 7449862223) (lf 7449862223)) (node (lf 17249018081) (lf 882782498684698636) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330573015638421454868) (lf 8486421091800106762264) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1098977826827436180) (lf 131954281152576) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135254830104726) (lf 96768163708966) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178801) (lf 855766398478565398) (lf 3178801) (lf 3178801))) (node (node (lf 10805829783) (lf 112160655638556) (lf 10805829783) (lf 10805829783)) (node (lf 12953575601) (lf 1080987063388209236) (lf 12953575601) (lf 12953575601)) (node (lf 15504023779) (lf 134704133898320) (lf 15504023779) (lf 15504023779)) (node (lf 3424633) (lf 6494019616045590200356) (lf 3424633) (lf 3424633)))) (node (node (node (lf 900803498022609030) (lf 119860189790219) (lf 999910174259609674) (lf 900803498022609030)) (node (lf 127005875364007) (lf 900818887158333492) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362699776136) (lf 1103469878763061256) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856913457) (lf 6051198665889813790732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 1053928084912439320) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 13691732044) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 1103496267982045206) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 693635712381304852) (lf 3227913) (lf 3227913))) (node (node (lf 1270031589404983306) (lf 8855446045267516456984) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953510069) (lf 1053965471529566280) (lf 12953510069) (lf 12953510069)) (node (lf 121510733373595) (lf 1103496269324222506) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 7453205266386399789082) (lf 3350935) (lf 3350935))) (node (node (lf 87045020344130017658339344) (lf 123155772080156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624729795) (lf 16107044948) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 630578720528236552) (lf 125909316706469) (lf 125909316706469)) (node (lf 1026904286984699928) (lf 7453367401470543560740) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 112161729937549) (lf 14630420491) (lf 112161729937549) (lf 112161729937549)) (node (lf 102816082665643) (lf 1080962874132299828) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 81373255860236) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 7674539165976971395084) (lf 2023669) (lf 2023669))) (node (node (lf 99516339658901) (lf 8486313005409049673752) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460911) (lf 128658297012326) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353741) (lf 1103473178908606496) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211543) (lf 882786897804951572) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 1026932871938080844) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008927827197264028) (lf 130853695766576) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3490125) (lf 936833391868379162) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454617) (lf 810742496564248620) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840344261) (lf 16644784248) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941383) (lf 675614716802023432) (lf 135805726941383) (lf 135805726941383)) (node (lf 1026906483658555403) (lf 792726999885283370) (lf 1026906483658555403) (lf 1026906483658555403)))))) (node (node (node (node (node (lf 155653) (lf 810742499986800684) (lf 909820590197129258) (lf 155653)) (node (lf 8265006124671624773776) (lf 128655344107564) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125358017413317) (lf 125359358771296) (lf 125358017413317) (lf 125358017413317)) (node (lf 1108016365720846502) (lf 7674539163777948139528) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647179) (lf 15704162315) (lf 647179) (lf 647179)) (node (lf 102816082649251) (lf 128657491656756) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104516) (lf 1103472078054785036) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 720652912099065868) (lf 2023635) (lf 2023635))) (node (node (lf 98966516727957) (lf 819738700702728216) (lf 98966516727957) (lf 98966516727957)) (node (lf 16174686381) (lf 16107651184) (lf 16174686381) (lf 16174686381)) (node (lf 132505178546321) (lf 107762877497376) (lf 132505178546321) (lf 132505178546321)) (node (lf 3408153) (lf 936830093333495828) (lf 3408153) (lf 3408153))) (node (node (lf 1279039888305635348) (lf 8412490002516081475612) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155454618) (lf 128657491853388) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025195679) (lf 134702925807678) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473749) (lf 7231862355198526914592) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 900818886352863243) (lf 909831584239665214) (lf 872488965)) (node (lf 8338730055520019054755) (lf 11543412780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 9150666049822886068324) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860044872) (lf 6494019600652427411464) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (node (lf 1351104630041640972) (lf 9150666023434607001652) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 990906280989720716) (lf 9396092940) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307046488) (lf 765688909446594572) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1253401) (lf 900803493995544600) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 8855446067257749012544) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1103489671851704356) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260711) (lf 747680007421476886) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 8486367050803601473564) (lf 1302559) (lf 1302559)) (node (lf 864796144299327662) (lf 1080992567120494668) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 141302345490641) (lf 1103503967784779846) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178857) (lf 7453367399271520305184) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1630343) (lf 12482936843) (lf 8191264204709729747014) (lf 1630343)) (node (lf 1368103) (lf 8412535051706494795828) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 16443113520) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058031) (lf 882780299661443080) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879587985) (lf 16107233392) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 15704965174) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103503964429336596) (lf 13893198023) (lf 13893198023)) (node (lf 1157561459784024256) (lf 7674755338759085572108) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88520954929289) (lf 1008889885857841176) (lf 88520954929289) (lf 88520954929289)) (node (lf 170428463505430) (lf 8855355999663247949896) (lf 170428463505430) (lf 170428463505430)) (node (lf 66526963769429) (lf 1103496269055787046) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375413) (lf 8191246163922941165590) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 1080949679992766492) (lf 14966579355) (lf 14966579355)) (node (lf 12953460897) (lf 1080989262411497556) (lf 12953460897) (lf 12953460897)) (node (lf 15504007363) (lf 16442523736) (lf 15504007363) (lf 15504007363)) (node (lf 3187075) (lf 765702102512386084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155085) (lf 1117002667811340360) (lf 122052770775128) (lf 1155085)) (node (lf 1450151) (lf 918833285667848244) (lf 1450151) (lf 1450151)) (node (lf 120410282221763) (lf 1103486371437723656) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657386792259289136) (lf 7674512144379207122956) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7748434236364146507923) (lf 7084324427007554584600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 123159933567072) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901283135817486237712) (lf 1103512760656707606) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195149) (lf 720657311219318804) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 8855464059666025971736) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499289) (lf 9150611991234194735176) (lf 1499289) (lf 1499289)) (node (lf 999920078253867210) (lf 1103486374122078256) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 7674584209669826576410) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910173) (lf 125354795368476) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 128658163056740) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 666607517547266056) (lf 1892455) (lf 1892455)) (node (lf 10201653272) (lf 1071946878650351652) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 286731) (lf 918828887084204043) (lf 1071950177185234986) (lf 286731)) (node (lf 2617548835) (lf 1053947877464211500) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 126458870415456) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870067985174806694) (lf 7231844327605877866504) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 1106004) (lf 1187975) (lf 1187975)) (node (lf 837765199746654370) (lf 8855446060660679245876) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724082885) (lf 1103475376589717516) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 738667311682322444) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 102264782618648) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953460881) (lf 1053954475876253760) (lf 12953460881) (lf 12953460881)) (node (lf 8855378520966094717072) (lf 1103496268653133856) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195163) (lf 6272613643467817746454) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 8412526031313100505116) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 8855446073854818779212) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 130854635290686) (lf 14967070879) (lf 14967070879)) (node (lf 3162463) (lf 747685506053357600) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409392645) (lf 119858847449099) (lf 7453376426261984362564) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 1053965469650518060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 15705358438) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 7674611221371986198536) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 1080989262411497483) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 9150485880549023481910) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1103472078591655956) (lf 6376005711) (lf 6376005711)) (node (lf 17249018103) (lf 7674638245168773726220) (lf 17249018103) (lf 17249018103))) (node (node (lf 18143619768329) (lf 1053952274168610840) (lf 18143619768329) (lf 18143619768329)) (node (lf 20669964324) (lf 8855464081656258527296) (lf 20669964324) (lf 20669964324)) (node (lf 14161600663) (lf 134701180977188) (lf 14161600663) (lf 14161600663)) (node (lf 3195179) (lf 7453250300183650320406) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 105563585773596) (lf 6375612447) (lf 6375612447)) (node (lf 860289795624386718) (lf 131955086458956) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345375905) (lf 134703731114058) (lf 141302345375905) (lf 141302345375905)) (node (lf 3285391) (lf 891800694129475616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760533807327459983364) (lf 1523719) (lf 999907975236354118) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 128655344173108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 2007144) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317913796782) (lf 8191246156226359771144) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 6346382606463792283672) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 918844287629230152) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1103472078725873686) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 76972793987084) (lf 3260675) (lf 3260675))) (node (node (lf 10805780629) (lf 1080947480969510936) (lf 10805780629) (lf 10805780629)) (node (lf 12819292311) (lf 1026930672914825288) (lf 12819292311) (lf 12819292311)) (node (lf 66526426865689) (lf 134701315325990) (lf 66526426865689) (lf 66526426865689)) (node (lf 3506485) (lf 936831191771381782) (lf 3506485) (lf 3506485))) (node (node (lf 8191210140627843104918) (lf 1035947771532460060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 1080990361923141716) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 134706147213416) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 702645113813434392) (lf 7453277329477995986980) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 81000834017446539126980612) (lf 112155823800331) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 9150503893848021368884) (lf 11879620745) (lf 11879620745)) (node (lf 129207314800843) (lf 1103492968507588616) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419117745) (lf 6493929530858903093260) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46732801155093) (lf 8412490000317058220056) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681342992) (lf 1026943872825852000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178595533) (lf 1103478676064174106) (lf 132505178595533) (lf 132505178595533)) (node (lf 3211535) (lf 6494019607249497178132) (lf 3211535) (lf 3211535))) (node (node (lf 120409073901723) (lf 9150620972045170425880) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482905) (lf 126457259802696) (lf 1482905) (lf 1482905)) (node (lf 999919527894007962) (lf 1103496269726875696) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293511) (lf 792718202718519322) (lf 3293511) (lf 3293511))) (node (node (lf 88521223381137) (lf 126454307012636) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042054213) (lf 1080990369036763238) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 102265050595339) (lf 891803992664358950) (lf 102265050595339) (lf 102265050595339))))) (node (node (node (node (lf 77978150488493595035746308) (lf 128654403534855) (lf 891809490222497840) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 9150485875051465343020) (lf 11476967587) (lf 11476967587)) (node (lf 13893181639) (lf 131956428636256) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642343) (lf 720650714149552136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302663) (lf 131956026171504) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 8855464075059188760628) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510062301381) (lf 107761535320076) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007221) (lf 747674509863337996) (lf 2007221) (lf 2007221))) (node (node (lf 100615582834835) (lf 7379562404179991855128) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827497320592) (lf 128655746039872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794259) (lf 1103503965234642976) (lf 1794259) (lf 1794259)) (node (lf 3490077) (lf 6272631657866327261206) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 9150395794262824747036) (lf 88521223348365) (lf 88521223348365)) (node (lf 1432179870104141854) (lf 1053967670821290060) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 53332690018337) (lf 134703328460868) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440993) (lf 765699904562872352) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 1116991672695062580) (lf 8781541999571487998020) (lf 1105927)) (node (lf 99517413499043) (lf 125355869110316) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259986953) (lf 16108044400) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207784521898) (lf 7231916385199915925512) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5436219409) (lf 15435874311) (lf 5436219409) (lf 5436219409)) (node (lf 96768634470540) (lf 1035927976699134006) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731147) (lf 1103486372243030036) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 855760900920426508) (lf 2007261) (lf 2007261))) (node (node (lf 48930482233365) (lf 918817892505059352) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170917) (lf 1117021363334217792) (lf 12148170917) (lf 12148170917)) (node (lf 16577519767) (lf 1103512761596231716) (lf 16577519767) (lf 16577519767)) (node (lf 3440941) (lf 7453277321781414592534) (lf 3440941) (lf 3440941))) (node (node (lf 6375596055) (lf 8486421093999130017820) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 1026943867054456916) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005126304) (lf 13959364688) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3252619) (lf 87967910264864) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10268844169) (lf 12885426187) (lf 1071965570348154950) (lf 10268844169)) (node (lf 12282355879) (lf 9150449850652492824628) (lf 12282355879) (lf 12282355879)) (node (lf 936859236700815496) (lf 1103463281693196296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1076488969238724782) (lf 936823496263729160) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 8264843990133075312664) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 119860459159628) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 1103486372377247766) (lf 53331750412361) (lf 53331750412361)) (node (lf 3514795) (lf 7010438369321756573716) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 8412724187497681911832) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 1117002666804412488) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 1103478677137915946) (lf 66526426767385) (lf 66526426767385)) (node (lf 3473719) (lf 6493974574551758274586) (lf 3473719) (lf 3473719))) (node (node (lf 53328528777241) (lf 1053965468576776220) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 136355146301524) (lf 13624713411) (lf 13624713411)) (node (lf 195720049893412) (lf 6272523563778688778248) (lf 195720049893412) (lf 195720049893412)) (node (lf 918817895927611416) (lf 7231979450987862016036) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 112711552966797) (lf 128656551280651) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 1026919677798547508) (lf 1400875) (lf 1400875)) (node (lf 1053962173398221003) (lf 134699302060040) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1153054011731607728) (lf 7231817308207136849932) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 83418980732527781374738436) (lf 7379508360984463310872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 128658162794596) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 134700510019610) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195157) (lf 7453367392674450538516) (lf 3195157) (lf 3195157))) (node (node (lf 981886983952629915) (lf 9150666008041444212760) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711688345) (lf 131954818023496) (lf 16711688345) (lf 16711688345)) (node (lf 15101305037) (lf 134701986414640) (lf 15101305037) (lf 15101305037)) (node (lf 3391821) (lf 7674755346455666966554) (lf 3391821) (lf 3391821))) (node (node (lf 123705863938193) (lf 9150666010240467468316) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713432342723) (lf 1917146) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526599) (lf 7305586267904576503816) (lf 131407143526599) (lf 131407143526599)) (node (lf 85767544340491) (lf 7231916403891613597738) (lf 85767544340491) (lf 85767544340491))))) (node (node (node (node (lf 1335443) (lf 11543085067) (lf 96764003287088) (lf 1335443)) (node (lf 12013854883) (lf 119858310840364) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 9150621013826612281444) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227529) (lf 7453223270889304653832) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695903) (lf 1026943867054456843) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 9150620987438333214772) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769924) (lf 114358605185036) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023655) (lf 7010528436916257636364) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 8486367048604578218008) (lf 10671546515) (lf 10671546515)) (node (lf 12148170899) (lf 14631305280) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1103473179177041956) (lf 14698569875) (lf 14698569875)) (node (lf 3227941) (lf 7453223278585886048278) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489084564) (lf 1035930179346415644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691405471) (lf 1053968770332934220) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315872) (lf 1103512763743715396) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457381) (lf 792721501253402656) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 12214255623) (lf 107759119564868) (lf 581639)) (node (lf 15369347237) (lf 15704883244) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 16442982432) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192090855) (lf 855758701897170952) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14026940557) (lf 136355146424440) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1103492969312894996) (lf 14027448523) (lf 14027448523)) (node (lf 17249018049) (lf 7453376395475658784780) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330573015638421438472) (lf 1053954473191899160) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 135254024700054) (lf 1103486373450989606) (lf 135254024700054) (lf 135254024700054)) (node (lf 3211569) (lf 7305793441184017317910) (lf 3211569) (lf 3211569))) (node (node (lf 12819112095) (lf 1008892084881096732) (lf 12819112095) (lf 12819112095)) (node (lf 12953575585) (lf 1117015860944044116) (lf 12953575585) (lf 12953575585)) (node (lf 15772459235) (lf 13959495760) (lf 15772459235) (lf 15772459235)) (node (lf 3449251) (lf 7010528450110397169700) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 1026930675263766600) (lf 111057654448202) (lf 106507)) (node (lf 8486322024707295297670) (lf 8265042163909842763828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1103472077786349576) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 6272559594774731063308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 8855139800492854706200) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 14631256148) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395921) (lf 114359276273686) (lf 53331750395921) (lf 53331750395921)) (node (lf 3260681) (lf 6051252713483388846100) (lf 3260681) (lf 3260681))) (node (node (lf 87421711769747) (lf 9150593950447406153752) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499317) (lf 9150593976835685220424) (lf 1499317) (lf 1499317)) (node (lf 122610245066955) (lf 134701583630378) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408193) (lf 720660608680460314) (lf 3408193) (lf 3408193))) (node (node (lf 87046200935750735069642768) (lf 8486529180390187106332) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 16643981396) (lf 14161600707) (lf 14161600707)) (node (lf 134155788370116) (lf 5534689829625983565832) (lf 134155788370116) (lf 134155788370116)) (node (lf 1026904284635267083) (lf 891802892078989348) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 918828892453732493) (lf 123154362794068) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129204361732267) (lf 1116991671688134708) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 1103464381473275916) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 693631314334793740) (lf 2007267) (lf 2007267))) (node (node (lf 810733705035423890) (lf 1053941279052169240) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16174686383) (lf 15436562534) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556881) (lf 1103478676466827296) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227927) (lf 891794095985967124) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 7084324429206577840156) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 128656551346252) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1103489673596534846) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 8781587012478017601562) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454609) (lf 8412526040109193527340) (lf 123708011454609) (lf 123708011454609)) (node (lf 112163609419970) (lf 8486529217773582450784) (lf 112163609419970) (lf 112163609419970)) (node (lf 135805726941351) (lf 675614717875765256) (lf 135805726941351) (lf 135805726941351)) (node (lf 128653329661963) (lf 7674701312056231444522) (lf 128653329661963) (lf 128653329661963)))))) (node (node (node (node (node (lf 286725) (lf 810742494416699403) (lf 936842186887659562) (lf 286725)) (node (lf 8265006124671624741008) (lf 12483657772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 1053968771675111520) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 693629115311538184) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 131948912214027) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 14631206964) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495239061920104460) (lf 90169349013516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 7010501415318493364236) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 8264961083723387158552) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 16644522104) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353681) (lf 1103490771094913056) (lf 132506252353681) (lf 132506252353681)) (node (lf 3490073) (lf 81370840498196) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305635340) (lf 1053936881274028060) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466155389082) (lf 14631403596) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321423) (lf 1103503967247908926) (lf 15101321423) (lf 15101321423)) (node (lf 3490133) (lf 7453223284083444187168) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 918833285130780683) (lf 936853182003937342) (lf 1409359877)) (node (lf 1351717) (lf 1008926174841929772) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 131956697071716) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962059) (lf 7010528434717234380808) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 15033171979) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510409228) (lf 131953475846196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 1103464382010146836) (lf 1695823) (lf 1695823)) (node (lf 25233924200) (lf 7010555458514021908492) (lf 25233924200) (lf 25233924200))) (node (node (lf 18143619768341) (lf 8265042148516679974936) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 123158187999296) (lf 12550824083) (lf 12550824083)) (node (lf 186922681532436) (lf 1103490771363348516) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309863) (lf 6494019608349008805910) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 1053947876390469660) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299327646) (lf 1117021364139524172) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025113761) (lf 134703462809670) (lf 123710025113761) (lf 123710025113761)) (node (lf 3228009) (lf 882793493800976416) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 14631256075) (lf 909835983359918150) (lf 1122313)) (node (lf 30239724199971) (lf 100067638165556) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729796874249) (lf 16443228222) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411994831) (lf 882780300735184904) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027071633) (lf 16107044875) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 9150666024534118629430) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 134700107366420) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 909804096448970764) (lf 3187075) (lf 3187075))) (node (node (lf 10805780631) (lf 1026904284635758616) (lf 10805780631) (lf 10805780631)) (node (lf 170427993604118) (lf 9150503904843137646664) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332287332377) (lf 114360350015526) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391797) (lf 891795196571336726) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 1116978477548601372) (lf 12819095703) (lf 12819095703)) (node (lf 17248559281) (lf 1117018059967332436) (lf 17248559281) (lf 17248559281)) (node (lf 15504007331) (lf 852056) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 765702103586127908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217805837) (lf 13422362631) (lf 130849266532440) (lf 42334217805837)) (node (lf 11879637129) (lf 8412634130898297126964) (lf 11879637129) (lf 11879637129)) (node (lf 129206375243971) (lf 1103489669972656136) (lf 129206375243971) (lf 129206375243971)) (node (lf 141303419363537) (lf 666609716570521612) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 7379472332187444281368) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 15705260218) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 130851950936086) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244301) (lf 6272631656766815633428) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 9150611964845915668504) (lf 120409073885339) (lf 120409073885339)) (node (lf 2039991) (lf 125357748158536) (lf 2039991) (lf 2039991)) (node (lf 999920078253867162) (lf 1103489672657010736) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162439) (lf 7674611231267590848538) (lf 3162439) (lf 3162439))) (node (node (lf 123705863954589) (lf 1053968767111708700) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 1080989269525135460) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 666607518621007880) (lf 61029942616135) (lf 61029942616135)) (node (lf 774704900767711243) (lf 7305793449980110340134) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 548875) (lf 94567060373548) (lf 7674701315354766327856) (lf 548875)) (node (lf 2885984291) (lf 105564659515436) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 1117021365481701472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243941) (lf 7305631303900850290696) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302673) (lf 688139) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 9150593965840568942644) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 121510062301387) (lf 1103478675124649996) (lf 121510062301387) (lf 121510062301387)) (node (lf 1108019663920054450) (lf 6272640659568023879692) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256632912558071889926) (lf 1026922979823222808) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16174817457) (lf 112163071557696) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906966672) (lf 114359947362336) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3277083) (lf 6493974572352735019030) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 8486313007608072929308) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211759) (lf 9150593979034708475980) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 1103490773510832196) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277151) (lf 7231889376796291186720) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 1026919677798285323) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 11611185315) (lf 9150593961442522431532) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 9150666050922397696102) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139978) (lf 765686709349597192) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 112162400469046) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1103473178103300116) (lf 7449747535) (lf 7449747535)) (node (lf 140754200477940) (lf 792710506137124876) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48930482233367) (lf 8855337958876459368472) (lf 48930482233367) (lf 48930482233367)) (node (lf 20669964308) (lf 9150611986836148224064) (lf 20669964308) (lf 20669964308)) (node (lf 16577716423) (lf 11006574628) (lf 16577716423) (lf 16577716423)) (node (lf 3260715) (lf 7674611229068567592982) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 900805693018800156) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 136353133035596) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 134703731245130) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3441009) (lf 909815091565248544) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205138888510980100) (lf 1523847) (lf 108858631192646) (lf 9740205138888510980100)) (node (lf 11745419427) (lf 12483723316) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614601) (lf 16443621486) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855513644349823500462) (lf 891787499989942280) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 7379400274593406222360) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 1080973874214862920) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1103473178237517846) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 1071933684510818316) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 1116976278525345816) (lf 10268876937) (lf 10268876937)) (node (lf 16577454263) (lf 1035937872303784008) (lf 16577454263) (lf 16577454263)) (node (lf 66526963769417) (lf 11140923430) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522869) (lf 82470352125974) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 14631010332) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1117019159478976596) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 5682227753418909384712) (lf 1876069) (lf 1876069)) (node (lf 774702707851493400) (lf 7674638258362913259556) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 95118293082253) (lf 119860458258443) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351817) (lf 112162266251316) (lf 1351817) (lf 1351817)) (node (lf 129207314768067) (lf 1103496267042521096) (lf 129207314768067) (lf 129207314768067)) (node (lf 140753663541456) (lf 7305586270103599759372) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 29139004465157) (lf 1053936881005592600) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124826914795126800) (lf 1035951072080609376) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573321) (lf 1103486372645683226) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244303) (lf 765693306419363860) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 126454038577176) (lf 120409073868947) (lf 120409073868947)) (node (lf 2039989) (lf 1117021363871088712) (lf 2039989) (lf 2039989)) (node (lf 15101305051) (lf 134701986283568) (lf 15101305051) (lf 15101305051)) (node (lf 3342663) (lf 7305793443383040573466) (lf 3342663) (lf 3342663))) (node (node (lf 106113677893785) (lf 1080992563899269148) (lf 106113677893785) (lf 106113677893785)) (node (lf 55530236715013) (lf 15436824678) (lf 55530236715013) (lf 55530236715013)) (node (lf 1612349146718330950) (lf 6272568599774962565128) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 900805696441352220) (lf 936839987864404006) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1204359) (lf 128654403534859) (lf 7674755358550294872112) (lf 1204359)) (node (lf 12013838499) (lf 109962706092076) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 136354475212896) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243913) (lf 6272631650169745866760) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433735) (lf 131956025982987) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 9150611980239078457396) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1103490769752735756) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 747674510937079820) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 864774696976515096) (lf 10268893331) (lf 10268893331)) (node (lf 12282405043) (lf 1116998268757901376) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 134700912672800) (lf 1728707) (lf 1728707)) (node (lf 3244321) (lf 6493992586751244533782) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682637) (lf 98966515908636) (lf 121506840682637) (lf 121506840682637)) (node (lf 1432179319744348190) (lf 8855464088253328293964) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332689952801) (lf 1103503967650562116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490145) (lf 7231916398394055458848) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 12080701492) (lf 936856480538820676) (lf 73735)) (node (lf 125905692565667) (lf 8855473077860397006892) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 16644915320) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071985919098699946) (lf 7453277314084833198088) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9731940489) (lf 15436144742) (lf 9731940489) (lf 9731940489)) (node (lf 95119165653132) (lf 1116992771199762486) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989319) (lf 1103489670777962516) (lf 6375989319) (lf 6375989319)) (node (lf 17181868252) (lf 7305793435686459179020) (lf 17181868252) (lf 17181868252))) (node (node (lf 48929945329673) (lf 8265060162915189489688) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170901) (lf 15705047104) (lf 12148170901) (lf 12148170901)) (node (lf 135254830104774) (lf 130852890460196) (lf 135254830104774) (lf 135254830104774)) (node (lf 3457325) (lf 792716003695263766) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 1053954473460334620) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 1035951066443415636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564843680) (lf 1103503968455868496) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375481) (lf 1071944679627096096) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490069641) (lf 109960223162440) (lf 936859779073704010) (lf 13490069641)) (node (lf 15503581351) (lf 105565196386356) (lf 15503581351) (lf 15503581351)) (node (lf 110514207752328) (lf 1103464381204840456) (lf 110514207752328) (lf 110514207752328)) (node (lf 1974385) (lf 74773770731528) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 8412417942723020161048) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 128656552181836) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 1103489670912180246) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 675621313871790100) (lf 3178761) (lf 3178761))) (node (node (lf 10404098780955983101962) (lf 8486511163792654336024) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 100617327796375) (lf 13422461000) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900403601361141784) (lf 1103486373719425066) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162431) (lf 7231844337501482516506) (lf 3162431) (lf 3162431))) (node (node (lf 53330676293661) (lf 8855446047466539712540) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 1917012) (lf 14161584323) (lf 14161584323)) (node (lf 195719848296484) (lf 6493884492663606050824) (lf 195719848296484) (lf 195719848296484)) (node (lf 83571944095768) (lf 7453340379872779288612) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 94568470151309) (lf 13690830859) (lf 94568470151309) (lf 94568470151309)) (node (lf 10994466657705893576714) (lf 1035926877187506228) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1053962173263995074) (lf 9127657480) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1153054011731607728) (lf 7305604284502109274124) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 86321931657363) (lf 810731501447970840) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 1080989267377651812) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579145) (lf 130852219371546) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227925) (lf 7674728321559367811092) (lf 3227925) (lf 3227925))) (node (node (lf 981886983818403986) (lf 131951596797976) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2039961) (lf 136352864600136) (lf 2039961) (lf 2039961)) (node (lf 15101304989) (lf 11812012080) (lf 15101304989) (lf 15101304989)) (node (lf 3440973) (lf 909811793030365210) (lf 3440973) (lf 3440973))) (node (node (lf 123708011454621) (lf 131951865233436) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 1117024663613931632) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 7453160220494521352200) (lf 131407143526567) (lf 131407143526567)) (node (lf 119857236639755) (lf 7674638261661448142890) (lf 119857236639755) (lf 119857236639755))))) (node (node (node (node (lf 1597587) (lf 819754097288069172) (lf 1071953475720118320) (lf 1597587)) (node (lf 15235080355) (lf 1008900880974118956) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 126459138850916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 7674584199774221926408) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695919) (lf 128657893621771) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 126455917625396) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 134699570364428) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781943) (lf 7305676342096147333132) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1053947876122034200) (lf 12282159251) (lf 12282159251)) (node (lf 12550856883) (lf 8412724209487914467392) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 1103475378200330276) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309861) (lf 7674584207470803320854) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489084556) (lf 128655343976476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911309487) (lf 8855473095452583051340) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457250336) (lf 1103492972668338246) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506533) (lf 7453340377673756033056) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122439) (lf 105565599039499) (lf 1071964470836396100) (lf 1122439)) (node (lf 15369412773) (lf 9150666019036560490540) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 16443015204) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090831) (lf 7305793433487435923464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715081) (lf 1917063) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 8855464076158700388406) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1103496267847827476) (lf 14027448519) (lf 14027448519)) (node (lf 17248952545) (lf 891789697939456012) (lf 17248952545) (lf 17248952545))) (node (node (lf 88520954929301) (lf 8855355973274968883224) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 918844280784126024) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830006422) (lf 1103489671985922086) (lf 135254830006422) (lf 135254830006422)) (node (lf 3244337) (lf 882787996242837526) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 1026906483659014172) (lf 14966595743) (lf 14966595743)) (node (lf 17248559295) (lf 15033172052) (lf 17248559295) (lf 17248559295)) (node (lf 15369789635) (lf 1103512764549021776) (lf 15369789635) (lf 15369789635)) (node (lf 3473785) (lf 7231889378995314442276) (lf 3473785) (lf 3473785)))) (node (node (node (lf 221195) (lf 1035937874518523976) (lf 1071967769371279434) (lf 221195)) (node (lf 11879637157) (lf 8486403092794760036404) (lf 11879637157) (lf 11879637157)) (node (lf 12175202411205714526218) (lf 1103473177297993736) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 9150287705672744402968) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 126456320278612) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 134700241453078) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 6125039689778361270292) (lf 3293449) (lf 3293449))) (node (node (lf 102815008792731) (lf 123155503644696) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282405017) (lf 123158724870216) (lf 12282405017) (lf 12282405017)) (node (lf 122610245066907) (lf 11409227818) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440961) (lf 6272631660065350516762) (lf 3440961) (lf 3440961))) (node (node (lf 87046201075363972919820304) (lf 1053967667600064540) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235342531) (lf 128657894621280) (lf 15235342531) (lf 15235342531)) (node (lf 134155788370084) (lf 5903624711100845686792) (lf 134155788370084) (lf 134155788370084)) (node (lf 1035911486239457304) (lf 909817290588504100) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 112161730035853) (lf 125351037141003) (lf 112161730035853) (lf 112161730035853)) (node (lf 102815948431523) (lf 12080283700) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 1103466580496564236) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 7231844329804901122060) (lf 2007251) (lf 2007251))) (node (node (lf 85772108734610) (lf 8855247886883911794712) (lf 85772108734610) (lf 85772108734610)) (node (lf 132504104607919) (lf 131957100331120) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579089) (lf 96767761055776) (lf 132505178579089) (lf 132505178579089)) (node (lf 3277079) (lf 7674755343157132083220) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 7527046286976412385308) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1080976068271833164) (lf 105015911211163) (lf 105015911211163)) (node (lf 192420910841886) (lf 1103490773108179006) (lf 192420910841886) (lf 192420910841886)) (node (lf 3342673) (lf 1071941381092212762) (lf 3342673) (lf 3342673))) (node (node (lf 7084274890716363292816) (lf 9150395803058917769260) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1026932878649893058) (lf 1053967672163467360) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143297191) (lf 5903651732698609958920) (lf 131407143297191) (lf 131407143297191)) (node (lf 1080949679992307723) (lf 882798991359115306) (lf 1080949679992307723) (lf 1080949679992307723)))))))
set_option maxRecDepth 524288 in
private def p33159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2a366c7ad0e31005636680148d931b2400a5123815600dc8915197806e069c0568133004e05f4891477380761dca885c0d30072442a0abc1a702ad42160619084a147031c85145df8d26177a19dc695067541ce021907284bb010c12e441f808a107a091c0410245016e01f805a8bc71a4c2f145e18d2617828a7c143229d465634b86aea0d7010c835519385c244da8a4c13903b9450e02081bb028e048a891d14900951c960dd8041027e1c920abc05f01a205f40ab511b8b92008a39bc7b30e6d1f1e05691228e7b1afc33c4731858202c41d882ec8e1f01840d8870f02ad1cae39582788e5b1cf439646f9836202b401b82c122861be43e286d7006e018488d87910e621f1c13c470f8e1e09e28c8c58f0e5f14542b5470f8e5e1c3a8c7c0c70a191d663c887588e4f06cc393470b8f8a1c2a8c6c05d01520a7c0178068a317007c2015189808606ec1a88122a30f06ec05051858042100a08ac11501c9460e08c853ca303106429e46f185b61952126c03b0499022e378808aa2ff113429b517d819212fc050517b898202828bcc2fb014145de17e80a0a2e70ec40ed50fb8ece1b5a3e3c00700951dce16290fa8ed31da43e387728ed70b3c05046ef86160282375c08b0dd61bbc3e287b50dae1dac8b98408a2eb010c16880a0a2e700240275171867e1c9a8b7c02500d945b601b842f08151df63be84e4a2d713fc050516981161bac3e286d7009d459e01b812d02194596375808aa2c70c3c1e550fda1fa09328adc03722b5458636d873ea2bf125c03c515d825a02ac029c03700a5456e014804aa2b304b405582bf0e4d455e1d882f0a20f165c2734727806e446c3c88727049600440039106a23700dc36f87012235455601b812d0221454e16a8654a2a3085415a514f81aa44c23b7c75b0edd1bb6376808aa13b022c273909d0dd5453616a866ea29726441dc5149a25a076a8a3c037014a01a402691458db61b9a8a1c0d3021509de03082768e5f1eb439746e98e621e443744a7981760abc03b49918f761d7a47ed14111fa29e40758990a283450407480ed138545064a580f111b51b5636a8786a27f144c2ce47bb8f7a1eea379c6f301151e063e48780a177049c197472b8e5642ec176513d8c222bd289dc1c3075944e6308907aa21f02e488746f58dea1f1c36c51378986028289ac4cf0b1d44ce05b8076a26301040e3834d024544be3e2872a8e471ed4391512d8e2e1b6e3da86daa24700ec89146cb80721b2a895c361075944a604e83aca24f0cb437ed0ed0d4d1b2e04586ef0d961bf408951258e5a1cf41775123804e012a372c7c70dc943d687a82eea22302f403b47218f8e1cb2367c0a9053e0bba363c7210e4e1b1c36786d70eda4442890c6ef01154446888804ea23f1ed43b5511d8cba25da88dc04b000a042a88cc06905da445e372873d8f8e1cf288ac4bd0141444e3da86fc8e871b3c3a151118012102a887c19500ed44363e286f88f63012c04587b10dad440e8818720a21706bc08551098f8a1c82386c7c70e191d9e3e287668e4b035409146ff8dfe1eb439251078216012c882c6f922071f1436b5101889e14da87fc6cf0e4d43f6393808b0d9e1bca87dc211049543e606e8178a1ef0bb487ac08b0e761ec63e286ea8da702441d643a78da61ec21d2c3a701360e92879c21d043e1a3a867c579219d1b5636a87c0a1e307542ce50ef80e21292876c7b90e8f1f243a346d18f761b443af83b2a1d70b8c1d946af8d221ae435750e98432008a873c7970daa1d841da47cb83b20ed23a8c7cb0ea143960eb83b48e931d241da86d10ebd438e02c8458a1c315c435b47838f7a1e0a383c6d50e0d437e34886aea1bb07dc2dc50db870a0e1c192828ea1b31c4c86bc7bd0e91435618982ff0141173600e801f0b99434e2bc807103ea067a868c22305b60a3a867c1f300e2067a866c67d2101432e16c828ca1930b5c14750c78ae211a424e50c58d4a166c289c7bb0f7a1e52284c5090126144a2eec6930bb9430e00f83fca183085c10a8388a17f0e141c4821521330b641474ba187b642625cfc4c507b611e25c9cb93173e183c30d8ba0973f2eac3088b9e97272e645cb861517253ea67d48fab085a3ec27d4c44308623ea285ed0bd1ca610b472550bda17239542188e488003001c00082bf049a0bbc39090bb8f8a1cea3abc7c50ead42e6221842b1c9d42de022869d083d052e01f80bf0296016a85ac7ad0dfd42ce04c80228433085c10c868e8a731a7429c8045098a107a858c4c708f142be34c86aea15b19bc33c82d52157133c05050a98aea1282853c6830d1214ea3c6c7c50f1942962ba84a48413023404a8204840708240478202a147169c850c4c10a21427e0628314a13b1f143be509b85aa194a84cc4c508e114fe29f86850a71425e2d685ab0d6d42562d285a30d6d424e34a823f0bc5424629d85390d3a423a844c3d52111423e25f804508960f4c20f5085897e4212846c4c10b1d422e01f80c308a2016a844c48d210f12f42385085889e144211cc2390045420e2a986a8a10315e435b507f85b60a4283ec21b051941ee35390798baa41de3dc879b8f921e6a83ac5750d6d41ce2ff906aa0e3036c071819c89df13bc28180a0a0df038c0b9506d85d61992835c21b05ae0972834c2eb0541136626c84df171d) (ReplayFast.packedGroup 6 0x58c19d92b504624b5422c52d7837a0e9496b809f07554b5e96281bd25760e240c681630676450c118853f25ab104401152c580824b12969c1bd22dd4b468358272a59f184c83d4e6188fe11f473052cd8cc60e9c3df52cb86320e92964c1bd258f1cb410352b584de0cec95a52c5808a14fa7a4cf471e9217a479152c3895610bc87d840ca583197490452bf8bfe097295ed14500d147be052802523ce169c285817b23dd4aee16c80a0a57302b402552b7a366014237ac43f0a3e013437a80f4a56b0de4396c6990d76437a13bc2bd05da1cb413b52b3857a083c14c8276a56312e42f3840aa55f19741785297898a4a5a956c1c306fe0b641d150cb86fe432a92cd2590b354aae1d4837d23c94aa605d807aa54f435c3af52a587320c7c1c152a38af201d40d152a18f36175235ec6bd0d6d4a7e06b8170a53b1c443c9529b85b20eaa94cc0bd0a1d4a5e1ed841ea52b1ae435b5293817a01ea948c493251f0f541fe528d8e9e0cb2945c46924194a263cd85d289130fc4244528784820cea942c57100ea4a0e0b381a0a5031a842a0527f8d820c3c338527d8d8616ba93dc0c50b5e06fc85652798d7e1ada93bc6bf0a0216e293ac6890bba0f5c1fe527385060e22938c5bd0c5d49be2b884690ac949ae2b9926aa4db1a8408d853aa4d7059c2b352698a261aa2933c5c10045499602c845aa4c71e1c3e086a8a4c30b641d4525f8f721aa292ec6930d6d496e36086b6a4b31e4c92bc7810a4549560ec85a0a4a70f9c2e952518b8216fc011524f8a8a148c29080e707ce068c25281cf09a21682926c167249714542b346ef85f21bba924c6a9248f26441da524583ea079c050524385d60a8a920c0f1031148fe1c683b4a47b19f4318523b850618c291cc5bd0bbd48de1418382a46b0b6c919c215051d48c6031805d090d48be9148712890f136c243522d80be0174915c1d7030d48a63dd86a8a2771304890c50701411db616c837f2275003601d876d223e43fc890800d0499489e03184b50ee1489605c80a0a44715c42b5447588ea11e41ea90a4a3cf031c8f34ead815e02940568eaca4430f4421a921f881643ee87d804ea2f706fc063917aa43b00ac0568441009d486e2e1862ea43315dc0d152178b1614542b2506f838203740b8455f8abe41ba2dbc093012246f42e186508b6316dc35985b0a42b050c09152138d1e086401185bf048548461d881ab2245483e0d9833f0215483628a856f0b021592905c0d7037206340b8417582e205d40718564a4130a641079124a3ab06f4103511b8052013a82cc65323aa1942822c5cb2235410682284ad096e4102822d05909564112903c5f50bf61a3a902c1c7069a0eaa901c6950d6d0f761ef83dd0d1d480624c819700f11bfe19f80cf0ee61bfc08551ffa3120ff28fec4bf083d47ee0dd81fea20708348ad9103049547e602081c7014146c62d38206858b0b148d851f78efe139a8fac0d50672050c07e51f38392048a8f8c5bd0bb9461e0209186a3df11ec03551ed8cda1ada8f5c0a5004a012a8f4d0970a15479e2d3820483630b1c385912f0362004413c41b1836205628f2c3a907560c7c1c451e3873a02828f0c1cb2155477e32986510b8618d28eec63f0141464e0e380412325476e8c48400a3b3133c8de50ab85c242aa8ebc5bd0c691bde37b86e6a3ab170c30451d3a25a077282dd05f0976416a8e8cebd0bd63b22374c29b0dd1473e19687470eba0eca8e6c4bf0a15472e36b870b02ad472636b87c6a38f02f40cc849900f147161df86b6a3870f4c1fe477d8ee21df28e0c01d048546fe1188022a37b0b8432951bb88f613928dcc6350b7a172c12151b1842246c28dbc04f22061dca8dac4cd07a6107a8d9c6d7236344bc13c51af8d2a1a441bc51ada12e081a8d5c1c701aa048a8d4c1af01a604328d3c5010cf1455e27b8678a24b0af48928276834f034c0d391570dc5469636d804aa347069c0be80272245468605e849700f5467e1e98400a33b012c36b910d0f791ba603486e904ed1cae0308299041e1caa8cdc0c7040146662ba8204a3130f641eb868ea2fb012c882910aa2df0b841d5516d87120e92387c1810e1d459e054802f053e43f28b2c0c70a154566096910aa2af1c2c0ac51478d420d62387c0d10e1d446606981128e570af439550fd80ba4462363c03b21f900f601e86c68a7314e429d470f858e1c3a883c4ad220d42e61609156a15f12ec2bf47c980ba451a3e2c04522f91ef60d491668f6b06a48ac47b3895645b23d6c05d22dd1eae22290b8809f00dc027404b806e012a028c03700a1013601b804c849700ec125406d80ba01b20acc05f02b1056e02f815a881700f4205406980ba01a2204c03d0811103e01e840e881b00f420641138072044a086c0390219043e01c810e822300e4088410b8072042a22fc06308bd01ae02e806a8f53136c242427980c209e23d3c691215d1e8e0a391888ea71ef43a947758f921dd2399c7c90e651c463e487108d931ed436447998f6a1e9a38ec7b50e391bde3da86f68ee31f148b247658f8a1dc23b1c7650ec51d3e3b2874e8e131d9438447978f321e5a3c3c7990f0d1dee3cc877a8e2b1e6438a479d8f661e8a3bcc7b30ef11e463d9879c8eb71d6c3d5477f8eb61dfa3c7c7910f511c7e3c8871e8f171eb43c747198f5a)) (q (ReplayFast.packedGroup 6 0x4ebe9cc8d94a75b10cc21a842f20c14eae72780451976182c72793ab20ca01142d193ad1b461ada9d6ce4f0892182c9d585a320ca01146d386b6a75701149d65065808a41949d585a5275b41342249052a757011465d5065885e10d421990650b4a41828b8c1b322e14e7619e83aa9c9f011401f939d217a393c022803f275342f472b8045007e42f42158e54a74f006c2ba83fca747393c2128e46a73b011401f939d27464e969c88e4aa7474e74022803f273e38fc21e8e4ea73f00fc9cf53a198e210c4634539f884a10c4723539d8c164b14210939921294dc6021803f26e11bf637e832ea7370a6c14f8e16a733006c3498400a72f005c34a8100a72b059c9b153919c8a109c72b488391061aaa9c5c441209d49663df86a48c17182c45250c58e8e0cba65dccbb088a111c8274cbba092112482548838f721e0429447698daa1a92305c8830b221da4022803f0c16392a441c59126ee32ea305d37719761da4635842101320234021803f1ca6388c862850b084e17ac23d8e45091a39443059259110543163b4938aa0bb16ec2ef4f598d121a0c29e4e818d2a4202459d2270dad1f7e16491708ed331ac9bb876911663a0465d87de9d03108404c808d085210cc81e90610a1611ec246860b20b922ce22484350fbf0114826869d26e91da63b48c6b0842026404a808d008a22cc740844908821f7c6d1903120923eac288850b029a081c24a925a8fbf02ac220844908424ddc04c808d008a01047a19031209204b4285847b092e3afc012804b0db21b94035817b1eb21f8c30c87de9eb3005c1b681029d034ddc9c88cbb8a9e150c44448b3885210d4219903d08664ddc21084350132023463590610a1612542888dc500863fc445985ed20ce199c35b48b3a18a22ca3b4ccbb086a10cc783460b87a212c42f28769081d181e30586830c0d32ee0228cba8f6300943d840f5830603d273bce771eb206047404e77830605f473b5393a67a1aaa9c6c4690c5d31ae6358447088a4e349c8c045209d31ae022938d007e31aa9c7c07509494e36217842d08564e2e01f8e56a71344fc35547698ed2117a9c3c3d108bd4e1604a8017210205ca6e8c7b91b9f1d1c19646f78dee37440c08dfe8def060c0be8dce81eb01ac37b80f4a43f004c003921ea70703b42945377808a01049bb853ea703011401f8458a51b4a342ea537f808a00fc72c85ed1c954df68b082eea6eb026404a804500824dd42c7537b9e4238840968f88a6f3010c020803f1c463c940968f8aa6ef026404a80450082163c34c93758a2a14f29b9c57302ce06729b7c0ed26dd4dc617182729f470cfc7d1536f865e435c3ca47e98d6e15e41fe47d18fd21f429b6c5730d6d4dae022804326d316ec30453678c5618b4301424d857e003201ec03d04994d96344868d04494d8e18f8384a6c30df40bc81710ae6068a9afc20d059609329aec0b700b54d6e859841ea6b3133420f53578c8e170c3015355892644661ea847082b303440c081588dd30af437441af835e44629a9c0b9031e01da9a8c51707c61a3a9a7c08d269b0f54011534b8ac22e829a4c45907fd4a7e0c8929ea68f15c42309216a68b076492386aaa68716bc96284eea683067c90c80d702f14cfe264862707c611ca414d2450b691fce3f9882911ae03b44df482981d203c44a347f391f226340758a748fa31f343eb80f10fa11fa641487e901da1fca414c0eb01d220a299ed2890f714cee350868ea6731b0c35b45258a4a4cde3c493358e9e0cc2999c6a10a7516d62bb85b4a6630fac30f85d2a65f4cbc3c885d4a1db43b4198532f8e960cc2996c1bd25754cae30e932987da4a22993c46909454c962dd85dca51f4a3c2ee53238d4214da990c6b308c6128298fc07505694c761fb8022a6370b8c3315319844e1752946d28d0f414c5e3a38330a62b1064304531381ce148a988c22906614c3e27a85b8a61b0fc42e9530b8f0e1482984c57909414c1e1f88520a60b0c3c33c530380b24c0620c8456a5ff18f433852fd8a9a4bee07692f6a5f303c497bc32f0e9e4bd63e186a8a5e703a419751818d3a4602978c29d05323a9a743ce8705363f22977c52325db0cbc3a78788a44312c491052eba4c6148a974c6d50a4541e683c86a4a5cf060474242218442088c34752e58d1e088c1c452e38192143a970c47308f215c492552df80c612cc3b852dd815202c46e852db815a02bc7e741118262044296cc0bb055601ea969c0c5037a0282967c0c5259706fc05052c9859e0aa495ac215051919de96481bd040e07fc96992b50aee06f41d28677249a0de4965838d039e0eac04b82dd05a60b641c4818d02c60cec1138231047e008c96792d90d7e19c296ccbfb25b22fba5b4c61f0c362da296ccb630d4e1ee43e1879b0ec617541da8b3096c7185430c861116c54b3e34e85c50c0919de1bc92cb0d2a06f41d2838d039e16042d385a90756025c16982d90cee0e240c681630676450c1138231047e008c28b92d50a7a1a7496752d78aaa252a2ecc61b0bb241de83b86a6a59f4b3c96d8b7725b21534494892f25ae24aa96dcbfb0a924b6635487c30ec60ed458e52cfa5b22f745e892cf17914b665aa8b4f16a62d3496bc61520f54b5628b852f07be1a3a95ad2c906f24b2c0de81ff040e0e9496b85a70756025c16c8389031a) (ReplayFast.packedGroup 6 0x163a44cc0dd226121f62e484670c5d21e62bb92789077009c95c481f87c6008a3fcc0d5069248523f5c69d0c051fa60e383aa8c9b084c12e464b8c96027c32647d985060ac23eac2c1016a197c84e47d18c2203d699e86a68063010407a80310fa210cc21a8f4e8fa3010401f8dfb086237f23e6c57903451e4e0c780788dc71e043c985a08c171b5435444ab8f02148222fc6e30eca117a1b5c63d0c0d091e2b0817283f719fc33d8540821f060c0be8e7c806303d40188433086a371a018c0f500624e2a01ac045008214fc2c088988063182c01880f5006a1f449bb887d0a86152445140358256039c2108045008200fc0a9853f021e16942c0939f00364e643fc8035270a0ff2087c7d926ee153c3f1403581ce00fc37b819b0f9900c630580cf01ea039c2108041007e07ec0878e1302a606a401a84ab0962394c0868e510df639343eb86e51c8a0fa401887d510f212446ed403583f600fc30580e70082043c0a98e1318e2010c71180f50842026404680351c9e395c2138e451c9a1fe47288ddb07a2091c0c1847b0f9a4864285410f81ea4e2c01f8c710086388c3058421013202343e88511021e1b041de8e3d11660cfc1b1836b03de20ec3f580f1103d043e2108099011a182c07a81fb0fa2142c23d8511008600fc71180cf012a08140bd87e91bb600b408786fb0e021b9487f806b015238e43358e5926fe09ac9af8e20821f00fc0218e23012e0254907810f273a38f2684c7970ec11fa601f8c7108421fe49c841fb807e31c407a860b084202540468125024e384c3f48e450846394c0fd87d1040d07ee1e481fb1167026404a808d0a16420410047e9807e182c0938e13024a31c42108095011a006c4598201040e0f243f44c6b8d0a1a341ac48b388424e9c01f860b024e384c01f8c7127861ada364c79124b1091e016805d019e06a443c80a70dce1b8c88986c90ee2091c08547f98132023424b850b0a1a1afc9d386b68f8f12c49c34209835206d6067810c81eb03d410480450ff206d48098449202906d62108d09273203d43058209036a01142108099011a22cc8f48cba836b37d40678129015a108404c8095011a011402180351976383c7268c6b08923fb482382bf0f8e1b5c36c910d0dca483c81183bd23de06d48294c6b825202b404c8095011a011402180351fd631ac82182bf0f8e0ef436b86d90dca47bc0da904c9c9b006c24683fc9c1f3b042248ebe836b06d496f4df5808a01047a184491e8d3426104804520c9336617583b88fa3169c96241fb83f607dc1b487d098d702b4022804300823d0c7f59021057e45c23fcc7f9008a108400d8c6b07fa4192635c3c518d601142108cbb0132023484b91ed0a2131ae04a808d0af24662459ccbb092e41923fcc421008a4e646fa47df8882363a3dec1b30fbd03d607a80451a1103d663580f50412182c02080451e82033c09980ab004e467238bc5710941069e0d480ab23a503d607a81a9008201140d68f4519b2082430590950082011409980ab004e108404c808d0a1611ec7a384411e7a012c24b86d91cde1b9443c40f58412182c09980ab004e108404c8095011a011400b87170a16144423d87bd116603d43fc85790ae212540b98e77034e110470786e710f23b02707c1330156009c8d241a7808a010475b8f3d1ede069c43c47f988f604cc0558027008a00d435b91ed0cce1fe4220804b0dae1b6437288791d523b0c75b82bf091a489c75e47f98266009c760901510f245143e340f581ce108402280410d261ad49cc8cd91b1e325c0d180cf030603d41f687f89167026404684210a22142c0228497092212644598df59b1e11046d348b3826602ac0138045006a1adc8f686671bea0b2c7078441205a22cc0254e0f859604cc0558045006a411c80a922723911ef604c808d0842142c10480450c16010c3de8e91092e3f9c2208fec8f7b010402280431e46033c04c808d0a1611ec01388790dce444c3de4df5a06a110482a47178412182c09980ab004e37d48d287169beb1644104860b026602ac0ee860b041237d40c18045192e380e84a92c49beb05f40bd8095011a005c03c8497092237d490681729beb01147b7843f1ee50826022803f0c16082472548798306029c0354209807e01142108095011a006c43c85430a3e152471f83fd1c9a37d41048575040a08041ba88a29beb00fc02280411bea04ac0738095002e054c70787d91c0614fc2c08172841300fc0228c690d6e0f2410493c38b524b12726c42110f2006c022803f0a3e38fc1fe85490a8615e49e18e4d01ce068a726c03f008a31a435b93af008a00fc72685a926ee228a9e1c42100360ff4022803f092e1eac7244879a78621e2707c03f008a01046fa812b01ce383c0a9817d0f994f0e02280410a7e16049bb887d90fa153c44453c1808a010c9dfc69d0c11474e09691d3009501b614f806c8cef0ef433b53bda76e177a9ddc3c70d6d4ee6106824aa76f01140208689276b1a0c2a053b38d1a4ec634385408dab1b54290460b8c164ebe2be92c4a75710c421e8e3ea75310bc781538b808a00fc9d693a8a0cb419481884492065419621f938aa07710a421a84332079393e022803f217a395a305c4210c16393c9d5842f085210cc83293a72076168c81b50659c9e4eac3058421085210cc9d790650d6d))) (q (q (ReplayFast.packedGroup 6 0x8ae38e822aa0ab159c5d3c67f0d6d15662ac8bd693cf2a8c0788c2317520fc49ed93111479156615493e7186e15641549055174e50c486c89b713be0fc43e8944113cd50a607392ea8ab30aa42ac8c3727cf1ae49f3847300424b0e14782cf25854f9e35c8feb897a301e264866e8ab30aa4a189055174e3fac351817b020640b455180f1285e301c2b785590ab628b4a1a853717fe08a40338687217e396a603d4312496158c29b867b0d3a1adc35f8b8b17fe50dc6035055803a007c82a4feba73a2a8a5d3d3f308e64fc485947a1a66a1e8245fc305056122f62a292ea85f3184435242a9855222fca1688bd05f22e9ca188feaa76309643044feba6464ec429b83ab1fd50be604882f9264f01e415a48bd8d820c2445e4ba78d1a158c1c44b6f860a50a245ec2b50cf202f403c46e38f0e14a2154d44704fe22fc37182a917ad1b8e35c94548553511c349944f04fe22fca168aa327ce2e9c4f880f10dc60aa445e9451166922f615489f101e2303c0eb943d103f0b8c9e846e38d26513c60788bd0d661b04a248b35103e075c9938b6f07d2135c3718528a7cf22fca2393e704fe5156154830528794f9e45f9447154650b49f389f2903f4c7440f85dca8a7089c19653e78d661b04349944f2496055459b80f127ce3042a28c309287950ae4c282b8855350ac82e801f0552512c239542b8b7617741ea942aa89f1afca26c56f0d6d512e25e84c90ce9512628e816f0acd511e5eb88bf285a27cc61188bf15462ea4a22c3f12875510e25e8472a88314549fc543f8c221a9aa1ec6790ce212f4378543b81e250e619793dba7b61d32a1bc3f10fa150d65d38545171550be354942f0f7150ce1bd868ea8630f6c2628472a85f1e04291852101e2277c1f889b6a85b15cc0b38567206a14741f0827f285742cc2395429847a0ac2a13c3d5270d4ec6a1381c3038e4ec41c4542787060e1c34381c10a81508e1c181c302e522fe45f8571206a05b4a118563284e0104022809728520e0c94083aaa85315c481a80450082158c9d85427917e11842b8903502da05bc23286ef056250961178022a8471b0418482b5092219e2a10c1d703a62552a0fd0ed0d5150760b181a0a83711e425e84a4a5cf4b9c4d15419813a0eaa46dc1d711b5505e0188868a73300c49cc486580622192a0ac01f0201504e1fd919ca823493c353540f89f20282a06c6910d761adaa05c6890c05502628b8022a297452c354540789f61afc2d75405860a0ae2a01c3e709a24672a00c1e301414ffe12c8606a7fb07b408053fb87c611e2927c5790f721f043c08797249d4fe634e8536a7ef149c9fac7870f3d4fce1f183d50bb94fc611182150bbd4fbe28c802296b715142a48b5aa7db1a243418536a7d7070406e8172a7d3031c28853e78a8a48bc96953e58c36198a9f1c7b90d4d4f8607889e6a7bf03c49eec1d703154f6e3c38526a66f4cdc29153d981e203b447048bf917e2fd29e9c0f127a54f5e011832716d7146434747ab96d61eaa9eac519023e4a029e9c1d727a30cbc95383b8a79f02d43be499193221a9a94ac69125294f362a28528a797078c08053c981da24429e3c019012e0a529e2c30705711af634886bca787026c10345138a261aaa45fc571117e492a9d6c2150bc14e9e18082b8a73f30dc60889f3273b151497c5399808a00fc43488af272313dc1fd8454917f2c0c23288bf04fe05bc011538f837202829c5c61917f94e1e11e85e0a70b00c44115345847a178a9a0c5430a8a2d92993c5430a8a2dba978c23d0bbd4bb63dc86a4a5cf075448d52dd85b619ca292c0f10a491fbe01887ee90c300c443048578062215a969c1d703094b0e16d8670a57f01640a952b984360b5c14a52afa16e14fa92cc0d7020549360789227a5da14a290ac3030571164e90a85930b32345290fc2db0ca1485668885971b8548062a1854514c147be2a28547120147a62bb9340a3cf154c9a250fd815243f2374c0a90dd13a1e9788e86a3a702d4957514981564522832c0af25851bfe0d986fe80db00bc036503ba07641928e4c571264d2da63088b68a34f0b4c96951a58d7e469a8d1c1332345441e0599106a17302c485c47c9804a1f22826c5732099228e0e288a2848f0714123519d8af24e3a8ccc0ad25b945c630785d4a2630b7c95f50ff839645ba86cc573249943460df91e6a19302e490047ad814a1eb285ec3190705157e0e2855ea15718a4868507d85ae41f2816d02d00f542761388672a0ab0a3c04f8472a0a717b401e504d82ce15a2823c167206b159c3468388a05b0244049828f004211ca811c4cf20430b6c0505015a1b20cba7f6c4db0b353fae34383829fcf08a41524f738c2a1a9a7b7c7bb0d4d16d60fb85b49ebb018402e82291e8f0a947a2c73521ae0cb27a0c5810b5d3cf634586089e4702b401e4eb78266009c9084ea986320e1273bc0bd00f939be26482db0c56193a01ed21f0079396626781cb0b1d233e46888cf0a92237a087c10f25ce3d7265dc61d0c2e188460e4b6b96d642f23d5cb6b1caa1eac72b4b6ba75a32ea5b1c60f0c3a186c5b54b6196ca2d8c5b048b3804a22ca728c03f016e42aa4c2c0b700f125fe4bf898507e22602727c5c70045393636086749c1f0e241d64df584364322459c0a5257a012a071c0e30ac605e2451c4c70ac2) (ReplayFast.packedGroup 6 0x50a418c8aa2a27f073c89f550d80f6067aa85c69d0d1e393e2e28e4ea85350a460854cd8b8e5332a84c1670709433e8678bf4aa0f13dca35550582ce43642c6929aaa071a7c12c85c508261822a14cbf5219e50a45fa550187560b8416e8606a85304fc5eb8545285228f41ae9455154550a60b383850ae604fc94d81bd2852067209fc13f186d433e0b38389217e42646fa81670712088c0108385073a15cc86c85150b1615aca5790cf08e553fe20c8452a9fb1b0484054fb9bea09caa7cc05908ad4ba697486aaa9ef02d432e82c321e953d618885050ce52d161f883ed16892d061f883ed168153ae10394eaa9e703b4197413f86e604faa78c327213104fe09f8bf4a9af0baca5f537787ce175a09fc69102ce15cc9bb869921b214542c6856b25ca50c418c831f064e535ca5e8091020201ec0cf813f0a794dde0b386910d321454911937708ca527c972d2e521314a9e3e592a7065d53be18a8272a9db0074080540f89d2503a9dbc01d276d53ae080819ca9ab03b491351c5a52645ec0cf4a7394e62a8c5fa831902ce3aa41c482d921321a4c8e290d929aa52341d554e989b649528e2c5732389539e2a88b54a9cb027428554e3818e081ca70c09d0a1d537e28b841107c95376047929aa943145c34753b7820252f2539c32b14e62fd42b9816726ee52849db54dba63a1772a6cc2610c114a6e1c4929b0709534e1758662a80f0ba4172808aa76f4edca0394d294e729cc61b54d78756436aa6ac5150d42523aa65c4c708e529cea6581670ae629cc6088bd70a8a4bac07394bca9a74a3c93a856aa997532c54254bb8b76530aa03d4bb280e0c94193931ca9a31a7498a54cba9962fcaa67c41908b153361298608a9972f7c5d8854529934bd4354874f0f720cb43c094c7844e14841f385e2a98b16ec2f054c388321faaa60c69f262952fe0ec83b8a97b06740d080b900f552ee9db90bf0bbd52e65c883e916bd52869db85dd0bbe0fe486094a0a96f0fe42f04b5d96ba2572934c5450a921534493520187f61772539ca7324024edca4585dd07f20efc93454ab8a8a15245af4b5d8a8e152c5ae53bd977e153c5ab5213977e154c4a84aad9576150c55646d58daa1aaa900c16717e929ce90983f914e649a49db85df217e1a3434383f924014ede34585c1213149a61c28387064a52aa900c6930d1e0deca4f8095012e4792539d21307f60fe40b3815f02c629cc9008233294200c442c5201a77a4532539c58f013249a48594a5d94ba2984547854314f9297652e92010a9e296a52eca5d0a9229ca4aec95d1262150c4a75213a80e15e40b3815f2426163c45184c10939484e0b186930bba178c344868b0d064edc90954b58982118424e54b380621f4aa58d49f070552be00c8225050a0282a55d4ab294149a6119914c8e4f0b2419f8129015a1c9a2cdd2690b3552b6304860304ae1942a55c097051d52a613583caa94f526c1c294a5837a0672a51d49f07095286a4f802302c64262a4fc325064e008aa4ec3b11f5d526e0ce81a10172081aa0dd41b0945526617583b2a92f0c94a4ac2cf051d524e1c190ab0d1d52461ea8472a91f1a4c19285c10d1d4d6e2e085bb26b5501e2ee94070bc5523604d81cb21b5522e3499080a8f309d4a3c54898e6a1d7c1d983b9071a073c1c181a304ea019415147498e920cb2a43c3f117515216078832ea90703c40eb82eb27a152060338c86a8ff075c2ce547d8b821772a3dc0bb00ed42661c49099070951e61c68386a8ef110c21e8431205d51d63458382a8e744fc354522b80ce48aaa38c5c10466177a533c69d0d1d27f6533806713f951be18f839f070551b626486728d371a4418f869b0d1d4eb69d6828ea8d71b0498254698da21a9aa33c3ab07055106339860704ce1162a05d40b0a6d4c2e17194408f3f4c2c3cf546587c214da877c57921dd2d0e1f883ed1685518e0768522a75b17049d654618a860fb4290545f87e24a22154c2a917e951761478382a8b702e403b543d81d6240a9cfc67b0cfa180a9c8c57528791b8e371879ea4cf075c50f523f839e48fa8a9c3110cf1453693385dea1d70e3487542a985522f5a40fd14d0cf115668a9867885530aa42ac881f273e4e444f9539f8ae2512423081671fd6159c344868d217e0e142f082d909260a3c0cf939f00324cb2a03c68b217d4e462ac8571280e4e4461b94358d721e9a9c8caa301e20aa42ac85712892207c0bd943507f613dc25285dd22661a2c9c8804528b54c8e28a9322a76316ec34f93b08ac7158c347545b8d260fec2ee85e30d121a0c9095459813607fa40fc81f21b227caa2ac2291ba3374435453fd8622028282ac16720a94e7e038819f27fa068240fc55905522a8c2b8939f103e515461b94578d221ada40fc571184628f41149457287a03c4a2b833301e24f6c1f68b711822455c0eb881ea8af1ae461b54558d821ae459a539f8ae2501c351817b273d5146032818aa88f0b6c7265441839e0ee2a1ec4fb0b5d50de346838aa2ef0c448bb542d8d3a106429b49e78a2a14da2accbd70ab23fac4f389f2a08f08a41964feb8ae6411a4f3caa313ce4fcc23984bd099250b461b8feb273a1afc608543596b64baa4f3c2a913cd50be1f893db066550b635c866e8f074e7451847778eee1e0c29353e7a73a301238ec5010cdd)) (q (ReplayFast.packedGroup 6 0x17742df868b0d1251c4a9d947d004603dcac685dd0af2057406e85bf0d061a2499295bf093a13b48fe95c0ab87008c07b81652b1957062c793ecab7f2e7c8588540ab7b0bf43228672ab7751f4a3883f9004603dc2bc95bb0a3a05949119291034156eea9d8bf4ab73539caa455adab4e2c1aa9dd47d255e51c42de85dd0bbe555c948848d08c656dca0b934d2a760284a0083112b5956de17e86410ce553f62bc869324b54abe957813ea73301c425052afa8fa16f42ee83f90d2653f42bc85cf2b6e4e642de94710d26563ca4f802302c6529c06a952f2a924a6c04e81cb255d56dea3e85bd0bba0fe4a3894172b53527c01180f702c61464ac6547d8d2651f411e95a90bc556d605b807aab5f15ccad7557d84a20892ab4c1b9040d52a638686d8a8fb55f42ee85bf295255a4a3e94172b2a2fd2ad9c5fd0d1d56c60fb9218ab5716ec12c91c32ae155f6a5495ab0bb64a3cabe8b02ab5f549c2b59217038a0282ad5c6932b53177c345868323fd55c634f8608a9531a4c43c813f0b7a4a3c2ef94a924ea17748d0863525b219e435990cf2b5152a63498879027e16f4947863524e20b6c31f85dd0bbe0ff400d90c3295256ac35b95710cce56bc08094bd070252841bc55afa802067c0af80a12b5b015406555ab8ae621e4ad4c22729562fecad3cdd1150d52a686186c1061e142c0f994a906e20e643b68101033556962e082370bbd568e95c959f0c09568606d81a0ab3f18f43228294a78702449e1559d837205e2acdc1a32b33067c06b8100ab2f0c8c0bc5595aaa2008aac9c1bd033556462e085deab1f008c0b194a287cb145c1f2558d822e0392ac5c179012a008aa50c6a1294156263228602ab0f06f494d4b798aa62de2ac2c5812495560e54f861914c5560631e863096d71a745b5557fa0fa5222abed557247155eea958672aaf3163c451946d83960e127fcc4ed28d93f46abc8ff91d5e0a747e85579aaf20a6414f8ea2aaf33a2c14d8fc4aaef539c99d542782ca509a99dc515267555d616782d50c6155ce2de905d0c7a4b2431855718b7a1a4c35b86692adf4a3c9385569aad248e2a72c08f29c955b610a8292aad7070406e8122aad316f49479556aacf070c0bc47d39dae1f4aab2c5df0bc616fc1fe4ed79bf63b8c6f2812d1dad558e2de86310c6a18fcab0d3f308e13c4618482b89bf7465c6fd81331e21465e09381291c253dc67d38e4520223be48cb8f70a08312cc820555f87c211c2aaed3752589556e1708654aab3132c20f55578b7a49c431a82152a8d0c5e18b933aaaab119424e5553a3fa4d6433955518ae614740b29551299615aaaa8c5732a4e159c239816521653cee0b085668a1719e428586709de73cec779554f8d3e539c34742d185a21812aa6c0270099552e149954724e155263508b6aaa8f18d4320828caa8b177c34585bf0b820cecaa1c0f90045550618d831d0045539e19094e6aa7f28545178543144554ae04880930ca9142e261850aa9cf0c8c0114b4ba9ce24942a98b4aa9cf15342a2892696bb54aca4d495d96ba2574a738bbcaa7b05942b545338a66054a9f8d3f1052954ee0ae80f703c6066aa9cc88d1192151445255358d421464191868ea95754d49ded4ab2779451e72c858f0392451aa9bc07526112ab65568ab6aa6b2ddc5ee8543182d54ce0f885b09e773cec0948e3caa630484940552f81b2036c347552d81260274103540183da5002a95c1bf033954a62bc84a2aa4f15cc2b255258b7a4bc2a91c0df0a79546e26b951aa84f14742b3536b8a9229fa81ac589024215021e0c5bd050618c41e0936b02ce15cc81a838705c2072c8f2536ba6d6509aa8dc3e90a8640da9b5c28300ea08f415b43c18b7a0a0c31886350992545c1e086872a36509c34982830b7a18d431884c92a2e0f04343931f08ce53f4a4f936b2135546ea8b869302ce15cc81a838724b647849b591d8a84f0a0c2de86350c621324a138470a3c70e6c8f1548b8aee4ce21e0c3890706057c0b3839b0142006c238948b07824c7aa8bc06f060e0ad2997c01b007e01142018456942308a499748f791ee155452d48e7942215242a688e6942328442aa88e8a5af545409f492da5ae15242a6892ca5af4b5c5a85515aa3a2fd2a44c69d0c0950a62088458a3e714f48f98536a2431b249984a9b8c22186c54d480b8062202a867c1670ad530be2bb940c97e7024404783aa976313cc8904a858c2630ba514c13f14521b0c2bb90cf0d021ada514cbf314520c64a8d8a84945328a4a148bb117e950a609f91c58d7e15dc9014bb1827e1afca8a91c4950b50a45424a29aa362fc4a8d8bf32a2e2ec4514813f0aee5222a90c22920f1545ea8d8b1aa9130bac35487b90f76545ca44551f87ce1f42368c6d10d51546ea8e813e94e70fc45394bf3827e546c5f9951d8b024362a8dc72d027d546651f822915494ede767829f1fc9471609f857702ce42641c2838905b200649db90d903e247142dc548d82be5232a8bc7812625545609f86bf02ce545400c9098aa2b15dc0b39055070a0e2486985830b0a4aeaa89c39f074204fc0b3909921a6006405084610b064132539c3ed168d13f627e84eb014104fe539813f184554462a98946827f04fc6085429a5ea1d3c1968229145104fe09f94292a1f15145eb5429827e50a4a2a8a3ca853) (q (ReplayFast.packedGroup 6 0x19ec358867f0aae13342088c3d0a7604644f58bbd18164ff433c4c0b8a0a02824f5c67b0cfe14ec08c80e70d6a1a444f5860f0142302c06380bd0a0a068c4fa4c0b80b2116c35886910142302cb229401018a19e44fa56458d6a1a440d180cb062227d2605c6930d621a4405d84030cf201c44fa49eb8cf619fc29d811901ce1ad434986b10d222f3c4f5851f01424d0ca0081a300e2302c2c980bd0806364261ec557099a016407386b10d2214c40a981bf28fa4b3ca00867901df03bc5dec6910d2a2ef43078bd901e22a925dec6910d2a2f3c0788a9c8aaf016433d867f0a6e1164260867f0cf6580432940ef93d6183c4fa40a380b2039c33e867b0d221a5433f93c10832533c29e84c302321c6407780a328fa26542778a8f03ae30f2077c6910d2a03bc2ab80f106e2295238cd4012c85155e1b889aa81df1a441b88b16814719fc33d84190a7a046402c94cf098619f49e081250842039c348947d2c8659144e3855701de1c6405084ef0dba028c5de804b03ae316ab22c0e70cfa4f0420c84c328fa590c078869113f1590e35a81a32c6a028293dc6b50d6249ea9e2d3c50cdd49ee28091a524f649dab20c67b0d6219fc049841509e242b429b563f85b60ac2b1ec5050cf158ee076897492db1a4434a896d01da2a72b1cc64528f958de3228670ab131ad433e867b0d6216cc89d85312b1158d605e80b708b158ce2c490acac631ad4358850303f216e2b17c69f06b158b62e18630a9270e042af9492ac5701bc15c455d87c2157423c562984420a3ab13c22920f5589613f8388ac47089c83d531584b24c52adcd5b900454f1626793c4a09b11a4826562184e601641bc546d838a51b2b0fc5152abd3e6e05780ab1f35459e1d882c122cd006601080192961587630d89dc8ac7158c1c4424785060e1c1c1868b01c2091c31a55818b865602b0dc4912525586631e921aab9f0b6ca3e50538d6a0672006c2bf0bd600327abc69d299a57e40114ee38972414a76dc0a5009d39fe16d82949ceb0fac2e94ce98b5e031c2d94c81990233a40c18c7e990306040be8c808f5f1ebc0c0817d1cfd1ebe73a81831ead05fe7338edb02fe3b8a3a0c7af0cc9077e0ef86cd0e8138e671c8139025a3cda71cce391be1388671081392b9d38e60978e389c4338840978dea80d30094034561784420a32b0ac1c306fe05d2b09c0c90a1958461648770ac1f023c04e850ca6bf12f4a48508d838a05c272dc74321711cae72f8e5b0e5639724e9c021003e0ca48c449a593a623640ec89a4983b06ec1034bfd83924232394d49b03760672363c0bf040d102e5fe8bc10a8a3072009c5e926be1ca43ad8622801b0034205800f00261b1ab06d60d164e248c0ea89acac1b58344ed81d312bd58360ec81d711c1582e2349222ac13159c2b584c707aa478ca515607815a4df4027560585be19328c2d1850485580e3dc80ed262d580629b853d03920284282805708b157fe17e831104ca02843218604abfb0164a6755fb847e4172afcc5c50836182283cc61b20f157de34485670ad60f8ca6555f586860d1c0d9810cabe715cc94a55f1898e11c2af7c68d2bdb1a1c29d4a1f943e23ac2a288e8945f288c517854711e1287e2a9854d143d57ae34f95e98b861812a25d44b0c7e18baaf3c3010fb157962378564abc70c3c360905d0cf219c42ef85e3098616f432a952b05be09cc1b8845100b5578628c853cabbf0c24aeec6c107954a6624892989c0b02b405a8e049e470afc79155db851209ec09f55d98372031c88a4197832e1ada1e7c18f037205c400b9224802b0f3c0198014abaf06440b95169806e45a2204c4b107a21022148c291051a088c31755d58b2a06b48a455d38376051c10046f5804e1bd290fc62b243d57462de8630ab9f04b479055cd815a013aae1c0450086181aa9cc5c3247544fe0b3884f8d1a0e122c7c6992a72570c9d7858e9003073c0a9458fa27e214c350913f114a1aa43e087970d0e51fc04c8095008a0104400884f0a7e54142c755cb8c5611caae4c22922e1571e2a9940483b702ac0ed912d009957160e79472a27f44fc1b887e4a8e71514a39513f914a570c962857d008200fc00b81250aa60404354913f1dad570e34c88c8824f04a40938e14ab831b041848670ab7701e415c5529a4760a0ca3a51d38586474a104c127041141062be9040a19f01d4a944e518ae6433a2dac6c30b6902a60e58e5080db02a403655858ade5612a13c573284d4d860e09360860f21e409f42f7860e0bdc05054fd84ae18127b7c5dd28e24c723d7cf6f0f5d51f60639136a48f491c353540581d24bda9e2c2d5259d15662ac866e96b72d6c5a8854f17714d6e03793c4a55f026c04e865082bb057411f85df06da0d74344868b0d0616fc19d80f926b647ca0aed47d02ba1f4e03a823d280905760ae869310f105760ae947d29fa4abc00b803f0082023404a8101040e215c432803124d21f4a957c15d28fa53f42bc9471255e4c942ee85bf2b763d64011811f06f14e9681d93a4ab774a5c8fe849ca55f0574a3e94fd28e20fe495785bb2b7556fe08f8f58ab771a0c344802306f256b608f853d2ab214ea957c15d255e51f4a7e83f90d2655dc1bc558d84c20d62957d4ab255e177c11395acaa770d3c347415da82e51c4add85dd0d121a2c2df95c32b76) (ReplayFast.packedGroup 6 0x1c6410980e70d261a5446780f30a3e24945a68a5b026a04dc30880e9169e26bc494921926ba316a494c8cf09e6302c35885f32c7224c492248cf98161ad435885af103e16e433c8587259d03ce05180550e32084c34984fb080a363c079854d026a2d346818611151a2d3a079c0a300aa1a4c10984fb080a1c6460580e70d6a1ac4348869511ea24a4492861101e203cc49588cf125e319c02886d7221a2a342d98d030a62082466b4a8d981619f433d86b10be658e4aff8670925f1ad433e935d04d206840d19489037258e238cc6930a921c6202ac2130d261a4449784310886112421e8aad00aa257428384fb080a016c6334145ac7224c40504055955a051402a8a8c955b1a4c547cd91233e3682546cc0b01ce19ec35886910cfe2a345478ac3029214ec66b836504d209c45568d3f0ce20cfc8f08d7c95871a4c8cf4a8f8cf619fc0a4853c951b302c3588a8d18ce31a425f908f014227d6322893185fa19c202ac69300aa319c63784ff080905160a280550a0e31ba0a2cc0b0d6a1ac40a296330b5d051607386930cf619fc27984fb080a319c4988985192627d40a285a70a7527d660586b50d621a442d98d030b1244ec0c182fd0ce219044f8493198161ad435881f10b66486449895b505fa19c4137963e92db027435884c12159102e34894aa8427102c109892e9263500405081c520a524be3488b768427102c2ab82130d261a442a18c290aae1ad435886910d2a18745528c1301e227d40f885b30b022fda2abc6930d22155a205c693125e102c30f8621178924be349854916ce186c5ba42138d26084c49885490a9a24bc30d892892631a4c20587198aaa187c4a3440b8d262d3430d8b5284271a4c348840b0426155e5e38bd90c3a2d52109c0ed0425102e349869112ce25d430e893084271a4434a89010a962982051cc0b0d261a4434a80a30e320d1c109840b158625b2205c6930d223102109c21318161c641a386b10d22310a109cc0b0e320d1c33d86910d2a19fc109840b151e27ac2ab809d2c0217cc692853b024247e461e4d258be619ec34086910d2a14c40e58359187b0de435891629543039401145f38cf619fc0df81bb0a75155e60596410141102e60586b50d6249ec550840b248a079c2c393428817302c35a86b10b6616e42c484ee8427302c38c834701ce1ad433d86810d6219fc2058415042609748f7811f0a7603940e280a113d62a84547924509de16e21a3c693068e15342f9927b0aae2f3e4b087558c2a25922f9c54d0a8a2ef43088954868f1a4c61e927b04361844a888bb484372edc2a989488427084c1288407048a1a4c35886911a4a2f1c55b8bcf129e183c0958137068e2f643aa927b0f3a086c2f985d10c723174227866e9a4b1a4c34886950a3e25b410d927b15872b0c54b860f1549086e109821b04a21ac45478d250896099433c4d258d22356469291af061e0ac46b38299145d47be20584111816008a5dec5450a9a255a547c6930d2231043488695158647bc5474aa18d261a4434a87f30aae2ef446f87eb938e03b44ca4557987a186c30887ea881719fc33d85370a7a072438c8c0b0cfa155c02b80a1099e161c26396410c5e2a8461e840b189f15142a6895a95431a4c348869515422b0c620cbc717b2183c5e74ac38d261a444b680ed12ea183c4b345578cfe19ec29b853d03921c6460580e70d261a4434a855708b20284b0084ef018e590c3f98ac3177a237c4e3854713b12b0e3088c3d08161fae2a6896a8e33302c349867d0cf619fc20c86030c1214f429b825905be07242678123003e028402b845908ae503c20140a38cfa19ec05187190832095c304471981461fac38c869118651c663498719183e186c61847198d021ac438c47eb86ca028c35886910fd658c43078c41158e0bf433886411585310e17e86710c8230da620c0591876009c210805901460aec0929645071a30ec02886d7225e591c62085e90492313c13c82db1885591e33e868105be0b5c1c1863116055916b2385e92c89591e62082dd188d591662782e1188d58c6348869318511fae60586930c2218543f585452c6249ec61356318d2630123f5c6810d6230f438cc2fd0ce20b6c170864107062c0a051c0590aae039c051871908320164546855718161a4c050963113d630f42a2840b180218443f5440b8d261a4430a861b081530f63498c3d27fb185430d8bc0987b1a4c5e6cbc50c222f32546c67b0cfe046429d81bf02a527ae35889ea8fd7106402c855718161ad433d86b10cfe1fac29d811901424d0c60489eb8a0a454a3f5c4190aae302c358853102a606fc8bd92cf014219e4b188c088e3301642ab8c0b01ce19ec33f853d08b2046438c960109de1fac30d89eb13ae15144e249eb8d2a2f6c2a280f115191fae34987eb17921a4c34a854501e22a223f5c693137e15144e845578cf619fc20a853709821162051c0591816039c35a86930d221a540518bc7152e03c44f194010346054c08c87190142104405e807101df100c22d40a380b2302c073867b0cfe028c2ab87eb083214ec0a981bf0d220284a0094f501dd1fae2ab84150822106460581190a6227ac05094f51779155e02c8c0b01ce19f433d86910cfe14f429b84590232130438c87eb2c0203ba051cc0b0146155a605c67b0cfe0104022853c8aaf))))) (q (q (q (ReplayFast.packedGroup 6 0xf3e1e7847d130203b44bd447d81d203ac4fd43cf91d2233407888e284cf17fc0028515099a0b7c32a926f252e19ac12f8267079e44c4b28845a879f1454089c121266504462b98f3a81a715e424e40339cc23bda00ac0151dfe12047324015890611f473140058bfe0b7c26680430cae005433486670caa18d4344868b0d060f7c10f8383083e097419e81212b1a09a41588005006638240698fc11e3a3f5c7e6853b1fbe071409886f91ec5034e21081a50052013c48786d7225e443406992b31e5a242c08881af03723da2069cf99037e429a019ce2b1bee0f3c70e400588420f7c341868b0d1206940318005022600cc01c83cf1c6238947168e27095202d4160853b1c5e1f5436581bf038a16640698dfe879f083c1e78df1035e1bec39092b31c660b1c13c43cf838a429a019c0331bdd044e03181a5011e00a408980af0952013c8b486e10efe139423d847f079e0af4160807b1d390f3e03d8e9b058e3a9a089c113015a3ab47cd910f079e2a82089c029009e37ac9048113058e403a6f5c6df0e861b5c88681a51bf23fdc7fe8f2f037e071485c81af1ea5044e014804f0dae44bc1078278800b10846f592db0226001478f8fc31fb23f3c29d8fe1038a04c437c8f64800b018c25480048227044c7dd82c11f79044e15e82c71f91001601b81a5011e022c8b4877d216a0014012847b00f6044c7344deb80c606940478e191c2e37ac70f82bd007212a405a877d21ea11ec03d8dd29bf3018c7fb90091ffa02b425982c122d137c67008e05241100ce6f880331bf1382605680af202d242e7c8890f1c5500ce05a9208802b06942ff82df099a195c32a91d70c6a1a24345868307be087c20f825d08420cf4090958d04ca0d941b082690cf2423c29d81bf038a0e2c00a890b00663e1c70e802b1c1100ce0198e0d1c5638dc7058e109c1b243c7c88f0b1f5e3e7c7ad8f9902621be2487c0ab009e1b5c897910d22aa3cd49598f2c92173f6c7208e0d1f4900564858015121e38347c796391f2d383601480ab009e1b5c897910d22aa3ccc9598f2a921f3f2c7c28fbf1faa3c6c7b08e210df100560158015121e38247c18f511e163e24056813122f93826055804f0dae1b7c886874322aa3c5c85c8f18921f3eec7e28f811e2a3d7c058813922f900560158015121e02ac02786d70dbe44343a191551e4e42e4794490f9f2a3c347c985d10262243a00ac20f1c123c2c00a96391ea938260558e292412014c48786d70ba2443480e81111e71242e48d890b1c12594c71d8e0b1c29382671a8e0b1c19242e70c8e091c42386c1d8890aaca7083c2e8890f1c5237fc6f4801580c600e406981af216a0052714ce391c1702c4904491b9c62385c7148e0b1c4e37bc7128e2f0ba20ec4097891aaca3008410f85df0805593e6968055195959366e68da70bda3532467c69307aa233ab25cda300aa32e2b24d6490bd217ac6d456499aa2179c6a0564780aa3152b22c3d50801590e0b68ea8abd318f4af456418712070c1c1563f83d216c2a1ec8d9138203b44c753d9a7b250f44cb4fa39e263e8c7c6437b8d1e0dec31a563b860a3c3e11387d89e173c3c7859639815a48220b8c0e102e1030e061805a8def04dc37b56358c8219c29e8c0e927a158ce21c9048ac034a3c20255ff88961772ac4c57703e249daa9fc6b3094154462bb9276a78f089c6e853b189b616820bfc06701e2062a087c10f02fd4d0e113905ca68310649d84ee9853a0a6c7744dd7a3be18ca6e9d3411ba60a646eb534185360a7470c4f3d8d0e3cf298ac45121394b3e94b91fd09414a96010801f06514a3615b82b9278e1daa846c01f0a36488c846856485a70aac16983890386028293dd1ef04fe52c28f7c02302de528a8bac4610b0615928b1c5bd003e0a0c193923b23ae0e24264816f08e1414e14187d9056e02ec03c4db784760ac26c8c6b50d6216e25a7cc75169e36ea6acc2e10c6134968a287ac99271a4434a8aa52c762f62497c42f087624ba621c67d0cf64c5261ec6b10cf12fde308896a925f24bc6d34b4f885e369a54dca9b1526185454a4b4d815e02b46b64aada2ea1812546c3d30805297624880bd097a143252dc30522ad27d60fb85b293c70a0c95249af84524a32498c9db01e22a42497cac31b3124ae16582bf1af124a624b8404924b164c68685950b3236da467c4930805207e22b84592c6a457a38cc44b1b311c0634986910d2a2a5c07889e280ab015462645a7818a0ae2205c6b50d6207a4203c5890b65084e33d867f0a75051608c815281471a543488a5d0d2654fc1148bc72682300a02ac0a300aa102a079c6b10cde207c605867b0cfe42b405084cd0a6d015607980a3042601542188443087a169c556405581e6028c02a821318161ad434986b1080e147c5a68611119e2d3c0a285b30b1227d489d41458a0e13cc35881e90289101e20388cf0b4f1a4c33d867f09f610146c787010b4e051c29d470186ca0dc432b80e70d6a1ac42d98d030a62054c66b8271041219c46b3870121fe1d0c85c8d7c880f302c349867b0d6219fc203853d0a6e0464467850709f644ec2d3840505fa0dc4ac48d030ce2359c16f91931a7e35f42f583b1166503ce05180550426302c33d86b10cfe1c645a588cf01e6101c29b85890b0244ec17e86710c822fd2079c0a300aa) (ReplayFast.packedGroup 6 0xdfc8ef934b08e250540a1853c86ab0b840e58e61033e0ea41aa83ad02ce4ce472c45b78c3a186c5bb4399968a2d4c1f58b7e86ab39840cf83a90346035c1cc956718164784350925b23b216dc99d83552bf255da605ce61033e0ea40d18045008639840e582e1099e302c89a8167075a1a8482c8e69272e496a605c045008239846058f5927823992734c1cb05c2059c1b183ac9ccf1a7482c43a985c2072c730819f21fe0ea40b181a31cce0d740804e6786ca43fa732d27923b1398e89d8d910d6d39862b985771cb1397e34583230642536a6e9c5bd1baa25fc8e48215055a374a72ec3fb0bc5392e03281b51e2a0a7c7934e41803a03fa71ec09128b138ee00e8021229a100271bc0f91c9d29de19c810091f750f453b80eb01e223ea53bc94901d229da71ac0b900f938ce9c690c70d16476a718c7a706f138be21f95d5225a0132204d0fb081138b606d94089c571bc4aad83829c5317748f885bf2835389e06b8172997702e403c4c1b8d664c1211cc51d0a3608e2542c635056e13249aa4a1f943e32ec542861f0c32306a542ccbb150a3092712c58502212a162e78cbb15093886010828d05260b6c43e4e1f8b96375270ec283056d386e26d86609c331afc83a4e17a4a23dba70ac63d2a71384636083090cf1383632091dc9c17550419d4bbd88324ffa2e2c5c50836180a4e2c41926d1264e4e280eb01da264a4e2c9c501d229ea10dcbbd0435382626392ca96972d2c7588e8d05323a92703c4f5214938160e28178926f0c7cacb4935926a24dc2a289409c030c5c21d8e4a9bff03248504df9863a03e49434df78c7257426f8d62d056218e498d4def81f252f26f5c2830c69376e1a783bf0755375623486349ba701dc04880bd218e0a3a5dac6b3093a2dce88884a296d308f482e4b638b1e55723b8c4ad036e1dc25b0c0d72bad2d2e5a58ffb053a3f4a5a5c29f05363f1a58bc6b303452a860e19592945f0b543358314943f2d845b48b6316e527ee3258653099218d24d5c49100f91c7e18c833a8217042c882915a8dd700dc37544e58052013c36b912f256508b6106802909ca08b438f86de843b08741ab825c92ff16f42f0497b8a1a15d4288495d886a4ac24a2c1ad25bd20ee064883a84975734003824a92370cfc125490f8eae0e523c5c78b0afd242e88f840891d311e423985710acd18061c282948bf317e4300868e91c717dcad948d58992189c970483b85aa44da026c0ab027201323eac66b0a211ebe2e1862b0c091cae22380af095a45a2390c0af22d11c0e3bf87028e1f03148c346f78cba4f3a365d1890045193601484e48abb004412544e5815e013a23fc2db099218ac32a447d898e15721efc48d26bd077e39883b10356077a1c5c06f03450c5e18b8e45085e40da18bc4230852394a128c95d02272d2c93485550a9e2512002c251000a072c0de9435022614042d842518bfe0b7c2669297083e0f7c31a86548227010c2088113062e1464128435b91a223542a288de862f17fc00281cb0226133416f865507420d540e18aeb0ada492c31386b52675099e2a685531769087e1828db6822713342ff82df2262087c10e801d0c9a00140e181cb037a023c32b86550c6a48e4089866b089e423c27b8ba12c3e044403c838905620e941d7837106d2040423f83cf09ca1fcc133851f062e1bdc486431793b623442a989c684cf1ebc4ed943d0fa2271c2a388de822700140e19131043a044c33c830f22d9044e360916c800b17fc16f84cd000a50d432a862704ce044c333831684a3094401143178bfe4a5c1ed804304d252c422d83e715f22bf43e88b0682ef2c6459385451679044e2ff82df0086133400286550c4e0f6c94b8267022642f40bb864d2a820da4898801d0d2a50d4134836d04ca469433c91571b6e423c5d0961f2526163434781110a6a03fc1018317079e3b5c479431784063f4418b82b312250c5e6e9891a856704c409b81391da505de1ed95410d2a048418b95772a9214acb0f835f06b63a049c8820302ee0732133c2610bbd082e666829d18f906d60da829d053239b20dace6905363c5a0bfcc6307623192089c5ff000a4a5c089858d08f9044e00284cd0bfe0b7c94b94350842023c32b826704ca469433c9157089e423c5d0961f0222044c898864d003a082c10e810300f205fc0e085350ace1ad4879417f8566044c08881a5036a054c0e781b9071605fc36546fb962e26ac0788a5482ff2c1c5718545152215144ed80f1065e1d3438a817f17211b2e5128a310a8a290a0dac2b306f20ebc0da84e5079f287c51741b585660f3c3f986fb0d9606d49cd8dd4836b04dc056883b0dae1b7c8868743036a0bc41608f288df70acc1e78dd31d0e009c09b82c7256d1be69ec89508d973eec7fd85d11fe913962728eed1cba0a7c77344e59dd2374c72f80ad0e55120629685350d1d099e00285ff252e099c23ecba104ca455a133c4cd0bfe0b7c32a808f0a2a49bc0888267060a044c32680790565099e2ff80050a2a044426682df0caa49bc94b808f0cae01f41338679089e423c08991310c9a00741058fd1020611fc092811902a606e423e84811d46376c75796391d1512062408fff1ed206044bf44818902381c3878e3c89030294459912503023db223fcfd1079e11f67778de51dd63bc473380a52411)) (q (ReplayFast.packedGroup 6 0x1684268938090370db45b182271036167c171801710a6010401f81f102a603ec41891dd2361206e42987610b3e0b8c6e88545114a477446282eb10351d8600b836d0ec207c45b1476186da1d82400c07505711d86020803f02a6039c1bb8045007e115c1f388348b3f005c4298045007e20040e781f108b2229426883b90ec21e5c9d7859e90030db44008377002e54444528d09808a010401f815308ae039c1f391c7106b50e441a48379a120eda400c80106ee2322400c017008a010401f853f1eb220042c081f102a6039c07d88370d4e4f0445b8615112920de3dc8747065e20da400c57d008200fc4528f9928e603ec40052099eb24bc200bc36d002d46c61758804802f005c081803f0082054c02291b0a3bb0114021803f08b209cc27a823d265d47362809380a38f151493193cca36314fc8688458a32f0c64a84517d8d7e480a8bac045007e151422c85011149166e2a293af0b3545b63468fb922d70a2c1c44ad9850649cc1c3868b063e072c8b7923a959f1a3c1c09616959b18bc31a82db2c2d135e26b8acd09b62b3a26bc4d709be2b628afc4ed22d5456e349948f27ad45563588670a28f1ac4337513b8cb2197c80f5137a5720ac2896c6c10ce144ae82e8400a24b109cb194423a07a413c21190609cf301740318e78926f24dc1c18178a23f5284adc51178d1e3ee628e8fb89f83460428b93ee9f73146c0114fad8d123f02273c4af0cba139a7c6cfb91f5a17b47c64901920214ea889c5bd19d333a4736510f9bd6132491d5105954e4e745ed50fb867e1cc4160855d0e7d43e60ab94a91ff943ce1569620a1bb172c1408630a18741ac31850b585060ad2852c4c92b9503960b7851d01c905c60e1837d02e1000615f80ad0002581a850c0ad26fa4872846c08f013a14427e1cfc3214d415607b819a9de3145429d4eef98f63bbc14d8ef091bb264c46e80f111fd1bde25786f6a06b418c32d901aa05f30cc61c860f185140865ee8547182d405e1d2949f2535403ea73953a947328e451f860f1465402623685690ad6478434486369e670fd47994ffd804e02ac099804a9ff703242884e9f80c2017474f4ff78d7e15d427d8ff58cf2128405d8fd891bf237cad2931c9fb70a0cae846e387e21b8c9864fd980ee12827ebc4c9223139d63098e749fab0a042e5957c86470a041124115864604527e9c41f0a813f3e2a486aa9f9b136c33246cf80da445c3674fcb87f647c2540ca810a8a29c23b4c61f0ed251827e4c3fb12fd082688682089f8f13242384ed5847a0c142f186791ec60ae26f0cde102623b526eec12f1bb9237e92885dc8df34f6437c88df13913f1613e86329f8755647ac49018b66051c0dd890099d3192490d4a7d949e26840788ae2929f430c081490199d207fc2d948df81d229fa3f5c8df0fd603ac0748a7c91bf253c46f80f112013f060728e4e9f7f1a2ca444f139dca049c7894b798a9a2de27decc130a8e2f627ddcb9113764e745c14b238e9a1c1c3cb813d088e16824eac26906b1256617a83030141236e46d8b2313aa074c4ac4fa592b624840eb88dc9f3f423c7ac4f9b97924f9c4f24f998b1e4dd27cbc68b0d0e1a3411092b91cfe1812717c02b1c5d23561f188d492370b2448d440d896e10327cac1a922a93e46232908c9f1f02b40294f89837e46c27c3c01d2aa11936223864c8fab03243ea49f58d8627d22e2c69d0b8928be0648a2e9f0b15bc8ba4f8386120ac276dc0251db53e0634e95f89edf12f494c4f6d8992487a65dc19519753d960e090f89ec702f48af4f61864a52ba7afc4c72af13d6e28a95ae9eab133c8a34f53895e53da7a8c3db28c93cee07093609e7302b49104f358256465a799c5712aa93cbe35090349e5b15d49874f2b8ae252d2794c57320a93c9e3178635099a408278fc44b23991e4e05c87929e3b113c061c14f0185157688987230aba483a034c29b00d10ffe1ea849307fd39260e192ba9c7f15848584e0185b618ac91943179c020c5c219842b084a390a700ce011c7e10fc21b8e489c7f40bc2228e3e9c0338048184f1b8d7e4e4246dc8db03aa07644d348db91b6247a331c3f10a8a4e4a289c5530a2643c231dc3e70a410b9e173863b0cc53c6617184d10cc90c4e36083132c793c5eab481a09e2b03ac2914f0da59a1a9a785c57721b93bfe20c940a9ddb0fec9a24eeb81d64ba24fac57713e908ae11586e69dd356ac9924ee7a7ea174a700ce0120913b4e674850d0b5d302e605906b07051ec602e8037014a1ec23eac4c30fa93ac634e853c9d5b2c6407889ac9d4f56bc23680a1022316340884e9d8ae6059ca5e45c78b86171c14a4e9b81be0ca2746c23d20ba48e43788b6e9d17471c9014e878b7a48040ae4e6d8c6a18bc735c2db0ca5392e9e28678836b392c0da8e6a9cd30d941ae81049ccb03141034e63a54a0f72730c53d01aa47ca72cc28b04491e863d0917098170b7412e4b538a2a49ba5a2c22925411db66ea86892c150ea686a95dc86c7411431a435585c2072c7308c0b06aa1ac41b18e6305c239840e5819f075244d40b3912a86c70d5434a8c0b05c2072c730819f0752068c06b84cf168a2d4c45191df0eda0d8c0804b5389fa36425a2c3551cc20ea40d182e1033e133c5a288a323be0d843b64b458cf61a5433f80d703960b84267858102f2) (q (ReplayFast.packedGroup 6 0x2d7c5ba85b716ae1abc3d4848a8d5f2d7c5a484db295636d22dbcb590a2a2dd45ab853916ce1abc41a8ad116e208e45ac84691036091c50b89b30afa16dc42085c316da183c35e8a6301e2284235ecad116b22dc429c86af16ea2d7c5b388350afa16dc11c84691036091c42086832c16285c4d986910ae242f435e9493161638cc0eb82eb214637fc67f4841ac161a442348635271a0a2456784cf0d2e194a40dd13f1ca116de5af8b5716b22b445bb94ab0b6e206c9c492e914c6073c07380f126e626ca41acb7116a62d6229ccb590b0214e23cac0f125d114e600b8b7516e22d6456885390d2616f43ca846924de18d4342868d0516445a3cacb750a722d642b788408ef355d405d83148a73005c5ac856f16e22b445b3853908d249bc2b486890a3605b431a828909fa1a6e20090c68a732d5c29c8b4916ee16dc1bad077261908e61ba81cb0f2a2dc45ac8ad10ef216f411c857108d21a6c41a938c9017133c8c8423996ae1e545af823916ea2d2428484db1b6a1ea62a3837712651e163c0852107ce47c23bcc3750f2a2dc45ac8ad10d5e15c4234869b06fe1cba34dc4691baa18cc2e191d886eb1e545688b5916e2202c2848b5f16ea2d2426d8db904722d5c35785bd0916151c2ca89331a1e145434c837521b214ec0dd869b17e60812245cb710b7a2d5c5a484db16b22b4442085731366214c1f385210f0a1de43d4848b08ba019c6f58a1690a747c45b8484196e216f45ac928f24ea1592405d26f209a1a2440546af96ce2d5c5af8b751692142420286ae8f2b08e429ccb59078715bca064239847252ac1e1858116b10f0e11c94ab16ae2d642b7823916ee2dc42a689330a2a4a2c906926d08da11bc76985390d862fcc28681470b6108e65bb823916be1e5453183c30afa2d5c5ac8ad125d6039c07889b32b8a4dca1e1c3c316ad20c626d8db487871e54531823916ee2d6456892eb01ce03c44d98f2926e60f0c362479584722dd44188b57039615f45688b5f16ee2dc45ac922910361e545b38fed0b7a2d242b88469271a375441ac4cf06fe4642418cb5715a22d645b8880f136608e45af8b7716ea48a440d879516ce16f44058b492762075c1b48b0a84732d642c082389047019413a924284732ddc11c8a6316ae2d6456892eb01ce03c407689b3126620160f8937284732d642b78b5715a22d645b8880f16ee2dd440d8b670b7a202c40280170a3608e41fe897e903716dc83c92e9044e039c38f480f802e059c8b6926a8d5f136c357480b8ae211a46ea96150ad1201694785648fdf03c49ed47e596aa29cc5b247e3802e3ee4af280228fc351fc94e922a85f30be4308933c8fb71f3c34747d783ae249a3e7c01720891d862b785b28e3b01bc85a46e384ea37da357c3f11b25167e87385a08b3709fc2bc80750b360f5c1f084a28b37005cac7802306fe56821b5c0171fd649ac13f8fb8854f0654082410b815a042a022c0172a8500fe00e827f2b39006e35f871c802f005c1b9801a8063186cb13401b80620dac1538b63008a00fc22b801b09ea100c3498e02806300c4432458f8d8219e21b5c369002d0a9e9c09416813303b4a1c4031802e00c442b837106d252cc411854d280a21643f788412a3a2d8a04bc54d01d61b8a04ac067054d02362bd86b68087089c91c4035a2121b5cae64017802e00d402180450c0e026404b8e66808308fc91c4035806a22da00bc035002e00c4022803f008221a445b87e508ae11648e695c306d619ac1ef8095002e023410388a5006a00c442981d90b1e154c2a388888b1f011401f93791c263eac7d78f9d09623c8a020c031232a217c8e6858e806b166ca1a8035115e01042cd80970bca0264329859f002e0254046804500864b1c7c6459f8c1e2312020c0970bca026432980450086010401f86af0b3e1f3c7a481391bfa17ac6f646af802e1f922cfc12f025a1d822cdc59b119100d62cd8099011a011401f941708ae11641fd859f0a1e1abc01a47cf808a010c0208f251e8617ac7a746afa82e167c01f804508b2115c1fd808d01321cb4287459fa82e166c8e6858f012a005c0468207114a214c02280430fc622240ec85471119163e357836f0b1d166e00b80311062166c41a86150d4e1f0c3b187cf296621742cf826b047a202c4298041007e0bac71c8cd88f9f20c445788310b3620d442986150d4e1efc1d3803f008a1164268906d0f9e011401f88530c2a1a9c3df83a708b213448368097011a010c3eb8315101e09cc2a68227047e374440247d7808a010490447cf802e1f6c3e795250fc1166e00b859b0f721aa440d9175239a22942a987d69037166c3dc86a9002e52cc2a688568b3720c400b80310e8e1e042cd881b296621742f19093044e4e1419980ed10ad166e00b8045007e2184a598459239a1344452859b0fad218600b8853012a0234022886110ae473445282070aa607644319378911b3e2c431cfab0bd63ed2430c3e7006221848e6886890c3153400b8095011a010401f88a5040e37ec9e64835806202640468045007e218c455845708b20fec28788950b024b12418d51f006221a440dc045007e115a3b0c043007e4dfc711459fa472218200bc031002e21a21b5c04500860daa00bc88d002e4dc42cf40178ec21a8c00b881b2b1222941b685450d521f043cb8d09039e) (ReplayFast.packedGroup 6 0x30149588365256e099c95952b786ca4ac44b48bc925f60d7454c495592aa4ace2a28946a5632ef43088365181a25bc2a98bd125f60d7454f52a59cbe15b25b6cbbd0c22187c5b6529d8dde19e294cc6c1098619ac2828ea70795044628a811085230a4431952878c861074301527b8d8220a4b1b80a0a4db190c91f52698c7a19ba931c4f10a0a0282928c27f056149161cf83a10141168e35f85a30cdd487e2b88e5f0ac90d5e2ff85f71d6204841ab933b226948262838678a15b1afc8564bbd84b22c8c1ae8bbd0d3e57a455148f58a9a152447a50ad89f63c6c70490aca3df1acc3384bbd86ca2ef48f792fd24112ef6591825908322ef490f8f3d0c8a491492580a100ae2c8c2828458a49716242c68f54a48b096420c93d5176148fe32280a0a4530c148d252258aee214c93b521f8c86105c303520996ae187c5e451ef92d2187c49951e789ee19ca8b6c1cb01412c8e8b68b2323c7186c618c611186145b68b68b2323c3187c05c51dd8582581a8e6c5d1283d471e91f9372a37f4bf44bb51b1882a438a8b6c4190d42540c8b694cd2b7e008a8d3c5812645465e2b785b90b661614277517b8d1218128bcd2fd17892c8e61386151646307a8afc52d0d1d2c8e31080b922be308a074c0e916460cba8bbc621017145d644a8e4aa2db0964a60515f84b2170ca60515b89f64536a9b96452339299e6e98a66a27f145c6c9511f81ae03fa88bc2272bcd44562a68eea8d7b15e435e50e9865e2a8a873c1670632465c1b581cb2535436631e927ea1ab160477850ad8d7e13ec2ba85b8a14711bc317507780ea15e40cf50458d8607dc1e5502381e21bf280bc5752405403e323864901414026202840107aa42a2262c64726ae131490d4fc184420a4a641c06719053ee64208e089f5b0e348f34f9983a633627c6c093013a07fa17bc15f05ed3d6e0bc819e9e333c648ce4f57865a0cbc11380e71e934a8c98588009e4f094c9b24729aad61ca2792c1c329493126720833a861b0c3462441fd83fa028203ec0bb00f9005e00b916c9e47005c8114ea7802e4e3a733c01722bd397e00b8fb89c9f005c7d64e4b802e447a724c0171f8138ee00b915a9c73005c8744e37802e50924acc01712b1237e00b88de9c67005c8044e2d802e403a711c017202d385e00b8f269c1b005c7534e0b802e3922704c0171c95380e00b917686c7005c1b14dff802e397a6fdc0171c1537de00b8e089bdb005c71d4dd3802e38b26dcc0171c9d364e00b950a9a1f005c71b43a9802e0ea2684c0171c19341600b91148d97005c365483b802e20ea169c01705a533fe00b954e9943005c8f74c9d802e494264ac01727ad25b600b896c9893005c8bc4bb1802e3d5a5bbc0172b9d2dd600b94b0868f005c1a342f7802e0bda5b8c01728f92d8e00b960896ab005c70b4b53802e5652567c0172b1d29ce00b95a89423005ca004927802e3d6a464c0172a89231600b934c916f005cabb48af802e478a455c0172a8113f600b84fc914b005c5d84895802e539a446c017281d222600b91be90d3005ca4f4865802e528a431c0172299218600b931c90bf005c996476b802e1daa42ec0172575216600b91a68ddf005c3774857802e4892429c0172489210600b917a906b005c8f04829802e435240dc0172159028600b80a089df005c2774023802e008a3f0c6951c3105d60ba85688f53005c04e960f10511af600b80752546467486795d903411abe2a6823886f701d415b4239a8be4bb205ccad116b22dc411c80b906f614e600b85bd08d218d41458fb9002e11a42de8635051608141bf83f923dd0dee5ac851516b214e42b989b316922dc405c85bd0d262b441bd855b23ae37ac1448a1700fe2b3c033869916b215bc357437b96e202e42de928f16b214e42b989b30ade2d245ab8b71017216f43498ad11bd6285c033807f06f63aa41c28a63064e03c40818c7a86f70dec34c86afa956328229ccb590a2a02e45b88b490b7a14e49478ad116b2059c4d98155047202e43498b7124b62c2c2de85651bd615f450b929524f22d7ca5587e08a7302e45b885bd16b24a3c2b540b996b214545b8823916b202e4234961916da2d9c568837f07ce14e4a1a8b7729560be229ccb5916e24a2c05c437f802e582c0b68469218e13fc8af8e0d051218ca102c0172c1605bc234837f06c502e65ab8b6716b2101429c82050a2a02e2102cb4907e22dc45ac8ad10ae626cc102855b0d5e091e14194751bd508165ac857313662dc45688ea9070e298c14180f1142e4f6c98840b996ae2d241f88c4916e22b4405c82051366091c357ca1700ce01fc64a420595a208e45b8925b16b2059caf9919710f22b645bb94ab14c6515450b40b995a208e46248b7124b62c2c5ac926b0ace26cc0b686af16be075c68282050172031464a90b500ce285a357d279047114e65ac851504722d64357856f286a14e2357c40516ae2d9c5a483f1189208e493c92950a7116de31683888a7310145ab8b6716920fc4624823916e22b445bb94ab05f22db42e195810d3a50ca245c01724f508e600b823916e22d6456885b70b7a122c234863510360a2c6e983f91f72008c0b7960a89172dc42db853916be08e45ba8ad11692142426d848b0d5e091c4d98a1700ce01fc64e46af96e216f45ac8ad1251e206a245c5390a12)))) (q (q (ReplayFast.packedGroup 6 0x1fbc4de84e10a0256f49128643082e510256fc01f159b145c8f94ab586da0c7419d8a939ba6398218ec68d063a47ca2e2cabd0a8a2ae212bc4190d3a171477f86030c0e11cc7ac8257124e2ff24f7c30f0d8210644f7926d1517181c339825724c5294693d864324fd27be0f289dd879627360e581c70a7d27162b2868522f52706048808f012607cc1d683a8937b1fbc4cec13f1605266e34e841923051fbe3f784e101d22c0c4c7c31906da1a7420c94cd213255ac758855f0a7d25262a689bc86370c6c62447ef9546138421085e50cae25242e786230f4a44345aa80cd20ba089c07487ef13360cb43a2875117ae2b34afa824510091fbe4a4905d044e4c941f3832d0fde2f5a4a4cbd7154627cca4280f112924f6ca438c2292931384a8384f72bfa236607488818d460de2402c69d1389138627080b88e1b08fc464458f843e08ec182906b057209cc1b6935c89c318642708805245e424c1f3836d0b1e15242aa89488b1f1aa43dc87810a422f2a1abc30506ae4d12270c0b9100a188430c8c2b15be201435184e1256e1afc30c861f0e1a163c76a8bc08e1b186430f8ed51525163e35f8ed50a92186430f92f913b9138695d8adf0c32201407486a30e1a13844c78a8b25e20c149a2823d16de16fc15c906b2aa63d8c139858f06f2054452881d71f511386402870d0c3222e43108adf052e03a446c8ab5110227045db84e10a9e27bc58948d9900a1c3456f861901d215244ce925f2b4a1d1c3c0948525e20c149a2823d16de1a2c1f3906b270614a413988d9139a039cab28b0b029203924cec6190a92267256fc0b9100a186456f854917952b7e55186190c42201461586190c3e201456f86bf21ca15dc92e8c18a1cb469c30c90e4a34f186440293e125ed2b7e30c8adf100a04fc38694c917952b7e05c88050c32469c2a48adea5771a8c95bc15d245f186430f88051831469e40291a7149a18646e886a9044e1ee42f1878107ce148487251a78c32187c60c499da5ee03c44ce50e5900a2f2a4f7cdd1044e578a386c6190c3e27745e0870d273a2a4a0c4c155031113862a786a90f861d8c3e0879721ca075c1c78391229613562d084e109aa43d24b8d35d04e520168d38b69100a2d44402922f0c422f4a402c0b9100a469c11f91a70a924ada402c0b9245e18844f78aa30a92188491792fb25d6039c5f88aff12e2201409f49ef954615244f752b7a98a0f9c3055287820a31ea4f7d2f701e227ba917d22f234e4c945ad90ad250e0ff2917d1a720ba08fc91752b1a17a42fc0e19500a50f417493bc2611f0148be8d3905d044e096a0b5ce5f02d6488a5cbc3e9172d47fe2a480b8a34f02e430f8c22928f15542a48946a2eb36e43024f9fa85609ca797d52f01fd3ba603984a09bff28440d14c4fa1262a8a5bdc21b0c2a2d9a1a5c34b04e52db628c8b6c8b831a4c99d85c116a52b36076854d283d062e9069431234d03a60c58acd16f603a45ddc615185903a6074818b159a30d25b3cc4f1776154c4a64acd8d421a4c2de91f124564bc4a388b67118a1b2c1eb831f15992dee34985bb04b23e04a9a8b67a8e2008a12dcdd1154503a60c580e904b646945aa8b670a021afc28c922b023e4ccc2c3855896cf09ac82e425b8d46062c0ae80e90d7e3b545b380e90d7e096c49cc26b0cf1096e351818b02ba03a412d8b5f0d261a8449c811f193a17741a491fe96cf062c074956516bf1a4c70c425ba64a3ba41fc825a92731a8427d8b7a84b7417435f825b0cf229e493486a10b764a1c3498b67116e11d47fb425b8b76096c350928709f6141c93a8b670142106c79740e981d2062c5aa801f28e237fc49c836116be45d49a283052a4a08f41588365245e114433c86730d6639fc0b194a701aa3e7a917c27306962b3c95c4f9f860a4d149788f9f0ce63a3426684cf27a945d60c580e916aa007c5af922b28e21a848ba8b02a4571a4c2de9534a2eb1a4c09f85bd19290d5e11e82b91ec60d5a5dec951280a27225afc35d01d2062c5aa811f06ca007ca388dff0d2604148ba85bd160603945fa493981d24d040c54867851e0b3c96e469f8c7e44621abc079017655ea12dc69f0c8a096c30240e98316195c351815d06ae0d941b0835d0226583449c958301d224cc43389b316be21ac0ad40e98c3225bc4f680e918192dee93a89fd0a7a17741e98b6696db1a84ad64957934a074c0eb895696cf0ff42ee4b23a9960aa2414c82907952c2e0118c9d14430fe42ee48638bc60fe443149fd8b7e3f0a4dfc4cf2ab524e6599861916150d5e0c5932506ae4c9482e83f9112a16ec34982331c950d5e34f869307fa49d47c085c508360d5c29b418b96464ac45b38b6d03162c8c9588b6724520d94856807f06ba1fcc0828c7b11da24e497e89bf1442019c5bd493993fa2632476c8d71272019c476418b96464ac45b3818b16db15dc28086bf24ee38242d7418b96da18445b38bbd17a22ef43088b23256248a4856836513da28ec4b78ba303a603ac2a68067245e062a878c54d12dd2db63088361177a2cca5b3cb6d21e218645b350f1977a2db460f470d8c3e4e2a376ce0304e5056e2a986a90f861d8c3e087970f721c440ec90f10b42452c1da84ad016a06dc16090f50efa1bb4033922b0e1a062c068c0d102b54ace18287d8a38f471c9ca52b1a562) (ReplayFast.packedGroup 6 0x27d478585890b0e140c27788af05f6411220bc4190d3a533455a425788321a74549424da6e6073c2ce857d06d50236126808d09c2095c5dd84168bef0d5c2fb85451799238e27491b0900b30c46134257900a52ec12b88e2855f0abc954498597ee2592483c6a922961ee4171871128a20ae2482c3e724c9238e2dd86930d3a1064a7f94cd10c2236628c95230d1d114622886152c391fbe28a858128591e4e9a18dd08cab241c2a285531209190e4c292d08bef30043088c0888a327a430889e084af0b7c12b4417811a30d2206c1d50b410d5e34e841929f253341fa8023022e3922131c27f1e4d095e2618650849b023461a861b184505a615f9606823b070c8b740138ba2004a046c41709c2023408e816909ee54dc182931f0ce63fe43784169823a1384046841709ee46741fa80e92a6e384403a8579060a20043398ff9045e38dc0b48a50823b105c12b8e11049a047404680e9060a08ec10f867305721c34378809d22de2ac41318ea916c21c7a12bc4e109e21414280824d023a105c04680e9060a08ec10f870d20d609cc12b8af904b7184457e425789c2113c12d89cd10b9093620b8257049a0474270821f2b7a4ae414a801d061710645d8425b9d5242f40af95db0141095e08e841709c20934182823b0572087c34a8f6325723e5c22786070676199c745424d882e023408e823b043e1a5418c871f04fe343c5334169803e2b3c5f9801f02d2058c1938e23071206f4156819e823b105c27080e90d46093408e850500ae53d4100952a849b0c145b4823d268a2dbc12b906b1c221144139411d882e1384914830501d21a8c08e8e11049a095c113825b1d62438c546926484c70dac0b384cf21fe1bc41c3424d882e0c1408e8e1109c203a4351824d226e08041318f81080653fa126c417060a047433986432b7a19e43598c3d1c22023405084e101d2093411795fd0d3a106418581c703963c946e98540861705a4566424d89c203a435196210bfa17fc2fb86a301d2588412995fd15be325208ec41709c248a418284d109e20474ae08371049a3ac4185955b0d52577c3e081cf0f2e16843f7430b915e1bc4aef83870f260ad2126c11d011a27bc270411d823a2ac420b86a301d213840468305023a095c11784f124520934050827b176e3fac2b9950516a6059c8c8832708220f7ca7c94ea849b105c35180e909c202341828257045e026c0af865523de0c2c1ab81c7037a3c940cf8dd3049a57b4b20435783960c2e0af80e90d4605a41c3824d03424f2c0cf4257ac4241ac158411d89c213c420b808d24520c14074869d0832095c4e294cd06ae199c4e6830b14a204745fe8e48823b10644e6811c8617106434e815f13360c2a1abc0a10c8a2a2a08ec11d0cfe50b208ec6b7032e064c0e6811d00460ca489f430b870a05a434691f2811b105c27080e9011a024404780930a0a0c2c94e8e110ce61acc1d5835700e60ae415a84a50942085473f83f5091611e21abc08d0126024420b84e10a0a0c2c339865501b6015c100c45908b6104c201408d840203a4046809d013e105c27084f11c220eac1828a5b1ff21acc24e83f506ae087c11d8dfb11560db472080ff01ae18021abc4e109e2105c1828673099a384487188d8849b41ac8794201882e138404684f11c220c147ac8673099a438a046c41709c2023406dcb691dda0d5a046c4e1082e023491482011eb213dc06d8eb129fe56f434e841907ea0284a668023023a578206dc417060a138404682011eb213dc3398a5b0d6248a410184211f3e087c11d86f105b60c6c2f280a11cfe069418c871f01fe51b406b801f01b623a490388e32c1a3ecc7ce8fb11f163eac820840d016a093289bd1372c413e7e10080e909c2105c04688809eb3105c7ac830501d24c9c46c906b04763e7a7acc4e1082e0c1434e8f59264e45ec33f86890a2e3254ad1517b88321a749fc853d03923c8c5454acd959a38da799c0e906f108062708417060a01645818f33264e09ec05082010caa19cc8f78c1921ca2fd2100c4170402138289ec16d254943c65eb8aa3290a27ca872c16d1f5215a4346946c9f5305b42b54f33882e2c0c18284e109ee19cc7d4955b0caa1bc40b4809b070e0e0c0b98f3310d13ea627084f72bf93d8e89b827294a30c1415c82b5045e567a100c059060a57f420c84f729f2207c8c582b904c22ec2046d229060a570470883710d82541c1b4820114a219149938f591cfe22bcaef9299037e0e14154868d0d0215b40464f59845e56ea0b4c01f16ea219413d81690141080610095c09dff51b494d499b8832266c346811917d751b429f4bb797ca18445f54afb822e4afa577c1e524c52bb618791a4956344f457d47ef95da18445774417882e1fbc5db4907920e15345584eb1843618444144c19a8620f7c22b441789c2105c60c86bf0a0219e400d8559099a3ac4a9584cf013a0c3c0ff85b09d6314048714c4f979215344b44c49a1e22f425dbc417176d080632a955b0136080260ccc19185b2f5c2a28c1096270c9c5894c2b97a215146064c19882e1aa43dc8781176e2f5c290852313e60f9c0788c4e976f30b43088c22962708fc84c80d70e3d25560b794f081cb0c9c072482984ce2552100c6c1040220a24e2c4f10a0a044491f8256937b181ca1889c48fdf1a4c1838b02882f)) (q (ReplayFast.packedGroup 6 0x3b6258ac7ab23862c4e58989ef089210f42218e42927b4e9481d93ab127900ce2e18032961314242028b0880672dac89f8022802b00540198ef4962727bc589843f086e3952589ce47088a40e2588c49d252e0c5a586c01f08012c2605c89ef93de2c2421c843b1cad2c26729844120c1049e0938dfc95ff25d430e896689b313645d58bd92a36304a57ac9fb0c612bc616d828c95af282c84d89fb0b9242ca562c7ab0171282e3e78630940b3ed472b812d1e9d27be81e9037088e39124efd09723351ba6783900b1f6a395c7668ff1203a08440c1894b0dd1275e2479442938b02b417891610095269e00f80fe8da71b4c286499386321c7c88f909892c712fc7fd494b804e009463d41e18156078249ed03b2745247e4e29067203a1974830491992f2305c0ea89f8922f027c8944907818e143a378c6a1023643522c7c57324b9095e51a8c271f3225a2126c6f10aa61534588424189ea504a11ac54925f103ee11382a481b7036c1b6808d0d4e1ee43a390f11606036c07d8aa3011a1bf407381f126e62fd207dc235160603ec04686a70f721d1c09f90f081f703ec11ac36d01b503ee07d808d0d4e1ee43a390f081f7036c0468b370d4e1ee43e187470ec603ec1268f571546090495181f1039e1f043cb87b90f3602342c7823515ea2bc412b9403251108d612092a303e2073c2bc8075034202340b1871f044e08d410f84d104ae17545ff42578a8a1682126c257049921ce1f480b88b1f245c5e1424d81b60db44838bb9049a163c5ad887317bd241e1268bd70a8a1c342c7c08d0d4e1ee43c0858e849b241c5c580db16fa151404686a70f721d1c07d824c920f023435387b90f36241c5ff930d1771241ea8780db011a1a9c3dc874701f6241a48bcae126321c7a488c57302ce57da2c7caa3298e449a07dc0e701f643a2126cb8b011a1a9c3e087970b1e093456b4907811a1a9c3e0879716062fd41268c1091bb152411c48c980ea493a120c2410676232434594b6919309046fd4881ab4a008a439cacd11bd1e76377962b01410b9e56782e700451c1e01083051c6e494206dc97301b615345eb46f1922e151448c46eb8ade45f22f8c1d51415105e0e989a8876f42c415442e782c63c94711421fa33a2314a9b41099e32200206dcac513de2cdc06d8109043e095ea8a8b02843f023435287c30ec604fc57f8a051222535c578410991021c34440823b166e036c04686a50f721e6c0848bd7184608e45d4880105c6087c3a084d124a6467210fcaff2a3a2fc2084c23b04ae0a5c3518109030b1a5409dc6c52101042604686a50f821e5c09d810912c630845ff94e91729042604686a50f861d8c3e087970e0e1efc1d3879d0f7208e449e8873174a2e7443a8b8b05ce4cac08480e713ad04ee4a58bd316fa53a45dc40db81b6220409d821f076e0614581823f0bbe16fca3890930fc22c4c1fe41859606023435287b90f021c443f08417030a089c83d8bc31dd6258a0c2c31906361c7c84c80e702aa148c0c281d312950ede581808d0d4a1f0c3b1813b01b6087c46d83b5071a080c44090bd1d5237d4ab58fa2843f220438680db1102267410f8af52a3a2f9210fc6951452386404686eb15c104ee04686a50f721e0448f813b134e3c5458a413b9102036c3868b2b14522c0a06dc21f076e220434a82570476036c2f892291c32023435287b9082e2ea43788bc312c6074c09d46f18f36517c5e58b7d1cea2d4220bc41713bd17c611d88db17ae27cc4b980eb120d0ede182808d0d460edc44086950476200443c8bd70be22bd4375c23915ad17c6873858f811a2f7c5f286631709087e182808d0d4a1ee43c08747123e163c4d392f31546095c10f80db16562c5411c80eb161a2c6c294934707da2c2437891e68b1f1a8c1db8b2b060a023435287b9110208ec4008b0d28be2c5206dc0db0b1d17be46e899312990ede11e88c906f104ee48380eb12d104260ec813b027a16842ce8109015e12b437585f10bde0cfc7a983b6963f0fa429048579c7a215a589cb1316a9036e06d8df911bd1ea604d87a893af1c7c56b49a9935207644eb48d791ae50849738b1e93fb16ec4fe44e7816a139a034c0a500d124be210892e96c31b0c7854b538ae64a0a5a1c5711f2125b6049896c95bf031c7c44acd803e3e1a510c5bf14412ad602f8e78950b2a1431846f785861bda546c5151c19270e014921084970afc12541df8162077a497c447125d26de1658ee28deb04dc37a49a38d323d4246bc9a311ae07644e8459b82c6222220bc08d136e08e44e1425786da105c11d869516060c6438f8257151a0dec07c859b1b252ac60399214951b105c11d831b16061c7c1b4831906ba1a5407f8a6701ae035494d946d214d095e20b823b16061c7c18c869504ae098e07c8d0f14ce098c6c94257951a105c11d831b16061c7c1ae8256951b105c5b4808d15192a4eb20946688370ae415b82f505290f9620d83e4882f57ec20b4a8d880a2f5c6118b431b352a2e2a4855512a129460948f4e925b14546c9441786da105c581892d184628a44f7c08d13d32f5c4f9911512e5278618c899f8d2a476a4c7c41b0639105e1ae8369131e2c0c18c8419082e42fc95881631bea2ec24c7c98f06da02344cf8ae1222a24424e2d13b2069266e0fb85772b62035c0cf44e18d86) (q (ReplayFast.packedGroup 6 0x61405c822b07ce287c1b682630d920f760c2802f080a13ac2468e6d0d062782131d19f158908ae0b9836f06da08ac11d80ea84bb4a5c25f8e6c845708ac0c2802f2222097403f40eb8e3e03aa12ec575162108ae05c8185005e0da4589825d063208acb07893d252e47f490685f884bb24f494b920d15d505ce1b7836d06d20cdc0b9805b011e02e45dc8e5482e70cdc19c836f030a00bc1b6836904c6099483581731b6e02e403b807f2222364c2ba8b1107fe18ca0b9d06b143e0ad45a580b91dc641ac115825d0f5605cc1c18a0684bb269c720841f013e0972131c33706720dbc1b4827304c651ec15582f51526395405c4263830a0ce4139802f06da02e4771822b127a2c4c25f9612845715d4251929712790616017836d06de0da4115826f04d206145f2857726ba098c0d1833b03ce07d48078fbe84c715dc9ae869502960cdc06180f900b6067c2d880b904c610146f6934f2151098e87784232696486c2959206830b08ac137836906de0db4138826917ca4d7415c81850d2a0cdc061805b04c6392405c80930d2a170c4d38f2f216e108a131c5c30d2a27ba115c22b04c61a744cf426384560db448a8400845708ac017836f06d2145c11d82630e3e02e44c7833b0d0e15dc34a84c51626425c1c592a30a19098e11583690a2e0f7406d836f160e08ac28b823b066e1a5413143dd866e08ec34a85c3017224f4191804507ba0f6c2fd862e8647170c12983228a2f0da44b1822b005e1a5405c8517162622ac1188335006522ae19d88ab0d0e12fc9ab48ab867622ac949918f2431145e1158b37066e0ce42e183690d2a1a74347851715ee094c0224af784e628bca4449ef9cb2299a441c09f1bfa51723d7c2531cb118de15c82650f5d08ae1b7822b160e08ac1b78c370c0e0c641b6802f0d2a18dc5dd8e41212a429c533463786da3b8c59b422b84560da406d80b90c0e0dbc1b680ea8c0f1a5418c871f046200ca26cc4d904e517f62e1825320fa17f4462863689b328bc303422b8d2a0da41b6833701b63904019420d970e4cc45f441858e3e220a0b9cbf31bfa1432017c36d06de0da40b98a1f030a4d74138826f04d213640bd832b04a23f8c766901d1fe200bc8c6829f041a08aa2afd60d1f69136644183190e3e016c88f94dc830b0dbc34a8369030a0db4362825121022c220c2c36906da080c1b78173143e1a5412888831f6a395c18c88d71c4e1c7c7838227026625e483c8fa482e70db41b783690abe09c4137826915ee05cc05c935d0d8a09440c2833b1e7a4214740840509b227bc7f1901d1d9a0ae414f8a06830b09440bd80b9074a4d740a580c3030a101426c89ef1c8e3f8c7da901d22ce3b3257bc36906de0db42af826f04d2220c0b9c6c50d2a0c6438f80c300b6023c94d80d71b7205cc840840504a202e426c80db1cb200ca0b9c0d7011e24b40b941279636049c6f349ef8c42187c57b496386de2f922afc36f06d21b141b6869504a22c2477a836f06d21a5418c855f046200cc5f245f9803e2f0a2afc36f06d21b141b6825116121a5484083190e3e269c7718bbb017224f44f78963211a12fc139929b216e17e406b81730abe3bc2713c6c504a22c248408ee321c202e44f7908d1c4e4a6a785d31317653bd605c908101d5136626c83e9206d343e89f840298130bf43b5866b1a0a18ca17cc0b915c62c1c6048af907da036c17c8bdf15f90a4694b82910042343a5f1cbe315c62be41f686c89dc7269c20046c9960e244c57c85d30aaa1b2276cd08b22a6016a754ce4114cd3a2eaba83149cff4d440114e49a3b639242024883817203ae4d08ae301d6220a73ccaf907da2b8a72ac0e71105392620086831bf1391e128902881d703ac4894e43a5aa16c271ec5810fc5388602b900e9c330fd423384f501a538363528ad595aa1ee25a8c1670ae6146c237856a87330e645a84dfd813e506256acaf915c6517c56a4dfb8b9237e67108bb69b27024404986529a1f17245e94c8385aa0c52624d29322ca068a618c61b160930864518540980f114c21180b8852718ac1494bd98a922eca212c6190c3e307a211c42328ee109481c842b206510de05c94ab0847108c8929037085a40c2212c437084a412a441caf9160e2b8c604861f07da220a1f4cc0707d22f1a5e6cbcd17b13026583854915c52e6630d866295e318d4578862e87d30fa41f68b98980f0fac1f68b8097ff15bca2444158a7e429c20a8e6c8adb159c2b689d7180e23a25f8c38d17e12016402902e92eb183c4ba49858c3626125fed2e917912fde57c825b160d2fc6491960d24912ee688f929a95ff2ee457f4be581b630da5dcc6210c3e25924c7c0db160d2456343898e8faf1f5c48a48ab863222ac7108bb897c72bf43098af88523107c9ac9297013e0a425efd5810b8618f4abf4bd3aa8e18ba5e5c09b011e0c525e1c17325352eeeab591ab070924764ab891c97731a2c5db88aa96872d0c0114b5b97b6151460a480596b620125dbc4670c692ec62a6895e97572e5c627913918912e9689a8f5f0c5d2e7610d87d110512e5e8108978972b3ef44ba4b8b905244e410d4b8588da485a48cca4313f224646418bae96fb186c30a8be296b7185430d8c1e96a32e5c5e24a3f9466187451f4b37962602e2595c029081129467838a511cad2c6e7898133025a) (ReplayFast.packedGroup 6 0x42418c8641152618ac145803306da13dc8ab86b3176a12847ec83e707ea01940478bf3253632840aa8bab17f61aa43dc879b0bae1c4446b8187139503be017817306da269c12687e1234a140413880ee849b0db41b7836904060934147807f12310a3e1b7824d06d20ce4017817302120c643208a930c5600cc835869509ee0a3c33490e117f509361b4836d04060ce40178173021200cc18c824d1d620c72126c0e70c822a4c315828b20d6093435482e30f7209cc3c080571a1251b489e80ea851f09cc33c91332a7d05ce1b7802f00661a540b986bf289a2fec1478bd901710a3e05c84251b8d05ce1b4831906da0cec1b7820304a205cc38f826f1dae25e412882031dae25a405c861f0abd05ce1b7836d06d2080c0848319005e1904549862b006641ac19c8ee302e601fc48c89a726b23b8c0738251049a0b8c13980c3086d05ce0b982730faa51ec24f4173a266030c24f410986da042411f92390636264a084c36906de2f94084803306d20db418c833b005e0dbc00d8173044e0ce413584c50ce613445fd8b8b0d521f043cb828f22722fba147c8d70b423012131c20311ae20a47428ed711d905ce1b4802f02120c641b6871f02e6427488f844f253627341c2424d8d521ee43c0960d0a46452c58c41738e3e00cc18c836d134e0424017836f06d205cc201802f0212006c1b4836f06da0c64019871f0636302c139817301ce53d419d869508b613442788c0923da51b42bd90a72c8618bc22e824d17ba30a45d783f10eee1212126c38d0406098c1268bf1051e3e9c722812d1e7d09361268eb12c1a491a147c20317e24dec2e88a0484c7080c46b88291a2505ce073801b09ee116c33783e70d66098c5fd8b9d02e504260198319005e0da41ff828f047e48e4a388108851f0dbc1b4828f17c90426605888302121bb2147c02f07fe00cc1b4836d06320cec34a828f0d7e49e4338866f0b4609ac38f89a708290ffe137909d01861c7a147c02f00660da41b6831906760dbc147833904d609843399111098a080c19d82511dae0ffa262c0e511121f3c85143ff84a219cc8f7820311a61314a7284051786007caa983fe898b21f4967840107ff24f43eb83fe851f1c7c1b4803306320db41474415a3fa14fa1ffce131f3a3edc7c58fab1f4e466421489b6851f0cec4d38fc30c5e4a5c29f946d11464a6a0c2cf5f252e14fa084c09b051e5902019c36f06d22f9401786952b020a2c18c8032805f0da4017896281ff4d1c2348e6c805f01041b4836f17ca00bc1b78b0701fe08ec1b7802f030a0db44028afd160a1a9c3df83a712262b8c57c854d0fa208e41f38adb02123bac4d040ff86de00bc583836f005e06141b488050d4e1ee43df879b074e2bac5038afd160a2b8c5658af90fa241b498683e709a2431c56d402f86d20c2c07f828706de00bc5fd425786320da419c80f9008a1f3c12b43dd87e24fdc98642878632059c77f880e805f06141b7802f0e3e089c402907b17d108c638f823106320da44448acf02c62fcc94d807b154100be0c2830b01fe0c64017836906de0db434a80e7067203e43e78257008a2fa41ee86a70f721e6c1ff8e19050d0ffe1ee86a70f721e6c362908107fe0a1e1438bb28827250c4a8866312bd0ffe4148bfc87bb2df45f6861117cd0c2e18c836904760a0c3ec82f51525095e72c828b049e2a4a07fc36906da0c6419d818506de03fc38f822704de0c2c1ee8bfb100a1a9c3e1876320f6095a1eec71f04620da41b68319067615bc0728e3c8617080c1858979100a049a19dd56b2536071c1c2430b86161f0c3b187b9100a4a8412b40ff86320614017836d06d22eec4d3833b07ba03fc88f929b013a51b45ff847108290f7618c836d06d213d488f929b070a0e24047809d28da217c2d8433b830a0db41b783690406201418ed60d1a310c2e3548b7b0d4d0a1e974930d0a9a250a131c46921ca2ee212bc9e504ae2cc212ed233152506161b4818512c508962e194c2830b0db4112823b030a0cec017868708320c72112c25d0c8e192411285c3005e098c1b686950d3a106418e8b6b23e65334b0f828d23bd098e11285c3005e37e41b686950d3a106418e8b6b299a008a12ec5c3298600ba115c0c91d15089630381858d2a0ce419b8185064600ca0c2c25d030a0cdc19c85c3005e08ac112826904c63c749df426381f21a5468794fe844b03e434a8201044a094c1318457080617f48c4426388260112112c36904e613640648413044a0112115c3370672170c34a822b14cd09760c280f9005e0dbc1b486950af21adc3628e19008a094c18542258b86094c112828729dd08ae2e187ae830b0cdc2e1836d0d2a3aa20b9c6a90f721e042948bb281d7148c5d9402f86d20dbc5f2802f01d60dbc0c2836d02e64d741378269045648640fa805a84574d7419b814b018602e45f180f90f9e402405c86951cb20114721842282e70dbc0c2836d017205cc115919f07ba1eaa115c3e7143e1b220b9c0eb005e15dc0b9836906de061405c836d045608c412e82e717c50976589893d0b920972115c0b90e3e2f8a0b9c0eb030a0da419c80f9017205cc2008ded080a0f64233887d0c6a39b46c9906b098609cc10f8c8282e703ac07c81850f9e2c4c12e893c81d70dbc1b48be506de0db40b980b9045609bc075422b86de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc483589708fab18f40b947af803e2db22aec33f0ab908c635f82308f5717245db479d805e58823c5c3af12ad1da604f91128d4b15143b44093812638ca2aec2c90ab9139605684e485a702ec169452183161a943868371005e01fc3bb852110511dde4c58a011462571c47945218a424f8a386c3710d4a0c3c8d284248d4b062c1b886a50f721d1c017870d00fe1ddc290c52119491dde479898b25e6280238fc79b0eee2d1438f477794de2a7c73a80b88e3f28ec50b8e75143514865a285208e1b25a44f292f315310c2e1858c4d28991bb62a487948dd730443318bd685ef1f649ad82f7115e443c34587cf02c649ca364cdeb221e11c234fc3f114fd0bde1418247070e54a426482f68d0f0a0c91d9641201e2bd2323d6271435181eb1386068b37089432489f50b12166a303ca311436198c51245fd91e6286c3578a248b47589c53f458f87d602e2290c99700ce29ba21bc8af0a4101f603e8e770cf10ff62808b60846314042b78f4083170ff421b82310b46062c35186c50b1e2baa21bc5a307fa10dc11883c10d46062c2fe42318316168c3039239086e237c56695910bc608c4323830516de3d8c9f882db2629191e2f188df07ae0e841cf879d24c60c143399135099a4f5221bc5e30316168c91c813f15ce08c42d18607247210da303c6a303160ff42d1815d247217f6362858f17e917e62de86350d3e57422e0cead14ad168e91c802f07fe168c0c5d2390462062c5fa45a3985a2a8c5eb859d8f2a27ca2cdc4ef16c110de1fb8895086d148603d85208af707dc2bb950c8a4307dc2bb899b1eb5122e08d89fc87fb0d8411841fd83d607f21ebc3f7159d08c691c8bf50a4208c491c80db160615cc9ad8167091657dc2f083fd07ae2d8a290c2312472267491c82310a42036a2afc02f149d005ea45816716a2219400b8e251c4514a62a28b90891715cc56681672bee17841fb886106d6122c434827f03960e6c70745218d26522a28bc54914c513ae35387b90e8e29f419744dda3463de2118d239046200bc1ff8aa309b31bf41b8914082eb11a49c685711bd639b4267809d02e913561418a8489a734948f544c5838a028225ec69d192907a60f481f91a11127e234938d1cda364c2618fd8890b15145d8445d9c561bbc33944378d264cec2df85c0884b2a2c5ab854d12651056361944c87ff48e404643e98ade159a00dc63d00350f76ae89271051a027c88c4391811e538218bc31708aa02e21c7c28115090dbe23180a086db15cc0b28dee86c7395c4598ecc86bb2e3c5c0854712810d6e1ad855312910c763458e4e86371a243174319a1a23822185cad50d4d0be68f8808c851f13d484342879cfe2ed2131ced904e509761f487e484af288c5c08067138d09365e38547180508fe09f8b008477008c6e980d50a7508c691c80da841b34243184185804611bc1b1415b95b60f74571403383b200ca084d00f0c6103e62678e6c81df0f9c07a402f86ba00ba019c1d3130500be1b78369005e08fc91c8be4805f03e4019802f01de0dbc5838af906da244c35f86eb2452405c57180b90a96187c70640f986d200cc01780ef06de2c1c06d91c513420db44898bdf17ee03e40e986a70f861d8c1dc82e3234a0be207cc03306d22b2a077c36906de2f941b78369006600bc32b836d01f208ec18280ef160e244c5658af303b2154c14b8851109a2aac1c783912106452c3e08797021226844008adb0b42137426990f4821307642a984d502b503be077803315e503be1b78033160e0da4019836d01de154c2a2895081df03bc56540f986de0da4019836d01f2281c5798913160e154c56581d91556214442683910d52452c3e087970b3a1684256878b280d03e61b78033160e0dbc1b48033074a00bc1b680f904a201047588d8a81f30da4019836d15962bcc077c6a90f861d8c1da81d91225034e2bc846927322a32020c63d044900ce01983690616258a019c0410e1a0da44b18695008200bc43c8369050e0db418c833b06de00cc06985c901de0944208853f28da2e92077c04106de0da414380f917f5034e0208257046100ce18c802f06d203bc320803315260a2c31580d281f30da4020802f050e0c6435487b90f0203e4084864115260a2c315862901a6061411894df07ce061e2908bb2830b0da4020828701ce1aa43dc878101d5034e017836909ee15e406983f504ae0b9a084c02f01f21a54020887906da0da407794f502120ce4135807b23de19c478b8b1682130da402082870d521ee43c08f0b0e3d03e61b48041050e03e401986a90f721e6c10680b880670da418c802f0c822a4c315836d0d2a00cc19d90810cce034c98491b500e22fac68440f98d2a0104017887901de03e419c826b046247bc33985c9189212f431740f98d2a00bc43c8369050e00cc1b6831906761c7c07c87cf030a18ba077c695005e21e418c836d06d221f42bc82570e3e166ca53404180660db41b48109030e01040774187863238ac04f888304ba0c6a0b9c425017103be077871f030e01fc017817304d646941b4836d04060dbc48c802f02e603bc38f826b234a0da4113842100660db432b824d227222e460689ed116a25bc0ad8b32849b03bc38f818700fe00bc0b9826b234a09bc1b4831906da0cec131418786de0da4017817301de1c7c13591a5044e) (ReplayFast.packedGroup 6 0x438433f867d0aca488c9c681c50c8234247338ee88faf0d0c5518177149e1e0e1f98a868c8f589c51e43438fae191c551878302ee29fc07a83ed07ce02e454383430ae211a4863938d093e439427c900e8f0705dc07a83e714961a7e86391112391191e0bb869f0f06589c323898a8f0729fc548854527260fb43bbd50701711a7e0bb84fb0aea1b0493e8e090b71191e3c18a248a2f4a84525822914050fce2348deb048e1a2410243438d1217242e58205194105de2e78176848b0a0ca9c8649152505de01781770c8e186c5d68177048a191c308861f07e6036a122c343048a05dc323861b0c22145c5c689b92b8e0dc449f4517811a43645c489b52b8e0dc449d434382ee01f4323861b175a184404688f9174509160bb824501b6191c30d86110c3e0d0c535424582ee09142f28647011a186c3bb424582ee01f4113913914d105de0bb82450a2e1a7c03e822720f6187c30d8dd111ee02e45b3832d0e961e4445a85d691ef089c6e883af01b601049de480fa112115a34fc07d044e44e447f451780fa089c83d861f0a2e089c34f907a8a2f01f405c91a50a0248a4136918508b509160bb83af0c8e091428b41778c8e01f440788f7122a089c35181771ba124563088b33011a186c59d88f98d7e23e247bc80f0c8e184430d807d044e23dc48a8dd112330dc45b34915811a436447fcc2b1ba123de323861b11ee187c40788ff288a2f6a47fcaed0171203e323861b101e0914529480f8c8e184430d880f011923e697f863d0b86097ca4448f78c8e186c30889ad011a23d64f690d913ed191eb11807d805e01f204bc0e90df901f604b818b00fa191c54c88eda7ce2f22323c18b00fa279204bc18b00fa191c04b470d863e234a323c64713ca2a643868bc925f203c4a42854927b602e445ac3e70d464c0c402470d97924be42a480b904622fa2323c9e51532408c5e44097812e1a8c799818b0e1a01f601786471752191c03e80e911da414c45a48ed8c8e2b6a469d23721d61f62441c38d05c651a2323c02f0c8d1e7626d87408c8f01f407488d301d21bf42c7c3650df10c2eb138a0684b703a41ba407d8616025c03e80db04b6184430f83f3974601045a4434394d2010452c425b80fa00bc3238a6e80fb01f430f809701b6091405c8041012e184412d80da848b187c06d80b90c2200bc0208a9e80fb01f442f809701ea0fac1f883f32c4e195c01780db0d46163c55c86a70f6e1f0c1bc87510ec6016463b88830f3a0914132834323ba35da3cec02f06f2016463b86571a9e1e740b483050772499c4c0488395924acc504485f805e103203ec07d06170c2c42f861b1759191e04b80db15b6414c323485f91da0c2e017830b0c36025c06d851710be414c582469f8c362a9c5ed944513ed0c2e07a8883005e1a7c1f8809701b61a9c3df83a7061613ac1418df117b51a7e07a802f0d3d220e0c586a311062e4c476c8ed0dfa2e0c07889ba91db00bc537488383161a8c402888301ea237e1f88bd091a71a7c07a4883805e025c06d86a70fa21f0c1f887630616220c58c84eb05061f6417182f507660e341239529267e27ea441c02f14fd0c2e3eb8a7e80fb025c06d807d0c22187c1858ba300362d22185c61f012e036c185801b01710c2e308809701b60c2c12dc25b256601fc441430b805e2a7a03ec09701b60c2c959807d005e22d63238a6e80fb025c06d86bf00fa170c31e948904ca4bfa03ec09701b64acc35f802f116a140403e80f5194a120c6de48b58e3e4f8a185c6bf03160c2a455c54f2241026e04d82d904192226308861b1536515451b488393da28ec114948090bf27dc520822900ce01fc643480f805e2a9c86c8a9e8eef00bc53590d914d1198e0178a988a53186ca2a8a408a4314a45c145178c362a9a206ca9102b729fc3318a6e812f0dc404b815b01d21f9204bc18b005e056c07480971531056e0ad802f0316103428b85210eee186c414885e8eef2d9c2f792f68a431f9428bc40d005e062c28b8aa70c362a62206c02f02b6062c206880f011a49fc31e852100fe3ac43bb885f8fe64bda3bbc1050c2223ec63d8fbb0eee019c4f6480f881a1f9601786f90df9103618786c1005e056c0c58517011a19e493f84d10c7a3ac435487c10f2e190c54488f9081a2632321c611153d145e017818b0c8a2a62277c22900ce3a22228c8f511ed07f653f8a6f0a2e08e20adc36102b5025e53f8a6f132e025c481415b805e0dc422881fd0316056c04686430fca170c34e880f0c4213bc05c480fa2f225923f2cbcf0fca185497e8bc08fcb45e45e7464395362a5434e862101722a0c20c858113cd11461b881fd0316056c30f80b9011a190c22885c30d3a13be11284190c92182420c86c304d20994a6784ef03d62772228c61b0d462e4c2288985179a0fc42a6924c8c87186c2f781050c86330a3f0c02f150d056e1b8815a8faf589c3eac6fd144a03c44c5415b93d200bc0c5815b0e1b1fcc37e8a7511f21534974415b8e1a00bc2fe86f906021f640ad470d805e19164818a7f0d5e29ba2fed6270bf9190e53d854d11fd148618093a70c860ac2283d627150d07f60c5830f03fa02348d287d524fd07f618785210e1a3c4491483711c2257049ae850709e618f432280a103fa0e747b141fd8d8607f41e54521861e14847c18f112452)) (q (ReplayFast.packedGroup 6 0x3fc07782f70d4615e406d851708d24d1c088872f12b2059440094ab034e38da290d0b504d6387228bc0ef00ea0bdc06d907b044e387403a8add28222b9207fc4e905ee036c07793bd0a0611a424280ff0b86106434e94cd15e103fe07782f70a0615e406d84690e5e05943e780fe8a07140cb138a808a0728742a28a2689d30bdc07786a30d8a0d02242c5a30d1214821b1c075052e04940bd836286871aac3dc93290686589c53844378826141a206c5170f710bde017809a843715cca1387e2834f119c1fa85c929bd044e24292128137069c04680ef0436044c04d82f6875b46041a342f781de086c0d3861f017202342cd91e2822703bc0d3861f0436044c0fb86c3017227d45b084c10a0615ec0e283ad0b0210da10dc1a7011a1844077821b05ee5704206863d1a12079427495de85ef069c30d891906e2069c08986a90f721e0430d82f714d64c1c53d42f78d521ee43c085fd260e1aa43dc87810c3624fc17b91cd270517f630d8bda8437069c04686110c3e03bc2fe86c106e20c3c93f90d90cf2190410d860721b2498c3c184e9873a2bf2089c0ef034e044c36181f70c3e3cb405c411386e2069c04680ef0b9e044c03a857909d2566a089c3710bfa069c046861f0c22541c86c81130c0f284ca2a8a5e8bfb0dc40d3861b16ce069c294c61b0a522a9a2ecc5cf1112187c1ab80b88827058c07b819c877f55ac29d43ad861a0f2a0d3c5cf01de069c1d683bf082613a42bc81ef03ca01d418093a7263e089c2fe86a70f722a8c98b80e70342181c0b395db0d7a0f9c2ec8bf88c0f2a8c98b93c915c117f67088b772b8113a60f981e506024c7c13e80a108c6433ca9b84e916e221f4200441381de069c1df80750af2104a2dacc710f92327a1dfc3ad01de0efc4ce450790fa18c41458022877f0c2c0d380ef0a0e43341df85cb0b922b3a2d1c4691ca1141e1d680ef034e0c2c290850714550dbe318862f2bb60dba283c3ad034e03bc18585070a4315e4234938d209a059c872880a8a1715e423481610ad10eb607781a70af20eb403a81f708270dc4acd43ad834e03bc1d68b6109ea02e41fec54914fe589c51243ad81de069c36183418af2371435b42f7927e03b45bf42edaa2e22ba16ec6a316f224d20d3c2dd034e14841b884130aa61abc5df41a7875a03bc35587b90f36069c56d82f71751069e0d382dd0d561f043cb87b70ea21efc1d387b90eea0eb414b83af07fa142c2d18fed27623f349188e1b097606b416180b105da43dc39d8039007620f43ab83950681168e07786ab0f721e6c17b8c108a17069c1d683fd0d561f043cb87bf074e1ee43ba8297075e142c7f693b11f9a48c470d84bb035a0b0c058884d21ed142e16e8af287fb1aac3dc879b01de2c1461a82f7a6320bda1f7c5a3159d0eb630382dd85ba03bc27083ef01de0c0482283fd03960eb416c82e1160648f4a4543fd93ea03ba16ec1a7017203bc1f78301208a0dc416e839b084a1aac3dc83fd09b34ca45eb43fda9160a0c340867d2a2e1a1a16ec1a701de0b742c08aea87df0dc42fe864485bb245c36185b50f521b4a0d3c3fd034e1bac5d441a781de173c16e8309234a411420281a7073a0e6c4528e10834f03bc184904503ee46942c8837102f602e44e0805b1c2257048c9887919c6345c6cc8c7507de069a206c9c10506545a1fec0ef05ba0c24360837101360ff433c95c10a0a1904684878303ca0e34206841309b21a9c3dc87b70e8e1d441a284132176346226ccaaf0d5e2ae21fec0ef09b227041fe44d986121b0414195170a150ff636083090a15026e86c837106121b042bb8aed03ee411443c867f0cf619f4a25809b00de566a04dc577013602848fc8f25039650547e942dd8e3e0b741fe864708190ff61fe80ee85bb181c38f80ef06e20c3c2bb9045084a28a44e089170af6070c21b80a105c20b7426c858113791c7e38f8aed0c0f181c2064783861e1b0457783ca8e3f43641b884d98e3e1094976438f845e0e3a077c02f01dd05ae74b85ed1d8103be077878302d6186c5fc416b81de1e0c0b5861b01b605dc4fb928b09b113ae14182d309d609123c1c16b01b61e0c02091e101dd1e0e077861102ee2a7c85689ed181a4e745e844eb8f560c9c71b40ef81de05ac06d817709d61e0cb139127044e1f54169c2830fb238743d5886916ea37f41694783954e295c47a8783140123d635387bf074e1ee43cd850720da15c423484d124a61272469c22711a513ae2758a4e86170c2c52740ef81de23d454388f902d62452499c227224d245606d963b224d23e657588f582d6036c0bb80ef11ea23de23485710a2a4d1c397926f038a23dc2508073014234247e248f78cce3f1473348f582d6036c0bb88b501dd1dde1418a9286871aac3dc9329143903be0b580db02ee0d0c27b877701de431a2d1c28b16e90d0e1a186a70f72168c5188a250faf262c9ce8a008b47168c99480b8868705ac06d817706861dde35387b90e8e141c512898b290a28021a1c4691fed05ae017834302d60234308861f0c3605dc47a877709b3441460a434382d6023430d81770b9e0d0c5fc86c3011a13ec934950702e50d0e945817682d700bc1a187d709b205ac88b912682d705dc575846920f6089c18082b1156209f41408b431cbe05ac93780a101de3caa45ac57108d2) (ReplayFast.packedGroup 6 0x105c59243d7844e0a4a1b6c2592ae20f4c67f42d985ee036a149c0e920f5057610a815d052613dc24f92010b7a219a149c293093d0abe31f866e85271a4c43c815d042a1b4c8f8829308960abcaed83d7139a498a157c2932526057410a86d323e2218414695570d661b04844821b06da03fc56f959a8527057436991f1042a0abc1eb92c9052619ca157c6d302ba08548f8886107ee089c1c682d921961bac31f87070d6615cc33c82e3055e21640cd905501ce011460d87a70da2044c5fd46d18e3a1b441d9875d0e8e0ccc554471d967a2c9c45e8b188e0f47c443085bd0d261adca5e952f1bb6023c0de950c8dd719bc33986b30d820abca5e819f01ee06f4732415da86a057424f46d3827e55b2146c215051a4b24b1a956c893f0854017824282eb15c40ba849e8d7b49cc3458dea8b470fec0ae40718ae611a42d1904d21ca19fc344909500e11a6e8eb876925691a1e7ed82830f562dd443482e10eed199e36186538d2641d2322c4190d3a3982314c6551211123e05a90f50efa0a5c23d95b48567123c35b41359dae0acc3148f35026a37a2314c2b31bba377a09bc27d056d04ae7798de1026e04ac6f94585834616140d04607ab0e0e122fed35108e117dea9693e88bb31acc58b81a103721b1a2ebc4c30ca516d672e818a8b370c0411e88008b0f15c4246872e8b0b06e4732453f898639b20f4c5bd03d255ba294d4710d2616f4294853e8af751c4585453fa8e248e49159557118a47c2149d07f0c520a4caa5452f8b7a4e32294c31f1c95145e73384a48a0727942818a988a0f0fe444a450381e22f22249d57515ad119e23780f904350ff651180f113110e7e1f683fc86070c7c91b9273073e119c34383030e39119e0b187ce86830afc87e432186420d02231caa50c1e2a72228cdfb0d3510de47b88b4881b0c7c91b43fd8f3e175a1c7c0b928c21874773436f8e0e008a1a0c22f1fa9093e937846901f1069e8f684a0803309fc00c418797ea278c57541798aee07c42dc40ff82ca03dca5e40d381de034c03a80ff0af20bdc06d86a3005e0c14400931f216a089c13e817909ee13b405c861f0d4e1ee41bc8dff01ce4c5c527417981a603fc07782f701b60c1498f953702a718ac33940d381fe034c27b91e101fe034c27b84fb277a0bdc0bc802f0d460de407780ff01a6054c333834082a703bc17b80db01fe034c27d818709fe13b427b887d083e069c0a984850d163d7c9f641a78af218bc31995db1422104c3e7415382a6078c1b7417985ee036c07f80d309fe03bc0bc8469034e190449341a788d24e34344922302ca1f3a0c3c5c32b0218f4b0c81532bb6118c50841538af210da069c0ff215a145c069861f0172054c06982f701b603fc30880411855034e17b80db02a600bc07f80ef2b6e034c281415382a647846e3415381fe0bdc06d80ef2b6e49941f386a90f721e04069818681ff03bc0a98075034e03fc17b80db049e0c2c27a80b90a921554290890c861700bca9b846306c6079c297424f81fe0bdc06d80ef02a601d42bc85cf03e24a8c0cf80f70f9e0e3c27a8521251647a47b281c52bde14fc8cf90cf08ce4a5c71b83230045054e0a9802f034e03fc18584f5034e00bc0a9824f061505e60178178861702e447384510c3e589a127c0ff05ee036c0a981a701de0c2c0f381f5049e0894206424f81de03fc18581f503ce0bdc06d802f044a0bdc06d80ff251603bc2bc81e71c32093c2d7817910d214a494d430b81fe0bdc06d8153034e16c41fe85890616103630d86a30b9e26142a68bcc87fb03bc17b80db01fe16c470c802f0b12093c185c5c329863884a67424f81fe16242c382f701b64a2c077850702f31034353415381fe054c27a802f02f2069a0a9c1a7005e054c0bcc0b90c3e0ff20a9c0ef05ee036c07f81f12a66093c01785790b9e386402c81530f9e008c0bc82150a5618c4932849321fe067c5ba8e0482f303fc17b80db01de07c470c85792a66093c02c815300461f3c93290e3099615ec0cf81c502f257f4185457b8ef2124c139825301f1054e07b841302a63d940ce41a7805e0bdc35181a706f10d8e03a85792b324a8a0d3c0ef034e01d407f82f701b615e40f892a3033e035c3e7838f09ea02e430f814f06c50e3e8ce9537043e11a41c7452f90a6256413e931e8a57090c10a91b8834f0bdc351802f034e0de2112d00f044914a627a8e19031e058c990830a8a0f21a41858163253501c6854862f0c6a01c4791434382c60e220d3c1a701fe0bdc94580da834f069c05c861f005e0d0a0d3c0ff01de00bc17b80db0b9e13d402c9533049e069ca678888849f11a42c18585215201c40508ce90d121f3c0b2960a834f03fc27a95fd01fe03bc0f88f2d05ee036c35884f52a6638642bc85890b0e069c01187cf01f20c2c0bc819f0926093c22982170a5e14ac3ed430b8f9e141c8de83ee849f0bdc06d80ff01de13d4a9981f1005e38640d387cf0046161c2c480710142093c7b0830a834f03dc57d40f981f218ba07fc5cf005e03fc30f80b90c36069c2fb8b66834f069c28bc2f70d4613a60178378834f03bc0d38075052e1a8c17b802f01fe187c05c817b024a01642da813a834f00bc07f861b034e2d9c017852901fd069e2e7802f01fe187c05c861b0bee00bc2ec80fe8223451476d40ff89d2))) (q (q (ReplayFast.packedGroup 6 0x7d20d3c0cb00e6069c0c28539093d07d635b8681217d069e1b78285019601cc2b89203034e090c71f81f507370854961428580e6069c06585712406090c142436f819601cc2b89203034e090c15482859fea13dc2008b72834f15c492e40cb8196069c0c2c76d1c3e06120d3c28500e6032c0d3857106de0c4417e8fd921ca399a1b7c0730196069c2b8828506de455c33886790736117473382df04e644cc251826306ee0d945f2445d82da50dc7d4439b89fe15c441a82e10ad205b4733436f8ae2496c18790e50d0219e41c1839b1ccd069e0b381a7060d0a16065857124060aa42b081f58d6e069e3408388819715c4065846903ea069a111d33b17c907d62b086b70d2a0aa20d3c073019611a42b88465034e4b0c1118df508c207d433c855929a215c42c6876b017644ac25241f580e6032c234857108ca069c96182850b1a399a0d3cba70ad9032e2b886b70ae219fc7d485650196069c38b40cb8cfe15c42b28fa90196069e27684ff0ed63c8c33840cb8cfe394403985711fb202ec33c40738ae20dbc06590e5034e0c140fa82b9056201cc13d8f231cce19d20fac0cb0ae2069c35b83f321ca0dbc94a81f504f60ab423a41f5860a1a0415a838300e620d433a84ed248a22bc5f241a783ea1ac40658571034e439422e83f3252a1b0403980a10ddf51bc5f24517967a305c0eb89f888bb032c2b8921683eb032c2b886b1034e4394039827b242e0282065c3050196119471b8115856209fc01140cb83ea11a41b7847d08ca11842b08571003a0c9c650946d07122174377827b00e613fc15c85170f12045413780ca822b0c9ca36801d19421b0471186bf0406117408a47898ae249748ab840088bb1b040a6820283eb11a41b7847d08ca11842b0928520ee06fc3778801263e430413d88690046399c06a81f5230211721b7c8b50ae251242b2851b06dd069e2b890e50e2e069c3c48e66916b0fcc01782a88a4f09ec29348a5a01e54e244ac56f0aca1774947848d1f0a49bc2ac488d8fd64a1a444c02f120522069ae959a90cf00fc120483d847a1352405cfc9031508de2de8deb046e458c23780228fc71a4c01f821f2916036c18f9513272905de03e83d702ed035e06b958a8fab1d641cb40fd81ae064407e47d3a5fa2f22121c0210485118e54d84628f9b15d4a0647af8c2a449a3b4c4cd0986114a3aac14314ed1b9e04882d515591b2e315907e87bb3f5c1ee46838f9a4faa32ac0b122e5176e015804c828303540a085da8ca7194c3aa89668ca718444ba461796ce2e522f7c47b00f9176e01781008b7f242c373459b88be01b2288ccc70d6d093e5d3824e88eb399c38b441781d2589a116c075239208b49c690dd0d1619f434186ca87f30234893436b82ce0a0c3ea43019cbe54f40114241847a062a116c1650a3a582a10fc485027d07d601f914c83ab08bc10d413b844e0ffa06cc693047a178c09d92f10d1648e4ad28eed007e3b545b482970b9e1adc3298ab1092a126c431841b01b2016c3d7802f020a080c60581d503ea17bc10f84171f490756082820311f6087c0ea891c843f3b747708edf1bbe3b94223822c83eb041410188fd11b63b9476e8ee11dbe377c30b822c81b308f42f18693247203641718653027600fc01781f506ee2cd45518c0f17aa4f4c4f841f5a472079e1b280da82770c0406c40f78ed2379206cc6b709360ae201fc03f20ee4a8c06b823d10c500fea92803f01b201d42bc823d2b4a220420d80f7283903661fc85bf270d00fe34980d9007e008400f9097043d00fe01780d90d26425c11e803f003a01d406c82410b36106c5b4886902c61ebc303403f80ea4c2406c85790276118432a90b302020dec01f81a0827707d40f3869308ea4db42d4942706d6195494640d98fa6166c349813b0fa6166ca96851114420362288d537018e144206cc8810b3654b423c859b00ea15e434981650a3a509c0d08adf037e036434c919d1cca1a3c2ed88008a2354dc86783fb0a211f5656c8fea8f93039ca1c47b79d0e558a3d4c27f05164b5a2d3c6b300de169c1c5478984f60ad2293c88d043d13be4469536830b05bc0c24443960e034c57c426d8c960b7c8358af483f343b43534015802a07e405c40158d7e16bc0fc85771e36005403e826d1629005600a86bf127109b613686788847108c3c485268847089c99a401583f200542f185df20ba46d49f640158e5a1afc2d785771e3616c439e83051c6a07e4202856f04ba108c2668ba11c0658fc08287eb1df63be477b801508862d1a211c4230bc629845b28b471362285412e84ee83f316c43db81f92c7e469417e87a88f6f16c435f85af0aee4694188830f03fe06f40dd87a706f2099463593328f53438c26680a08f3f250c4bb84db12bd1e2e260916c88c7118c54b478385ee2a621aac6a301d20bdc1bc40a981520d5204dcac701362afa1fec3fd13fd0ea61d481f383e60282085c15d0bbd033e067810a850f008c8c482868efb15dc0fb90452196067a3bcc577241a160415985ae89ab16f41e0828312fe13546ea905283a7074c9e84769a7523bf232ac237004518a63148655156e151c55d471f82262e5a38ec9c9144a019c5c14707916e048a10bc2171d351bae4a5804a8da71a3c10c80e111891b4615f93b883ab04944d2878b03aa2c8220bc9a903aa) (ReplayFast.packedGroup 6 0xf4c2f28ebd081e1dbc3708ec708660132005c56100ba018c030806f1d4209f449382810ae62e140b28161252a05ec001838b18f637fca7186c71d8a37640058eb90f9e008c07c83d30bca419475e400b8102002c031805d0dea3b1a070c573170a1454037816501c1086e15b82b514ee1612070d52708de15cc94a8691043618fc14090dd21360adc34b8e3880df01bcaf9889a80df226c0378573114e038446380750556136c43b42ab80be018c0308f751ece0aac7b68f6b1efa196c7bd40e19ede1cba037c0e1113605840b281d500de1f3c317863505023c8c10d4477890e21da1f0c7cf1bd5038603a88a301c211da0eac1671095038607088a303aa228c03a83e111463d945d086910d324ecc2a085fd013a038a1f0c0750bf2058c4d1802281c31a6c35c86a101c2063e037807506d6057c0b182830fb222942fc87cf0925038634d86a101c21ab42378f6507b60f8461040e18d361a8445186b9031e064c03a80e1056217c410d802317423d942e69071276917c603780750be243740b0846d201e426a070c18f03261a44140862d004641c407086ad0d1d1a86451807508ef212c0b389a308ed1a6e0c9945685db0a0c176447f86e6232a0b5c8b900ba01840b5869b1d1e3a4423f85e71d3105ae45c868700ba0184752847f02d51a6e02e85e90bd63b0c3158e9e8d0f018c02e91d11d25161e0b3857300be018c02e80610d82496c794868119d633c463f84c70b0e429405d80bd1c9919ce14182470d7a0474319464381a6190c5df860b168202e4214c61f0851190e30580b90d4a182c06982d902b619cc59f861f0d0e1a6c11391270c851a6e50c92b315a51a1e339860b01a62cfc30f8b7f0a12137c6de46738ce6187c45546738c1602e2321c02f14c9182e16c86430d0e19cc02082d90c1600bc34d460b82b6182c5df8a2517b6186c3ce912705c63c3c571460b87e203d430d8b5b0c151a6e5488aa7173229fa343c2f705b203bc0ad87d107e219de5128ae306d62eca339c64311be2f44615860a8c870bdc16c80d301de056c50d858f95b60dac5c3415b8c8603a42c79627005e2a440ad899715462a1c1c08a4e8c8719cc321802f23c21a8ca5595211522034c0ad46738ce6034c30d962710bd190e16c804101a619dc89c802f11fe190a33bc0d3045200bc321ca910c86056a339c02f154e08a45ad8dd08b1f05ec07780e92c4e00bc548817b01de03a453f85450b1e4ba2149c29301dd195665f8cb30cba3322329d07d000918fe8a882b88bf300842f8c5cb050217322efc02310d258922edc26b056917363188fc70c69162622695e08033006409f4587915e0e1201dc03b2c2115b68a1853981be2daa299c7691cd514a600e85cd192913fe11487a089e7089c2da44ed894200bc23180ed179a4ff462044a18ca625ac4b0861b186500ce01988cd11ca075c4754033806617c44be4307869a19da0f5c1eb031e3e32146c6c10d260a34183449f8d36202a23ac0e90d4d04ee86b87bb065a04ec353445d8aa2152c5df412982523d32214c54927250fae35d8af283d706e40f541a7834e2c8a1ecc3810fc50f5e0d58654876f02f44d5439d887e176a1c0c07109090d762a48b1e85bb00fc8ad426785ba0d72126c267049900d601480350da1036611e80d903150dfe0738e9c86f356942de8deb118a1a1c8b1436f9c2257042618e8c86db1bb45df42af8c2a1a9c3dc87bf0e660e9c83486e329a50aa61eb807c851b1a4c2de810b26da1eda144c23709a908c6783901d1cae3b3481482311f690a1e3a6878728c50a161f5861f01e908c60c18eb682d705ac768421f9b4e10a46cc420581d2118c102821f1865088e47889ff01da288a10fc0ed0ca508160748c4083eb1fac07787f283d7063c42b41e9811a30ca0d3c073076d0616893890282db0d8417b4015830a00520a2c8af248a036a065c339020500565fa8b5f005e051406592710c7e19ac70185890029032e0a280cb034e15bcac2816d170a380a0d3c6bf2ac213cc15741458b7a1afca2581452ac20616349944e828b1afc8d281850d26032c43c802f0e5a16f493881a71a121cf42ee9275129e08140a281eb03d20de20a2c1f5028908162c4908b023242420a2c14506f107d61ce83ca834f1afc90441858d26032c2de831f29424cec3648528819716f42ee85bd0bbe061435f80cb0b7a069c2c085151129069e35f85bd0bf24bc414641858b7a48e48d285dd04624b242fc40cbaae64bfa039c073030a14541bf4073805e061403980cb0d7e087c0fa8bb4830b01cc06586bf043e1b0435c86b1005e088c0c281a705160a24899945b1cbe0814b058ca102de49641c083d9050e4cec2998378844715c406582a900e61afc10f82850d62088c38b8fd9017619cca95836d064a24b21b6c0730552032c35f821f0ae2088c7ec871701760a14339952b1b721ae436086b11cbe0db45f24223844615c406582a921ca1ae436086ef1ccd088e06582a90d7e01cc142857b043e37d424f836f09ee161c200838107b2088a1b7c5710e2e3f6489980bb04e50aa601781f4851315c4234818521ca12841448e668447032c36086b90d62088a142c01d12a907d606586c10d6201cc15485150b1a11a42328e3f10d24b94350929a834f11a40c2828b243d032e03980cb034e15c410f816700e2)) (q (ReplayFast.packedGroup 6 0x210c1b587f0810b230403c83af0006021403e80fb90de0dac421408580c62244460800300f2211c38680d280c72304001806300ba11a41f9802f109220840fb80d300ea03a47644045810202142e788c1008a21ba042c05f0e22017401f80fb010a49043fb40fb807e00bc46083f303ee20e2040c06f028a069c040805f00ba01e439980612486089c01787470e22093c413886f248203ec199837f0fe1093e119805f118216f4388805d049e225c41984691cbe49045788e510ffd093e02f88c10b7a1c4403c80030d46017400a85dd0b46093c91692411521093e3fb807301f5069e460806f0b7a1ccc388807900061a8c02e806110da20449218887002a2efc2ee922d0b461fd2037c73300ba0184458806f11621ccc460807900060174030808102b63f9c92182a305c600bc413882d154e01cc27d91a508a10206406808100be204c38888c100ba490440483810fcd051691c88c081b3000c23d80d9028a069c0c588b0834f1d1c399822703aa00bc0b5c32d100d051623d8161044e05120b0c8c100f20ebc001818b00fa22441b58848828b11ec3a3802f065a2304417882d046e2082070c32d105501be4088fe700dd03663ba8289111d0216017882c80f301e442a800302c20bdc4584079828a0214001807901b21aac07082270b6a02e42a4888681c300bc0a280791066000c89380d9805e20cc00183ff044e08f40b2881880f301e442a80030d8251ac93f80d902d6038404680e905f24364844908f234222e4b02868682d7000c031805d07fe062c2f1848d23423b220a2c00310aa021423a82f700f20514448416580ba01847a341458006021435386210172021400186a70c2a22e404686930b862d5434e841911b101e6001816100f2051442a82f7115a1a4c042841511421aa42a28886828b000c04281451ee622e20a2c00310a221540b082f70a2a1a74458905d0b7649dc71d40e1810a038203cc00310aa01e404280b901c2023430c90d9117101e642a950710aa0d84042885500060bdc03c8aed113a0dc484187dc81c31a9c00140798d82000c3498313002a062c9b6807901b251ac93f823316aa007c070808d05f216f486c824f1e3e2f4cb02816a81c3018c02e80611d924294752408590aa1ee40428165034e09fc017871101c20512144c06300ba12220fbc71100be01740fb41458d82000c02f806300ba0184417884910fe01cc92087fb0ae6059c92d8c7f1e52161c3408cf119d6131c5a89509205a0514156935a84ff000c0b68890834f000c0b688ac82cb00bc42887b90e8e1c44001836102ca1b0406c8747034e093c039882d00860cb2127c5bd00061a8c14686930d821adc02f805d00c201fc12793f304fe17342ad8e7284ff093c315927e849f000c351828d00fe062c2de96190c5e22e4b0291f10d0e51acaff91b4834f000c36081a7049e09fc1cd818a84ff1b0434986b70006069c127808d00c60174764849909364eb417f9446849f000c046806300c240120d3d3f3034d0596001805f00ba20cc19688bb044e062c33388872482225c24287fe81f72024399805d00c203ea042c85502c2000c17b88b1005e20e434981650f721dd4031805d049e00fc042948b0782227c2438874849f1ee4388805f00ba093c3fe92411109093e3dc824f0e8e514c26a424f8e22017c02e87ed248221120fbd2410fd9075602e80610549059600182f70f721ccc02e806102ca22a440b802f054a089c0c5888500be224c388800300ba2a8c425924107b21ff20b2c81d03aa00bc0b241d580060bdc3dc873300ba0184152822703aa093c399806100ba0a94113800305ee1dd43a3807d031615cc4248871065e059c91880e7033a07dc44e424f8f721ccc030805d054a089c00182f70e22017c127884907021fec920887e849f000c3dc85bd0bc2202c1f3888f23fe12aa0eac003112216f41ff85e1101621ec1f3885b0a921b520b2c00305ee1ee4399805d00c220bc07d85bd0cae1efc1d3800307fe062c82e880b104a20b429785710c72198426f8a910d86093a0b0c36110a903860b68002810b1a4c01f948b108648c45794081805e201a001c89b009a000c23f8855010a02044534085a45a1c4c86b9485111d02061e188ca8007000c401406f805e20aa026c02f10710116421828910e1000e465847f0e5a000c44d400f81da2efa001c851000604fc1c08855114e2074031805d00c257cc46392430e721dec23b400b9cf22b42001c89b00de000c1b58167156a017c030805d1ce609fc13d800f005e2d4c0b38ab50ae6067c02f806100ba39cc13f827b159a0114a0a94cb00150116508846b2165003e2b98167033e2d4c348803f08c211945088045001611f40df884101421a64877934f080214a406a918080172d4ca138100800700bc001806f00160584460806300ba0184234822d26123a845bb837706c5002e55a84691181000e2b9929500de229c001819f118e21dc55a805f00ba212c26d846d120e39ea001c84b00c6003c037805d02c2018475092611d66000c741920b00160382001c573252a20fc1d881cf02ca01bc348800f26da1ab4001400f914603840ea40038a2a15cc031805d00c23a842b28eab044209c41678dd9052a018c02e8e8300c23a841408003004617241f284668007003c001808500c601743e7802301f2) (q (ReplayFast.packedGroup 6 0x406c765819128f503ee2568db30966415c25d9063010615f401380fb1f62036434790ab11aa401c06e956b0f460cf48db8fee81f7009c2568083010e0224099954d03b61b5c0be87571ef2226407d4157896e12b482485350a5a36cc25990570976418c04180870112129c092814702863ec4781802702e255340ed81570dae05ec0be92070d1e1d5c7bc933f0c4e4fec83780730c9e0e54170902682e312b478184b320ae011c2108b1302d64a447654157804e12b40418087011255340ed86d702f605f43ab8f7902e203ee1ca9026817718acb14404b895a12ec025906300960ebc25984b70976129c14b80bb1b92417c82883db01f64a5c85b852d02ae3c24b0d8ecf02d63edc0638147037603640ff82070d1e16b42e193fb0ef250c20abcdc9052e0354b0d8e391d9e3f9414f829d203e403406482cf0442099418a95e9292903ee25b84bb20a212cc82f83af0106022414b8421089640fc015804f0dae442407d80d50286586c7678a771fca0a7c14e901f201a0324167802f04ca0c547f9866d27720cf471840fb897612dc8289067089612cc82f83db075e0a5c2be8f092c363b3c0b58fb7018e051c0dd81ff040e14042d684f5051e1e9ca21942709d247c43d195eb09d902ee02584bb19cd012e02384b3052e012c05d80fb1e6e3d2c0ab8f310536586c73840fb8176012c25984a701f640640c1900305b6069c06380bd1f5e3b1c1d8816b204a453c78041a7a326461ca4e9024830736b41d7829b1d8e02f48c9902507623ebc0a381bb235903ee07d8d7083030364240416b826600b20acc0c7028e47ea07dc4b70966051414b857d05d6056407d961b07be50c47668ebb011a110490e86df0f1e18942f28109a52e13dc32540fb852e011c1ed8157075e020c313816b092237547518fd1030203ec75a83b11d0a031c0dd820702120a3c94b416b8c4e0a5c02383db02ae0ebc0418ba102d6042c7e88c9f030203ec75a83b11d0a031c0dd81ff284e1c1a0c0c12502861bac36b8261058a3a52068cc9f0076034473e416bac363a8a0acc297008e055c14d8d5e80cb01947e8829b1ffe487436b870b02b23bbc0b2c0d50ea905666ae81591ed200ec0928147005a3e4a0b0c0651fa20a6c012847b091a37547ff921d0db21b94035817b27d647d47b481811ddd055e3158e0129f5051614b90432026042c75f829f05363f74700900082170a5cb0d40fb85c24812070c17b076d02ee02584b3096e12b4253857d1e9a02ec82483af0a5a415c29a901b1b6603847d883b1204e0b848a7834d038e0e8c7818ffd0dae1c2c0ab8f7906fa1a3c99f862727f601cc32740e19b660a5c0a380d90d1e42ac46a900703d60a6c76540d98692037c8a140bba03641242fa8db3075e14b490383490ada3ec41d8902705c21fa2053c4410171012e14b83af145e12b47a69061052e0ebc51784ad04ca3fbc2be84b320ae0b54253870f0b623ec40418089009603a419e8047005e09ac1b283671fc225e401493b9026607648848f0315221b5c06a8229009e300c589886324725242025c4ad052e28bc6d984b7209212cc82b82d50106129c1358fe100960c5405d852d1d960a748038e6f0c561b2ca4b9206809709ac7f0802905aa1c3c7d886691c061e9c0e084e91ef204940a1804b23963c0a01dd56b06924cea016c0d9035a060c0538ffd0dba1b340ee85972baa1b5c0169123075e22cc14b90f901c2484401d8d71145e36d201dd12f052e35ec67b803b1ac60a741638d3704f2097c1088d528077000c6e080c9059e09946a9803b0f7a129c07d81c10141038687c80d903063ff436e86cd2baa06b405386d711660a5c0169123006e038414f829b05ca25146978d5f0216085467b90cb1b19042e10a8e011b02432c67940e1835a060c0538ffd0dba1b340ee88b3005a448c1d9875f0ea61d7439980d90b2e575436b878d22120ebc0708209068a1dcc1509103011215fa07dcce7145e3372070c29701c209946b840e19a76351c5178d5281b306b47fe86d70f1a42ba042c4a10c2e3ac4126860f186502063f580e903e901e626084c480df152c05c40639f6e3c240c18ece80bf097465b405d94da265403389fe809b041403a959a808b4dac5314003800601143dc8475009a017400180450f721a9c30d88b080bb000c02287b900ba22e4a1f88b1009b000c03c80450f721a9c42888c1075e0be41bc804d103a000c02287b90d4e0ffc113816480bb231c46085c3000601e44288e152b0220740268f5d11620054085813b114e200c389922c808b00bc02e8227008a223a02ec74701c2011403787750e22230403c83af00be017444d806301020dac11b8085051220bc92087fa810b017c02e882724821fc2040c04500c61dd404088490512210a040c045047a01ba031c1a700dd011603780450102018c44d408180de1dd44608079075e000c03e8161051203ea022c045010901be399802f0102089c0228775111e0214037828911610216460800307fe202c7e7886a810307543a3816a80c321a48b58022808b230406c8081008a21b442283f310f6011606c80810f861d8c38888c10006017c02e8061008a02140a281a7112200bc416884724820a0c06987f701d201d475241a7844e23041f98dcf005e20820a2c05f0e22230403c83af00ba21bc01788272482) (ReplayFast.packedGroup 6 0x3a40258be90c36190c9148bf880975494046404180822fa45d9804b007e408c4e7407781e207e2025c04104822fa2020c6a300962c740208bb28097061c17b4043817601dc0178a870106010c30c861f17de1e4c5f4404381760d940178a8701b22c7406d804b224e010c5f440d98176020c06c83610d561ee406e80e1044e1e0417b8be917662bac0c5857903de104c64e863b0bc1038601795a681bb00bc54389cf0f2a2eca06cc621011a18645fc90d917dd02ee05d8bfb005e254c54392fd176502ee05d895281a303b486240bb86e62c743968be103b200bc5438083286a2fe426f8bb326de1682041c0bb12a615542a8808317f502ee5ec807786ee2fea025cbb300ee010605d8bfb00962e1c1f884290fa22d645f7804117e9012e35180d1005e012a068c0d301d203445f0815b0a8a28ac46486aa81a302ec35f80d301d200bc54396271456296c16e40bb805e01dc5fd8bf90c362a1c025962720f628ac11380f50dfa26441f880e71e922e1a03bc0770fc1021ea1d89ce80ef021c4e7807701da01aa03bc69128720fc45c390810d762f8403b832f012f1d343c380ea810f03c4a42874d0f0e148c03b80838e5a2f8203bc54700d70ddc4a9404b9766273c54380f117f6025c077403b80760a7414f8d548077347c14d8d20805b12cc25b84a70afa012c07d8133005a00ec3358297145e0f141e383bb04d60d841b8956b00d61a0435a8dad1a5a0e142d986cb1ede357414e8c9e80d728bc064866b05aa09941b0837100d6416484d852d285a05c47fd406baad60f1c06480470d0a01ac0c182b325c614341f4880e80d714d482140638d620f2c8d7403b89660a5c01d8dad2032018c0358ec7017a01dc8c98f01204a020c7d781470376516c8649353212e1adc1e4949a8107021c0448ffd121e1b5a03bc29700d63b1c05e914f00ee06440b28fdf0532400c16d90db20fd01ae14b829f05363f7c91a900280c712cc25b814500764064253829700c601ac76380831f5e00bc0b58f0101aa050c080408383762dda035c2db215602f470b918703823ebc7bb91a31e02050c017806581aa0402031c29723ae400c14c8fdf005e14aa01dc4b7096605140438297007635bc031862b1aba0a6cb0d8c9e80c737146b7867d052e2e7cb0d83df193e0a7c0328e011a5900ee25b84b3028a15f4031803b021250c201dcb9f052e586c25383db008e17d42fd806b0d1a23a40e080bb1fa203643fc803b06920cd410b8eef1e7649ac118837706e2023437d406b8bea17ec8af4063896e12cc0a2852d010612dc25981450c4e01ac031920701be19242fd862b2b020f6c0238119023610645b88a5d1fa2050c10c8335042e3bbc46283710dd2034484386830336043c7b88441136503469b985c0810712dc259814500c6011c14b908f23e2020c17086412c36051c0a1823106ee2012041c119252e34149318d9280d70b7c2ff821d0901018e313862b096e12cc0a2810b0106018c03540838c4e0602035ceaf1fa23e740b581591ddd018e043806b1d9a018c24684691d76487436b81811d0a020c73e80dd0382226449b956a81073a8c7e891a31dde453c8fa8eb502f606c2031cecd1fa20a5c5d080631d7647c490e81570dae3bbc38580d080d7020c043829b201605845d0806500c7112cb00402d826603ec02584b3096e12ec25382970afa416c6e4806300d6414480f802d023e0384767817d1f6e06ec1e486b70566277c2b98ba081c30edc4fa80e082fb12ec0b5829f1e123f940acc0d514ed03868968f6e805b12ec2be84b320b6021c092814702863edc784802d004e3b3c0709122823f0a5c0be8fb7018e03640ac9187060e4f0c2d585ad023e069c8a1411f87b60074a13961b159e421c8448e290f4e047c221417d82fa037406a8f7f23463c220bec17d0692069e1a9852d0fb505f61ed829709d21a64296961b1c724eda035c4bb096e414403184bb01f604cc2be84b320b6372402584a700d609ac0be4183878a0f1c1598ba10ec24b8a0becfe52472419c064817d078a0bec1e393bb061a0acc4bd8391232e2e820bec2970456170c316908f201a40fc14e85d11d9e2ca459684911ede18545d083c3165d01ae06484bb094e19b43d3927f05fa380c8c381c11f6e3dfc8d18f09028604842744063897603ec099857d0966416c02582972c36018c8068ecf053a0a6c7f2826b203d018e25d8dc90afa129c0448087010612ec25b84b320b601ac82883df052e586c1ed8b9f286214b494b89d70ace11ec29a8e0709f203740e08ecf1f8204fc705876b004a018a035c69d1b920a5c6fa817d08f2145414b8df502fa08840358fc082fb0f6c1f1860c80d711e4474816f0045018e767903f203e40ac833829f243a3f9436b86d923ea1d5c372839300d60cf48a18062826712ec0998ce682e325ec99c413389663d2c25b8f4301f6129c2be83db052e337cb0d8e7102663cdc14d829f1e6238047904133852e28bc41d866b078e0eec1e2826b056607347b684710ab604ca05dc2db0175055e53b8339238104ce14b81b5145e4eec1058cd081f7012c2568f4d096612dc25684bb052e15f48319057209236cc1ed852d0a6a055c0998f0301f6108494b920706920364ab584dd1f6104ce6d980d51c723f84099868f066e0402099c297215623548038299053a))))) (q (q (q (ReplayFast.packedGroup 6 0x27405680a5197606be02a8cb282230444036419198a2139464640a5813a02b40528c8e821b027413940698452295201ec67d0cf61a44034818303560984304803d186604342618e6d00d2098433d867d03061824348803d1866192c086d6492c9900f603482610cf619f40c18609035602743498695021a02343258da71b5e31d46ba8d4d1b9a24ac25883d1015a17b401e8421080a100423d84970486328c14b845f0f59043633e853f0c5d01a6086869100d21a4c4024185811a08fa086c1af083206d2066c5eb1865032e65c85eb195d01a60d78421044e027435a86b10d221a540e0871918ea35d46e2802b03861444ae686d70db21b940348a7701aa338c098818480d30dc4886809d1aea050c67182611a9a053468b87b5067a02b409287bd1b1206a408691a9019a33d40658191255a05ec65180691ac1070e02a8dc48383115c0d741b58cfa19eca6c41af817206bc63a81b1823203ca0c2c18512f106be0d78187017106be05c8c67023236520d5c69307aa123420141a7804a10220c1c6930896467a0c0c67d0d2241ac3188c368243011c070821e8233112421f8d9881e73654075c4411b89038607087df18d10386213843518cd03266518c97086a3142060c441087231ba057c2290e010276132809d0cfa19ec07580c1061a03041b8867d013a534406480af0d2209446e240c984e2032404e867d0d22534405c80af211a09446d9844718e1032618780c1813a19ec34880e101820994af48be48183027433e80c104ca5342060c119013a2f2c07983150182427c06480e1017236440908dbb18ea11146e241218d2202e434a81210302190ca8c8c130aae150c1cf41818d26309a090c6930d2218743108c0309be312a079c67d0cf603ca064cbcb0cfa19ec064883b05a20c5208cc11901c204840e581c70425048617a83aa8233038404e86930cfa19ec340869104ca46bca448609083a2564957840b246e2c1c3218af881c30384090809d0cf61a0433f82592c5e072c29d40e1813a19f433d80e101e7027c37340eb883a1822070c09d04b2310c05c809d0d2619f433d82710c123e043e28401162502be35a86b10be6101a04ec09d0d261a444028c4c813b09c4132867b0d021a4408c830f030230cc4bc8183235e02bc6a68c750052038404e812119c60d6409688591a2d038663a82fd060a19fc70184a712da372c0d38da7250217b41a68dcd1b1228bc16481b7169e03ac6dd40af861e04641328691030230cc4bc8183235e0bf40708c5f005202bc0798e03034f1f14266914681e719ec340809d02420d646678859025a33ea057c3050d0219fc6a09649086a28bc6a280af0812350c2648e03249654c2070c30f023209943488181186625e40c191af06220bf418285eb0bd2069c090834d1c0625b40d5802901e636a46bf8da5145e0b240db80e11b4103ce3e280f2835731a42668c78834f1a440c08c330bd217ac1328119061e0c448d7833d060a195c33d86810d620d640d581a718f2315c5178835099a31bc63985591c06491442c81c30522316c62c8421220e1c0c0d741ab9b5220d40fd41a784ca1a0433d830f02321a440c08c3312f2060c8d7835906220c1432b81a719ca28bc41a84cd19b6338442c84470c9a332c370877f220d069e13286810cf60c3c08c8691030225e48d7835905fa1ac409681a70cde346c0de87c4834f0994340867b061e04648d78359062219fc0cdc8350a75060e33d8681030646bc1358c5d1a3a17ac2f48d271a6a13347018121199a0d6409681bd19f1060e1358d3283030c3c08c91af01d231320becdbb18ea060405c4119861e0d940be866b03060bf434884f70cfa19ec33f9263023214ec29e858d082257c43178be483070d940be866b04ca0bf405c81250306353463a8dcd0596066c6cc843f1b89066e3498405091a125c7338daf1946069425a87b0830702e4349867d0d22061c0c18405091a423c317964901b630ca0c3c4411875060e05c867d0d22319c6ce8d3f086a17a46c78c33252e18bc06d417d86ca0c4434881871866451cb18818302fa03ca0c1c0b90c26060a0c0c181169d061e8a3869301b634240be80b902e6060e5a78c751b7606068da843b1b3105f608c86930cf61a04348867f2852499429d840328da110a0b8c27d2aea0ad20b5c57300ea11941fa84a282cb117405c416195220db44e84159864a45aa08dc54902350516a6a8978826701e40e2881a812f02d42568096811706ac16083d70d9a022a08fcaa30c8e308a08dc54f177d02ce0d584af01660e5c3ac8096821f30140ad8a308217089c084c0e9224d000e001848e81f7000c3b840eb80061c82070c0030e55037600186f681b3000c8b440bb80063d4a045c0030115025e00186f2810f000c87a408389ae2bca019c03302b6235a035c2eb239e51e4035407780ce4f7a035cf4520d1012e11e85b480330064567404380362fec396801b17f601ac5f08bb3005e2a1ca7980ed0a8e025a020c01b06ce2fea00dc7e1008228ac00d804317d2105c07740438036273c025804300ee2eca021c01b05f20f9c0438bb28037010c5ac801b17d2012c893808d07fe0be42de83fb07ee2ecc97e85cd12a608545398aea8097010c2798b5880370104515815b2c4e010c5ac808d0c3618445fc801b17dd01060218b590082) (ReplayFast.packedGroup 6 0x312a036c09d1889017e34986910e022f1a004c009007a027434986910d2a021c6b68dbb08c60174052805f04520a646128d5b05d641ac1b08b2e80bf027401e805f169a00243498691010e36ec50f8421014a446c36f874304c235b434a806d05720ac4835834b06ca08146c18cbf0e6204140ca8d0c810f027402f80090d6a1a04358869504c2021c14b80bb20d641f419e836106960d941a88385018235d46998d8919c60a7c0d98ca301fa07ac2888127019d030604e86930d221a5402e8205094203046698cb3025a04140c68cfc81831a4c34886950cbe309459c95191a4632b41d88105031a33e205dc08b187e027402e86910d261a542318229184a197c622408b813a35d469982991ac1021e130809d007a017c5a68009010e0ebc1b0906b056201b46ba8d331ac2083c13b408784c2027402f80090d261a4434a808720d60d2c1b2835101160174036820509420ae4060865f01762ce46568d23076239a40ca8cf8818302746598cd31cd206540968cfc817700a4223865f2c0e0b04623408b813a00f45a680371aea34cc6c48ce300520b040d980bb1b9a39bc0be8daf084212a406c408784c2027401e805f169a0024158806d1aea34cc6b08087084205f49608dcc810f02740048261056201b46ba8d6100be1394699406d8d261a4402e8a3880d31a4c348869500d22cba02fc261001231d402e86910d260274631803d18de197c61288c30d2a118c05a8c5d03ea546411482b90562233c8358c6d06960d442548c6518ae0b040d980868013313404e8c450bca00f402f80090cb6197c6df85ff007a368421a80b908aa02745a68693014a00a488d92210db236ac37283d5119e326c036847b2691002602f85e5007a0964045842101920b0c13080c1013a2d342f287a50eb61d9c370804f223600240528d350f6617fc69340c98bca017c01e808b04b202be210809d169a1a4405780c18c4a188c05ec6b10d2a03bc321817906a902be3cc875b0e7e1b841788f8f075e049427440a584c234aa045c6930172030421a8447151d017e01e869318de017c05c80c1085a319c8cf8c6880bf533c01ecc4d00be00f434986912602201202ec67d01d2023413690c2807b01740d58dad00be108402e8c71013a35bc01e8d2d0052573436b87670896368c0868c4d07a23ce44ae85e503b6372202ec05f08960274064805d015e022c07980ab036a33f2045c03d014a313402f844b103e1a4c057918b00ba032408680e1084202b404580292b9a044436e86cd2c9605ec05e8695020206540928d07138657546bf878b1b49022e056817b017a00dc22580e108421a5469384b10222009c6568101032a049467c8f8f01161b7469186cd0f16575469840a5815e0174064803d00be112c05280f30302349c642802502210606052809d05721a4c8c584210d221a5401495cd0db21b940888c97053e46340bd810300fa0ff465c411188421022079c03d00be108404e80f2815f0174064803d00be112c210809d08f6125c05280af01e735a45958d20815f02940578d27034e3212057c0292b9a1b5c36c87650dca01b43e38c9680bb032402f8421007a027402e847b091a125c6948d6b0222326202ec0c9007a313402f844b021a0384210809d0d26017405e881f119e05ec6cf8d291ad6100c01495cd079a1b5c36e87670d9a25746d884c30a1e02842c88853034a4524685405d8d26462c064803d00be112c210809d0d221a5415c80f3020601f40c083df030e34846478cb304ae017405783fc830f00f403e809d0572043402f84210cf61a4434a8187190a22340c8836526ce41aa0c3cc4d007a01f402f84212c9e1a4c33d86910d2a139414f83fd14724d9c6584181813a0ae434886951a5235ac64c8cbd053e0ff2079c0a5013a05ec0d58d291ad6326488d914523190326626805f0896043407080c9035631b2070c67d0cf60b7c30181808193032404e8c6300be112c0ea86b50d62038405e881f2342143c050817b052e16444298c5b0b66077c0e58c6481c3032402f844b18d200f462e809d18c6108462880e102f616fc8c640e198ba02746318c51053e0ae4349918b0d221a54081807d07fa3152064c05f089631a41e884b1007a317404e8c6308f6125c2cd8c5080bf313401e809d0d2619f434880b9143e09cc02f812501e611ec0c381f9091a125c070862f0bfe03240fb93a083f3319c2248d9481e7313401e809d0d221a4c02f837104e6287c12c80b90d6a19f434086b10a121014b07893d097e17fc769850d017a0ae407086310c5e41f49a5929a81c3027415c86930d2202346fa81f880bf31343498691143e00f404e827304a6096405c8695235e03842848405127a12fc2ff850d03f601f4040810500bd038601e809d189a1a443498273143e096405c8aff0cf619fc07985ff01c22c348f940f3989a1a4c3488a1f017219f433d860303fe155c2a58c71158603ca0ffc67d0aaa0234638862f091a03ca0fdc09d0d2619f434880bd26b61df4318803b011a28fa0fcc03b147d07de04e843509a635a414f8d2683eb31742e88c668077027401d8c8f190a0a6464641db85be175a0c0c67d05ae0954318808d0301043601e810c83ab19ec33f84c10a6d07362ff91310042107a0c1c14d054d028e05c811b0145046605c81830231070602a8510836b)) (q (ReplayFast.packedGroup 6 0x18a4092855d0e7e42e462d81bf16ee053401b8c60800b004463a80290996001c004809d0d6219e42828671009a00b401586930cf61a0434882df24c63ee40028c5b079641cc0bf958d01d207d4597402b8012001c04e844b1879004601484cb001210840038657013a1ac401680250a0a112c3388035009a00446be8d6719ae02b409887bd00a634fc36f82df0e863ee485c8d02802300b40128009089600d404e803d19a604c401484cb000e14143588671009a3594015842100a21b5c8869109009e34e490780111235013e0048025013a00b466980070d6219c4282802905be498c7dc8133000a33f46769073067a456201ec02b0052132c0038009004a141404e86b10ce2013421080ad007a013a026c2e122d900f636f87430dae4434056802d004a00242258035007a0134160806502623352026c0070cae01341774065800e02743588009004a19c416f8505005a00a416082bd19aa355c8398133067a442c677404d800e027435880090ce20b7c282802909960a5c0508029000e1a04a368652807b1d0c0158007013a1ac433880090a02141401486570d2200f46a68ccf1a7a04c416090b9138a428467d83af052e013201ec6810cf60d643a180ad0056002400384210cae0afc0b482f1075e00f409291ae807b02b401e8ce30f7a362201ec743000e195c05682bf05e20ebc14b809d0d6219c400485010a0a00a4348803d21721ef4665804d837e0c646848184807b0a5c004800709ee0274349869504e647049498c91053601546ab8cb502ba040a01ac007013a1ac433880090a0a00a432b8d951ade337c6e2921d015a1b7c41a87431b0a0b0485c82f11a220ebc4208adf05be04943de8d48805b14c40144009801200f401680b9187610cc2228007006a13ec6d04009805a30ec0038119001100f6003809d187a19ec016867f005202e461d8433007a046429e403d80aa1a441288531028632e2016c02d18e100de37f8c54805b1a4c0168037233e365201bc0eb017100d605c8693080a0482016cda3017210d46e240298cf619fc29b8037005202e40d88ac3005319fc33d85370cf619fc29d8007013a1ac401286710896140428280370cae464c0148d731b2e372c6c380ad0582487436f874305e242e41d78d15028e3072014c0070cae009401b85050a02027435886710052112c278802d1afa35946808d89015a48740a381bb2ba61b7c10383a90e860ebc15d82f0805b001c32b8025006e1414280809d0d6219c40148107084206dc01e802b006a35bc05682c12c0e00b406c4035800e00942808107009a015401a404d8d221c7a01ec44b0d22365468181470e3d00a62258421013a02ac0148d671b2a04e48c980531afa396c36f4029813a00a46b78dc5243a464c36f8e5b1b0900a604e86950b2a04e41ce8e2f177e2a4436e817b01e21b34014803d19660ec48c98cb4807b1a540a18104806f19ec33f853b006e31c434a805500ca315201bc1432c8e31c201ac035029a050c66540359952051c6534029835a0782012c0070013027461e4007807a001c0368c4d0cbe312a003c0070d221a54553809d007a30ec5a6808700da002434986b1004a0afc01483af06c20dc41e582f101360e3439f86db2236013c013802b06621d143a8834522ba33e46548d03282a04140ab8363080500a6036803d0012021c61d8007004a0afc3488695154e00a48d7833d006a013401b8b3916322484b018474809b1ad4349869519f2345c0748c93195250540ab8297009a42842018d02806f1a545538037237e2f6a01bc6910d6a1ac44bc81d90b72304a014c69118721a54553809d007a30ec5a6806d0012021c0038025057e049402986df0e860bbc1b280b90d2600a41148c2680531a545538693224e309c30880ae804b02745a68d4519f600dc044802b004a00a469f8c89024a233c0298d491a861b842cc84a923ed022602786d70dbe1b8488687430efe42e48838d3d1a9602241b290ff1aa20b0c25784e723a6074406c4089a35e0cf41a68f95199d00de67d80b9013a19f435883af06e20f2c014804f0dbe1b843a1877f23a6441c6a88d4b29a24762014c6930d2a009c0158025005232bc69f8c891a3a040408280fd02ae41dc8c54007813a00f461d8b4d010e01b400486930d221a5404483af06c20dc41de809b006e0a5c0038d3d05820bc439f86db1db6013c01380a4800f1a4c34a82bf05e21cfc36d872322363b6c0278007004e02ec6568cb523820cfc8a18ca6806f02745a680370d6a1ac4179873f0e761b6c3918edb009e001c01380a5057e000405d8cbf196a0cfc07d8511194e331429880ca81771a540828725032a31f448d8c90814b1a5464482a7195d022604e800904e6002434980a51a9a022414b80bb235e055c0748c93195d02ee004814d195e01546a44089801202946a6803d1a8a027461d8b4d010e02e40368693017604940a68053195e116c22c86e1004e0f4c3bf9607080602248dd40bb8d2a46bc0748c93195e04140bd81951912009495e8eda814b027401e8c3b169a021c03682bf01760bbc39f86db0e46014c1258125014902ee3498691007a021c05c80bb0182309434a8aa7044e0cb43a5879126ee116a060c69301d202f461340bb8d2a2a9c11391270d261a446128695135e2a9a052c33d235d021e61d803d125e) (q (ReplayFast.packedGroup 6 0x1c0148269004900a602a8004800f001400380090002113c2268055004f027435886790d261a446b780271a59001600380090002027434986b10d2200141348d6f1a5a3714012844f089a19e4013cdb31b2a197c2e88c24804b35246e2867d0cf61a446d18609019900460688704800b00140088025000e000435a869500ae09a408080d5003a0414acd9415013a0ae433d86810d2208ec2f988351e460d6401d91af208a0f3a012c09d00220ae400280070012000435a86930cfa1ac43488511006a0f3c13491a529a228e2008c691001200144bc800700020274349867d04d200943b48027005200446568cb30ba209348d28c2529a2197c32585331cda32fc158961a8023000433d8695282a04140c1810102820074008823a8053000435a86b10d2a14440c181411a2e04bc67140258002001c35a867b0d621a540128511020205042c4402780021a5465b81830282340c0978cd6804b000413480070012027435a86930cfa19ec35886910d2a422c22686790c12021461985b90306032a002c005000f000435a86b1017200940a7800719821444218843d19722b0c65b4007804a0004013809d000e0ae413480b7052e052409280290cf619fc02a8d111ade337c6a490fb03363612013c26f0001001e0008025029e00a405c8009013a1a4c348802b004e28cc51183ed006e01546e28d95147e001c61e40378d6a1ac46568cc1196e028c00385b8804f00a40008025029e1ad40159133033a0dc41b28009013a009c6568cb3195201a414c83b119624ab465a402780520004012814f0d6a00ac899819d06e20d94004964f00d2015404e8d6f004e0a649568d5c80570004012814f029200a400486b5034600ac01d8035006e01546964037800200940a780290d6a068c004805f029200ac348869504520d941b8899514aa32049568055004d00d604e8cad19660a7c63d402b81721a4c33d86910d2a19fc5198a2307fa0fb465b919f0a79009601480b90012000404e86b50d261ac4348869504de4d7444082b90fd600ac4468cad19660a7c13480250a22098c51f4029800202fc0a8805a804b027415c86b50d261ac43488511195a32cc65b8c7b0ba20a7c51940098002027435a86b10d2a00240e7815104de00a401b803502964d7415c8ca31aea34cc288829f004900de00080470d261a541aa8037179225a454c80ed027a1c2497a4035800200240a88029006a371435a86b10b5e044a01bc0010d6a1a4c33d86950cfe03a41aa91af1052251c93e9101017100a604e8001001209bc05f81bf1e460ac40a886930d2a00a46278355011623cc2a68a2480530274000800904de02fc0df8f230562054434986951ade34b46ae8299146a0d546e2402591e628940768a008013009400481c2804f02746c28d6f07623442004c0270012000404e80e900ae20d402c8062804f1a4c05c80270c42023430f81730c7a309a013c1c3004b000435a86b1004a02e4013814f1982152428886930c42023430f8619178a18f45e040278172000404e86b50d621a549ae826f110217bc0158cb318f632b41348511195e188415f86ce804b002435a86b1004a00ac6608029004e14440e48001011a0d1c02b8224804f00a4012802b198219fc1d6802680530094015803d0001009e012802b0d6a1ac42884025800200940a4814f257d009600480010152027435a86b10022018c07481410a210046000809d0cf61a0405489d500c500260048011004a009c000867b0cfe001401481410a75009e00086b50d2a02e4440811b029e3302012c01100021ad433d86950cfe009c0128880804f108400880e702f6002404e86930d2a00d401380371ade34446e18db3016a06b42568593177e2a4407681dd0e361dfc27183f1180900d6000867b0cfe4402008c0010cf619fc0089101006900f60a492be806b00ac00880090d2a009c01a80371b66164c4988bbe806f147c4928bbe806b00ac00080590053330435a86930d621a5441483550a21009e013802900aa32da015c0010d2a053c0824029800219ec33f917e804f027434986b11ade36cc2c986791b8a197c07480bd1801004600486930cf619fc05c811b0022009c6ca919f0a6d009e08d86930d2a36cc2c98439177e0fb40b040118172046c000867b0cfe030c0088025829214ea008c6930d221a546e280811981002635a86b10b65001e3498928800b0164000c001001200a4003809d0d6230f44f584c1009a19c2000c001000e0024014809d0d6a1ac433f86790ce2455c28280050b1a15ac6848c18800b001c04e8009234a1ac4338868100020e1401580291eaa0042000c029000215840214001800200240148007013a1ac433c86710a0a0b6c03c4001800a19f433d802b0c121a4431a800118d2317c01b8c7480031a040038009000a19f433d802b0c1200a431a8035137e0e0c0e284210cae027435a86930d621a5401e80250a0a13dc03c82bb04e6461414b82b5253e013cb038027195e14440658000809f02740d78d6e807b00240028456806f17ac0f44035800e00b604e91548057002400380250a0a00a42608005013a19ec358867f0a7a072405082df0ce100463498691160e182c57c4005813a004463180290996002400386570cf61a0435886910cf219c48d28505005a01346388c5718ca001462f8359067e) (ReplayFast.packedGroup 6 0xce0088033052608a4503403381de11d43dc879b01d2174c0bb8011005e0f9c526869f0085004601980110c8611d4074815b00824cf483d83e7044e010c039939511e628c47d68a0e80e7010c34f807c8067004432184750f861d8c3e0879701d20cf42e7815b008204fc019898711de283440a8a2d076a0ee42a9851324aa0b040db8080802301cc00880ef01d201040bb928b13d10106020836501dd01062e78041011a036c1af811e80830104045857700c1022e0ad8a24808300bc0458095008203ba04ac5cf02b61f5c087408b8116024e2b980428117022c0f3406183e2104c021816700c1022e045804302ce03fc030cb5100c1022e1c08042811350ec4ed40418de20102043cf9b153102161b2808501de2b041b88004810b07bc3518365000607c406d80850af200f436284f711c656dc508408586ca000c0f8860b010a1a2c57c81ef06ca5414021408586ca000c0f8860b15f202140f786a306ca000c0f8860b01b607b40f18a112bb60834362850f010e043c5e48c27173615144184087809a05c2042c1ef06ca036c0f6809f151a010a040c7d5012d01fe0ad8a0680f34dcc0214073aa3a010a036c1670ae60a0c1b583872a2e024c4574001800215b2034c0010a7101960008e6280c70004369405f80024db202ec00124b5016e000944e80b3000425e40178002005a02ac0011c59014e000856280a300044e9404f80024202026c001032d011e000933a807f0004a97403d80021ada01dc0010d1d00e60009338806f08f4016c0370006062c016803f133a0004a4580da806f48e4001402d800648e45eb800307fe02e42a4802f0b3a2a8a012c5710085000e017802d0006034c01280b90c3e03bc06d84250d561ee401b8a7f2c4e19da01bc74728be250ca798a6e8007009401680b9006e000c073802d01a602e430f86a70f721d1c19781fc8007190c07781f101b600e495180030076163a001c00101de190c06d88790c3e2b8c001907a8073190c07781f101a60a1401c403b8c3e237201cc61f0d4e1ee4021937314922d1450d4037817200b40128b190a92187c0698239161d00d60028ac0805b009405c802f005a00144cc8a45046a2aca016c0db15f200b435487b90f022f241ae8b9b07022fa2016c54917910096012837105ee00ae3e9896880530004a45402780021054021402586d21e0a00ec00110f1000e11387d91106000a00dc5bd1016480424f91f104660f72009c3ed0171004602080ee800b0cf40778005166100362e5801d05160c940ac8dd52845001e1758094800b001419e80ef0d4627940038b9b00fa089c0068a3500fe019c0178a99224e0cb430c874b0e6e025415282e505d213a4130826f024a322c62982492366014a006c2270bca00340178a99224e05cc18291a511d900363518805224e198a003c0050bca1a8c00688050d4e1ee40178006801b0cf407789e5005e2a6485688ec800f0cf40778a99000e036c3a3832d044e0b4c57c400780360cf407780db000a179451a800700e62be2003c6a3184e201417586a70e823c343dc84d10c721ccc00d84690c66208c38b4005867a03bc06d8005000e27940068011146a004c613862105d600bc05c8a9903a60d5c4b44013ac3211a45f44011801a0cf407780db000e13ac57c400d867a03bc06d80070b86003457c8deb048a2fa42378868801b01f4113833d01de27945cd80db000e28d4006873521ae0cb4331400d80ce025415282eb04ea56046134007867a03bc60f4005800a0cf437e832b01de140a002c33d005e03bc54c400381b60a0c1c382d31c3a063c03e40018cfe1a44358867b0d6a00040028003000e0164008844f273e0032008c007000a19f4a6180070002001404e86b10cea016400880030d261a440098d791b3a36fc6e6865f068e09bc61285d11a69004e0038001000a0274358867500b2000c34986910026185c04280248027000c33d80070002004c0a0867f0a760044229869500b21ad40828005013a1ac433a867d0d2216e42c08195094a2e843178c3717ae0d1c2a68d75223a36ea012cd750cba36ea009c001000e00442108003000a027435a86b100aa332465b865504de09a46568caf00261442008c001000e0014226939f00061ad433d86b10d2219fc02c800d8a7a01540a08cc9197214441a38010800f003400280010d2619f433d8691004e000400380c300061ad435881c0800f0014000867d0cf600a401280068053001404e86b10cea02e400186930d224e7c50f8da7085636ea001c005013a1ac43388003000a0004349867d0cf61a440148dc500b2050466082690c0a13b2014c00500021a4c33e867b0d2200a2001c00500021a4c33e867b0d22000c00680299b8a009e50f802584d21812006c0050059000e002809d0d6219c433d867f0a7a084c0018d11037e000405f86911b8a011c349844d0996113c050800d00b213b4250813d04de1c2497a8026801b001433e867b29f9000e0028dc9013a35bc6e2865b0842337c01c82c3000202c40d4800d089a113c6ca8db3095e03742418003193d00366e2809d1ade00146e486911b464e7c25c85e7001a30cc02e8d488023179c6194009802204f2003cac30172001404e86b10cea1ad43498691143e4a5c6e68d751b76366424e865d07310016000826f000a01546e280090002)))) (q (q (ReplayFast.packedGroup 6 0x15a4021409f8ad6010a04ec4690085026e2368042812f119402140958b06010a046c58b008502262c68042810f1604021408582de010a040c167008501fe28d804280e3147402140698ade010a02fc5150085016ea1a802a80b313340e6404d803a52ac2924045808a01c41e792268093013445f802f00920e3400d8011044e016400b80390e920dac0344053864e0d0a026c2830035012602d80428023009c008830906de1b041d7837100e60944029817b009e00f402f8405009201340cc819326ba3dc2024c309202202e41d782971e223aec13782611c8a3fa4024834080a700441b4837104a202e41b786c100a6041401e807f1df2101424d840107a61254788826f01ed01fe012805e8023004400d82830065004603f83090d82455c008932680ff0c24360963c80fb38dc4ac81148007000c614407980060512039c00312f101c6001822280db000c44640698006145a030c0031865017e001825c80b3000c5fd405380061faa025c00313b101160018a228083000c521403980062cf201bc003187100d60018bae8067000c583402d8006305a015c00317b9007600189f88037000c61b401780062aa2003d4270085001623780428007001c001823d07fe219c00287e5003900463608032800b001c002804b006e122c978400586ca00141b880db000e00440368af8800b0dc4002801106ca2b02003c6a3000e000c00b833d0056089c00e8dd10e3e001c00d8017003a000c19e802b044e449c1198dd1023602e417c886107ee02347e5813b0e262efc1b88b19022e2ecc57180e514e6039c38e93dd1391006e00b801d00060cf4015822707f200b400d85490172000c8f883e71f9600743e48007003615140218e9d15e500b600d800323e20f9c2a280070112007200dc003002e0cf401a802a802f005c00380e900361d3c3e185c50d51006e001801707fe089c196801c802f005c23a87b90e8e0074a298003003616f40c5897f0a0e010200dc01b000e007437e80f1160604fc4f9401b97ae0074001810b2471005e0168002800f001c001801d002e006c0468043007216d40c580b907b21bb44f94039803600e2016c01d126600aa00dc01d0006006c00b93c7008616f400a905d005a062a01ac2271ba2007200dc003000e152405c91f107ce00542da822728e20fdc2a685bd002e007402c801b0f5e25dc539943b13ed006e4b78a73287627b200bc0070006005400e80170056089c01a8dd1224e1524046861501722bf43f7801a8073089c1fc801c806b000c00a8b04802f000c00a8b0506c22b2c4268017140d001e571801d144a000c00a8bdb1116001c0298b19002e00ac06d8227224e3f2c8bb4017867a03a423a87bf0f860e9c3b194d320da3364a4c82cd0165001e00e80030316089c08480030316089c5c1801d144a00545ed813b224e1cd404680430ade005c01c89c9000e2c62016c07102e900ae2da802c800700445e48035008a017c001806909c2011401a806900be15dc00e801101b60184015405f80be01a60088af880bf007401a804500be03b407384750f861d8c1b0806903e2248c8e3804280d300d402f80e700f1017e07486fd003901160228011117a3012022c01d01da011400880e7006a021402f937315f1017e0088be8808b00444b44035808a00d49754045803a03c402283650022017a01ac045003a004401a80f106ca017e1b88005133100d6022801d0022017c03e822706661d3c3e1837108ea00d202fc011005e021c2a480b9008a007427a8905287101160088c4f002200bc3f992ea803b00bc551801d005e29fc02286a8806f012c01b40458f7200443c28662803b004433185bd005e29fc02285450a9a16d45aa804b152222241138519003a280400a8371153e2a9c1578a5680a715d401c40478076443c6f5955f1bd60a0c0294041808e010a00ec0692301004600e805f01de004416c804100da2b6a00ec05f01de004416c806d15c60fc407a805f01de190c00e8c3080bf03a402f837500fe0d8423a87c30ec603a40208adb00e60c7c00888d320f501fe02f804104b62ea2039c05f01d2010458786af06ca248a02fc04100be2b8c039831f008624440234073802201b6036804280bf0aa4020c04100be02e406984750f7203a426c404181a603a4b11804106ca034a020c04100fe4a2c02140418022020403980d30d4615e403a803d060604dc3628041061613f42d2850b15d102060088437008501ce1b080d280bf034c1b2805f0656034c23a87b900220204039809501ce4c5c113837b100209ec04b936320ee0e8442c84ef08c2010a04bc1630201025694280428117057c0b18075263e18fc2934073802202042bc8043160605ac23480730601020604080d308ea1ee4862805e8103017c19586f880ff017c19586f900be034c074807f177e408c351835b25d501fe02f88bd02262ef2039c2811c3d017e0178aa3005e293c00883f30085010600880d3064211d43df83a70f721e6c07486570022013c03a85790d461b142ea8227100204dc17193e50cca18e4268822d10fa4c8442981a301ae067a019c05f008500c62b28042802305b40398033002201040188b0480e700445034033806601fc00891c500e6022c0408a0681171ee423a801d0c8502063a3904680ff004403f40738022293a020c0110abd) (ReplayFast.packedGroup 6 0x684400931f080206e404580e30b8e018a012c02f009a0092018c04700aa013401d8027005201a405480010d66016c04d80c700ea3a9c0d0802f282a0096018837b282a01340238025020100c6023826b1c6e4c7c012c0190b8e00fa000c04700aa009c000802d0012004e026803b0d66020a004c419017100060238055009a016c000802d012d00060238055005a0004026803b26ba052c0494001804e011c02a804d00b600b401d802f0d66073c0048001002605948308e53014e02b481b904907a6009403c812900e1004e01689768003016c0238055009a009c01680a900f600040b28951014a004a000c04700aa013401480690152016c8308e53123e029c0568651206e41242e183d3004a016400080308013011c02a804d0176016c4bb805b008e0154026804b015e00245ed40af808e015402686b3015e02c4059903d209e0f4c012807914a100260048aa680970594025895a817b1acc0ce4041838e00440204015802625dc00a8950813b027405040bb8156004a05cc04900be14f2041c72500f1012e05580a5129900a603680288017020c005903715c6029457940258802012c89585bb007e29da008c011004902de00884ea816b004410d40a980224f0a051c0110b090286008867280070fac001409f8f9a000a04dc01129c5025e00885f6812b0044303409380221762047c0110eed021e0088dfc810b004408e407f80220b9a03dc011213d01e6008872880ef30bc001407380225832036c01117e501a6008952c80cf00445ae4061a86a000a02ec0112535016e8ca800280ab437c001404d8d76000a025c6ad0005012634c8002808f1a5c001404580222c62020c011074900f600882068077004410140398022248a01bc01114ad00d60088b2680671e9c001401d803a234200cc3ef00310036008800c8063409c80d8fef1e06394c3938f4c805300448ea4013800650d40178031177e004c01983e7297215e49928af318220204014403380062efc0198a908027000c5df8a91180a004c019c099006500c654889db003a03c40188c05002650e2018c0f1287200d41f38227006100d600180f1266e01bc019c37712bd00c64bf8c10805b0ddc001402b8e5a000a00ec01d177e000c00886990d7601a402f80871201009e1b38002803b00440018b1903ae16441bb801b802200bc10181050df232aa00bc05f00750056009838e80230dcc001400f801e2a42004c0ed001100360c68202800700f40198015008200ac00d800d00aa0cac008802d00fe005c11383310e961d349ed87910f0e0f9c29180a50e3e20f4981800322e2018200ac29700390036013800c802300cc01b800d00220052006c00d003900a604e80b7013e1a2407c401d802a00ca006c00d0065005e00695e70035003600d8017063e49cc04282830092007400687ab0045007618f840d069e1f3c023401780622fcc024801b0506005c993800d0f5621a4011808524e5005e01c80490052006c001802f14f2005c169801d0056511401a40398a42006a018c01b000b0a0c1c18247000a21a2014c83d0035009619d80df02450056014803d0062009400a84fb065600ac03f943907ce013400d40158062009400a8003009600f2012c031007a00e401280450006012e01a802b00f60cac03f942e808b006c02d946b22220cac8f883e706e2011403c807300da151c1338067009500960188039004a017201cc03d065601fc01e832f0e9a1c54020802b011e007401c802d00ee4b4c02f801b006a055404e809e811f007401c832f0e9a1c54012803500ee00b2018c031006d0136012809d093900c6020803d0656013400e808f005a01fc80a801b00be01a40438031013a010c05e8188811f007401c948300550136047803d009a018400d8657065600ac05d8003012347c491c83e70845013600d802700be023c01e869d0b8600ec020802b064e0134001822906621d349ed878707ce004c29193030e3d0136015905d0af62d54113803510e60132047c03d065601fe05c802a80f708a402040719bc63c0c0548f0480ab00a4019403d805e005a014c081012600f404780290122056403f805500e2008a02ac093012a01fc0ac80490086027c2d4809d033e01ec567805517e50256344868b0b6e027a048c08f0122021c0514091811e02540148093007a012404d8043291a16a40cf80a1071203044348091012e01ea050d02d21a6025c42e88648137012434683890f52426204ac093012a02d2047c093007a012409f80a1011e026c051809f099e0c6a050d5db07120e1c3458d58811f024c024813f00fe0564047819d159e21a40118389000e01c40e5809f0c5a376c01f408f8126030c362808f014606fc8c8408f8186024c05080c5018e023c024813f0196054c8f240cb82a60e1a050c0a11bee06f44278042818707940f9407f80fe001404f4049810201242bb80c301690326003804300fe177a061c04900522b6400d40498036024c04082830d7a00f41c3809b00920bb436240bf80be02fc02140c187120e1c0e592aa817f022404680a08147020404980a2817b00d403380408177005c02084ff006d02e600b80f1003902de012809d014502d602f8042816710bc05c40b1887602e2057c447017102b621a80b88157137c05c40a9889202e2052c5430171010e2b380428147)) (q (ReplayFast.packedGroup 5 0x48e45e49047144a001c57140038006009c527812500021be41c6802b000b039c09280330d6601e4040838500ce57ba001c009000a0494001833d0002039c0158033005202a403486b3002604ac02b8ea7017d0026000802b0016002453f400b806600ac5488003067a0004073800d017a2a9c01b81d91f6a3e8400580851f6d003609286f8800b00ac548800502ca2a9c54880ab0b3e00da001c027148d0006017800300022a8a005c65b0cb2002a002c1d9006d00060178003149e00340178027024a0a0c008827105ea023c345832715ea04040008005008204d2008c00d0506009c008809f00ee4c9c0368004802300343ec826f216a0a0c0178027002200640298e3707c20f541ed8f6f062d00661418027000a01b40439327016e46f2008c283024a54a450580410052014c0828134801b00340178003002229fa00bc64500f24602008c02b00062a442a38a01006e0baca5f92570eb900360178aa70007000c01580271572003455e4003800601140158035001b151c977400780661acc0038081011a0224033805d282a0c9c03e400780be00cc359800c80070cbc00b800700de151c3a587910056305401986b3024a0cf402f800d0132000c608808901220044602918107e230345c895c9013a28c2003cbdb065e1d1c3ae812500562efc0ec92a719b20e345718a2517ae006c0408006802f005c19787470eba1d343cb8bdb00562efca5f92550cbe371a00bc287065d003602483bf0085002e0ec883724a900262a3800e800f0a0c1c34001805a00040178031008e0154026803b004e00a403480a90d66016c0128007032a0034a7694150012002c32880170d16025430085db0835005e023803f0c0a38dc13282b8801753b402385c3048e00fc1948016801300bca0a804708e6170c01f8e370c6e02d2003c04700aa0004013804d005200c4012803b002601a405486b30016169c01e8ea7037e0c7400f800908e6001c02180230d1a0c8a004c04700aa013401d8027002602a40348001005200c4012800b0b4e3a9c18e805b0012094c30286510502477a004c04700aa01340548069007600040138029002600c4012800b0b4e3a9c359803d037e2da40d0831d003e100c603801900b600846eb862f25b217fc139800926b900860238651052a181413282b0803f011c02a804d000200bc034802700b6008400f804b118a01441e980a12959012e018804700aa013401d802700021acc60380c900c9002e5b4804700aa0134359805b04de09841178201080a301c005807f003e0f6c8ba83e10ca1002e202800a804b2da402680a900761acc0238075233a54dc1ea80250146) (q (ReplayFast.packedGroup 3 0x54944b94007920623cc175895f12a24f4c48988e1027e48e4113800a800b000401c4003800200e40008913000a009c001802f0012001a002c005000600040178903122623cc4b482290017020403540098012000c026804e801300ac01780011206000c002896912861e7c00a895107e250e40738027009200cc3598079001225bc307805f1b7a366c225853c801300cc359802700be005a002c00112ed000e000802f0006240c082801d01e200ac01d80731955000e4708001805e009c000800301da049437c8009071a2b8c015800500010026000800301da0114015800f03b2049437c87cb0e921d74113874717ae) (ReplayFast.packedGroup 0 0x61005a00ac0008977000200bc0018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33159 : (runProg 6 (evenMask 217) (s33159,get4 s33159 0) p33159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h66 h69 h84 h92 h94 h106 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s33159 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4118 u63 63) u127 127),(R Z7669 u108 108),(R u1 Z3 1)⟩,⟨Z806,(R (R Z5207 u63 63) u127 127),Z806,Z806⟩,⟨(R (R Z1762 u66 66) u106 106),Z5840,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2659,Z6768,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z302 7),(R Z4569 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,(R Z5390 u45 45),Z1056,Z1056⟩,⟨Z1931,Z6042,Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z6939,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z4797,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u84 Z1219 84),(R (R Z5582 u29 29) u53 53),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2073,Z6314,Z2073,Z2073⟩,⟨Z3428,(R Z7159 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4927 u106 106),Z657,Z657⟩,⟨Z1490,(R Z5715 u106 106),Z1490,Z1490⟩,⟨(R u107 Z2428 107),(R u61 Z6579 61),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3708,Z7399,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4259 u29 29),(R Z7778 u108 108),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5271 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5857 u53 53),Z1818,Z1818⟩,⟨Z2683,(R Z6802 u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4663,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5413 u53 53),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1974 u118 118),(R (R u61 Z6087 61) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6976,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4835,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1276 121),Z5633,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6358,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3498,(R Z7211 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4978 u29 29) u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1591,Z5745,Z1591,Z1591⟩,⟨(R (R Z2480 u46 46) u64 64),Z6634,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3783,(R Z7457 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4374 u29 29),Z7818,(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R (R Z5311 u63 63) u127 127),Z908,Z908⟩,⟨Z1834,(R u61 Z5903 61),Z1834,Z1834⟩,⟨Z2855,Z6857,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4719 u53 53) u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z6154 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3305 126),(R Z7020 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z574,Z4857,Z574,Z574⟩,⟨(R (R Z1362 u25 25) u28 28),Z5656,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u107 Z2241 107),Z6422,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3548,Z7273,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z742 71),(R Z5016 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,(R Z5774 u106 106),Z1641,Z1641⟩,⟨(R u121 Z2542 121),(R u61 Z6687 61),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3863,Z7506,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4498 u53 53),(R (R Z7844 u108 108) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5361,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1899,Z5982,Z1899,Z1899⟩,⟨(R (R Z2899 u54 54) u64 64),Z6893,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4750 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5547 u29 29) u53 53) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z6222,Z2048,Z2048⟩,⟨Z3359,Z7077,Z3359,Z3359⟩⟩,⟨⟨Z629,Z4889,Z629,Z629⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5693,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2336,(R Z6486 u116 116),Z2336,Z2336⟩,⟨Z3618,Z7312,Z3618,Z3618⟩⟩,⟨⟨Z783,Z5044,Z783,Z783⟩,⟨(R u65 Z1703 65),(R (R (R Z5822 u45 45) u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u118 118),Z6739,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨(R Z4034 u53 53),(R Z7557 u108 108),(R Z4034 u53 53),(R Z4034 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4199 u29 29),Z7679,(R u1 Z7 1)⟩,⟨Z810,(R Z5237 u106 106),Z810,Z810⟩,⟨(R Z1787 u43 43),Z5844,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2663 u116 116),Z6779,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4582 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1064,Z5397,Z1064,Z1064⟩,⟨(R (R Z1949 u46 46) u54 54),Z6050,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6951,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,Z4811,Z499,Z499⟩,⟨Z1223,(R Z5594 u53 53),Z1223,Z1223⟩,⟨Z2077,(R u61 Z6323 61),Z2077,Z2077⟩,⟨Z3439,(R Z7169 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4935,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5733,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2434 107),(R Z6594 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3715,(R Z7407 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4274 u106 106),(R (R Z7792 u108 108) u116 116),(R u1 Z38 1)⟩,⟨Z882,(R (R Z5288 u45 45) u53 53),Z882,Z882⟩,⟨Z1822,(R (R Z5862 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2758,Z6821,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),(R Z4679 u53 53),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R (R Z5417 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z6110,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6985,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z548,Z4843,Z548,Z548⟩,⟨Z1282,Z5638,Z1282,Z1282⟩,⟨(R (R Z2162 u46 46) u58 58),Z6378,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3506,Z7229,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z710 7),Z4988,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1603 u127 127),(R (R (R Z5749 u53 53) u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2490,Z6650,Z2490,Z2490⟩,⟨Z3799,Z7469,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z156,(R Z4399 u29 29),(R Z7823 u108 108),Z156⟩,⟨Z932,(R Z5329 u29 29),Z932,Z932⟩,⟨Z1838,(R u61 Z5923 61),Z1838,Z1838⟩,⟨Z2864,Z6864,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4730 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R (R Z5511 u29 29) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6166,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7025 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u92 Z580 92),(R Z4863 u106 106),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1370 92),(R (R Z5662 u63 63) u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2256,(R Z6434 u108 108),Z2256,Z2256⟩,⟨Z3566,Z7277,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u92 Z1651 92),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u121 Z2550 121),(R Z6698 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3875,Z7513,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4510 u63 63) u127 127),Z268,Z268⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5368,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1905,Z6002,Z1905,Z1905⟩,⟨Z2913,Z6903,Z2913,Z2913⟩⟩,⟨⟨Z452,(R Z4774 u106 106),Z452,Z452⟩,⟨Z1196,(R (R Z5563 u29 29) u45 45),Z1196,Z1196⟩,⟨Z2057,Z6234,Z2057,Z2057⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨Z637,(R (R Z4893 u63 63) u127 127),Z637,Z637⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5699,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2345 u125 125),Z6506,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3644,(R Z7339 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z791,Z5048,Z791,Z791⟩,⟨Z1723,(R (R (R Z5827 u45 45) u63 63) u127 127),Z1723,Z1723⟩,⟨Z2620,Z6749,Z2620,Z2620⟩,⟨Z4058,(R Z7608 u108 108),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4215 u106 106),(R Z7708 u108 108),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5248 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1793 107),(R (R (R Z5849 u53 53) u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2668,Z6787,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),(R Z4627 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1073 u69 69),(R (R Z5402 u63 63) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1954,Z6066,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6964,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4822 u29 29) u53 53),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1227 84),(R Z5610 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2081,(R Z6334 u108 108),Z2081,Z2081⟩,⟨Z3452,(R Z7198 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z683,(R Z4948 u53 53),Z683,Z683⟩,⟨Z1559,(R (R Z5737 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2454,Z6610,Z2454,Z2454⟩,⟨Z3756,Z7428,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4302,(R Z7799 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R (R Z5297 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1826,(R (R Z5867 u63 63) u127 127),Z1826,Z1826⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6827 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4691 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5466 u106 106),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z6122,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3200 126),(R Z6990 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z555,Z4847,Z555,Z555⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5642 u63 63) u127 127),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u107 Z2233 107),Z6390,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3524,(R Z7234 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z5000,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R (R (R Z5764 u45 45) u53 53) u106 106),Z1614,Z1614⟩,⟨(R Z2502 u108 108),Z6670,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3829,(R Z7479 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4419 u29 29) u63 63) u127 127),(R Z7829 u108 108),(R Z165 u20 20)⟩,⟨(R u84 Z945 84),Z5347,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1857,Z5954,Z1857,Z1857⟩,⟨(R Z2875 u127 127),(R Z6870 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4741 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z5531 u29 29) u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6186,Z2030,Z2030⟩,⟨Z3333,(R Z7036 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u92 Z589 92),(R (R (R Z4867 u63 63) u106 106) u127 127),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1375 92),(R (R Z5668 u53 53) u106 106),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2260,Z6446,Z2260,Z2260⟩,⟨Z3572,Z7293,Z3572,Z3572⟩⟩,⟨⟨Z768,Z5036,Z768,Z768⟩,⟨(R u1 Z1672 1),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6716,Z2576,Z2576⟩,⟨Z3986,(R Z7518 u108 108),Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z288,Z4531,Z288,Z288⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5374 u45 45) u106 106),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1919 u69 69),(R Z6014 u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z6913 u108 108),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z459,Z4782,Z459,Z459⟩,⟨(R Z1207 u20 20),(R (R Z5568 u29 29) u53 53),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2062,Z6270,Z2062,Z2062⟩,⟨Z3386,(R Z7124 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z646 u69 69),(R Z4898 u53 53),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R (R Z5704 u53 53) u63 63) u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u126 Z2382 126),(R (R u61 Z6519 61) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3661,(R Z7373 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z797,(R Z5052 u53 53),Z797,Z797⟩,⟨Z1729,(R (R Z5832 u45 45) u53 53),Z1729,Z1729⟩,⟨(R (R Z2637 u49 49) u59 59),Z6753,(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩,⟨Z4079,(R (R Z7628 u108 108) u116 116),Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4243,(R Z7719 u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5258 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1799 107),(R Z5853 u53 53),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2674,Z6795,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z329 71),(R Z4642 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R (R Z5407 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1965,Z6078,Z1965,Z1965⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6970,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4831,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1268 121),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R u61 Z6343 61) u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3472,Z7206,Z3472,Z3472⟩⟩,⟨⟨Z696,Z4960,Z696,Z696⟩,⟨Z1580,Z5741,Z1580,Z1580⟩,⟨Z2472,(R Z6622 u116 116),Z2472,Z2472⟩,⟨Z3763,Z7438,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4311 u63 63) u127 127),(R Z7810 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z5305,Z899,Z899⟩,⟨Z1830,(R (R Z5872 u63 63) u127 127),Z1830,Z1830⟩,⟨Z2825,(R Z6835 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4707 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5472 u63 63) u106 106) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z6142,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3301 126),Z7010,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z564,Z4853,Z564,Z564⟩,⟨(R u92 Z1328 92),Z5650,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6406,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3533,(R Z7246 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z733 71),Z5009,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5770 u53 53) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u108 108),(R u61 Z6679 61),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3859,(R Z7488 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4482 u45 45),Z7834,(R u84 Z187 84)⟩,⟨(R u84 Z952 84),Z5352,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5966,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2884,(R Z6880 u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z421 65),Z4746,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5539 u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z6206,Z2042,Z2042⟩,⟨Z3352,(R Z7051 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z621 u45 45),(R Z4885 u53 53),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1393,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1393,Z1393⟩,⟨Z2326,Z6462,Z2326,Z2326⟩,⟨Z3611,Z7300,Z3611,Z3611⟩⟩,⟨⟨Z777,Z5040,Z777,Z777⟩,⟨(R u65 Z1695 65),(R Z5786 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6725,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z4022,Z7534,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4558 u45 45) u106 106),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5378 u53 53) u106 106),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z1923 u69 69),Z6026,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2930 u116 116) u118 118),Z6926,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z472,Z4793,Z472,Z472⟩,⟨Z1212,(R (R (R Z5576 u29 29) u63 63) u127 127),Z1212,Z1212⟩,⟨Z2069,Z6294,Z2069,Z2069⟩,⟨Z3422,(R Z7148 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4903 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u92 Z1443 92),(R Z5710 u106 106),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u126 Z2394 126),Z6530,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3675,(R Z7388 u108 108),Z3675,Z3675⟩⟩,⟨⟨Z802,(R (R Z5056 u63 63) u127 127),Z802,Z802⟩,⟨Z1744,(R (R (R Z5836 u45 45) u63 63) u127 127),Z1744,Z1744⟩,⟨Z2655,Z6759,Z2655,Z2655⟩,⟨Z4098,(R Z7639 u108 108),Z4098,Z4098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4119 u63 63) u127 127),(R Z7674 u108 108),(R u1 Z4 1)⟩,⟨Z807,(R (R Z5227 u29 29) u45 45),Z807,Z807⟩,⟨(R (R Z1763 u66 66) u106 106),Z5841,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R Z2660 u116 116),Z6772,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4570 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,(R Z5391 u45 45),Z1058,Z1058⟩,⟨Z1937,(R u61 Z6043 61),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6940,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z491 u66 66) u106 106),(R (R Z4798 u63 63) u127 127),(R (R Z491 u66 66) u106 106),(R (R Z491 u66 66) u106 106)⟩,⟨(R u84 Z1220 84),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2074,Z6318,Z2074,Z2074⟩,⟨Z3430,(R Z7163 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z663,Z4930,Z663,Z663⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5716 u63 63) u106 106) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2429,Z6582,Z2429,Z2429⟩,⟨Z3710,Z7400,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4266,(R Z7780 u116 116),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u65 Z856 65),(R Z5275 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R (R Z5859 u53 53) u63 63) u127 127),Z1819,Z1819⟩,⟨(R Z2689 u20 20),(R Z6814 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z334,Z4666,Z334,Z334⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5414 u53 53) u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1975 u118 118),(R Z6094 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3071,(R Z6978 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z540,(R (R Z4837 u63 63) u127 127),Z540,Z540⟩,⟨(R u121 Z1277 121),(R Z5634 u53 53),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6366,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3501,Z7220,Z3501,Z3501⟩⟩,⟨⟨(R Z704 u94 94),Z4985,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1600,(R (R Z5746 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2482,(R Z6638 u108 108),Z2482,Z2482⟩,⟨Z3789,(R Z7459 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4379 u29 29),(R Z7819 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u66 66),(R (R Z5312 u63 63) u127 127),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1835,(R u61 Z5907 61),Z1835,Z1835⟩,⟨Z2857,Z6858,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z367 71),Z4721,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5504 u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R (R u61 Z6155 61) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),Z7021,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4858 u63 63) u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5659 u53 53),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2253,Z6426,Z2253,Z2253⟩,⟨Z3550,(R Z7274 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5017 u53 53) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,(R (R Z5775 u53 53) u106 106),Z1642,Z1642⟩,⟨(R u121 Z2544 121),(R Z6690 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3864,Z7507,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4502,(R Z7845 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5362 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1900,Z5986,Z1900,Z1900⟩,⟨(R (R Z2900 u54 54) u64 64),Z6895,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4768,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R (R (R (R Z5550 u29 29) u63 63) u106 106) u127 127),Z1182,Z1182⟩,⟨Z2052,(R Z6226 u116 116),Z2052,Z2052⟩,⟨Z3372,(R Z7078 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z631,(R Z4890 u53 53),Z631,Z631⟩,⟨(R u92 Z1426 92),Z5695,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2339,(R u61 Z6491 61),Z2339,Z2339⟩,⟨Z3619,Z7314,Z3619,Z3619⟩⟩,⟨⟨Z785,Z5045,Z785,Z785⟩,⟨(R u65 Z1704 65),(R Z5823 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6743,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z4042,(R (R Z7562 u108 108) u116 116),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4206,(R (R Z7683 u108 108) u116 116),(R u1 Z12 1)⟩,⟨Z811,Z5240,Z811,Z811⟩,⟨Z1788,Z5845,Z1788,Z1788⟩,⟨(R Z2664 u116 116),Z6781,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4585 u63 63) u106 106) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1067,Z5398,Z1067,Z1067⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 Z6051 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6955 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R Z4813 u29 29),Z514,Z514⟩,⟨Z1224,(R (R Z5597 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2078,Z6326,Z2078,Z2078⟩,⟨Z3441,Z7188,Z3441,Z3441⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4936 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z5734 u53 53),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2438 107),(R (R u61 Z6595 61) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3729,(R Z7419 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4275 u106 106),(R Z7793 u108 108),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5291 u45 45) u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1823,(R Z5863 u53 53),Z1823,Z1823⟩,⟨Z2761,Z6823,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),Z4682,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R (R (R Z5430 u29 29) u63 63) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R u61 Z6111 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6986,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z550,Z4844,Z550,Z550⟩,⟨Z1288,(R Z5639 u53 53),Z1288,Z1288⟩,⟨(R u107 Z2226 107),Z6382,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3517,Z7230,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),Z4989,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1604 u127 127),Z5750,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2495,Z6654,Z2495,Z2495⟩,⟨Z3800,(R Z7470 u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4407 u29 29) u53 53),(R Z7825 u116 116),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5332 u29 29) u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1845,(R u61 Z5935 61),Z1845,Z1845⟩,⟨(R Z2872 u127 127),(R Z6865 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z386,(R (R Z4731 u63 63) u127 127),Z386,Z386⟩,⟨(R u7 Z1148 7),(R (R (R Z5520 u29 29) u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6174,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7027 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z583,(R (R Z4864 u53 53) u106 106),Z583,Z583⟩,⟨(R u92 Z1372 92),(R Z5665 u106 106),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2257,Z6438,Z2257,Z2257⟩,⟨Z3568,(R Z7279 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R Z5030 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u94 94),(R (R Z5779 u53 53) u106 106),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2551 121),(R Z6702 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3881,Z7514,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4511 u63 63) u127 127),Z269,Z269⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5370,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1908,(R u61 Z6003 61),Z1908,Z1908⟩,⟨Z2914,Z6905,Z2914,Z2914⟩⟩,⟨⟨Z453,Z4777,Z453,Z453⟩,⟨Z1197,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),Z1197,Z1197⟩,⟨Z2058,Z6246,Z2058,Z2058⟩,⟨Z3382,(R Z7091 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z638,Z4895,Z638,Z638⟩,⟨(R u92 Z1432 92),Z5700,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2346 u125 125),Z6510,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3645,Z7348,Z3645,Z3645⟩⟩,⟨⟨Z794,Z5049,Z794,Z794⟩,⟨Z1724,(R (R Z5828 u45 45) u53 53),Z1724,Z1724⟩,⟨Z2623,Z6750,Z2623,Z2623⟩,⟨Z4062,(R Z7614 u108 108),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4223 u45 45),(R Z7714 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5253,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z5850,Z1794,Z1794⟩,⟨Z2669,(R Z6789 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4635 u45 45) u53 53),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1074 u69 69),Z5403,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6965,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4825 u29 29) u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1228,(R Z5612 u106 106),Z1228,Z1228⟩,⟨Z2082,(R (R u61 Z6335 61) u108 108),Z2082,Z2082⟩,⟨Z3454,(R Z7200 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z687,Z4949,Z687,Z687⟩,⟨(R Z1574 u29 29),Z5738,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2459,(R u61 Z6611 61),Z2459,Z2459⟩,⟨Z3759,(R Z7430 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4303,(R Z7801 u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z5301,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1827,(R (R Z5868 u63 63) u127 127),Z1827,Z1827⟩,⟨(R (R Z2769 u118 118) u125 125),Z6830,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4702,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1125 u118 118),(R Z5467 u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),Z6126,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3202 126),Z7003,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z557,(R (R Z4848 u63 63) u127 127),Z557,Z557⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5646 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2234 107),(R Z6394 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3528,Z7240,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5001 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5767 u45 45) u63 63) u106 106) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),(R Z6674 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3830,(R Z7483 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4466 u63 63) u127 127),(R Z7830 u116 116),(R Z166 u20 20)⟩,⟨(R u84 Z947 84),Z5349,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R u61 Z5955 61),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2876 u127 127),(R Z6874 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4743 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R (R Z5532 u29 29) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2032,Z6190,Z2032,Z2032⟩,⟨Z3335,Z7038,Z3335,Z3335⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4882 u45 45) u63 63) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u92 Z1377 92),(R Z5669 u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2261,(R u61 Z6447 61),Z2261,Z2261⟩,⟨Z3575,Z7295,Z3575,Z3575⟩⟩,⟨⟨Z770,Z5037,Z770,Z770⟩,⟨(R u65 Z1689 65),(R (R Z5783 u53 53) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6717,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,⟨Z4002,(R Z7520 u116 116),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z289,(R Z4537 u53 53),Z289,Z289⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5375 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1920 u69 69),Z6018,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6920,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z460,(R (R Z4783 u63 63) u127 127),Z460,Z460⟩,⟨(R Z1208 u20 20),(R (R (R Z5571 u29 29) u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2064,(R u61 Z6271 61),Z2064,Z2064⟩,⟨Z3388,(R Z7141 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R Z4900 u53 53) u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5705,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u126 Z2384 126),Z6522,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3663,(R Z7379 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z798,(R (R (R Z5053 u53 53) u63 63) u127 127),Z798,Z798⟩,⟨Z1731,(R (R Z5833 u45 45) u53 53),Z1731,Z1731⟩,⟨(R (R Z2639 u49 49) u59 59),Z6755,(R (R Z2639 u49 49) u59 59),(R (R Z2639 u49 49) u59 59)⟩,⟨(R Z4082 u106 106),(R Z7629 u108 108),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4250 u63 63) u127 127),(R Z7723 u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R Z5267 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),Z5854,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2677,Z6797,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4647 u45 45) u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,Z5409,Z1079,Z1079⟩,⟨Z1968,Z6082,Z1968,Z1968⟩,⟨(R u121 Z3048 121),Z6971,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4832,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 Z1270 121),(R (R Z5628 u45 45) u53 53),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6346,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3475,Z7207,Z3475,Z3475⟩⟩,⟨⟨(R Z699 u94 94),(R Z4962 u53 53),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1581,(R (R Z5742 u63 63) u127 127),Z1581,Z1581⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R u61 Z6623 61) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3776,Z7439,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4330 u106 106),(R Z7812 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5306 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R u61 Z5875 61),Z1831,Z1831⟩,⟨Z2832,(R Z6837 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R Z4711 u53 53),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,Z5492,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R u61 Z6143 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3302 126),(R Z7012 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4854,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1339 u94 94),(R (R Z5651 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u107 Z2238 107) u108 108),(R u61 Z6407 61),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3545,(R Z7261 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5011 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u92 Z1637 92),(R Z5771 u106 106),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u121 Z2535 121),(R Z6682 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3860,Z7501,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4483 u45 45),(R Z7837 u108 108),(R Z189 u66 66)⟩,⟨Z961,(R Z5353 u106 106),Z961,Z961⟩,⟨(R (R Z1870 u108 108) u116 116),Z5970,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2885,Z6887,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),(R Z4747 u53 53),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5541 u29 29) u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6214,Z2044,Z2044⟩,⟨Z3353,(R Z7064 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4886,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u92 Z1421 92),(R Z5689 u53 53),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2330,Z6474,Z2330,Z2330⟩,⟨Z3613,Z7301,Z3613,Z3613⟩⟩,⟨⟨Z779,(R (R Z5041 u63 63) u127 127),Z779,Z779⟩,⟨(R u65 Z1698 65),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,(R Z6727 u108 108),Z2596,Z2596⟩,⟨Z4026,Z7540,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4559 u45 45) u106 106),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1051,(R Z5379 u106 106),Z1051,Z1051⟩,⟨Z1924,(R u61 Z6031 61),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6927,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z478,Z4794,Z478,Z478⟩,⟨(R u84 Z1213 84),(R (R Z5577 u29 29) u53 53),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2070,Z6298,Z2070,Z2070⟩,⟨Z3424,(R Z7150 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z652,Z4921,Z652,Z652⟩,⟨Z1484,(R Z5711 u106 106),Z1484,Z1484⟩,⟨(R Z2396 u106 106),(R u61 Z6531 61),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3677,(R Z7390 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z803,(R Z5198 u106 106),Z803,Z803⟩,⟨Z1750,(R (R (R Z5837 u45 45) u63 63) u127 127),Z1750,Z1750⟩,⟨Z2656,(R Z6760 u108 108),Z2656,Z2656⟩,⟨Z4099,(R Z7641 u116 116),Z4099,Z4099⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4190,(R Z7676 u116 116),(R u1 Z5 1)⟩,⟨Z808,(R (R Z5231 u29 29) u53 53),Z808,Z808⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z5842 u63 63) u127 127),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨(R Z2661 u116 116),Z6774,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4575 u53 53) u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1060,(R (R Z5393 u45 45) u53 53),Z1060,Z1060⟩,⟨(R (R Z1945 u46 46) u54 54),Z6046,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z6942 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z492 u66 66) u106 106),(R Z4803 u106 106),(R (R Z492 u66 66) u106 106),(R (R Z492 u66 66) u106 106)⟩,⟨(R u84 Z1221 84),(R (R (R Z5585 u29 29) u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2075,(R u61 Z6319 61),Z2075,Z2075⟩,⟨Z3433,(R Z7165 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4931,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5728 u45 45) u53 53),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2431,(R Z6586 u108 108),Z2431,Z2431⟩,⟨Z3712,Z7403,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4267,(R Z7783 u108 108),(R u1 Z36 1)⟩,⟨Z859,(R (R (R Z5276 u63 63) u106 106) u127 127),Z859,Z859⟩,⟨Z1820,Z5860,Z1820,Z1820⟩,⟨(R Z2691 u20 20),Z6818,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4670 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5415,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1976 u118 118),(R (R u61 Z6095 61) u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z6980 u116 116),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z546,(R Z4839 u106 106),Z546,Z546⟩,⟨(R u121 Z1279 121),Z5635,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2160 u41 41) u58 58),Z6370,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3503,(R Z7223 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z705,Z4986,Z705,Z705⟩,⟨(R Z1601 u127 127),(R Z5747 u53 53),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2488,Z6642,Z2488,Z2488⟩,⟨Z3793,Z7462,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4383 u29 29) u106 106),Z7820,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z5321,Z917,Z917⟩,⟨Z1836,(R u61 Z5911 61),Z1836,Z1836⟩,⟨Z2858,(R Z6859 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4726 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5505 u53 53) u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6158,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3315 u127 127),Z7022,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z577,(R Z4861 u106 106),Z577,Z577⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5660,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2254,Z6430,Z2254,Z2254⟩,⟨Z3563,Z7275,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),(R Z5018 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u92 Z1649 92),(R Z5776 u106 106),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u121 Z2547 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3866,(R Z7508 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z247,Z4506,(R (R Z7849 u108 108) u116 116),Z247⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5363 u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1902,Z5994,Z1902,Z1902⟩,⟨(R (R Z2904 u54 54) u64 64),Z6896,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z436,Z4771,Z436,Z436⟩,⟨Z1184,(R (R Z5559 u29 29) u45 45),Z1184,Z1184⟩,⟨Z2053,Z6230,Z2053,Z2053⟩,⟨Z3373,(R Z7080 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z632,Z4891,Z632,Z632⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5696,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2342 u125 125),Z6498,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3620,Z7315,Z3620,Z3620⟩⟩,⟨⟨Z787,(R (R Z5046 u63 63) u127 127),Z787,Z787⟩,⟨Z1706,(R (R Z5824 u45 45) u53 53),Z1706,Z1706⟩,⟨Z2613,(R Z6744 u108 108),Z2613,Z2613⟩,⟨(R (R Z4046 u63 63) u127 127),(R Z7563 u108 108),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4211,(R Z7684 u108 108),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z5243 u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R (R Z5846 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2665,Z6785,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1070 u69 69),Z5400,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1951,Z6054,Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R Z6957 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4816 u29 29) u106 106),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1225 84),(R Z5604 u53 53),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2079,Z6330,Z2079,Z2079⟩,⟨Z3443,Z7190,Z3443,Z3443⟩⟩,⟨⟨Z679,Z4946,Z679,Z679⟩,⟨Z1553,Z5735,Z1553,Z1553⟩,⟨(R u107 Z2440 107),(R u61 Z6599 61),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3750,(R Z7421 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4283 u45 45),Z7797,(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R Z5294 u53 53),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1824,(R (R (R Z5865 u53 53) u63 63) u127 127),Z1824,Z1824⟩,⟨Z2764,Z6824,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),Z4683,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z5452,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z6114,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u92 Z3104 92),Z6987,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z551,(R Z4845 u53 53),Z551,Z551⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5640,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2230 107),(R Z6386 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3519,Z7232,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4990 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u127 127),(R (R Z5751 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2500,(R Z6658 u108 108),Z2500,Z2500⟩,⟨Z3823,(R Z7472 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4417 u29 29) u63 63) u127 127),(R Z7827 u108 108),Z163⟩,⟨(R Z940 u20 20),(R (R Z5336 u29 29) u53 53),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1848,(R (R u61 Z5947 61) u116 116),Z1848,Z1848⟩,⟨(R Z2873 u127 127),Z6866,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z387,Z4734,Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5521 u29 29),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6178,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R (R Z7032 u108 108) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u92 Z584 92),(R Z4865 u106 106),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1373 92),(R Z5666 u106 106),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2258,(R Z6442 u116 116),Z2258,Z2258⟩,⟨Z3569,(R Z7283 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z754,(R Z5031 u45 45),Z754,Z754⟩,⟨Z1659,(R Z5780 u106 106),Z1659,Z1659⟩,⟨Z2556,(R Z6710 u116 116),Z2556,Z2556⟩,⟨Z3974,Z7516,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z270,(R Z4515 u106 106),Z270,Z270⟩,⟨(R u84 Z1008 84),Z5371,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1911,Z6006,Z1911,Z1911⟩,⟨Z2924,Z6906,Z2924,Z2924⟩⟩,⟨⟨Z456,Z4778,Z456,Z456⟩,⟨(R Z1203 u20 20),(R Z5566 u29 29),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2059,Z6250,Z2059,Z2059⟩,⟨Z3384,Z7107,Z3384,Z3384⟩⟩,⟨⟨Z641,Z4896,Z641,Z641⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5701 u63 63) u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2347 u125 125),Z6514,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3649,(R Z7349 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z795,(R (R Z5050 u63 63) u127 127),Z795,Z795⟩,⟨Z1726,(R Z5829 u45 45),Z1726,Z1726⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨(R Z4067 u29 29),(R Z7616 u116 116),(R Z4067 u29 29),(R Z4067 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4237 u53 53),(R Z7716 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5256,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1796 107),(R (R Z5851 u63 63) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2671,(R Z6791 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z327 71),(R Z4638 u45 45),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1075 u69 69),Z5405,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1961,(R u61 Z6071 61),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6967 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z522,Z4826,Z522,Z522⟩,⟨Z1232,(R (R Z5613 u53 53) u106 106),Z1232,Z1232⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6338,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3456,Z7203,Z3456,Z3456⟩⟩,⟨⟨Z689,Z4950,Z689,Z689⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5739 u53 53),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2461,(R Z6614 u108 108),Z2461,Z2461⟩,⟨Z3760,(R Z7432 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,Z4306,Z7802,Z88⟩,⟨Z895,(R (R Z5302 u63 63) u127 127),Z895,Z895⟩,⟨Z1828,(R (R (R Z5870 u53 53) u63 63) u127 127),Z1828,Z1828⟩,⟨(R (R Z2770 u118 118) u125 125),Z6831,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4705 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5468 u106 106),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z6134,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),(R Z7005 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z559,(R Z4849 u106 106),Z559,Z559⟩,⟨(R u92 Z1316 92),(R Z5648 u53 53),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u107 Z2235 107),Z6398,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3530,Z7242,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z723 7),Z5007,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5768 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2504,(R (R u61 Z6675 61) u108 108),Z2504,Z2504⟩,⟨Z3854,(R (R Z7484 u108 108) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4467 u63 63) u127 127),(R Z7832 u116 116),(R u84 Z184 84)⟩,⟨(R u84 Z948 84),Z5350,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1867 u116 116),Z5958,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2877 u127 127),(R Z6876 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4744,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R (R Z5534 u29 29) u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,Z6198,Z2035,Z2035⟩,⟨Z3337,Z7044,Z3337,Z3337⟩⟩,⟨⟨Z599,Z4883,Z599,Z599⟩,⟨Z1378,(R Z5670 u106 106),Z1378,Z1378⟩,⟨Z2262,Z6450,Z2262,Z2262⟩,⟨Z3577,Z7296,Z3577,Z3577⟩⟩,⟨⟨Z771,(R Z5038 u53 53),Z771,Z771⟩,⟨(R u65 Z1692 65),(R (R Z5784 u53 53) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6719,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,⟨Z4006,Z7531,Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z293,(R Z4539 u53 53),Z293,Z293⟩,⟨Z1023,(R Z5376 u106 106),Z1023,Z1023⟩,⟨(R Z1921 u69 69),(R Z6022 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2928 u118 118),Z6924,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z462,Z4787,Z462,Z462⟩,⟨(R u84 Z1209 84),(R (R Z5573 u29 29) u53 53),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2067,(R Z6286 u116 116),Z2067,Z2067⟩,⟨Z3413,Z7146,Z3413,Z3413⟩⟩,⟨⟨(R Z649 u69 69),Z4901,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u92 Z1439 92),(R (R Z5706 u63 63) u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u126 Z2388 126),(R Z6526 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3672,Z7383,Z3672,Z3672⟩⟩,⟨⟨Z799,Z5054,Z799,Z799⟩,⟨Z1739,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),Z1739,Z1739⟩,⟨Z2651,Z6757,Z2651,Z2651⟩,⟨(R Z4083 u106 106),Z7635,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4251 u63 63) u127 127),(R (R Z7728 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z5269 u45 45) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),Z5855,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2678,Z6800,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z331 71),Z4651,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,Z5410,Z1082,Z1082⟩,⟨(R Z1971 u118 118),(R u61 Z6083 61),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6973,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4833,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1271 121),(R (R (R Z5631 u45 45) u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6350,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3491,Z7209,Z3491,Z3491⟩⟩,⟨⟨(R Z701 u94 94),(R Z4974 u29 29),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1582,(R Z5743 u53 53),Z1582,Z1582⟩,⟨(R (R Z2477 u46 46) u64 64),Z6626,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3780,(R Z7440 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4365 u63 63) u127 127),(R (R Z7813 u108 108) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),(R (R (R Z5309 u53 53) u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1832,(R u61 Z5895 61),Z1832,Z1832⟩,⟨Z2852,(R Z6852 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z364 71),(R Z4714 u53 53),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z6146,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3303 126),Z7016,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4855 u53 53),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1341,(R (R Z5652 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R u107 Z2239 107) u108 108),Z6414,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3546,Z7265,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z739 71),(R Z5014 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u92 Z1638 92),(R Z5772 u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2538 121),(R (R u61 Z6683 61) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3861,Z7503,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4490,(R (R Z7838 u108 108) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5356,Z969,Z969⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨Z2888,Z6889,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),Z4748,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5543 u29 29) u45 45) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2045,(R u61 Z6215 61),Z2045,Z2045⟩,⟨Z3355,Z7068,Z3355,Z3355⟩⟩,⟨⟨Z626,Z4887,Z626,Z626⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5691,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2332,(R Z6478 u108 108),Z2332,Z2332⟩,⟨Z3615,(R Z7303 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z780,Z5042,Z780,Z780⟩,⟨(R u65 Z1700 65),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6731,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z4027,(R Z7548 u108 108),Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4562 u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1053,(R Z5380 u106 106),Z1053,Z1053⟩,⟨Z1925,Z6034,Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z6928 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z487 u66 66),(R Z4795 u53 53),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u84 Z1215 84),(R (R (R Z5580 u29 29) u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2071,Z6306,Z2071,Z2071⟩,⟨Z3425,(R Z7154 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z653,Z4924,Z653,Z653⟩,⟨Z1485,(R (R Z5713 u53 53) u106 106),Z1485,Z1485⟩,⟨Z2401,Z6570,Z2401,Z2401⟩,⟨Z3689,Z7391,Z3689,Z3689⟩⟩,⟨⟨Z804,Z5202,Z804,Z804⟩,⟨(R (R Z1760 u66 66) u106 106),Z5838,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2657,(R Z6762 u116 116),Z2657,Z2657⟩,⟨(R Z4107 u53 53),Z7655,(R Z4107 u53 53),(R Z4107 u53 53)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4191,(R Z7678 u108 108),(R u1 Z6 1)⟩,⟨Z809,(R (R (R Z5234 u29 29) u63 63) u127 127),Z809,Z809⟩,⟨Z1765,(R Z5843 u53 53),Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R Z6775 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4579 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1062,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1062,Z1062⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z6047 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6950,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4806,Z493,Z493⟩,⟨Z1222,(R (R (R Z5586 u29 29) u63 63) u127 127),Z1222,Z1222⟩,⟨Z2076,Z6322,Z2076,Z2076⟩,⟨Z3437,(R (R Z7168 u108 108) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4933 u53 53),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5731 u45 45) u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 Z2432 107),Z6590,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3713,Z7405,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4271,(R Z7787 u108 108),(R u1 Z37 1)⟩,⟨Z864,(R Z5285 u45 45),Z864,Z864⟩,⟨Z1821,(R (R Z5861 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2757,Z6820,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4671 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5416 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,Z6102,Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6983,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z547,Z4842,Z547,Z547⟩,⟨(R u121 Z1280 121),(R (R Z5637 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6374,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3505,Z7227,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R Z4987 u53 53),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1602 u127 127),(R Z5748 u53 53),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2489,(R Z6646 u116 116),Z2489,Z2489⟩,⟨Z3795,(R Z7464 u108 108),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4391 u29 29) u45 45),(R Z7821 u116 116),Z141⟩,⟨Z928,(R (R Z5326 u63 63) u127 127),Z928,Z928⟩,⟨Z1837,(R u61 Z5919 61),Z1837,Z1837⟩,⟨Z2863,(R Z6861 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4727 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z5506,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z6162 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z7023 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u92 Z578 92),(R Z4862 u106 106),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5661,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2255,(R u61 Z6431 61),Z2255,Z2255⟩,⟨Z3564,(R Z7276 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R Z5019 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u92 Z1650 92),(R Z5777 u106 106),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u121 Z2548 121),(R (R (R u61 Z6695 61) u108 108) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3868,(R Z7510 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4509 u63 63) u127 127),(R (R Z7851 u108 108) u116 116),Z267⟩,⟨(R u84 Z1002 84),Z5367,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1903,Z5998,Z1903,Z1903⟩,⟨Z2912,(R Z6897 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z440,Z4772,Z440,Z440⟩,⟨Z1191,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1191,Z1191⟩,⟨Z2055,(R u61 Z6231 61),Z2055,Z2055⟩,⟨Z3375,Z7083,Z3375,Z3375⟩⟩,⟨⟨Z635,Z4892,Z635,Z635⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5697 u63 63) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2344 u125 125),Z6502,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3642,Z7338,Z3642,Z3642⟩⟩,⟨⟨Z788,(R Z5047 u53 53),Z788,Z788⟩,⟨Z1712,(R Z5825 u45 45),Z1712,Z1712⟩,⟨Z2619,(R Z6746 u116 116),Z2619,Z2619⟩,⟨Z4055,Z7605,Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4214 u106 106),Z7700,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R Z5246 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R Z5848 u53 53),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2667,Z6786,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1072 u69 69),Z5401,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1952,Z6058,Z1952,Z1952⟩,⟨(R (R u121 Z2964 121) u125 125),Z6959,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4820 u29 29),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1226 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2080,(R u61 Z6331 61),Z2080,Z2080⟩,⟨Z3446,Z7191,Z3446,Z3446⟩⟩,⟨⟨Z680,Z4947,Z680,Z680⟩,⟨Z1558,Z5736,Z1558,Z1558⟩,⟨(R Z2451 u127 127),Z6602,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3754,Z7426,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4291,Z7798,(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z5296,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,Z5866,Z1825,Z1825⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6825 u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4690 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R (R Z5463 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z6118,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6988 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z553,Z4846,Z553,Z553⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5641,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),(R (R u61 Z6387 61) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3522,Z7233,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R Z4992 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R (R Z5752 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2501 u108 108),(R Z6666 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3828,(R Z7475 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4418 u29 29) u63 63) u127 127),(R (R Z7828 u108 108) u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z944 84),(R (R (R Z5339 u29 29) u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1851,(R u61 Z5951 61),Z1851,Z1851⟩,⟨Z2874,(R Z6867 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z389 1),Z4739,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5529 u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6182,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z7033 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u92 Z586 92),(R Z4866 u106 106),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1374 92),(R Z5667 u106 106),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2259,(R (R u61 Z6443 61) u116 116),Z2259,Z2259⟩,⟨Z3570,(R (R Z7288 u108 108) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z758,(R (R (R Z5035 u45 45) u63 63) u127 127),Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5781 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6715,Z2560,Z2560⟩,⟨Z3982,Z7517,Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z287,(R Z4523 u45 45),Z287,Z287⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5372 u63 63) u127 127),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1914,Z6010,Z1914,Z1914⟩,⟨(R (R Z2925 u116 116) u118 118),Z6910,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z457,(R Z4780 u53 53),Z457,Z457⟩,⟨(R Z1205 u20 20),(R Z5567 u29 29),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2061,Z6258,Z2061,Z2061⟩,⟨Z3385,(R Z7114 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z644,(R (R Z4897 u63 63) u127 127),Z644,Z644⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5703 u53 53),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u126 Z2377 126),(R Z6518 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3651,Z7370,Z3651,Z3651⟩⟩,⟨⟨Z796,(R Z5051 u53 53),Z796,Z796⟩,⟨Z1728,(R (R (R Z5831 u45 45) u63 63) u127 127),Z1728,Z1728⟩,⟨(R (R Z2634 u49 49) u59 59),Z6752,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨Z4074,(R Z7623 u108 108),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4239 u53 53),Z7718,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z5257 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R (R Z5852 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2672,Z6794,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z328 71),(R Z4639 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,Z5406,Z1076,Z1076⟩,⟨Z1963,Z6074,Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R Z6969 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4828 u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1265 121),(R Z5615 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6342 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3471,Z7204,Z3471,Z3471⟩⟩,⟨⟨Z693,(R (R Z4951 u63 63) u127 127),Z693,Z693⟩,⟨(R (R Z1579 u29 29) u63 63),Z5740,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2463,Z6618,Z2463,Z2463⟩,⟨Z3762,Z7436,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4310 u63 63) u127 127),(R Z7808 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z5304,Z897,Z897⟩,⟨Z1829,(R (R (R Z5871 u53 53) u63 63) u127 127),Z1829,Z1829⟩,⟨(R Z2771 u125 125),Z6833,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4706 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5471 u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),Z6138,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z7009,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z561,Z4852,Z561,Z561⟩,⟨(R u92 Z1317 92),(R (R (R Z5649 u53 53) u63 63) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R u107 Z2236 107) u108 108),(R u61 Z6399 61),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3531,(R Z7244 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),(R Z5008 u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5769 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2505 u108 108),Z6678,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3858,(R Z7485 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4474 u106 106),(R Z7833 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z950 84),(R (R Z5351 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5962,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2878,(R (R Z6879 u108 108) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4745,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R (R Z5538 u29 29) u53 53),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6202,Z2041,Z2041⟩,⟨Z3351,(R Z7049 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z620 u29 29),Z4884,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1381,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1381,Z1381⟩,⟨(R Z2266 u43 43),Z6458,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3606,Z7299,Z3606,Z3606⟩⟩,⟨⟨Z774,Z5039,Z774,Z774⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5785 u53 53) u63 63) u106 106) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6720,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨(R Z4010 u106 106),Z7533,(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4551 u63 63) u127 127),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1044 u29 29),(R Z5377 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1922 u69 69),(R (R u61 Z6023 61) u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2929 u116 116),Z6925,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z467,(R Z4789 u106 106),Z467,Z467⟩,⟨Z1210,(R Z5574 u29 29),Z1210,Z1210⟩,⟨Z2068,(R u61 Z6291 61),Z2068,Z2068⟩,⟨Z3415,Z7147,Z3415,Z3415⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4902 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5707 u63 63) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u126 Z2390 126),(R (R u61 Z6527 61) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3674,(R Z7384 u108 108),Z3674,Z3674⟩⟩,⟨⟨Z800,(R (R Z5055 u63 63) u127 127),Z800,Z800⟩,⟨Z1741,(R Z5835 u45 45),Z1741,Z1741⟩,⟨Z2652,Z6758,Z2652,Z2652⟩,⟨(R Z4091 u45 45),Z7638,(R Z4091 u45 45),(R Z4091 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4254,(R Z7729 u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z5270 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R (R Z5856 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2680,Z6801,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z332 71),(R Z4659 u53 53),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R (R Z5411 u63 63) u127 127),Z1088,Z1088⟩,⟨(R Z1973 u118 118),(R Z6086 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3059 121),Z6975,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4834 u53 53),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1274 121),Z5632,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z6354,Z2151,Z2151⟩,⟨Z3495,Z7210,Z3495,Z3495⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4975 u29 29) u53 53),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1590,Z5744,Z1590,Z1590⟩,⟨(R (R Z2478 u46 46) u64 64),Z6630,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3782,Z7455,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4371 u29 29),(R Z7814 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z5310,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R u61 Z5899 61),Z1833,Z1833⟩,⟨Z2854,Z6856,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4718 u53 53) u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5496,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z6150,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3304 126),(R Z7018 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z573,Z4856,Z573,Z573⟩,⟨Z1358,(R Z5653 u106 106),Z1358,Z1358⟩,⟨(R (R u107 Z2240 107) u108 108),Z6418,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3547,(R Z7268 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),(R Z5015 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u92 Z1639 92),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u121 Z2541 121),Z6686,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3862,Z7504,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4494,(R Z7839 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),Z5358,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1893 u45 45),Z5978,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2897,Z6890,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),Z4749,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R (R Z5546 u29 29) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,(R Z6218 u108 108),Z2047,Z2047⟩,⟨Z3357,Z7069,Z3357,Z3357⟩⟩,⟨⟨Z628,(R (R Z4888 u63 63) u127 127),Z628,Z628⟩,⟨(R u92 Z1423 92),(R (R Z5692 u63 63) u127 127),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2334,(R (R u61 Z6479 61) u108 108),Z2334,Z2334⟩,⟨Z3616,Z7308,Z3616,Z3616⟩⟩,⟨⟨Z782,(R Z5043 u53 53),Z782,Z782⟩,⟨(R u65 Z1701 65),(R (R Z5819 u45 45) u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6733,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z4030,(R Z7553 u108 108),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4567 u106 106),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1054,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1054,Z1054⟩,⟨Z1928,Z6038,Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z6938,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z488 u66 66) u106 106),Z4796,(R (R Z488 u66 66) u106 106),(R (R Z488 u66 66) u106 106)⟩,⟨Z1217,(R (R Z5581 u29 29) u53 53),Z1217,Z1217⟩,⟨Z2072,(R u61 Z6307 61),Z2072,Z2072⟩,⟨Z3427,Z7158,Z3427,Z3427⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨Z1487,(R Z5714 u106 106),Z1487,Z1487⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z6574,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,⟨Z3696,(R Z7394 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z805,Z5206,Z805,Z805⟩,⟨(R Z1761 u66 66),(R Z5839 u53 53),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2658,Z6764,Z2658,Z2658⟩,⟨Z4111,(R Z7663 u108 108),Z4111,Z4111⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33159 ok33159)
