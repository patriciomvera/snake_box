import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s43895 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 111063023157322) (lf 90117)) (node (lf 15235113123) (lf 8855256909476329340980) (lf 15235113123) (lf 15235113123)) (node (lf 15570862216) (lf 1080981566769725526) (lf 15570862216) (lf 15570862216)) (node (lf 16712081641) (lf 134701986283568) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887797121270128132100) (lf 10201653272) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1044936280432214152) (lf 7896125297933001785398) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14430150867) (lf 134699301863432) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 138004682096720) (lf 811091) (lf 811091))) (node (node (lf 117110136316053) (lf 9150395792063801491480) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686289) (lf 1117019159478976570) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275482) (lf 1103473178237517846) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1941725) (lf 765688908372852748) (lf 1941725) (lf 1941725))) (node (node (lf 14698111123) (lf 9150666008041444212760) (lf 14698111123) (lf 14698111123)) (node (lf 3959775259) (lf 8265105227498765598796) (lf 3959775259) (lf 3959775259)) (node (lf 15504023779) (lf 1103478676735262756) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 765702102512386084) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3440993) (lf 8560199081786545356862) (lf 1335431)) (node (lf 12148056197) (lf 12080627764) (lf 12148056197) (lf 12148056197)) (node (lf 981897982156300482) (lf 9150621011627589025888) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1080994217999302828) (lf 16845832272) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695889) (lf 13690830859) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 1026920777712959542) (lf 3288703019) (lf 3288703019)) (node (lf 1531270608053633044) (lf 1130493675819008012) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 5534689829625983565832) (lf 1859795) (lf 1859795))) (node (node (lf 118207768879251) (lf 123155503644696) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187621) (lf 136353133035596) (lf 3557187621) (lf 3557187621)) (node (lf 1810637) (lf 1103509462121775126) (lf 1810637) (lf 1810637)) (node (lf 3227907) (lf 828753600833699860) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1080958476085575724) (lf 1302559) (lf 1302559)) (node (lf 11732696719070564040734) (lf 8265105231896812109908) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9003074085041039229124) (lf 1103512761596231716) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244331) (lf 101166210400294) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 1044957166320730182) (lf 4630814725)) (node (lf 12282290339) (lf 9150566944242804670516) (lf 12282290339) (lf 12282290339)) (node (lf 1062970472097464460) (lf 1080990362862747750) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438291503) (lf 1130531062570352702) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 1117009264881107028) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 16107044922) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1130534357749841932) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 828753600028393480) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768329) (lf 8486457120597125791768) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 131955757547606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195679) (lf 137999044771866) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260681) (lf 855785094336987158) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 7896161321232462676012) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1035944469642133588) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 134701315194918) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277119) (lf 999890383050309670) (lf 3277119) (lf 3277119)))) (node (node (node (lf 145137145552900) (lf 3473785) (lf 145137145552900) (lf 145137145552900)) (node (lf 15637733513) (lf 963870381587251254) (lf 15637733513) (lf 15637733513)) (node (lf 16040845519) (lf 1130493675550572552) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662138960) (lf 134705744511046) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46730922074131) (lf 136348502573176) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 1026938369496236090) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 134700107087892) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956299961) (lf 6124985642184786214924) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 101715094446217) (lf 8486511163792654336024) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 126459138850916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315920) (lf 137999447277600) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 828753601639006240) (lf 3195157) (lf 3195157))) (node (node (lf 123705863905425) (lf 8855464070661142249516) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369674949) (lf 8486511197877514797142) (lf 15369674949) (lf 15369674949)) (node (lf 1621361844068098150) (lf 138000118448170) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178833) (lf 1071957878195994672) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 130854232637520) (lf 155659)) (node (lf 55528894341157) (lf 1080962874132086836) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1008926171754922074) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 1103509463866605616) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11610988677) (lf 83571944439832) (lf 11610988677) (lf 11610988677)) (node (lf 58827831861283) (lf 918834387998048310) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698602707) (lf 1103503963624030216) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 134706147213400) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283269) (lf 8412535036313332006936) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328720) (lf 8456585274) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224371956933029675210) (lf 1130500273559961622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1720444884563640382) (lf 855785093665898508) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14832378011) (lf 7822230229749414133804) (lf 14832378011) (lf 14832378011)) (node (lf 483373) (lf 8486529206778466173004) (lf 483373) (lf 483373)) (node (lf 15504007331) (lf 1103486373316771876) (lf 15504007331) (lf 15504007331)) (node (lf 3326241) (lf 855785095276511268) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3391845) (lf 999903577189843006) (lf 1597603)) (node (lf 125906229502117) (lf 7896161325630509187124) (lf 125906229502117) (lf 125906229502117)) (node (lf 119860593516738) (lf 8855473108646722584676) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129856929871) (lf 134705745166440) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433759) (lf 15033171979) (lf 1433759) (lf 1433759)) (node (lf 3020251149) (lf 1035927978309894198) (lf 3020251149) (lf 3020251149)) (node (lf 1098999269653364884) (lf 1130496974353940492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2040053) (lf 5682272789415183171592) (lf 2040053) (lf 2040053))) (node (node (lf 100615985488019) (lf 131951596797976) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973740197) (lf 123159530176596) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690001999) (lf 1130493676758532122) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293443) (lf 855765298966937620) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 116559775957036) (lf 6375612447) (lf 6375612447)) (node (lf 12819284126) (lf 8855401042256591503444) (lf 12819284126) (lf 12819284126)) (node (lf 9003074085041038983332) (lf 1130500274633703462) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211569) (lf 999900283486847014) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 8781695125257353756746) (lf 13221568645)) (node (lf 15503646887) (lf 8486529193584326639668) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 1117024657439916144) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058031) (lf 138001863278660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570256915) (lf 1008923970718318603) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 1008918473160097850) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 1130491477332590612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 101164197281800) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233365) (lf 954846692342661144) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107957911) (lf 125358956118106) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245099679) (lf 1130534358689366042) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195149) (lf 1071957876451164182) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 8043744281021662281772) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1080980466318524500) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996386) (lf 1103509463195516966) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3227973) (lf 8781650069469870669862) (lf 3227973) (lf 3227973)))) (node (node (node (lf 17716936713) (lf 3219847) (lf 17716936713) (lf 17716936713)) (node (lf 12416491657) (lf 100064014319670) (lf 12416491657) (lf 12416491657)) (node (lf 1513262256791076940) (lf 1130496974085505032) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 132507192107241) (lf 134703731048522) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981044251920580612) (lf 8043555118842196099096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16040583343) (lf 119853881704506) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 137998642053140) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284664) (lf 7010429357724455305228) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635278484) (lf 8486529178191163850776) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107974297) (lf 15301853284) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490593) (lf 137999447359520) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162391) (lf 101165807894560) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 9150620983040286703660) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1008923972731666518) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803303) (lf 1130531061228175402) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342673) (lf 1044931877553242160) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 1071978769453793374) (lf 548883)) (node (lf 11611185315) (lf 117659824472116) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 1080983764853407834) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098538) (lf 134702926594110) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385035) (lf 98965107228724) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 8043744286519220420662) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 1103512759717183496) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 1130534363252768862) (lf 2007219) (lf 2007219))) (node (node (lf 47832447000599) (lf 819738703521300504) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 116561923440716) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 1130511268676403222) (lf 14832853205) (lf 14832853205)) (node (lf 17249018097) (lf 8781505939988143390732) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805747853) (lf 9150395803058917769260) (lf 10805747853) (lf 10805747853)) (node (lf 34638576148511) (lf 8855473095452583051340) (lf 34638576148511) (lf 34638576148511)) (node (lf 1603338648727339076) (lf 137999715713060) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162407) (lf 855774095059959844) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1044942872669519940) (lf 1409359877)) (node (lf 1368103) (lf 9150539922645040398388) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1117018059967381604) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 134702925660222) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731940489) (lf 868363) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 13690830906) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 138001058463756) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 675614716802023432) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 8412634115505134338072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098979476296319124) (lf 131955623329876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825364418639) (lf 1130500273828397082) (lf 69825364418639) (lf 69825364418639)) (node (lf 3449251) (lf 7010483406417541988374) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 8486511196778003169364) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1130507971215212582) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326257) (lf 855775193363628070) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 1044957166320730192) (lf 11074183301)) (node (lf 12416508069) (lf 1035926877456089140) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 1130484879457419272) (lf 5302214727) (lf 5302214727)) (node (lf 131957436039342) (lf 134703730999366) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14161191059) (lf 1035947770123173978) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 1008922871206674490) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068439) (lf 1130494775867523092) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 999873890375745544) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954929301) (lf 8486466127796380549144) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802102669479) (lf 136354072559706) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008928926708908190) (lf 1130494776672829472) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326221) (lf 82469278236694) (lf 3326221) (lf 3326221))) (node (node (lf 1297089471455674392) (lf 963864886713696300) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 13758931139) (lf 1080980467258097748) (lf 13758931139) (lf 13758931139)) (node (lf 1108016365787996326) (lf 1103478677137915946) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3227975) (lf 101166478917674) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253513) (lf 3408255) (lf 1253513) (lf 1253513)) (node (lf 15637881009) (lf 119858981978166) (lf 15637881009) (lf 15637881009)) (node (lf 1728595) (lf 138001058430984) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 1103509465611436106) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12147925139) (lf 774702707247513624) (lf 12147925139) (lf 12147925139)) (node (lf 1369155862660497452) (lf 123152416636986) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 66526963769369) (lf 1130531059751780372) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105595) (lf 666609716033650700) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1026904286380720152) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 15436071014) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 1130525562998865952) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293463) (lf 855771896036704288) (lf 3293463) (lf 3293463))) (node (node (lf 3422904355) (lf 94566456573996) (lf 3422904355) (lf 3422904355)) (node (lf 1468220762757849154) (lf 9150611998930776129622) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16712016103) (lf 1103486374122078256) (lf 16712016103) (lf 16712016103)) (node (lf 3473749) (lf 104465953325118) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 999903577189695550) (lf 1204357)) (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 1117012562812010586) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177901) (lf 16845832262) (lf 16175177901) (lf 16175177901))) (node (node (lf 1216014783430770698) (lf 475147) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 11544125602) (lf 8486484158687564480566) (lf 11544125602) (lf 11544125602)) (node (lf 48933972254741) (lf 1130485979237498892) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 6051162634893771505672) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238889312274) (lf 112160387203096) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12282388643) (lf 125358016593996) (lf 12282388643) (lf 12282388643)) (node (lf 15101305037) (lf 137998776270870) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 675621313871790100) (lf 3162371) (lf 3162371))) (node (node (lf 120957017735316) (lf 918828887084318764) (lf 120957017735316) (lf 120957017735316)) (node (lf 69823216672815) (lf 112158642618444) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727093284) (lf 1103503965503078436) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 1071967769371164742) (lf 2483134469)) (node (lf 1324114368627269666) (lf 8412679166894570913844) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 130305886871693) (lf 1080990361923174502) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833839) (lf 138001460625470) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 1032203) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907620) (lf 15033172026) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 134699570298892) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 7010483398720960593928) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 918817895323631640) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424395685918) (lf 1130511268944838682) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 136350985551916) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 1026937270387376212) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780423) (lf 1103492970520854566) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408183) (lf 909818389160575014) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 9150666023434607001652) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 1130488177992351752) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913489) (lf 16442392646) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013756563) (lf 123154363039840) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 1117009263874179130) (lf 11879702695) (lf 11879702695)) (node (lf 135254360342678) (lf 134702523645972) (lf 135254360342678) (lf 135254360342678)) (node (lf 206716307161192) (lf 5534689831825006821388) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715631349911) (lf 963853891597418520) (lf 101715631349911) (lf 101715631349911)) (node (lf 135801968320663) (lf 15033253984) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018385) (lf 134702523744288) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 1044917583902081046) (lf 3260687) (lf 3260687))) (node (node (lf 15100813471) (lf 8412724198492798189612) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182403) (lf 981902373625217110) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1130507971483648042) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162443) (lf 8781505956480817807402) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 3539327) (lf 614411) (lf 614411)) (node (lf 1044936280432230564) (lf 12214681654) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5704933395) (lf 134699301781512) (lf 5704933395) (lf 5704933395)) (node (lf 1153054011597586608) (lf 134705073340496) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12147957909) (lf 8264952076524132401176) (lf 12147957909) (lf 12147957909)) (node (lf 167133284016172) (lf 1080989262411497530) (lf 167133284016172) (lf 167133284016172)) (node (lf 1794139) (lf 1103469879702585366) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 8781316788803793485836) (lf 2105581) (lf 2105581))) (node (node (lf 10404368998033136959498) (lf 1035911485635477528) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228341811) (lf 136355548954736) (lf 4228341811) (lf 4228341811)) (node (lf 6913040483) (lf 1103473179177041956) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 1044923081460219936) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 100067638165556) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511682) (lf 1035945570495938646) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145189) (lf 1103492971191943216) (lf 16175145189) (lf 16175145189)) (node (lf 3424599) (lf 107764488273988) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3293529) (lf 12348751952) (lf 155653)) (node (lf 8338730055520019054755) (lf 12080070708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15570862216) (lf 1117010363788755030) (lf 15570862216) (lf 15570862216)) (node (lf 16712081641) (lf 138000521166896) (lf 16712081641) (lf 16712081641))) (node (node (lf 1207006484530044938) (lf 963853892201398296) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1400875) (lf 8043699250522946633782) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 137997836746760) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 134705073340504) (lf 811059) (lf 811059))) (node (node (lf 12147925125) (lf 100065759117336) (lf 12147925125) (lf 12147925125)) (node (lf 16174686381) (lf 126452293746746) (lf 16174686381) (lf 16174686381)) (node (lf 1558295504352788506) (lf 1130494776001740822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1153058959936815324) (lf 8560054939110678544396) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 119857371898002) (lf 1080947481909264408) (lf 119857371898002) (lf 119857371898002)) (node (lf 34638576115755) (lf 963882477557563468) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789635) (lf 1130500274499485732) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 8560054952304818077732) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3490145) (lf 104459510874174) (lf 1597575)) (node (lf 15369412773) (lf 8486421107193269551156) (lf 15369412773) (lf 15369412773)) (node (lf 113263389532354) (lf 9150666047623862812768) (lf 113263389532354) (lf 113263389532354)) (node (lf 1957999) (lf 16443179096) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 8855464076158700388406) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522401300) (lf 1103473177566429196) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 5903624711100845686792) (lf 1859763) (lf 1859763))) (node (node (lf 100615985504407) (lf 125354526933016) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 13691240524) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 1130531059885998102) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 855785094202769428) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 1116987273641410604) (lf 2214846491) (lf 2214846491)) (node (lf 96114251522628260181950494) (lf 8412679184486756958292) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003074085041039229092) (lf 1130534359360454692) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260715) (lf 909828290939273254) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 1071978764487606342) (lf 9463472261)) (node (lf 15503515811) (lf 981883683269722164) (lf 15503515811) (lf 15503515811)) (node (lf 8707854107422429315212) (lf 1117019159881777254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567638062) (lf 1103512763341062206) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812111379) (lf 116557293273172) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 16643981370) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907527) (lf 1103464382010146836) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798647) (lf 6494019600652427411464) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233367) (lf 954846691000483864) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512780695877238806) (lf 136353804124246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025162959) (lf 1130525562596212762) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293449) (lf 101165136740374) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 8265096202707324796972) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 8855473099850629562452) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 137999850078246) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 1044926379995103270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 145137145552900) (lf 3506553) (lf 145137145552900) (lf 145137145552900)) (node (lf 12416589989) (lf 981884780365168694) (lf 12416589989) (lf 12416589989)) (node (lf 130856783569098) (lf 1103473177297993736) (lf 130856783569098) (lf 130856783569098)) (node (lf 1657386792662138928) (lf 138004279394374) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46730922074117) (lf 94568200896536) (lf 46730922074117) (lf 46730922074117)) (node (lf 16040452267) (lf 117656200593466) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 137998641971220) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956185273) (lf 6272559594774731063308) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715631349897) (lf 8855446045267516456984) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 15301689444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315872) (lf 1103492970118201376) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227925) (lf 855785095008075808) (lf 3227925) (lf 3227925))) (node (node (lf 1008894837821472912) (lf 9150611975841031946284) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14295801989) (lf 1008923971389489238) (lf 14295801989) (lf 14295801989)) (node (lf 132506789404901) (lf 138000118513706) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211601) (lf 855780692129726512) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 122058139484248) (lf 286731)) (node (lf 10773132750418740527108) (lf 1116991671687921716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 1035947768177016922) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1130531061630828592) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 13758472325) (lf 12080021515) (lf 13758472325) (lf 13758472325)) (node (lf 90067113590792198824411146) (lf 7896161326730020814902) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 1130525561388253192) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 138004682096728) (lf 2056437) (lf 2056437))) (node (node (lf 7822230218758660702340) (lf 8486322012608304431128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 1117024657037197370) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 134702523662358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1720444884563509310) (lf 101164465651724) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403094669) (lf 8264952087519248678956) (lf 10403094669) (lf 10403094669)) (node (lf 434221) (lf 8855464088253328293964) (lf 434221) (lf 434221)) (node (lf 1035953273856082082) (lf 1130507971080994852) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195173) (lf 101166076264484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 873787397950718084) (lf 3424613) (lf 1044939574134636606) (lf 873787397950718084)) (node (lf 125905692565637) (lf 8265096207105371308084) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 9150621013826612281444) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 134706147819630) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 9150666024534118629430) (lf 3288703013) (lf 3288703013)) (node (lf 1098995421161226388) (lf 1103478675124649996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007269) (lf 5903633718300100444168) (lf 2007269) (lf 2007269))) (node (node (lf 118209782145171) (lf 136349643374616) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 125358553464916) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 1130494776270176282) (lf 69825498701911) (lf 69825498701911)) (node (lf 3318163) (lf 999880487445512212) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 117659287601196) (lf 2080595991) (lf 2080595991)) (node (lf 12819218590) (lf 9150548947436481200212) (lf 12819218590) (lf 12819218590)) (node (lf 1892455) (lf 134702523793446) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 1044936279760633894) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 122052099637328) (lf 10000375941)) (node (lf 127005875298467) (lf 8855464075059188760628) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 1103458883646619656) (lf 5436465223) (lf 5436465223)) (node (lf 131957436235982) (lf 134703328460868) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10134659219) (lf 1035945568885194763) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 1035940071326974010) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 1103472078591655956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130743) (lf 855758701897170952) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945329673) (lf 8043744270026546003992) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708973774) (lf 1103472079396962336) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244301) (lf 855766397270605846) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 8265105209906579554348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 1117009263874359380) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 1130531060959739942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 792726998811541546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 15637880997) (lf 112162400469046) (lf 15637880997) (lf 15637880997)) (node (lf 1513271052884099148) (lf 1103478674856214536) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 141303419363561) (lf 138002265931850) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981059645083369476) (lf 8264916047727113371672) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8781505959783715651750) (lf 1080983764853276730) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769429) (lf 134700107235348) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521933496) (lf 7231790286609372577804) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828746454143238280) (lf 1026904285038542872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 15435907174) (lf 12416639129) (lf 12416639129)) (node (lf 140752589668572) (lf 134700912541728) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211543) (lf 1044936279357980704) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 1035922480751755308) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 8486529212276024311894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 1130534359763107882) (lf 16175145191) (lf 16175145191)) (node (lf 3375445) (lf 1071953475720118320) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3211615) (lf 882809985267433534) (lf 548899)) (node (lf 12148056227) (lf 119858847760436) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 119855224012890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 138001461477438) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385055) (lf 12214919222) (lf 385055) (lf 385055)) (node (lf 95669055742114) (lf 8486466144289054965814) (lf 95669055742114) (lf 95669055742114)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1103512766159634536) (lf 2056439) (lf 2056439))) (node (node (lf 47832446984211) (lf 10201022488) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 14832853197) (lf 137998776188950) (lf 14832853197) (lf 14832853197)) (node (lf 17249018081) (lf 1044912086343942156) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832377997) (lf 810742499382820908) (lf 14832377997) (lf 14832377997)) (node (lf 69823216705591) (lf 9150621000632472748108) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727339044) (lf 1130514568150859812) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211559) (lf 8560145024297365651492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 111056043720774) (lf 2483101701)) (node (lf 56628540137507) (lf 954862085505450036) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104460) (lf 125352782151780) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574767) (lf 138001460543550) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805715085) (lf 16107233392) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 14227767354) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106587207) (lf 1130507969470382092) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523817079) (lf 8191029983444245594120) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026202252887867526) (lf 8486421091800106762264) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098977826827436180) (lf 136353669906516) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 105785658228184424664186958) (lf 134702523695130) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3482023) (lf 720658409657204758) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 126455380754476) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8855446078252865290324) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1103489671985922086) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 855775194571587622) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 1044957166320730200) (lf 13221666949)) (node (lf 11208532105) (lf 8855473082258443518004) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 1103464381204840456) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317645164718) (lf 138002265882694) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403111059) (lf 1117012563415990362) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 1035944469373550650) (lf 7449468967) (lf 7449468967)) (node (lf 135254830145746) (lf 1130496974890811412) (lf 135254830145746) (lf 135254830145746)) (node (lf 1117028512710705334) (lf 909801897425715208) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84122774184073) (lf 963853890255241240) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 14630764634) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926440472734) (lf 1130496975696117792) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162383) (lf 1044917583901933590) (lf 3162383) (lf 3162383))) (node (node (lf 158336117121054) (lf 8486484153190006341676) (lf 158336117121054) (lf 158336117121054)) (node (lf 14295802051) (lf 1117009264277127252) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720846502) (lf 1130500274902138922) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260743) (lf 101166478983210) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 15637815433) (lf 123157516910646) (lf 15637815433) (lf 15637815433)) (node (lf 5839167571) (lf 1103486371437723656) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 1130531063375659082) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295408787) (lf 98966247473176) (lf 14295408787) (lf 14295408787)) (node (lf 1369155862660497452) (lf 123153758814266) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12691900407449987498068) (lf 1103512760522489876) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056429) (lf 666609716570521612) (lf 2056429) (lf 2056429))) (node (node (lf 50031738740763) (lf 1035911484293300248) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280857) (lf 16107044970) (lf 136901614280857) (lf 136901614280857)) (node (lf 140752589668512) (lf 1103509462792863776) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326231) (lf 8191210140623480274976) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 9150666019036560490540) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558850871362) (lf 1035945569153761366) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1908967) (lf 1130507971886301232) (lf 1908967) (lf 1908967)) (node (lf 3490133) (lf 104465953390654) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1044939574134489150) (lf 1335429)) (node (lf 12148121765) (lf 12080463924) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 1026943867457142880) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 134703731900490) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 117656804573242) (lf 1187975) (lf 1187975)) (node (lf 11678343330) (lf 981884782781349942) (lf 11678343330) (lf 11678343330)) (node (lf 1531272257522516036) (lf 1130488178260787212) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056419) (lf 6272523563778688778248) (lf 2056419) (lf 2056419))) (node (node (lf 10256777044239291973655) (lf 116558433779736) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12282388627) (lf 126457528238156) (lf 12282388627) (lf 12282388627)) (node (lf 1843421) (lf 134700241453078) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075))) (node (node (lf 120957017735308) (lf 963864884029112364) (lf 120957017735308) (lf 120957017735308)) (node (lf 69823216672799) (lf 9150666036628746534988) (lf 69823216672799) (lf 69823216672799)) (node (lf 125909316706469) (lf 1130525563267301412) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 122052099637318) (lf 4630618117)) (node (lf 1324114369164140578) (lf 9150548929844295155764) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 130305886822541) (lf 1117019159479009382) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 138001460691006) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879587985) (lf 1117004866834595916) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693907596) (lf 15301640250) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 137998105182220) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 720650713075810312) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768341) (lf 7896161310237346398232) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 125358687682646) (lf 65424633159703) (lf 65424633159703)) (node (lf 105785658223678075989245982) (lf 137999044624410) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178761) (lf 747680007421476886) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 11543756844) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 8855464092651374805076) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 1130514568285077542) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424567) (lf 999890383050162214) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 15637815463) (lf 1080962875072053300) (lf 15637815463) (lf 15637815463)) (node (lf 7449862223) (lf 1103469878763061256) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 16845045830) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 1080990361923141643) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 116556688949306) (lf 12819243183) (lf 12819243183)) (node (lf 135254830145686) (lf 138001058529300) (lf 135254830145686) (lf 135254830145686)) (node (lf 206716307161176) (lf 5682263784414951669772) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715094462601) (lf 8265123213309972791320) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018337) (lf 138001058627616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293455) (lf 1071939182068957206) (lf 3293455) (lf 3293455))) (node (node (lf 10805780625) (lf 8486511174787770613804) (lf 10805780625) (lf 10805780625)) (node (lf 14295867589) (lf 9150566962934502342742) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642343) (lf 1130511270018580522) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195211) (lf 855785096081817648) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155085) (lf 136348502523915) (lf 1155085) (lf 1155085)) (node (lf 1044931881714614408) (lf 131953610063926) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6107619411) (lf 137997836664840) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 138003608223824) (lf 974947) (lf 974947))) (node (node (lf 14295441557) (lf 8412526029114077249560) (lf 14295441557) (lf 14295441557)) (node (lf 11879702701) (lf 1117018059967332410) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905995) (lf 1130491477466808342) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105565) (lf 738667310608580620) (lf 2105565) (lf 2105565))) (node (node (lf 10404369013426501148682) (lf 1080947480969691160) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341803) (lf 16107159664) (lf 4228341803) (lf 4228341803)) (node (lf 7181475939) (lf 1130494776941264932) (lf 7181475939) (lf 7181475939)) (node (lf 3244315) (lf 8560289137286418513952) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 7822239241346715402292) (lf 11476983971) (lf 11476983971)) (node (lf 15637979273) (lf 1117010363385987158) (lf 15637979273) (lf 15637979273)) (node (lf 16712016101) (lf 1130514568956166192) (lf 16712016101) (lf 16712016101)) (node (lf 3490135) (lf 12348686406) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 122058139484240) (lf 286725)) (node (lf 1351717) (lf 954862082686664756) (lf 1351717) (lf 1351717)) (node (lf 1900680) (lf 1008926170412744794) (lf 1900680) (lf 1900680)) (node (lf 1974505) (lf 1103503966308384816) (lf 1974505) (lf 1974505))) (node (node (lf 9887797121270128132100) (lf 981868290710913048) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 58827831877675) (lf 8486421108292781178934) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 134699301928968) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 138003608223832) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 7822239225953552613400) (lf 14295408773) (lf 14295408773)) (node (lf 132503030833297) (lf 131948912394298) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 1130496975025029142) (lf 122610245066955) (lf 122610245066955)) (node (lf 69826438225983) (lf 792710506137124876) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805797013) (lf 1116976278928293912) (lf 10805797013) (lf 10805797013)) (node (lf 34638576050203) (lf 9150548943038434689100) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 134702523777060) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 792723700276658212) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3514795) (lf 999903577189777470) (lf 1335443)) (node (lf 15369281669) (lf 8855355988668131672116) (lf 15369281669) (lf 15369281669)) (node (lf 119860593524939) (lf 1117015861346893920) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856929895) (lf 134705074077790) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 1035927976967716918) (lf 3020251173) (lf 3020251173)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 828743704423596040) (lf 1728691) (lf 1728691))) (node (node (lf 118208171548823) (lf 126454038577176) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557072917) (lf 117661971955796) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 1130534358420930582) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260675) (lf 101165002522644) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 94566456180780) (lf 2214846487) (lf 2214846487)) (node (lf 105015575691422) (lf 8486466160781729382484) (lf 105015575691422) (lf 105015575691422)) (node (lf 9003056068993060733092) (lf 1130496976098770982) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309867) (lf 101166210482214) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 999910174259544138) (lf 10000343173)) (node (lf 12282355879) (lf 8486511179185817124916) (lf 12282355879) (lf 12282355879)) (node (lf 1062970472097415308) (lf 1117024657037197418) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110621361578709332299202606) (lf 1130534361105285182) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812127763) (lf 981902375571374166) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 1032250) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1130485979774369812) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 855785093397463048) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346057) (lf 8855392002071987912728) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503480342) (lf 14362329174) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025162911) (lf 1103509462390210586) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326217) (lf 101165136805910) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 9150539918246993887276) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 9150621005030519259220) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1103503965637296166) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178821) (lf 1071947978161979430) (lf 3178821) (lf 3178821)))) (node (node (node (lf 17716813828) (lf 3539321) (lf 17716813828) (lf 17716813828)) (node (lf 11879620745) (lf 1035927976698921014) (lf 11879620745) (lf 11879620745)) (node (lf 62128917192781) (lf 1130494775062216712) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 134706147213382) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46732801155093) (lf 7822194189957278826520) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 1008926169741606970) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 1130514567077117972) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284712) (lf 6493920523659648335884) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6789122479188201341064) (lf 9150593950447406153752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 131956697071716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457250336) (lf 1130514567882424352) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277077) (lf 101165807747104) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 1035922479409578028) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 8855446079352376918102) (lf 15369543813) (lf 15369543813)) (node (lf 15638257893) (lf 1130525563669954602) (lf 15638257893) (lf 15638257893)) (node (lf 3244369) (lf 8781505959779352690736) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 127555697705048) (lf 548875)) (node (lf 10773348927599370608674) (lf 112162266251316) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 58829174300739) (lf 8855473103149164445786) (lf 58829174300739) (lf 58829174300739)) (node (lf 58830516477995) (lf 1103512762401538096) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 13758734477) (lf 963869285364187188) (lf 13758734477) (lf 13758734477)) (node (lf 90068884478223274941366282) (lf 954863183674900534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 1103509461182251016) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 1103509466953613406) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 8855256894083166552088) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 131949851967546) (lf 3691421747) (lf 3691421747)) (node (lf 9224362949183415074970) (lf 138001058545686) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1720444884026638398) (lf 101164465717260) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14832328853) (lf 8486313016404165951532) (lf 14832328853) (lf 14832328853)) (node (lf 1564735) (lf 9150611993433217990732) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1103489671851704356) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 101166076330020) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3457381) (lf 1071961172301512766) (lf 1089541)) (node (lf 125906229436549) (lf 8486457135990288580660) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 1035953267077333092) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 138004682702958) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695919) (lf 15301640203) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 1080963974583681078) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 1130500272888872972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 828744803935240200) (lf 2007253) (lf 2007253))) (node (node (lf 118209782210711) (lf 10201579544) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973625493) (lf 126458065109076) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001951) (lf 1130496975293464602) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 999880487445659668) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 119858310889516) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 963886876946251860) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731273482311) (lf 138001058676774) (lf 57731273482311) (lf 57731273482311)) (node (lf 3260721) (lf 1071957877524906022) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 127550328864848) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 9150611980239078457396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 1130480481410842632) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235950) (lf 1130525565414785092) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10403094675) (lf 1117010364392734806) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 112157300195386) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038389123694614) (lf 1130493676355878932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 8781505937789120135176) (lf 16577781975) (lf 16577781975))) (node (node (lf 48930482233353) (lf 8265105198911463276568) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091735) (lf 14630600794) (lf 105015777091735) (lf 105015777091735)) (node (lf 8265145767599913156766) (lf 1130493677161185312) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260685) (lf 855766398478565398) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 8486466138791496826924) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 116556689129556) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1071984270166999206) (lf 1103512761730449446) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162439) (lf 8560081977201117233194) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10268844169) (lf 3359103) (lf 10268844169) (lf 10268844169)) (node (lf 15637717129) (lf 116560447045686) (lf 15637717129) (lf 15637717129)) (node (lf 12396716473473078771788) (lf 1130500272620437512) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507192074417) (lf 138002265997386) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268876947) (lf 774702705905336344) (lf 10268876947) (lf 10268876947)) (node (lf 1450033) (lf 119855223881786) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 1130525562193559572) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410180968632) (lf 666609715362562060) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828750302635278472) (lf 8855464059666025971736) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622839) (lf 131956831289446) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095008) (lf 137999447425056) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227927) (lf 1071957877122252832) (lf 3227927) (lf 3227927))) (node (node (lf 3422871587) (lf 1080958476085968940) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 1026938369899003990) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175145191) (lf 134702523875376) (lf 16175145191) (lf 16175145191)) (node (lf 3391829) (lf 104465953243198) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 9518817198302440800260) (lf 3244383) (lf 8781532989073698357310) (lf 9518817198302440800260)) (node (lf 15369281699) (lf 123157382692916) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 9150666044325327929434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 134703329247300) (lf 16175177957) (lf 16175177957))) (node (node (lf 647199) (lf 12214255627) (lf 647199) (lf 647199)) (node (lf 95669055742114) (lf 9150548930943806783542) (lf 95669055742114) (lf 95669055742114)) (node (lf 48933972369477) (lf 1103463281961631756) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 1130534363923857512) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856673923090) (lf 1026904284635545624) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12148170915) (lf 119860458373196) (lf 12148170915) (lf 12148170915)) (node (lf 1810651) (lf 1130514567211335702) (lf 1810651) (lf 1810651)) (node (lf 17248952545) (lf 5903633724897170210836) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832279693) (lf 100067101294636) (lf 14832279693) (lf 14832279693)) (node (lf 69823216705583) (lf 1035940072937799756) (lf 69823216705583) (lf 69823216705583)) (node (lf 13134550210374361710628) (lf 134701180911652) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227943) (lf 8781505953182282924068) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 999910174259494982) (lf 4630585349)) (node (lf 56628540203047) (lf 8043744285419708792884) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920055308) (lf 1080989263351119972) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324327) (lf 1130514569895690302) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 14362001466) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106587159) (lf 137998105100300) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147495) (lf 5903651732698609958920) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551489900678) (lf 918817893981454360) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1098979476296204436) (lf 14228111444) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 105784551419033653416149022) (lf 138001058578458) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3514795) (lf 828752501456273430) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 11543593004) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 9150593983432754987092) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 134701315047462) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506485) (lf 8560145025396877279270) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 1071984262045827160) (lf 13221798021)) (node (lf 15637733541) (lf 9150620987438333214772) (lf 15637733541) (lf 15637733541)) (node (lf 7449731147) (lf 1130485978969063432) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 16442327110) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 119855828156506) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 116555346772026) (lf 7449600047) (lf 7449600047)) (node (lf 122060220809366) (lf 1103478675661520916) (lf 122060220809366) (lf 122060220809366)) (node (lf 2039929) (lf 74772696924168) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 8855401009271242670104) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 125359358771296) (lf 105015642742935) (lf 105015642742935)) (node (lf 1004422578034032798) (lf 1103478676466827296) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211535) (lf 999881586957221910) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455674392) (lf 9150566939844758159404) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 15369543875) (lf 8265123247394833252438) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 134702523826218) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 855777393594843178) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221195) (lf 3473791) (lf 221195) (lf 221195)) (node (lf 15637880969) (lf 125356540198966) (lf 15637880969) (lf 15637880969)) (node (lf 6107603027) (lf 1130507969201946632) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837104) (lf 1130534361910591562) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117110136283283) (lf 7822230218754297856024) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369155862660497452) (lf 1035953265466703930) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12691792317210438565912) (lf 1130534358286712852) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056413) (lf 8191020978444014092300) (lf 2056413) (lf 2056413))) (node (node (lf 50031738707987) (lf 8855473066865280729112) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622809) (lf 16643981418) (lf 16711622809) (lf 16711622809)) (node (lf 140752589652128) (lf 1130531060557086752) (lf 140752589652128) (lf 140752589652128)) (node (lf 3408153) (lf 1044923081460154400) (lf 3408153) (lf 3408153))) (node (node (lf 11476967587) (lf 1080958477025542188) (lf 11476967587) (lf 11476967587)) (node (lf 1468229559387742274) (lf 8855473100950141190230) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 136905372803301) (lf 1103489672657010736) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359063) (lf 1044939579503476798) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1071961172301365310) (lf 1597573)) (node (lf 11611185285) (lf 131953475846196) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 9150612004428334268512) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 138002266783818) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 126452897726522) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 8412724203990356328502) (lf 1417261) (lf 1417261)) (node (lf 1531272257522515988) (lf 1130491476795719692) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056403) (lf 6493884492663606050824) (lf 2056403) (lf 2056403))) (node (node (lf 10256777044239291965458) (lf 117657945423896) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 819754100241744018) (lf 13691076684) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832804045) (lf 137998776336406) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 828750302298767380) (lf 3195139) (lf 3195139))) (node (node (lf 120956615032972) (lf 981879282807029804) (lf 120956615032972) (lf 120956615032972)) (node (lf 11732412989545260630046) (lf 1080976069211586636) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474179749) (lf 1103509463061299236) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3441003) (lf 127550328864838) (lf 2483200005)) (node (lf 1324114369164197927) (lf 8486484157588052852788) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1062970472097464516) (lf 126452293779558) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438324271) (lf 1130525565012131902) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 792721505079361672) (lf 963886877550231636) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1062944631225090188) (lf 15435874362) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641470535) (lf 1130525561656688652) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800663) (lf 6272631650169745866760) (lf 8523800663) (lf 8523800663))) (node (node (lf 13745439023113) (lf 8265096191712208519192) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579116744491030) (lf 126458199326806) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025195735) (lf 1130514567479771162) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 828759098526138390) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 8043699245025388494892) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 134701315129382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522871) (lf 8560199068592405823526) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 12416508041) (lf 1116991672091082804) (lf 12416508041) (lf 12416508041)) (node (lf 14966972619) (lf 1130491476527284232) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 134705073340486) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 126452293746699) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 981902372551442490) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 1130507970007253012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 206716307046488) (lf 5903624713299868942348) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 88520954912905) (lf 981868290106933272) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 136354475212896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 1130507970812559392) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 828753601236353050) (lf 3326223) (lf 3326223))) (node (node (lf 15100813465) (lf 9150593961442522431532) (lf 15100813465) (lf 15100813465)) (node (lf 15369609413) (lf 981902374967394390) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 138000118366250) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342667) (lf 101166881570864) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1206988890263601156) (lf 810731504870522904) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1044936279761125512) (lf 136351656640566) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5839151171) (lf 1103492968507588616) (lf 5839151171) (lf 5839151171)) (node (lf 974931) (lf 134705744511056) (lf 974931) (lf 974931))) (node (node (lf 99516071190661) (lf 8486313005409049673752) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849709) (lf 126450951569466) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 1103472078725873686) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 8560027917512914272268) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897410068490) (lf 1116976278525526040) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341787) (lf 16644030584) (lf 4228341787) (lf 4228341787)) (node (lf 7181492323) (lf 1103475378200330276) (lf 7181492323) (lf 7181492323)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 7896026217641687826484) (lf 15235080355) (lf 15235080355)) (node (lf 1900740) (lf 117656200757334) (lf 1900740) (lf 1900740)) (node (lf 16712016101) (lf 134701986218032) (lf 16712016101) (lf 16712016101)) (node (lf 3178841) (lf 12348751942) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 127555697705040) (lf 548869)) (node (lf 55528894275619) (lf 1035926877187293236) (lf 55528894275619) (lf 55528894275619)) (node (lf 15570862216) (lf 9150593986731289870426) (lf 15570862216) (lf 15570862216)) (node (lf 2040041) (lf 1130525564072607792) (lf 2040041) (lf 2040041))) (node (node (lf 11611021453) (lf 1116976279532273688) (lf 11611021453) (lf 11611021453)) (node (lf 58827831894059) (lf 918834386655871030) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 137997836812296) (lf 14295916691) (lf 14295916691)) (node (lf 1666396739890462770) (lf 134705744511064) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14295670933) (lf 7896026202248525037592) (lf 14295670933) (lf 14295670933)) (node (lf 16174686353) (lf 136347495776314) (lf 16174686353) (lf 16174686353)) (node (lf 122610245001371) (lf 1103478675795738646) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884563640414) (lf 8560081960708442816524) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805797005) (lf 98967589650476) (lf 10805797005) (lf 10805797005)) (node (lf 483381) (lf 981896877409255500) (lf 483381) (lf 483381)) (node (lf 15504007363) (lf 138001058660388) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 8560081973902582349860) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3375461) (lf 1071961172301447230) (lf 1597587)) (node (lf 99517413499013) (lf 918833288486420532) (lf 99517413499013) (lf 99517413499013)) (node (lf 119860459299010) (lf 1035953265735155812) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574827) (lf 138003608961118) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 8855473083357955145782) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364932) (lf 1103475376589717516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 666607517547266056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782161559) (lf 10201415704) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387137825643986964) (lf 119860995244116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 1130491477735243802) (lf 69825498701915) (lf 69825498701915)) (node (lf 3285391) (lf 101165002588180) (lf 3285391) (lf 3285391))) (node (node (lf 4228128799) (lf 112161729380396) (lf 4228128799) (lf 4228128799)) (node (lf 12819284142) (lf 963886875604074580) (lf 12819284142) (lf 12819284142)) (node (lf 9003074083391570215076) (lf 1103478676869480486) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178801) (lf 101166210547750) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 1071967769371279434) (lf 11074084997)) (node (lf 15503581351) (lf 9150593965840568942644) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 136347898544234) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 138001863196740) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422773267) (lf 1008923973335646294) (lf 3422773267) (lf 3422773267)) (node (lf 4228259887) (lf 981896874993221690) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 1103469879568367636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 101164197216264) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 9150539907251877609496) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 123159932829786) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245099727) (lf 1130531060154433562) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178765) (lf 1044936278686892054) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 954857687458938924) (lf 14966579351) (lf 14966579351)) (node (lf 1017928978064244931) (lf 1035944470984310868) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135805726941351) (lf 1130525563401519142) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195205) (lf 8560289140584953397286) (lf 3195205) (lf 3195205)))) (node (node (node (lf 145137145552900) (lf 3187075) (lf 145137145552900) (lf 145137145552900)) (node (lf 15637815461) (lf 100062672142390) (lf 15637815461) (lf 15637815461)) (node (lf 12396716473473078771788) (lf 1103475376321282056) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1657386792259289136) (lf 138004682096710) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10182836929063844724740) (lf 7895981166252251250712) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040452263) (lf 1035947767908483130) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 134700107169812) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302812360888) (lf 828743704692031500) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720660063086346376) (lf 1008889887871205400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416639157) (lf 136354743648356) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401054597152) (lf 134700912476192) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326229) (lf 101165807829024) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 8855473077860397006892) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 9150593984532266614870) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257893) (lf 1103509463463952426) (lf 15638257893) (lf 15638257893)) (node (lf 3260753) (lf 96762929479728) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 130854232637528) (lf 286739)) (node (lf 10773348923200854310916) (lf 116560312827956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1035947769519194202) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 1130534360165761072) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 918828891648401540) (lf 1116991672695062580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884532267570048622602) (lf 9150539923744552026166) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569923) (lf 1130531058946473992) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1130531064717836382) (lf 2007251) (lf 2007251))) (node (node (lf 30238650343447) (lf 9150404799263056248856) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 136347898544186) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 1130507970141470742) (lf 15101305051) (lf 15101305051)) (node (lf 14093884494345342271550) (lf 855760900920426508) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14832328845) (lf 8855247897879028072492) (lf 14832328845) (lf 14832328845)) (node (lf 34638576148527) (lf 1035940071595622476) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 134701180829732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 855774093852000292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3506533) (lf 8781695118660283990078) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8855392017465150701620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 1080989262411546724) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 1130511271360757822) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292645) (lf 1116992771602710582) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269653250196) (lf 134702523580428) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007221) (lf 7010438362724686807048) (lf 2007221) (lf 2007221))) (node (node (lf 6715326495144419672198) (lf 7896125281440327368728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296319140) (lf 14227947604) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364451415) (lf 1103478676064174106) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 828750302432985110) (lf 3416479) (lf 3416479))) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 105015575691422) (lf 8412724220483030745172) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029942616135) (lf 1103486373450989606) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 7231979452087373643814) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 130849266401360) (lf 13221601413)) (node (lf 11879637157) (lf 1026919679543509044) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 1103463281693196296) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317645164718) (lf 1130534361507938372) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013707411) (lf 117656804900950) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 112158642372666) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631447) (lf 1103473178103300116) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781943) (lf 74772696842248) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 8412679151501408124952) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107859607) (lf 131956025983066) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926708973726) (lf 1103473178908606496) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293453) (lf 8191210135125922136086) (lf 3293453) (lf 3293453))) (node (node (lf 158331889238040) (lf 9150548925446248644652) (lf 158331889238040) (lf 158331889238040)) (node (lf 11953940565910645915652) (lf 9150666041026793046100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108013067185963174) (lf 1130534359494672422) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211591) (lf 855785095679164458) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 12416589961) (lf 117659958689846) (lf 12416589961) (lf 12416589961)) (node (lf 1513271053890756686) (lf 134702523547656) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 1130525565817438282) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235091) (lf 9150359763266782461976) (lf 117108257235091) (lf 117108257235091)) (node (lf 167129056133164) (lf 1026943867054456890) (lf 167129056133164) (lf 167129056133164)) (node (lf 66526426865689) (lf 1103509461987557396) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056411) (lf 7453151215494289850380) (lf 2056411) (lf 2056411))) (node (node (lf 828750302635262088) (lf 9150611964845915668504) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 136354877866086) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564941984) (lf 1103503965234642976) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277079) (lf 855771895499833376) (lf 3277079) (lf 3277079))) (node (node (lf 6644097059) (lf 1116987273641803820) (lf 6644097059) (lf 6644097059)) (node (lf 56630687948871) (lf 8855464093750886432854) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 138001058758704) (lf 16712016103) (lf 16712016103)) (node (lf 3424597) (lf 909831590682116158) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 104459510792254) (lf 1106053)) (node (lf 99517413499043) (lf 125356405981236) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 1080983765792981082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 16443179078) (lf 16175177933) (lf 16175177933))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 11678351531) (lf 963870384271835190) (lf 11678351531) (lf 11678351531)) (node (lf 48933972369429) (lf 1130484879725854732) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044749778962) (lf 1116976278525132824) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 134700241387542) (lf 15101305045) (lf 15101305045)) (node (lf 141303889133792) (lf 828744804740546580) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 87971266199692) (lf 11543199788) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823216705567) (lf 1080976068272013388) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603336999258325028) (lf 137999715794980) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260711) (lf 1044925280483475492) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1044946171204288582) (lf 1409392645)) (node (lf 1324087980348203042) (lf 8265105214304626065460) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 112713566560397) (lf 1117018060370149476) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833871) (lf 134702925742142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715081) (lf 1106046) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 14630469690) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 1130514566540247052) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 828750301493461000) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026205551422750854) (lf 9150503878454858579992) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 119861129461846) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664121374) (lf 1130507970409906202) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 738672808166719510) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 131952938975276) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 8486529211176512684116) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 137999849930790) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359031) (lf 8781505954281794551846) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 8781695136252470034526) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 1035926878798266420) (lf 12416589991) (lf 12416589991)) (node (lf 6375989319) (lf 1103466580228128776) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 16844980294) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 1080980466318344250) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 1130500273425743892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693419988264484952) (lf 999873890375893000) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88520954929289) (lf 9150548914451132366872) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 126458870415456) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 1130500274231050272) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 999881586957287446) (lf 3244303) (lf 3244303))) (node (node (lf 10805829785) (lf 981879285223211052) (lf 10805829785) (lf 10805829785)) (node (lf 117111747289283) (lf 8486484176279750525014) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 138001058709546) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 8560145027595900534826) (lf 3342663) (lf 3342663)))) (node (node (node (lf 352267) (lf 3506559) (lf 352267) (lf 352267)) (node (lf 828759099600830600) (lf 126456051843126) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5704933443) (lf 1103489669972656136) (lf 5704933443) (lf 5704933443)) (node (lf 1153054011731804336) (lf 16442392656) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10268876933) (lf 7896017195049270280216) (lf 10268876933) (lf 10268876933)) (node (lf 167133284016174) (lf 125351439925306) (lf 167133284016174) (lf 167133284016174)) (node (lf 12691900407449987498008) (lf 1130488178931875862) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2105589) (lf 8559955859918876213260) (lf 2105589) (lf 2105589))) (node (node (lf 10404224882845061103626) (lf 9150620972045170425880) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1116994424628740248) (lf 1032298) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1859683) (lf 1130534359092019232) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 999887084515426336) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 1116987274044571692) (lf 12013838499) (lf 12013838499)) (node (lf 1468229559387799623) (lf 9150621006130030886998) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16175145189) (lf 138000521019440) (lf 16175145189) (lf 16175145189)) (node (lf 3408215) (lf 1071961177267748926) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 909831584239665214) (lf 1204359)) (node (lf 15369347237) (lf 136351522422836) (lf 15369347237) (lf 15369347237)) (node (lf 981897982156300482) (lf 1026943868799320160) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906480301) (lf 16443179088) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 9060728890) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 8486529194683838267446) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544182333624451366932) (lf 1103472078054785036) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056371) (lf 630578720528236552) (lf 2056371) (lf 2056371))) (node (node (lf 100615582834835) (lf 119856968712216) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 1810645) (lf 1130525562327777302) (lf 1810645) (lf 1810645)) (node (lf 3219847) (lf 720657310145576980) (lf 3219847) (lf 3219847))) (node (node (lf 120957017686156) (lf 94565114003500) (lf 120957017686156) (lf 120957017686156)) (node (lf 11732696719070832476190) (lf 1117004866230616140) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 130307497435301) (lf 1130531060825522212) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 130849266401350) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 8855419039062914973748) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 990904631520952460) (lf 9150666050922397696102) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291535) (lf 1103509464806129726) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 1008922873824018516) (lf 1204243) (lf 1204243)) (node (lf 1062946280693858444) (lf 868410) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641470487) (lf 1103509461450686476) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800631) (lf 6493992579054663139336) (lf 8523800631) (lf 8523800631))) (node (node (lf 48929945346069) (lf 8412670144302153367576) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578662) (lf 14362165334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195727) (lf 137999044706330) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227913) (lf 792716003695263766) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 9150503889449974857772) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1026937271729553492) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 137999850012710) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 8781559997477323096102) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 15637880999) (lf 12214288438) (lf 15637880999) (lf 15637880999)) (node (lf 16040714443) (lf 1103472077786349576) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 138003608223814) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 1117024658043895920) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 1008923970718318650) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 1103489670777962516) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956300009) (lf 6051198665889813790732) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 101715631349909) (lf 8412724187497681911832) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 15033417824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287299617) (lf 134700912394272) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 101165405175834) (lf 3178773) (lf 3178773))) (node (node (lf 15100813457) (lf 8486529189186280128556) (lf 15100813457) (lf 15100813457)) (node (lf 13758931077) (lf 8412724221582542372950) (lf 13758931077) (lf 13758931077)) (node (lf 1621357445551800420) (lf 1130514568553513002) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391821) (lf 101166881636400) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1207006482449645572) (lf 83571943882776) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1044936280432230536) (lf 12214845494) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5839151123) (lf 1130514566271811592) (lf 5839151123) (lf 5839151123)) (node (lf 974899) (lf 138004279394384) (lf 974899) (lf 974899))) (node (node (lf 117108257235077) (lf 8855247886883911794712) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686383) (lf 1080990361923141690) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275530) (lf 1130493676490096662) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007261) (lf 828753600296828940) (lf 2007261) (lf 2007261))) (node (node (lf 14698143899) (lf 83571340296216) (lf 14698143899) (lf 14698143899)) (node (lf 3959840811) (lf 8043744298613848326220) (lf 3959840811) (lf 3959840811)) (node (lf 7181459523) (lf 1130496975964553252) (lf 7181459523) (lf 7181459523)) (node (lf 3293467) (lf 7010510435711887654948) (lf 3293467) (lf 3293467))) (node (node (lf 12013887651) (lf 8486322028001467220020) (lf 12013887651) (lf 12013887651)) (node (lf 1605768) (lf 9150666042126304673878) (lf 1605768) (lf 1605768)) (node (lf 1908965) (lf 138000521101360) (lf 1908965) (lf 1908965)) (node (lf 3227993) (lf 130854232637510) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p43895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c41bf82b51c1e0acc6f581eb05860cdc83590e2a23b09a4716511990ce1e42878ccc106fe44548828d7700e61bcc88c8deb057a447c0e481c503823a446928d4921e2050488e50f1937e437c87880990596093c6e7511f86fe440c88a511d84ca324a88dc8690ef14466660837f222a44146bb90df05b601cc14e86ef055e0a6c6d18025005200e48708d4900fa1d1c38d8777075602ac0e481c508523a446928e75018a445e27e8178a22b1bcc15d82bf05c2443a889c09d013e0eaa888c2bf221f07d414d50f383761bbc8798554a10710ac37784371cce393c740844b0766442c748845d0aa215542ab84b12105443643387cca217112c0d780990ea61d5c38d87230fc21f44234852507e144260bc8099220f1de44348754a20b06ec881c2db07550dfe1bf8e2ca1e3031487850f9a1f21d6a880c1cf0132275686b878086ff43a46f589d521fe35dc1bf8e0f074e0cdc1a6834b1a4a373c0f582cb04c609bc11b8da319261e4401981410e361cec03050ff83760eaa1bfd0e91bd60dfc14f8da313aa35dc1348c9321be0b0c03b83ab039207140e08e911a4a35244df814121fb031404c90f18ea61d543ab871b0e3e1c8c3c087790eda07440bc8525022d43860e090d493ab27541d350d1819604ba4ead0e91bd60dfc16d8e0f053e368c1518cc105ca373c0f582c1066e0d346928269192641ac6bb818703222752835c2370f221c6c39d90df20d605040018060a0d7050408a9065846e275e3b788430f2d27566a480c5035633d41348c93027a00c44e4c11500c226963b4899390ce1cea397c783075321a43b0437f874e0ea4377837f13ae264c1d582e5074e43848748deb0d3e1a4c1c68d2506c21cbc1b6836b0d7a2754474870920ca41824c9c6ef0d3a1a4c0e481c51d22349473384dd098a27221bfc3a7075243a46f590d121e20eac17283a713e22694870837f13621a7c3498d2506c21cbc1b6836706d611ec4fb899311e21adc830830f20d6216487ac86f109d43c634e8693039207147488d251cce137426289d0a1a3434487890e10dde349487a8e91075602b417085551bd612c4397d0fd017e031439750f59a4a43c487086ef0a5e43d427e8d49030643a405f8deb21fb0e9c1d5833705820b9408e8dcf21f71dc40f590f9846e43de3958798a1eb14bc29190f10dde1a743498e7521d213746f5899b070235240c18027085243ce05683aaa1e31bd4378869d0d2607240e281bb1d2214bc29384dd0ae2272a877c871107721ac41d50ed8f320264395875aa1d71bbc86e50e985c20a5a873c34d074d43860d090e10755437e0d086ef0346069486f50e583d608da870c1a101261bbc05682e505c243846e78deb1d2207ac2aa84b1074e0cdc11b87970e4e1dbc8728d49030602fc06980cd1a4a33d408c813f1d1543960d590e3875234921bfc37f074d438637781b3035e437e6928d4921bb034c0c150db85de026486cc7a721af219c3a949ef85de1e9c38d87530132112c73349bf88ae399a425c09d013e0eba399c7331095268e35987090e73419436b437f871a1ce41bf472fa1aa35221bfc6ef21ae26fc2fd85e5138a27bc4fb89d5134627a423a86bb0afa1c24438872f10762144308837f0d0d26fe37986f10dde1a6c349868b0b421b941ee83d513de27544df8427081639d239cc3a90e71435e37a869d0d160f8425350d58dde060a39cd0d31b9e3a2c34e869b0d260e3469287391d2a172c26c90d50976399a86ac9cd0b66399a39ccd251d161a7434985d520d227c42f289eb0afa1ad436c88590e7220c42de84bb09b22742834c6b320d1434e1a58e2ca1a30e9c1d4c34d1c590e9e1d480a9074d433e174865501560eaa3dec6ad07b6147425347378e6e1ef2866c6ad0dd1432e35485ef0dc9432624e90c78fe61b6c39ac73510c54306860886ca18b049c1b050c38d661c2a3d9c86b0f6542fe35790bea1831ce442c86daa17f0c4c19850bd815a154a85dc6a90e22180c37345e98d521c442f450b98d661b6a85bd093005542d635f870a8f6f21bc3db50b38c0219ba858c6ad0902147c07d84a8a15f01c420250ad82220d02429c8530d0d1fbe42f87ee900f201c43788588bd317a437250ab8d52180437247318e621eec1a050a98fd61fd643787f4a14f1b142738111099142961708292a1470b7c14a48478e0e1984436886f108d208642e885f1041423e35585a10e02129a5c6c47309352e2e225865f211d2e265c48b8b0bae17745c94b8b973617645c84b89971a2e2c2ed8b888ddb1c4c37650a1800a0b1411c909f85e642763c888670f4d426e0038003089612ec1f8811721331f4c84bc8430edd4256053802aa12707dc0fc86a6a12311742144f2d8cde19e416e8f2b88c202ba78dcf2d1e3612ec795508f800e0fc483f846aa11b1b1c375508b889211b2408c8671021422628c8444a10f1aa4376508581760c22841c3f1210311a483fc7cd20fb219c3f0507b85ba194a26dc4db0d2e135283ccc7f09fa322a2a7c6af044616a22a5c54f0156152a83bc5210e0541d61718296a0e707ec14950718db2164c837c85b105321ac414506d8a321c0a835c57b0d0d41a636c90678e12419642c906390de21b2830c6b709d21b6a82fc6b90db541762428487005518ae314862b0131416e0fd82df04994166292847b09fd) (q (ReplayFast.packedGroup 6 0x354489d8c6522c209d432d8dcaa25743f486981c5230e44ac17083af069a38642dd8daca37736ec2dd8e52a257461c0e290eb21a61c9c16490fd0de61bc48a291bb238e44ac6db84592386189431a86752389472e4348748a38b1bbc60b8b0d050a05cc8b051c3a1fa1c9c8698db70b5e372c8e590d321fa1bbc6db84590e4e0b2437986f1239a0bcc3d3871b238647128e6c29f1af609ac6d651cb8cba36fa895d0d321fa07148759187238e46ec8a2912aa39309ac70e512ba1a607ac39382c92256448c86986370c4a18d439386f30de21bbc33a8c17161a05cc892512ba1a616ec39382c90de61bc433a8e57089e19748958635050a2c32895c6ef18222c140b9912aa38f34ac2dd8d3aa38b30443028670a3871d4c3ce828f02e602628e0d063104d448e146879f0e3e1e4c89151bf8b2643d634390f5104d46f61c08ae8a377461c86990fd1b4a16ec6ee51b98c5a189460951b780ee07ac8bf91b5851a46ce3c991b190d21e7a8aad1550f2945be8b78c38a35f189c60751ad9b76427c8bf51ab8ea6219c3a351a9809e023a8d3cb030c4e2bf28c8c6f5008601140ce5187a30e463c8739190a34b00bc395806504721cec009871b0f9a0fca8c3c1c521d643f486991870e4d468e4f289e793d6189c4f351a188aa1164729519f8fae1cb604c872d0eb91cae3c887990e361cac39d87d522954676391919b8eae02628ccc2c90dde45146968ddd1bc231a422c865d181a2bfc0b9919781321d4c3ab871b0e461cec3e8914ba29601928cac09907e61d5c8c9c8570fa146461708dd6a31f07141d5518d85660a5a8c4c79910321f528c3c0770d261a6c2e982c90de61bc433a9187231245fc3c887950e361c8c3d387572316197472b8d3f1cf611640d78098a31730e457f828505e5462603b82c91b7e34ac6e3844f0cba06bc17acc3915fe026414282f4a30f01dc16486ef230e113c32e8c39181a2bfc14282f30f4e1c6c3a98791013245fc0b98d2aa30f1bbc6df8e5722fe11643cc872b0faa0fcc1fb83b7096239ac22e8554a30b08e48c1c1e5053546068738e26a2ff07ac11c517b876e0fca8bbc3b707f145be1428afea2db1a7c3498361074d450e1db84c507f11c9e869917121fa36a41698727015206840e281c1037634c403a80990eae1c8c3ca8def22da382c2d8823903ca07ac14d8dd28e4f1c9c87e8da921a645ec8968dd3075602b48b7914322ed45be0f582d322de08e42dd8df6a2df43ac698917105a61e543cc87230e561d5c3ea8099035e381c8b78dfea2fb16ec1f9517b80ea01dc6988dd321aa0b848bcc025053545de8b882d301321d5c3918795224245d28b6c26b04ea45b28bac23721ca07946e9917385c20a6a8a1d1732286061c6ab47278e4e0e9a8b9c1a3034a34c48758d088e4f43f486987271bfd45c622c8df69c07182c1db84fd082d1c9e6d4911521d2374c0f582d3066e08dc3cb87270ede1e543918757195a01cc22780990342380c8758d31035e381c039844f05a61e543918757013206843cc872b0faa1e4c38f87db22de11746fd8df70c1610bc1db8414a2df113c3778555096237dc879c5bb07ed380e0d083371a12450c0d281b321aa355c70380bf019a43cc66b84b1023204fc70149ed93ce27b431a89f4a2db355c6c18c6d227634228b5c76d022945a605f80c521c234b28b3c0c522a5459603080030229458e227914ea2c30bd404c515f8e9244d643487a8a1fb43f412890fd05ca43c4869911f034207240e281c103760e9c19b82531a1a44d46f7515da2ae026289ad1452269454e8a98098a2b7215c3b6515996f62dcc31a8b6ca2af1db48aac8570ead44d663882c91ab634d489a8141018a454e3ac9151a12e04528a7c0990cba0bd63ad82f50f5f1cac3d7514d835606bc68f514b800e0fca8a4c2c921b5451e3058d14a28b01d403b8d2ca1fb0b9487e83aaa27f44fc8a0829f228734c40d58d08a28334b40d58d04a27f33fc0d58d28a27b361c14f8dd6a267219c3b450fd85ca43c486981a1039207140e081bb225e01dc167913319fe34a46a68d9b08b643f40a08d8704ba3182899d0d305ca43c489782cf00ee06ec0e281c9034244cc6ab8d091c0e116c89d8c6d04ba37ba89dc033028244e6030809921af435c39d5133a1a60b94878912f0392068414f906b226544de262811ca2670b3c03b91330f4e1c6c3a991359c4e116c04c5133859e0bcc898c65d1c4144be8358dd68efb210c3be50f183f60a6a869d0d306fd437e2d583f8a0d70d2c1d3437fa0d60dfc37990f10342437c6bb9105057244b617083aaa24f427417750f19b9e449c70782db07560dfc87882b11bd60b2c03b81c91d2226fc895c0990eae1c8c3ca9122a24f41ac6d18dcf03ce0dfc37982ed05720b8414d802521c2352403a9127224944a62698130a24f0b8414d80212226111c4df80af03923a42892c2c501321d5c39183a70f2a0cdc11b506ba1e20dfc15982b51bd6383c03b82c320d606840e48e91137e02643ab87230f2a434c6e79123a1ca448619b83a6a1a7434c1d3511f85ca0eaa4c9c9930f2144764f78e80a1c706ac08a506b874e0cdc878837f056a383c88e8c9320d635dc1598deb05860eac17281911b9e33d487280310f221c6c39d80611c5a04f41a68d24a0d741ac88e8c92a0d70eac1728dcf074e) (ReplayFast.packedGroup 6 0xeaa861c141027a33240c38c9690db21bc43690c28ec31d84434873ca3bf34b43058d3ca0f341e462c51dd8de21bcc23086790ca1463e8c78360a3171a6c349918aa3b7001403251d788c215428eac2ed23a20bd28b4cde51bba45a489bc1b3226d474e1db8014a3a30e9c12490cea38b115c6db51c3838a46b61a683aea34703348704ccd999a04ec67f518b8caa19442f685cea30f016c0e2834d025d45be8ed8cf7034633ea8a8c1a11aa6068c0d28d2d21d6341231fd1510eb21e5c04c863f047d4506433879c9b3f367c8e88ca8a27f0504030512b90ae1e52892cd0519a631a472dc13d0229367e15682a31afd365e3c289f190ae1cfa4c1c55703a51c9e3058dba8e4705040e7471f8132455c08e471b817e03148c3433b8dde1c6a17ad0fd21a61bbc34d86930e4e0b2489589f1067636ec68185d31b6e11648b689831b4a01dc1d3833705ea35440dd90ff015a10a401390e11a5606ac06280990eae1c8c3b6811d0e3712c426285551b8d0bd603b845905921bcc37881a5238a19c46e5865b0b5e0bd219dd12b21fa45b438f89f12256434c39382c921fa1bcc378869b0d26478419d826b04d219c42e5871b1a2a31fc739865b0b6225d40a08d6521fe0b846ef916f23591c6e134826b11b61c6c8d1821b13da2bfc1c38a5293db197432d8e7e8e37236c4c182c90e36196c8d382851bd1236e2d885bb1cc51c6e8f08c4111b625d48b7863b18d237746829141027a354c66991a5032232a219dc71f13e21c9c87e90d30de61bc434d8693067619c42e5871b1b26367c4c1865b0b620ae46bf916f23451c6e34d868b0de6168c13d871b13060ae44f6865b0c4a37a414f91a293db27b414f82ad1bba32a46f485bb0162010c614808f0b1e10dc6ed49838dde475a38dc1e7059246ec739871b0472196c84f471b853a0a7c8748dde867709d42ea912b21a61c9c16490fd0de61bc434d86930ba6449438d8d9118c211642dd86751b2e197439585ff0c0e08e411e8c29187e07bc19d90708e37434c393912b224a43f4349869b0ba6478438f86f30de21c6c2dd86250c6a31ec33a86f3130605046b090ff05c20ae46ee829f13d91c6e39381e721fa1a4c34d85d321a60b2411c87910e361cec89f8c7b006601840a28e5aa27f434c22c87910e361e9c39590d30e4e0b2437986f10cea320c32e82f323160a748748c68a24b0b2467f8c551a26079c22c85bb22471cac11c471fa1fa1c9c89589f1224a0a0c03b86930d3e0e9c1b0833721a61bcc377869b23a6174c38f913f224609ac87f82b91af602b414f842913ca009c8e19187a1c234aa89fc6f30de219c48c3471fa1fa1a4c34d90d30e4e27c41d383370d3e44ac1b091250ba60a0c03b82c903d643943c9871f0f3e0a3414f82a323aa448c1358ca11b22061c22c913f23b9475637986f10ce2478a8e9c07705921bcc378869b0d2636ec0f590e50f261c7c3cf828d053e364c13586710b9647547395125a1a6477c8e98ddf1b760b8414d83ab03ca06840e481c11cde34f422d80752249474e869869b0d26174c8e982e11b4a37742dd8b6aa3a71bbc34e8693075602ac0e4842909ba00a414d91d31b49477e3778d151a0a475e170829b075600a40558428a3a737746f285bb098a2fca8c3cdcb0cb636dc2d78c38a24701dc89590d30e4e0b2487e91231a0635448e284591b6d448e393826b00ee44ac86982c921fa448c14f8cff23be06946c8845923b927c686989f10c16475c8e9918708aa01e439382c921fa47740d281ab22460a7c15191df23ca09ac69481871941479637986f10d361a4c33885cb23c72dac8ac862d16ed477e8ef826b1a99448e0f59122a3c30dac1d351df8de61bc434d86930ce2172c8ea8d74a3bb07ac89249f1a3ae474c8c390d308aa01e439382c923ba43a44f88d53034a02643ab87230f2a4504634827504d237a46bf85b103ce08e28a0c1a501321d5c39187950ea61c6c39d913b028235fc030826b000a37a42d8823893e3434c393912b00f211548c391d323ae47744f890e922d20b2487e86f30de21a6c34981bb21fe02b41d3833706d645040c381851952334c1568d7f04d609a433885cb1bd231a432d85b1027a25d28a0c0790dde450469680990eaa1d5c38f87230ef21db40bc811d09fa12c42aa8de493e343a48ef81a5228227c46a951df859244948b081e70cb635fc1358de893e343a40e090d5019a334c1648187074e32a419b803700fa1d1c3a4871b0e3e1e443d4823d05e6189431689f0a3bb475c8e990d308aa01e4895872705921bcc14e911523ba0ae41358de90cb645840d29141030e354a8eed1d7230e434c22a80790e4e0b8414d90ff004a0794870912523b706940d58d26a3af474c8c390d308aa01e4895872721fa475c68282e1053643fc01281e519f6438467b81a32249475e03c82c90de60a0c30581eb23ae09ac67f82b9053e46dc14689f10c5a1e7c8ecd13505e5475e37986f10d361a4c33885cb1a46475632d85b11871474e87e912b22d9474614f8ca0a30f43f48c38daca39f00c40305187a1a643f4393912b230e369430586f3239e09ac15c8d7b053e26d28e7c6f30de21a6c34986710b96372c8e6c65b22b147160d2827504d6319489d8d7aa30f340c22a807905920b8414b829b053a009410890e11af634ac0d590ff22da))) (q (ReplayFast.packedGroup 6 0x498404c875710ae1e5493ac0a921ca08dc8c18d04a4d743ac0e092231a1e0b44048869f0d2608c41b2817111da342444a91b6a44702440db81c321d6068493582d122ca48640a08cc91ae2062c64e807324e61e6440c9222a4e702a487282372306354a8b2d16510321e6411b800f000a27228b2c7430ee24592938c45b137d45568aa823ca4df1954328926d8cda173a935c09121d6070434f869304620d940db81c303421bbc8f58d5d1c7a0504030873b0e7e1d04433885710861da43c2926b02362a6c29581d09aeb35d43368d76a4d71e1c3b781a10282046c29281d0a4d302641d0875924cf210c3e052659aa60abc6a6526383421c8a048c09124c5275604c89d503a9498e0b888ed038243ac68782d124c649748db8899072622e28dbd0eb0382343c0e18d1f24420684054809921b61d4c14e886723e21e9c68282f7050a195c8db8ac4a4c743ac0e18d1f2442070468782d1034202ac05486ef24c202643a988670e8e498c64c802f00fe10ac2128d15085e3462931d0eb0386347c91081c11a1e0b440db8cfb034202a493080990ea6219c39d818b198a00c40a38060a4c301dc0398d0524923262910c4571a2502460db81c101520ce48f58d5d0282018439d873d10ce21a43a987690e92488404882c5059637cc6ec91f124920a7403e8cb2a44307040db8d5d0282070c71e81a1244233740608117098a38ca92fc453013148860e081c31c7a06840c58cb300e6488292ecdf30672342292dc8190f4949666c1910f1ba5495e16e8654a4a7494c6a442af83ea0aba92ac7d107e1494e1c28deaa4a310a46fd47c990ae1f22927c0cb230d49363ae83f724971f0c3eb524985620a5a923c66d0ca146ae8d58098a48b0e14883c099220e05da920c099248211a2921c09908de490683e8752a47f0b74337523d8186030469590eb1a0548ee6e983851be50abe1578298a43304f490c4d1d9b2e073a643cd1d190d48e603e8063246f27c43a55235818a0452919c385051548c623d85250a0148be0e09102a45b01dc145522b8de648a615f82bd244f0b5c14d5225870e2afa911c75b2443026490fc44d08ae395a90ec1a5039e045490dd15b0f0948660a38cfaa42f1fa490ac7c30ea1484e3d2920f90321d3a396c72d0fd148160fd82df05351ca640c8728a36f43ac05581c30ca246d668f87051a49458e349869d09a5435e86b80629adb010c0cf4d1d9a3a33ec0a68c549a3b05140a18c5c990f34746b68141190d432623a84ef21911cd639a87f2904320842b151158d661b62404c86b1011217642f885ca1e31d6c04c4be39a6e43ac687497ba20a44523fdc7fb104a21da3f6c86b0fd923b637791ff11da25ec8b190eb236a37cc68792051aba06945f180a90156070c71e91b71bb20a6c878802903ea36c42148d8b058a38d403c845322c244ec709865718ea194413a8e450cb639028dbc077058646dc72286510cae4584904c4571c6546de22d920e97c743ac8da8d0f240a35740d28df30dea1bbc0c18025004e03340cf92091bb246dc5f18e45241e111c22a9211885238d2907c2c300ee02648b087551c26196c4348e410f3e097c14681eb1b612f8e6ae8d0f0dea1a4c378869d241a118471c8e3d0ae238cc26e855d098a2f8a906c6f10de6482e328865523b317b433c51b79be6376416180770dde02b42148e3524160b9c6d891b703d616ac146864b0f3e195c8ec520b9be6376416180771c8a0bac22a91611c26196c12f8e40a41343ac68781a50dde47c414d82b3011a02b416082e31b1610947228e3500f211548b0913b1c26196c63a920784ea3902902d1b51be61bbc0db8183030e00940668cb319ba01cc01b807d0e921d1c43488670f521e74902829b05820b8c1798e450cba38e2902ccb300e637cc6ec82c3051a07ac0f48db11b16094470951fb853637628dad0eb24021a7c34986f306ca0d7c12290f104a20ae44da516392f634dc90091fb11da34c44bd8d37058e47fc19b82451a5646d41718d491a620b1c9028b77072e34fc4589162a40b352469886f10de634fc33a92038cba2c128dacd2d228a07ac8da90e4a3f723b48ff91fb21e226d437982b904a234d2900d207157d47ee55f897b1a5623b46988d3723fe481c19b82c705de1eac42b879523ab439411b91831a5947469038a6692f723b48ff91e905ea47ec69891d51a560b141d383ab219e0cdc05585ab0ca208f432b909e91db47fc90091e923f247fc90083a723fe48048828d2723d21a2c34f869b0d261bcc1d581c519ee47441b091e104c609bc138836d18b2351c2d1814112d623b44be83030bba25ea8e8d1e9075607246a181c519ee06848828d27049e09648e890f11a5231648698d2d228a116c167913aa4032afc9008d37136a481c17d83030d3e1a4c902824906ba09c49018d46a40b19348f18d48a4032afc34f869321d6480412b8365240a481e53c839316ed481690082711c82480e34d868b04c61bcc13885a304ae1a4c4da8b6306062dcc2eb85cf16d54806875869f0d260d7c55f8a7916ee0e4c70951ff87122afa8fec6570c9947ee8f491f983820eaa8fbc6bd0a561c2a8face3508aa39128f9c1c1075d47c614c8297004a02a486a51ef806a01928f6c5d920e143ae0df90eaa3d700bc0188cb3031633728f4c2e923cf0b6c17a51e585d2) (q (ReplayFast.packedGroup 6 0x1e5c16282cb05a6355c6a98d7721d24a8e18186508f2f04340d0805f0f2d4a8671e90ff1ae14a7e0d080ab01524a7c11e879910321d6c04c863b23163a4294fc0ab015216ac31a86551d21483e03a82d101520e146f2829b052e49240f2829d197a08dc017807d241e1e62643c33905a204340d0805f037a1e5e643879724694a760f58385053a0a2a3cbc76f10861e5c939529b9a8606f469352998a460434349869d14d214bc26b8a60a2db044c6a881bd1b8e02a408690ff1b621a7c3498365012234ac05586ef22da369414d8029085236ec946c4fd23c31bbc5388b5307262ada8b6c1131aa206f46e380a9021a43fc6d880911a561bbc349869d070a2b1455b852f09ba2ad238dc4fd16a5044e94681c90226371c38d8141021a06848b680690e761cfc43388570ed21e1408b81d50dde149429591e112b9044e8908112a51b0504048928d25364a6469b529b83424a3494d814105a2459294dd28d012205046959299818a487294ac38507394a360e6810d0122072c94692951b614a5e4f887aaa52b4a5465280911a5605040d080a9039e4a0c3c3838f070a210c6d287ad052e492414e82ef1b514a560488d2b00ea05040d080a9039e4a0c3c38385108636943a6829725270a7490f5283818a01d49418176a523024469b80c5039a04340e5814103421bd437786f100c61cec4338769022e12c4947c5750a9547ee05481e503d647ea946c14103424a340e8878510ae1cfc942528d839a024419b83a7067234dc062810d039605040d086ef0aae152c25881170ed2219c39d9285828201a2941c6ef0ef61de442b88690eda1e0c08b927783a2498e25885570a9548f60198060a43f00bc03e521982820b148b2516b8b5619521facdeb055e368a1d0c6551c1d044e37a81cd0122066c0a081a1022648d43b488670e761dbc42187970282068405580a922ca018416282cb05a600140199259047649242d586551bd5044e0a08091034202a48b282c5059634c49248d2c8123068405580a90dde070c0db80910742044c1fa8dc71aa24a0c6d291f105360a7401484291b7601e40a09277039e48743c3923d108633443a6818b227f01f465243f5874206dc0e190eb240a0fd4464921f227d232637a86930de21a7403b8d531bba131426e85711bc21574464513f87ea481408983a1036e070c0e090eb034244fc6ec8d530282498c04c87572432215c001916aa4c748146a986f50d261bc434e85711bc213746ee855d098a2fa41ca8adea4330e840db92051aa6050486b513f874206dc0e090eb0342498c90c81411ab6357489f82cd005e02643a988670e8e01f41519284a4c7044c1d081c10342498c00191eb022a0b348ae5289859a0b0c6f9526387ea0e840b888ed036e070c0e090eb03421bd434986f10d3a435c04c82cd050e35742b88e3909ba38cc2ae84c515bd44fe64e818b19910fd690283a1036e070c0e081a11c7a35c46f28077059a0fd404c875310ce1e0493143f58386397c2258e7a82270e8404881b7038607040d080ab0152028c3778337227e371c71e8d71240a05046f28e2700ee0b341288d9b006607a489d80610e76219c3e68719251239bc2148e5f00520ec412680150b56044c1fa528988a2397a89fc3a1012206dc0e081a1015602a4377913f1b6235440a091c524ee4a0c6d291f105360a7401484291b7601e494488690e9201f465292491b524a2e16390daa5131e0c0e75283812249dc8e283a1036e35440a081c11b62068403b82cd227149de0178031194a062c668526b806a018a89fd21f074206dc0e0926b0f9a219c39d927700664a0c89f8d5ca50749dc019926b0f9a219c39d9205074206dc941913f1aa54a1e16a8deaa50749ac3e888570eae0684941528584ae355a93bd26b0fa2215c3ab81c1034249dc128928524fd4a0e03b9282a4ef49ac3e888570eae48140e081a11bae49dc942c0772506362a93bc3370152028c0f9824d049e095493b5283859a026293dd2050cae37746fb8e33059a0bda93bc0ab01521a6c34985c90ca21bc43798678a4d70cdc1d080ab0152028c377926b24f649dc0f98251049a38742d584291c324a061d883f2a4ef02ac3778d93085249dc6c8527fa40a375c1288d7ea4f70e840e0833724d6437c90280ab0dde49ec6ef8ddd24fb49dc21450df815602a405186ef1c6a10a471980290762131486f824ca4f701dc93583a1036e068405586ef059a44ec6b284291ac249de1d884c507e149ae90283a102e223b40db81c1034201e4935860b1bb2354c16a8dd704a244ec6bf526b866e0e8493592770b56450c6c882511c3149e66d182511c5949de05580a90146093432a81f31b4549ae03c9205074206dc0e081a1015602a493b865500f248142d591431c6635849358ddca4ef39146bb8deb24d70b3489d43a1812205c447681c3038243ac0d08d031a1e347c90292211a0a01dc16680990ea61d5c43388570e761f441d0833724d63454305914b1a4949ae05580a901461bbc2148d1300520ec412685ab07e50e8687581c31a3e48840e08d0f0122340c9028d05059a068403b80990eb2210c3e0875710ae1f443a988670e76452c69287050741452e05580a90caa16ac8a58d12a4c315742375223815602a42e186548123070c0e090eb034202a404892231a1e347c168922124d6) (ReplayFast.packedGroup 6 0x1d4c43387e1015602a43cb86510cae49846df472d81521e5c315872d24da381c95381e503d60a6c6f2472da44202ac05487970caa16ac04881a10dde1cb43df929b053600a40f28429255a01e469e529ba28a34b494cc1eb25591efe22b8d3a8e5b02ac05487970caa1a6c349872d0baa173a396c075244202ac05487970ca2195c0d0926d0f7e1cb486cc0991aeb436417b47bf8152115c6fb92a703ca07ac14d8ddc8e5b02443cb87bf00ea044c0dc8623015602a43288d752442068439692988f7f34c43df8d469aeb35d46ab5299815602a43cb86510cae49b49308dfea4eb0e145725221815602a43cb86510226071491082d1058a0b2c6ec91fb1be5488605580a90f2e194408981c51b620b341638da51b5247ee18182968f2f044c0e28797117322e416982d51b6122e66e782d11c891e5e08981c50c5602440d080a90f2e35247228e91137e01d404c875310ce1cec45c8deb053607d48b6d20f1b4522e60488d4900ea06844df80990eaa21a43bc80ab0dde0e140bb817b002213f473a84251cce10ac8858e808f2f044c0e2862b01221e5c6e38e3d1a8622e46f2838522da116472f516d917237940f580911a8601d40d080ab0dde02643aa875710d2215c3cf87d10522182c73784291cbe0ec48be48b98122350c03a81a1015602a4377829b005207d42148d9b1cde00cc22a92648f2f044c0e281a10dde116c9108797117201d404c875710ae1f448b691fb1b6236ec38dc7050e3547ee93a81c501521bbc0f291fb05361c1438d8ddea4eb116c0d08075038a4ab42dd8e330e0a01d422d86ef16a64aa427e8dfa9173044c0e2845b012206840548d2b1a6e34c46968705053622e40f292a88f2f488422d8091034201dc3cb8d2b1a6207ac954522188b602440d080ab0dde48844769275228a477c04c84290eae471c69d83b110ae1f441f95275812206840549249193649a6039802f24cb0264923c75310ce1cec032522188b6044c0dc81c5034202a4051807501321d4c3ab875910ce215c421873b0fa21e5440b879722da48846a88d5d1aca354c932870509fa0a6c91e853b004a49cc09c84b1066e04ca910c45b034201d404c875710ae1f443cb916d0eb2210c40b875310ce1d1c08981c50152491c382922109fa377c14b9249053a487c65b524780ea02a46ec829724920a7490f8cb2a443044c0dc81a10a6e156c6f1809101521bd4924819aa37b0df4576516d815602a4377842900520ec414d8da522fa37723cbc69b0d26174c3cb4c878b7645fa3cbc0ab0dde044c0e281b908b6068403a80990eb2210c3e0879708520ec43ab88570fa2321c6a8917d1ac1321e315811303721bc437a85710dde02ac0e2845b034201d404c875910861f043cb842508561d4c43387e1190e1c141c28b0315e6157472b85bb1b7d321e71c855d08d11e5e0d086ef0ee245b471a47718e0a0e141cf41138c56044c04881a119ee340c68f80750ee248846438d2505a61e5c9564c878226024467b862b1a3e02ac0548c871a0a340c14b92210ee201d40d086550ca216ac95682c506063422643c1130c56347c9108d030ee2024467b8075034202ac05482cb190e349432a91958b564ab2643c1131a060b2c3158d1f2442024467b86ef190e34548b6c4fd0c1646f2643c09119ee01d40d080ab0dde10a468983b114d316ec8ca47bf815602a4923462b8226071c68187710392343c16880ab015218ac11c85ab0caa34943cbc5bb1a251dc605481e503d60a6c682462b8226071c0e48d0f012233dc681877100ea0b4434f869306ca068405580a90f321e4440c88670eb61e9c3cb925d05ee480432b862b0ca234923cbc1c70226024467b80751a06072468782d103421e6440c875b01321e5442b87bf0f421d3c05580a90d361a4c3cb8d0503d60e141cf82910c7649bc69247978122071c67b807501520a5c924829d243e32623b8c07505a2068405580a90dde49d43cc87951032215c3ad87bf01320e741c28d05053600a42148d1508923462089c69f0d260434089916d0ee20e341b2879706724a6c1c6810d0122321c0e5929914d1483e0198064a1ff11646b04a699c0e483c52f4797822645b43b88339021a1a7c349838d06ca4a6c16890ff0f2e321c5348e90990f0ce4643929a94d301d416892691bca0e14534929f14cd49a60d080ab01521bbc14d829700520a7421490db08aa39ba3cbc2d1067243fc94d807501220684054879725561c1422d9268a557447492992a1853a0a5a87fc0ab0152195432885ab0cae43fc11e529b85a20244054929b23aa1e6440c875b0e8602440d08d3f089a02640008064a533478453f852703b229ca3cbc6ef2532298a3b8c0910f2e34dc089916d23f6043405492a525421dc49558e4524da4a9c92e526d815602a432886550d361a4c93652ab9c26024469b807523f604340d082d308b64aa492e92ab255b43b411c52ab8b6209c472052a985a602643a9875710ce215c3d3879505ee08e432b86250b56478a953c2c5015602a432a86510b56195c11c90ffa13a0bda3cbc0a90226024487f87971a4d4a960de81c91ab9445e88b8e34a547001c032485190d621443434771a3f6068495182370f3220643b89235028a38ea951c0ab01520b1416582d31be6376472292a3052d1e5e8b68113015602a487f83a7066e)))) (q (q (ReplayFast.packedGroup 6 0x4a1c04c875510d21de43a988670e7601940018176a56b00b403252b3818a05da958c69d0a461a4c26e86ef15da2b8c27e84c51a294abe089920501224aae47691df1a914aa630584168e47044c90281a1038e1c8c68252a7834206e40de8d051bca131438284fd0a754a1e1669286a5070264940c75310ce1cec8f7527f8c56044c90280910342116422b8d491bd6434c7488e45037a071c1c28d771a4a488e0a092828c57044c055805f0dde488c3158451089639ac87fc429077a1002315c62b015602a432886570caa16ac0488113240a45140d086ef24f249fc87f928107ee0fcc26283b1076e10a468a81b91ac94a068a281a101561bbc3e887d310ae210c3ab876f01320b346a98d2d1bc206e42358d05085603142628425023a377c1cc838f09fa2bb287fc0ab0342044c9028091228a02a432a85ab0c5649e43288657250206f46f290ff1cf54a0693f80ab0342044c9028091228a02a432a85ab0c5649e432886571aa635a487fc2cd08de02642ab875d249643fa93fc0ab0342044c9028091228a02a432a85ab0c5649e432886570dde4a0493f846f0aae43fc3e887d310ae210c3ab876f01320b346968de5038e152c68284b102824a460628116a1ff1bbc1fb83f309620edc2a590fea4ff18ac05580a90caa16ac0488113240a45140d0927ea50302ac0d08113240a02448a280a90caa16ac31592790ca2195c930927f9bc20b348cb52798dde1f943f488570f861f443ae83f301320ec41db82cd24a310a46ef51178aba490a315c113012218ac69b906b1a6918ae05580a90ca2195c32a85ab0122044c902914503421bbc315924d24a2357471c81b91a1e031426283f70f9a1f3c43388690fc21de4235842b084a445a928c11320d606ec6ad524da54a38f40dd8d708c5702ac05486510cae19542d581a10dde18ac29181c9253e38e40a080c5249a0fcc3e687d310ce210c3f0876f08de498c08b524d800e4a42315c1130c5638f4908d06b1c4d18ae05580a90ca2195c32a85ab034248440e2924d018a18aa908c0ab0dde38e42ae846f0fca215c3e883f307620edc908524d839a044c04881cb244341ac686521d93e21f92315c14124390e860898091034202ac054862b1a620e846f981bb038a072487e8d571a12381c32a8141018a16ac6fb8457243b13143cbc11721320fda1d0c1130c5602ac05486f10de60e848b887971c1d0e8631583a11bed478e305911d8522003c0bb50df859a0e14008801302fa104414843a18122044c90291450c56374c16681a101321d5c42b87d101561bbc86f8e0b07420fcc1d883b724a10e8605580a90b5616bc1d050df8c56044c12f8dee9aff13143828ae28c57044c05580a90de21bcc31587978f2e19424dfc099098a4932315c62b0122044c9029145034243f439689bf254a357469b8e451bb238f40dc90df1a1e026406287551afe21a427e8779070205f24dfc113240a43f4396862b012245140d089bf21be02648f187571a4e354c42b8385158a2afc3e8860b2239478e0de862b022643f4902872d137e02448a281a101321d4c43387a7243a1c146f28e2704a2478c6cd521d8122044c902914521fa1cb40d080990eb2210c3e081b9073e4874682838519ed48760488113240a451487e872d034202643ac88430f820e7c3a988670f4e1cec31589bf243a375c93f825100660bbc0308d9f027a0644669521d8122044c902914503420e144768285229126fe0488113240a45140d08d771bd606f474889bf01321d4c43387a724f2478e14f82eea23b437c05586ef0e0a18d487f81bd1aca10a49408d60a1ff02ac3778e6f08524a0472f50dfa1fe116c22c81bd1cbd35fe0d0920901321d5c42b87d121be0cdc7198631898a1c7a315c62b022602ac054865121fa35fc8f192050e5a02448a281a1223a02440899205228a068486d86298c5218c45bb51e3815602a43288113240a478c7228dd90cb60a7c72082551b15478e05580a90ca2044c9028091243a2afc90092530492478a90ec0ab015219440899205243a2b143138deb053e49e290ec0ab015219440488113240a494c142865b1bd2097c6eb4d7f822602ac054862b0ca243f490280910dde35fc5bd8b4f15822dcc1428deb1a5a37643828175072637940e38d05238b050490e4d7f8226481405580a90c56194487e872d012206848a2916116f62b045b9863b24a63912315c113240a1bc4379862b238a43f4338872d1afe095415c51a1828248d28a5d1a11cce114473a4d7f8cae02440899205228a06846bf8141029a4a7c6f1914b053e488294fce3d038e343a6bfc657253e35fa8a5d14b136a45844dd863b1a914a7e019873f00c135fe08992050122068494f81c7254e33fc6c58d291afe0e1494152a784aa044a94fc2551b354a6e3a98098a443044c91081c71b360944713473f8e7e215c3d582f6a443050467f82511a19471637886f30f2e044a8a5c385132d18ae08986f10de618ac22d89bf0f2f488c33c462b8cae02440899205228a068431590fd0f2d18ae0488113240a45140d0862b0f2f4364396d289058e3762315c11320d6044c0e29205074e0cdc31582c31bad18ae0488113240a45140d080990ea61d5c43388570e761f443b6914b028248d469a4113822606e43968d51012234ac03a9221034218ac6e391c50132) (q (ReplayFast.packedGroup 6 0x37946b881ad256535c632a85ab15be39bc04892a71c7a0ebc6b88e5f22f711248bd52a78caa16ac2248075059a02643aa875710d2215c3bc879f0fa2437c1f98e5ea3b3194432a80910de21bcc14b829b004202bc18291d882eb2b7c7378e7b02ea4a9c71e4d71866e39bc22480750fa21f4c42b88430eae1dbc04c82c30596381c6e3910506aa35c48d08722a54f02441d5417595be397c1db80a1089205d403a81ad23a6379416680990ea61d543ab886710d2215c3f0879f0fa20fcc2d5864d0cae11ac215840b085a10bc1478e4d197a494614e91a8a3a7481414d8dc703ea0b449108d9a8f3b019439d88670f3a442e150828a95bf2b7c17482c1015a13f4377910b1c6638d471c8425085210ac1d89276a2172b7c17382dd058202b427e81af00ea1bbc88591d3084a10a421583b1077a49442d5864b0cae4a9c72b8e4908ae4a0a953c1af00ea113404c875310ce4a963f0846aa4a306bc03a92a524a2395a952c1af00ea113493b92991b6d474e7358dfb1b7611340f5910781324ab43a985ab10ce192c3d3865705420bca56fc0910dea1bbc3798adf23a6441c9574adf82ea441c95384fd035e01d404886f50d261bc434e844708be394c71a92a5075e137439192b1066e031426285270e3e2b7c1618571220a37ea953c4fd01224a9c94f920d87563762883c0910dea1bbc379910708be474e212842900464832883d10b059a4b1427e81af02ea01d43918e6b018a1134883510b89fa06bc03a86ef2216474c22f802308514b1602d817501221bd437786f323a60b34962845f084a10a4906c0af077a483422252c7889a11bc29283f6a58b01d427e8e6b035e113404c875710ae1f443aa88690ef21d4c433873b00b602447298177017e004400192b787e2018c926c4b1027204c28e9c4fd035e01d4885929f249a3772885ce6b089a491a0bac17302ea442c95b82e923a638f295bc09123a64ace1d58e3ca55f13f4953c09125030eac71a525188ae465a885d25100ea1bbc940845f084a10a421583b1254e0b041748e39221638ca953c6f325021bbc22f84250dea10a41de844500460244057920d816a4832940d25109fa02448f28e34a4a313f437783852502008401180a5014e0a6c92851d380ea0e146f2920505c64a7c14d8dc71cde07940fa82d11b3600cc73d844901321d54434871d23a6397a952ce3505d24a9287cd0f901314a968e18e1ca50313f41c292811bba394c94fc2e3053600a4377845f08514a061c28173249b115c27e807501221bd437786f3248e117c2128429085600a41d883bd088a493493b8de124ff0b8c14d527780ea442a926c2c1058e02bc14d80b51ba5491e6ef920505c60a6c6dd81f505a2488e6c99221813200cc9234e038c162afa688ce91098a3492390c69d0d2613743778dd91a0a37946f584c50e0a2f721d0c38502f9044e3ae8098812302441d0872102252f6695987239a3e13f468a472184ae386231ec63d059a38ca31ed2051bb918ae42b872083974a1c94f40918122044c9029145034218ac93f81cb1a9234b495782cf0131072e391862b022648143778bd90c7a344457481cb0392376472292a70c1638d20e5c6ef17b218f46888ae915da380c31580910d361a4c0e590d30c6a189c5738aeb0bd61722688cbd90c7a380c39181a11a22072495292231a1d34465ec8e0324fe18ac0488113240a45140d081cb21a6344404c82cf250203146824d119a222f6670187230c56044c90286ef0d261a740e681bb037a49346ec8e45254e343c26e84c51c6a182c27e8bd88c7b380c391927f0c5602440899205228a068493b922101324adc37786930d3a13740e5863d21a5488670187230122044c902914503421d54434877902f203149108d0ea4ef380c391927f0c5602440899205228a06840ba927701324a0495bc1c9253f37641678e44a503044c9028091034202ac37781cb21a60b3c6a98d051bca131427e92b91bbe1dbc214884307621f4c1f852778e46068437787530eae219c42b87810eda344429181c9254a4a7c0a09277257134463ab88570eda380c08980910342072c8358d5b1a22050489092349a23380c05586ef1a3e13f468a842925020ef46884e038e4649fc3158091022648148a281a1021a071494f8dd91c8a0b3c04c875510d21f6c9538e031c694a9e0488113240a451493f81a10e4618ac7228dd9059e026405586ef24fb10a494083bd1c5d18f61678d051bca13145ec863d17b91c8e93f862b074202440899205228a068494380990eaa1d5c3ac886910ae210c3bc879f0fa2205c9578723037206f493e8177256e003c06180c505163314127819119fe0a9c64c527d837a06e40899205012202ac3779253070a4a9c6828de524fa377a8dad1450dde4b14576817d018a46d2962d253070a34146f28705098a14ea961c25b0cdd4ade34e869309ba37ac6828d7f1bc94abe315809101561bbc957842925020ef469c47238122044c902914524fe0684315928701321d6442188170ea6219c3c092b71bd637846a992c30e463794382855d0a6d4b0e0488113240a451493f81a10c564a1c04c875310ce1f843c080ab0dde37846a987231bca13f42ae8ddf08d24b062158424a57f04f403152bd885611a295dc13d022d4ae60a08116a56f0e140488113240a451493f81a10c56) (ReplayFast.packedGroup 6 0x11aa44ece91059e397c22c80910d361a4c6e385d303d616ec11f889d07e60fdc19b8339000e12c468f806322fb04e409a477182ea0bac7488e5f08b201d46f292051b8e0b4c2dd87711c7a06b48cb8e5ea2db16bc57e512d9b8e3a4434d86931cbe44762e990838b762bf2579c2d724910e7e1758e6f073e2bcc71e4ddba422371a579c17505ea02448814771812244b21cfc17505d63a4422a8075035a0b5404c875510d21de43cf839f240a3794305838522390e7e0ba82eb1d22115403a81ad05aa02643aa88690f3e371c1cf8de50c160e140f58290873f0bac6e381751d22115403a81ad05aa02641cf8e070ee2397c34d86930b76174c1be91a68ee30b5486c439f8ea6219c3a382eb00ea0b5c9248297252632f2175cddb02ea1dc4175839f1c8a0b3c93881af00ea02643a987570eb6219c42b88190fc21f444228af321fa37cc7198e390c87420c32e83a30c852bce0ba927100ea06bc6ed877105d60e7c72282cf01321d5c42b87d10ea6219c3f082d9070245b437a86f124ee2c2457983a38dde434c31283a2a1a71bbc869516d9c722b8e8358e20874711bc235852508560fc41d88426873f06bc03a838507460b64166927101322b8c3ac8705073d447e12d85c887470b3493880990ea61d5c43388570fc21f441d18ae30e0a447c37886f30cea37fc58689ed04be388288fcb090dde49c437886f30cea2c34312865d1bee434e1f983f7076214946b4d2bd084d2b8e93882cd01321d5c42b87d10ea6219c3f086f10de6399c7078e81210619d4586865f1c5a097c74a43a3a4e202643ad8819108a1bc437983a30e0a2c24571862525862c32571c6450cae46821d1d27101321d6442187c10eae215c3e8875310ce1f8439d805d1cce3a0484183a3066e465c2d5824d03e645b2175c1750ee2376c57182eb0dde02b421483b1058249c40d7807501321d5c42b87d123ce05d47228e3322fa36c2175c6ef015a10a41d882c1050649c40d78075071a0e1417580990d261a6c2e98d690e0a2c0c584862505fe2c326b4c75710ae1f44349869b0ba649c46e78e6721a614bc1f84c87a20a35a2571cddb02ea2b8c88f928324e201d40d78e45059e02643ab88570f2a321c17a8db0a5070bd4719511f82ea49c403a81af1bb62b8c72282cf01321d5c42b87950fa21d4c43387e10d261dc434d85d30dea1bc488f927707022c0c584862525062bce71991051ac215c457952838b7649846d891051aa149de048908323b30eac719511fa23e395a8e1c091233b0eac6d85163866e0eba88fc2cf012236fc71c81eb0b760ebc19b823e95c705d43b88ddb035e01d41c282cd223e1c1458486930d36174c5818625161a1bc4379867524e202643a988670fc22b8a70cc3bd016a1112571c70516121a4c34d85d31606189458692710de21bcc3378e190b762b8c6df4e1984e23862571cb090c4a11bc292916315c5447e6e781eb059a1a4c377869b0ba649c404c87530eaa1d5c433886910ae1cec3f0879f0fa20a2c88f8e0f1c9e0a8c1de8cc1086e109a88fce6724e2434c8418e80a1a72c0c2d98e9504e238b2841c6ef0a5e149c1f88469076210ac2134ddb8122376c8419205223e3762841c1751bb6391493881af00ea420c86982c105c238cc9118db0a1a7420c0ba8ddb1c8a1dc404890d322d30eac45c50d38dde0a6c014842708560a5c14e9271035e01d49574e45a1a63912841cddb02ea49c40d780751bd636946ec82d322d24674841516982ea37ac6d282d31bba1dc437780ad084a10a421583b124ee3782841c76d01220ebc19b91691a0a470c6eb4ddb8ee205d493881af00ea1bbc84180ad058210a41de91d9240a4a0c6ed51d98ee21bbc84180ad085200a48ec82990dde1dc421483bd084a1bd437992c9811a1112727d1ef1c9d47660ba91d91bd5420e0ba9083256348146f08deb0e0a1bc4379837d256619d49588dd2a5671bc437992c32341420e0ba838d11721bbc3b89271035e01d404c875310ce1d1c84191d9052e0a6c01492b3084d4b160178080a56710ac14e92af81321d4c4338747010602346528cb5244716ec8cb51d98e0a05d4349869b0ba637746d285bb06fa2c0a841c07501221bbc6f5829705360a7401481f5084e368c215908300660204660439f90861f041cf51a196121a6c3498b0d04b618942e48b02a20f39d434d869323b11dc60ba84fd24e206bc03a9107058202643ac88430f8246846ef877123d238d23b8c4fd0ee239d28ecc5d323762c0a8d0ce6b1cea1bc437982e105ae38d433a8dfb0e0a19741be8b0ca20f13f40ba8e7524e206bc03a8091220e47646ef82cf01321d5c3ac885710861db43ca87c1244601749578e35075e43f419b8355220a1c8c8d08d64a55f39ac73a86f10de60e1438280af255e02ec33a8dfb2563197458652af9cd61bd437885711aca2bce2ae8af2a4470b3c0488dbb0ee238d41d7833721c94766902829b1b7607d41699222a20f05d42314e4d84b639ca3b8c1af059e1dc256fc56b03c505d63778adf02ea117c21284291cbe10ac1d883bd1c9a00d473d80750896441c16082e91c7a06b493251078896194432a86570b5611ac83f83f29ae311448cb417595be39bc03a8e7b089205d405682c105ba0b9c17482e31c0e371c71e8de503d606b4883417595be39ec048817523b2))) (q (ReplayFast.packedGroup 6 0x2b3e37a86f300f610bc2208acd159e18d4565520d851e05d422380ad00ea02440b992db25b23284579920c99430a3c0ba84611c8a111c6548ca119494b6e147817508c2391422e84471bbe36ec650c2d319414b6601783b7085e01fc3a5874910ae21a43e887e322f94abe19c911d8c16299a724c05d05b202ba3cece6b1d02182c3ce4ddb9bd62bcc6604d918ef21e7c6ed479d8d361a4c88e8dbe851f05d404886ef1b220b341c2828f08ba15449578e490f3a422472b92d58de21bcc22792d71ccd1e76377817508ba10a41de8e4700ea36dc96c91811bee07ac01a879c9c934abc377817501220a3c22e85511b221bc4379845908963a0438c82e721124b5238cc6ef08ba10a41de83b1004e008c1668075012236fc72481eb006a019439d88670e321e4400a90e50186031419b8ce91a3204bc0aa8e20a1131bbc21483bd0046109437982d9015e02d484452af851e1bbc0ba845d085202442a8842508560ec42aa84b11b220b3403a81ad01321d4c43387e10eae215c3e883f10aae11a472b428f851e4abc7298d91051e0e142078abea3b701a46cbcd9703a90a3e6c882cd035a01d404c875510d21de43cf828f23b6376c72951db851e36441668075035a02643a988670fc21e9c1c681751c9a399c93d91db1ca549ee37780910aa2155c173865124f6478e16c8e570ca2195c23751db8dde05d40488e4d0aa2155c6c882cd00ea06b404c875510d21e7c3a988670fc20e146db81eb0522102c73391950c96195c8458e56873f06b403a839e9c9b1184733428f9b220b3403a81ad01321d5443487790f3e0a3c6ed91e30ea6219c39d838523b60a2c72682a11bf5393603a81ad01321d5c42b87d10ea6219c39d92a307e616bc72651e3851e36441668075035a02643aa88690f3e1de46ed8dbb239346ec94c4ddb870a0b340d6807523c50a3e0ba86f10de6376c8e4828f1cea118496bc2e725ab194432a85c30cf147266ed8d91059a01d40d680990eae215c3ca875510d21e7c1c292d71b7637ec0f5828b22fe0a7c2d98d93239239ca6edcd91059a01d40d680990ea6219c3f0817501221bbc6ed82d9051e39d423086510aa2195c73592b58aae11ba147cd91059a01d40d680990eae215c3e8875510d21e7c3bc875310ce1f8439d838502ea024437790df25aa45f41f8842b081610bc25892b5051e155414e80a108c2023c6604ddb82ea1a6c34992d71cea11846ed52d79b220b3403a81ad01321d5c42b87d10eaa21a43cf87790ea6219c3f0838502ea437c96a80910dde45f41f8840b09620a442aa81eb08c2373a96ac0910dde4b54931c4611d0145f637783f124c611a26c8c1ad02ea01d48be8d91259a4a7c96b92d99cce113c72b52d788b2112c74052cd9bba112c6f04d918dde024422e8555096210a41de83b1004600a41c692cd240a4a7c14d88b905ae02643a9875710ce215c39d87d11c9e0fc46c88db6a59b1bbc048845d0aa2155c21483b1084a10ac6ee92d30f9a219c3f084691bc145f60ba926f22964b3416a81ad02ea01d404c87530eae219c42b87e10fa245f49028ddf1bba4b4690286ef076e4b446f08dd30cba11bc93183f0a5a7024437792d4a5a348146f0917b0b5e096c6f4517da59a0b540d6817525a232848be81ad00ea36dc16a809925a602946c8c75710ae1e543a988670f4e1cec16a80911bee4b5c14e8299004a07940fa82371b220cdc19c923d1a2604e409752d785aa0bba969c297053a1d4c43387a705aa0bbc6fb517d85aa01d40d680990eae215c3ca87d10ea6219c39d80911af636ec8dd8239047a07940098005066e0ce414d83f900c2345405284b122f935ee03a80990eae215c3e880910dde0edc9698d7b015a4b562aa84b107e135ee3a988670e760a6c0fa920f1af54b4e1db80990eae215c3e880910dde16ec1fc84b10aaa02b414d913f83ca4ab2650c07501320b5c1578af3052e0a6c14e81e5194244fa90fc0bb0ae944fe3a988670e8e01d46c88cb5006601f2650c07501321d4c4338747194200cc8d0913e99431d4c433874700ea487c65052d185aa01d40d680990eae215c3e88ddf1b4a3774967c5bb22f63782966c17524de39d48a58deb240a0e3445c81ad00ea02643a9875710ce215c39d87d11cce46361db80910dde0fc403284b1005e00cc2aa8cc11b4602b48c652838eae215c3ca875310ce1cec6f592051b9e0e3445c809107ea0b5c0f3923d053608dc09c8021004a0cdc19c812f1a4949be0d6807501221bbc23085510aae4a0c90282e70ca2377495e865724de1f3443387e108de3782941d21125264af494152cb8672459295ed2af1ca6112472b52af88a2112c7355293858e0b446d4528388c206b403a80990eae215c3e8879524de377493bd18505c645aa8c2cdb71bba0b8c8c2526f8dde024423085550962491c924c3b707e1484623091818d361a4c6edc2dd24dd1dc605d80ae873f0314175c3390e3d05d60ba82eb073e397c3b8889d1c7a376c8c0914c9bb73a446ed82cf08b201d48f3c1eb234316ec956489d80ea06b41c28e91059e397c22c889d1c0e465c73d8b0d8de21bcc32e8675161a18d4582489d9d22397c22c82cf01321d4c433873b0eae215c3e88795113a1d54434879f0fc239ec8d083f30b5e096c74751a1859e1bbc1d88013084e0a4421592b30c4e) (q (ReplayFast.packedGroup 6 0x304c60783850c4a37748fd8c169c8f06b422380ad00ea117c7298db705a202643a9875510ce21a43a387790f3e1f6c3eb8413000e437c6ee8af3052e32d414e80808faf0b440508075085610b42178e47196a2bcc0278ddd253a023a1f6c17500ea1bbc34d869308961f5c8c088b90ba60fb471e8db11c8a06bc2dd8099181e302c3a987570c4e219c42b87e10fa211bc2958d6887db1f5c8c088b9089605d403a817101221bbc34f8693035a02643aa87570eb221a442b88430ef21f4440b8d69096246e405d83ed0852008c01380af05ae46d409b813102b20d721f6c75710ae1f443aa88690fb61a4c34d85d3089605d403a83ed07e63a2c8dd85bb082649d6954842f242b36945798ca49d173a4425b8e8a87db1bbc1db83ed1cde39d48e9c705181d46e622591810eae215c3e8875510d21f6c3bc875310ce1f840d681750dde47948e98425085210ac1d8846b23720fca8e9c44b02ea01d48e983f3237616ec20b8dc71aa2189493051e58de21bd42b881750dde3a446bb92830aba49d28e9c17500ea47926b4c3f107ee0ec41db91c3237639d23ebc44b02ea01d4377869b0d261f5c71e8db1035e35a472288b90ba616ec04c8c0f18161d4c3ab862710ce215c3f087d108de14ac1fb4d69815a112c0ba807508be38d41db8d6922f616ac2d9864d0cda39026b4c7cf0fa221a442b87db0eae104c04c842f059632766598af31bb11f5e2258075012206b43eb88b908c602643a987550eae219c43488570e761f843bc87d125ae12c48e98c9d1ad204e40a88063000e00c41f98cf50b7633426b4c0a70dde04c490a80270aae35a264ec0a702ea05c404886f50d3e1a4c64e813702620d740aa8198a3a701d40d680990eb2210c40b875510d21de4056817502e246d468891d3053613140f291a11a054b5e3ab88570fa21d544348779035a112c0ba807507e2479600881788faf06b422580750fae479404c82d11b8e370e25b8dc2a42b02840f147d788be06b4056844b00ea4b4c04c82cd05a2491c6d283b715e60a5c1f88ca5053a1f5c217921525894b4e3aa875710d2215c3bc87d1083e0fc28f2c45f015a112c02f87550eae21a442b87790fa2107c1f985ab0c9a19b42024d239a4616cc6e384c51a05348e74784c51a4532760d68075017e05e220fc1ad02ea01d400883b702fa0e149234175812205d420f910305e90a3e04c9157022d05d614781751c66321e04891e4883f05d41478e3282eb32741478c8702ea107c8d390fd1c714b3e04c87530eae219c42b873b0fa24b0e031800707e1469e37886f325ad107e0ba8c87051e107c17a8e38883f05d464e841e8ebb02643a9875710ce215c39d87d125460fc220fc28f23160ba471c4175990e1bbc0ba8091193a15442ab855509620a3c03a844b083e48148a88e4521fa37646f982cf0cba11bc3f287e910ae1f0c3e8875d07ee02640b98b0ca2a30b9c83f441f8896321c3778175012232742a885570aaa12c4147807525023914897915102e602648ce841ea2a31a4c34d85d322a2469a940c44b20fe0b0417482e31bb236c40f5921f07e20ec41db91c31c69487e3e687d510ce20643f0879908de08e432b85ab0c9548360b881a322de35748b4c355075d321e64e81750dde02442a88c870dea1bc490f8e48a0ff112c32886550cae41ae2d5907e990f3274147817500ea02448c08e4508b241ac8b491990fa2215c3ab8099034647646438d5ca3b3441471c519988b21bbc0488555096246641d883b7238646ec1fb51c38dde10a28b4c2c122d1466622c92d2a0d70a3c64e91811c8a11643778175012215442ab8555096201d4835841f233216ec8e18db1059e441404c81a31aa1466664e81750dde02442aa84b10aa2155c14791811c8a41ac20f84590d261a6c2e980752332469a8e1c6ef237616ec2148da50052489a8d3c459234e41fe1fb907f08dd107e22c86ef0ea61d5c43388570fc21f4423483f107ee10ac1d8841f237541ae1478c9d2302391422c86930d36174c3778175012215442ab8555096201d41db83f10f9a1f4443388570fc21d5c2378469081641ac8ccc17301320b0416991c2a0d7195c584862d229d327604880ad051e476404880ad051e32741d58e38993b0a3c0ba84611c8a117437886f3193a41ac33a919921fa38d46f9860b0cba0e04582519d8eae215c3e8875310ce1f8437783b722f60fc42dd84b11b52152c32e92b4a0d70a3c0ba845d2332467471a906b1c3946768ce9199051e05d42308e45193a1bc4379860b1612483457e862d25862c12906c69b0d2617cc2e4519d870232728ccc28f02ea327422e80ad01224664940817508c21a4c34d85d3051e391405680910c162bf42dd919ca3330a3c0ba84611c8a3274167845d088e02b403a809102e602643ab88570fa21e548e181eb0b7645ec11f91631c6932760ba8461051e32748cc920521fa37628ccc17508c21bc43798c9d0cea0a3c722845d088e02b40b8869b0d26174c6508297053a35ec0b9914f22a316ec5868da8a29f469c57f4d7ba25e01d46bd914f1bf544be16482d31b51328602f8dd31b4a16ec8cc4c9d851e3274902912f1bb13276147817508c2391422e8447015a01d4048869b0d26174c9069281159e32745798dd91b4a441416992cf22a2467a64ec28f1966328488281a31939) (ReplayFast.packedGroup 6 0x2641db87530eaa107c969886710d216ac26184b70fc21f6c32684170cae19e42be846f0baa1844295883910de180442c86d7183138be22f80a1015a0e8403a928901321d4c20f88670b561f84326865708de11ac8aa842b1c6a37cc217842d22c232cc9288e2e9bc7117c1d080751ba63764602c2c701324b4c1f6c4b71bc50e8604883ed07421dc472b8771088e114422b86ef1cf639ac84485508ee3111c377844b08924b842a890891ca50e861f682d901220e843b881ad23b24832571c6ef070a1c14576477187420fb45718770913b118473d477187420fb4902817500ea38e48cc8de087430fb416c805d01223a2c1d081ad0ee2483231ec4d90aa90e868fd8e8b07da01d41d0863d01321d4c43387a70fc222746028e33240a05d404886ef1cbe154473390891bba0e145748c098c16394a602d27b1cbd227603a83ed074218f404c875310ce1f8444e8c091c65227674583ed05b2017404891e30aba1dc46b043a19d160fb4902817500ea02443778c0521fe072c04c875510d21f6c1d08dd91c8a38f48de8551211238d21d0c75710ae1f443aa88690fb61de41f6920502ea01d404886ef113a15542a884b121120fc49418011074122760ba80751d22379444e91bd1cdd43fe1f682d9240a1944336915121fe38f28a8c0910dde15542a884b10aae454287fc05f0dde379495390ff1cdd301674583ed240a05d403a86ef180a072c04c875510d21f6c6048dd91c8a46f493e8e3498133a2c1f682d900ba02443b887591086205c29183ed240a05d437791e50e0a2bb429b83850aba354a602ce8b07da0b64902805d02ea01d404886510cae302460287711ab930162918c05222d30261f682d91d1619542d586510cda195c902805d01221dc403a805f0dde49d4604809921fe107a93ad27924c13a2e74591fb87da024416c83aaa37b0edc95451b58dde2bb4572852b15b93a2e8da8e8b237306b47194e8ba36a38cc1f692051d16072c03a8099236a05d437791b9237a37741c28ae90c16397c22e8e52a37b1bbc8de51b587da46d40d69274a36b0fb49028e8b039605d403a8099236a1d5443487db254638f4722845d1c6a0edc8fd52a387da481474581cb00ea02643aa88690ef21d4c433873b236a05d49518385256305f40018064a54748146f2845d25071d5c42b87d10ea6219c3f0920525064b446ef51b59d160fb48da927584ae384a8dac07501321d54434877902ea437c95883ec9d170fb4902817500ea11848c18e8b1c6637748ccc385059a02643aa88690ef205ea8c1c1ad035e38f2745c075230602647459199059a384a8ccc3ed240a3a2c6eb4c058dea1bc40e6855d0ae230128c1ce8b08be11841f682d9240a1d4c20f88670b561f84326865708de389c22f8dd71c2645560ba86ef25a60e142958aec9d17095c1f64c099aba0b346a94c058dde2b946048c05050e0e546ec441f8eae215c3e8875510d21de48bd83f3083e38d21f6c09122060fb2723d155013114ee16590e487db0fb429d8e3891a339146d886ef0d361a4c2dd85d311a2302c5738c0f015e189c16b8c0d1bb20bf414289d294d339141db8a688a770fb429d84472302370e72b84591d0114ee29d83ed1b8606b403a9181117202643ab88570fa2391c8cc8e569cff05340e84e478dde02442aa84b11ad2399a6e1c1750dde1a6c349846124c6395c6df85d30b762d2a29dc3ed1b7e06b403a853b230222e404c817501221bbc34d86930ba64b7c8dc85bb11a2302c5738c0f070a1c143138de525ba303229dce4711723a2c0d6807501321d64421881702ea1a6c34985d31cfe371c6e78dc30a7539fe0d6807501321d5c42b8795015a05d43778e7f0b762b9c607838507261c146f29183047d39fe0d6807501321d54434877902ea46d2723c0ad035a0fb403a845f1cd636fc72b83b705a202643ab88570fa20fcc3ebc5ab0b6619343368e7e87db391c3eb8db107da05d404886ef24ea15542a891810962155c7228e330dde1a6c3498d690b76174c3e68c0f1816219c31387e108dd49d60ba807508c211747198e451c6a16ec1db917b23f649363e7922390d21f6a3ebc7d71c8f111c225844f2302399a3ebc3ed0fae460445c8e46a2fb0b5c0574e478dde02442aa84b1230201d40d680990eae215c3e88d690eaa21a43ed875310ce1f8439d85510aae399c234842b1c8e10947294e4782ea01d4951842f255232d45798ddc8faf06b41f6817500ea118422e88b901321d4c3aa875710ce21a442b87e10fb61f443eb8db71b76373c1db927522f91f5e03a81ad01321d5443487db0f3e1d4c433873b0d26118434d85d308ba029c0ba8e471ca61f5c95184129c8f01d40d680990eae215c3e8875510d21de43a988670e7605d404886ef1c8e0e140be8ae7017e004400180c50b760fc4031924d1a49391e03a81ad0132488c94143ed87da391c71952e1889a397a723ce4707da05d4048918125bf1bbc34d86931cbe399c2e98705181e2bb460988d50c4a0e1460b8ddd25bb0b5c96b52db81321d4c433873b00ca001495652d7852e4a7618280ae9c8f0fb47238e32a3f74aa42098dd9085e2bcc6594e4787da05d47238e8aa37b1c148de51b98eaa21a43bc81ad02ea01d48dad28321bf0e140bd453b8e0a14ea745c0ad02ea1bbc34d86931cbe399c2e9870515da))))) (q (q (q (ReplayFast.packedGroup 6 0xb4403c844705ba031c04c875710ae1f4438c8d3f113a1f5c87591431a31321e06380910dde34ec5748ddc9817031c04886ef1a562ba46d24aeb818e02443778d3d1bbe2ba68bc81828e33031c476840b06fd0e860d881b51a3e43ac6a1437f80f20bd404c85ab0ea61934433865725490bd603c919f22f505d66d88e450dde1a6c34985d31c6616ec60540c78742031c17a8c87018f05d43778aeb15d20dfc38c80c71bc6391238ccaeb018e38e472b83a106fe111c8d380c708a2115c73587191cf52bae5758dc29c9f0dac1ae4dc386fe031c6e14de388b2395a6bdd1711c1d2bae1bf92cd0fb74a7c95e437f87420dfc17a8c8706fd105e258855486ff031c5758075082e0e841bf92050e5a02643aa88690ef21f6c71c817500ea437a3edd2051bc11c9e3938dce86ff031c57587db06fd305e04c875310ce1e9c95681e505320a741774aeb835a38e23edc7db018e05d43778e3915d30e1455b47db882e031c6df8de11c720b441718297035a0a743ed4417874237fc063c3a10de21bcc063844708964b5420b86790c0a105a531c3850672298a20bc44b089e399c223864b0d361a4c064c5f30b9d031e1d080c705ea03221bfc8b900ea02643a988670e76019403a80990eaa21a43bc8175000605e2064c0c906fe105c719920507421bc437980c70cea0dfc0ba86ef1cce377432e838515d5105e06483a10de21bcc063867506fe05d420b47db80ea436a300c6ef0cba1c1460b44178d361a4c73385d321fd03261d0837f1bed031e643837f074205d403a8417018e48148d3872d08c2460c7198ddd01320e143aa88690ef21e7c0be800f2215031e1bf91b906fe38cc1bf84170c460e840ba80750dde1bc437982c701321d5443487790fb619e42ea8601070a2ba4576817d001e03240638d7b15ce15f435d85bd106721444194d7ba32a36da300c07506fe105c16380990eae215c3ca860124ee35ea3edc07506fe105c16380990eaa21a43bc875310ce1cec745837f082e180432882e31af5180603a80ad08c2460c6db8e3305a202643a9875710ce215c3d387950c0216ac602864c8c0336dc8bf9184882f0e846fb437f874205d4377869b0d261bc437984170cea180487e837f0ba643fc7278da90b7646bc605460187421bc437984170cea18040ba80910dde3a3c9028de30fb606b48c18e450aaa154432e90ff0962155c83547db882e3a3c90281cb02ea0e8437886f30cea378c30080750dde02643a9875510ce21a43f087db211239146ec865d237a11ac9608e34a113105c7479205039601d404c875510d21de43a988670fc21cec0ba83a10de21bcc33a8de30c0202448448e8b870a3a2a844c6ef1bd6197460b846f0e0a155c2a88de49d1f0e8437886f3082e19d4300817500ea1a6c34988b90ba63a3c04c81ad1c8a43fc6f94e8f8d261a6c2e988b90de21bcc33a80910dde1d4c3ab886710ae1cec3e887951ad212c42aa8e8f21fe344402d9088a1ff19747275089896202446e78d1100ca01a40028139046e0cdc09a4e8f8d261a6c2e986ef1be636a47078e07083f1c142dd8c0e882f18041d086f10de6105c174920a882f0e8430091a701221bbc20b81ad230615542a884b10aae4a0220bc601074201d40488417251202643a987550eae219c43488570e761de43e887951d160e146d892db21ca019403485ab066e001c09c865507e202942588111026a343a20bc3a1082e107c94982c51b61107e20b860100ea02646bd929f05c645ac20f4d7b80ea02643a988670f4e369496d85ab0c96301632b82f6882f0e846f98dd3253e0b8c93784171c0d18061d081750dde1bc43798601240a301487e86751bc635ec0d691831c8a376422e865d1c6a182c6084d7b82ea0e843009205180a43f40e5807501321d4c3aa875710ce21a442b873b0ef21f446bd83811d1705d403a92b09bc71bbc91d8e0f15d22bb43138aea9af71bc437986750dde37646e98deb0cba305c60887050c6a37948bd845d1bbd301630080ad01221184602918322d24532602c0ad01220eac6024ca19c0e13146844c0588be118405683a102ea01d4602928901321d4c3aa841f10ce21a42d587e10ef2193432b846f1942437c71e4ca18ab2455471d4c0588be11843009205074201d46ec8de5180a374a300c3a102ea1a6c34986f10de6180433a85d31af632840d68e451c9e19746f18df29c9f1bbc60b8c110c6a30326f1cda91bc616ec3954ca18742180417a83a10c0235ec650828300ea0264349869b0ba61bc437986751d16393c6e38db11b9e11741c2919d2376453a745c283074235ec0ba8e4f1b622b8c6e74e4f80ea02643aa88690ef21d4c433873b02ea05c496d80650b76000c722925302f935ee45c912f06fd328637983a1015a05c43008ca1052e0a6c0fa82bf053a00a403a80990ea61d5c43388570e761f843e88e8b1c9e118c6bd918d1ce9393e3778427085610dc235865d1c9d3286349869b0ba61bc43798675194237aa745cda924b2383c0f391a08c0302b404884610c020eac8c14601815a02441d586009c5f16ac8fe4de3812202b41d7833722ea36a2300c461015a01d43008dc71c7a0b4496d85ab0b6619343028e8e8c03117c05683a100ea38bc6f1829b03ea105c6d88df31b160b1491044178c460e840ba80750dde1bc43799293248e) (q (ReplayFast.packedGroup 6 0x1bbc04882eb0aaa12c41bf88b90d261a7431f90eb09b118fe8a580c71a9234ac69e8c870b760edc15783f91a521f540f388190f3208e2175c69306fe1a6c2e988b90746031c04886ef07420bac2148027076243546a48d43238e116438283f311ba467a175c69306fe1a6c2e988b90746031c47680910d3e1a748a5863f1d1643ac691836509ba0b5c38c807705d6182c8dd8e6f1a2a1c143b742eb8dde02440c180bf21d6031c1d08d251a220baa31fc37f2296031c1d088b9074623b404886ef0d3e1a4c84490eb0306348c1b280bf019a0b5c38c863f00ee02643ab88570fa21db46b48cc1098a451a844d14b018e35246958d3d0b760bd2691c6f50dde4222643c0c725550e8e1d18c87015a029c1bf8e8b21d61bbc0488183004a348c34d8693223d434e03b871e9d17031c69f4c87874639346438e569c9b02b406388ed01221bbc931845d1a7e39ac0c1860b004a0a6c6f04c878d260dfc34d85d30746031c34e8e811a7e36fc73d85bb21d61c1468c84dd0edf13145fc47198d261a6c2e98de50ee21dba1d1c0ad014e0dfc04886ef0d361a4c38c8c87181e43ac0c180250745321e0638719190e0e841bf88b91d15321e05680c711da393422e8c09190d3a2e22380ad01221bbc60790eb0306009405f80cd053637746db8d1319c601dc72dc339027a454a68fc447018e23b4575807701321d5c42b876d1982182c6dd8d1508c63392660cd2519ea118c6e74aeb888e02b402f8aeb1b4a341403c83390132455c8924c0f818e34ea5eec447015a0bd45758bd79a2a339456ec0770faf00c409e91388e331a4c1bf871921d60e5405386ef0122060c012869b015a0e8e88f8d22872b02b437780910306009414d80cd017e43ac06388ed0d3e1a4c1b2839508ba0e8c393c1b11a4a3454390c60b1a090e8e9438447018e23b41d1877100ee02643ab88570eda1c9c2dd8d2519ea118e19c8e5a87471a4c34d85d3088e02b417a8e751b762bac68a8ce503d601dc1d14395a1d61a7c34983650d36174c05686ef0122060c012829b250e033405f8027088e031c476869d0742118c26e8427085618fc1ca872100ee02643a988670e8e1f8423584690aae15748da828501061f5c312889d9aee061c66047d78dde303c2958bd68c7f031c1d086930d36174c9438e911bca371c68f8ced00ee16ec0f583a3867204f431f8aa8872b4a1c06388ed072a1dc403b80990ea61d5c43388570fc21f4423483a30a4a3494175c2eb1b9d1dc66f585bb1b490e56349869b0ba64a1c3b7807707291dbe6f58da51a0a1c1419c8aa88e33031c4768d490e32481469691df08ba350c382837b25651c660638d4905aa111c47686ef0d361a4c2e98d2b0b761dbc8ef845d1a861c648e9476f818e2bcc8d28c9a8e33031c6a48d2b0b761a4c34d85d305aa111c1d084631a861c1446e839581321d4c3ab886710ae1f843e890d286ff031c04886f50dde0b741bf8d370306007c0668771018e2f8c69b86ef0122060c0668cdd027a47ac223845f08c238d471e8e33076e3a2a1bfc37f05ba19448c08091060e39221bfc719018e024437786930d3a111c22f846107421f5c1bf8d3f113a39ac875818300f2346426e80bf098a2f7456e83950edd1f5e06384610742111c16e8c8700ee0b3404c875310ce1cec897437f818e11841d0845f088e1c6416e80910dde1a4c34e837f15d634f47378077059a43ac0c18d1509ba02fc2628bdd15ba1dbe1c9871e86ff1f5c90280c708c20e8422380a705ba0244377837f21d6060c01280bf019a348c2d5917b05ea1f4c16688431bca3414669876f1d1f131495d4d238d3e1a4c126825706bd0dfe3eb9205018e11841d0844701420b7469682cd06fe0bd4215842d085e16ac69c8c9b0c9a013c181808e8faf031c23083a108be111c16e80910dde348c6dd8aeb1a7a39bc16880770fad348e06384610742111c16e80910dde3a3c8758183004a0a6c69182cd21fb0b446d24d23876e01e416e82f5013216ac3ab864d10ae19b43e88d2307e13a3e06384610742111c16e8d2b05a20bd42d585b30c9a19b46a3471985ba031c04886f50dde1c6469b8183003e03343b880c717c634dc37780910306033466e813d23d623b4223845f08c238d471e8e8f1c651c6616e80c701221bd437790fd0e3234fc844c183003e03343b8d089015d1c6687e80c701221bd437787190ee234ec0c18e49019a42223b8d0fd23011c6616e90fd0ca2195c32a85ab0ee20b3403b80c70dde112c8c091510742026438c87530eae219c42b87e10fa24b1c23592c11cdd43f606384610742117c2238771059a01dc16e80910dde02643a9875710ce215c39d876d225e43f469f889d21d6060c68c80bf019a453626292bb19d144be06380910dde34ec87581831a260334671910b80624afa87ec0c701221bbc38c8d3d1cde43ac0c18d15017e033426292bb19c941ae06384610742117c22380910dde1c6469e8e6f1b761f5e87581831a2a02fc19c86308ee30b7406380910dea1bbc3eb92051bc234b43b88183019a41ac7249089816a02ec0cf506b818e34b48758d050dde02440c180cd19a604f401888ed08be11845758de5190e3a3e2088e8b898a378e0318dc387e2302e886873a95d3031c04886ef1a6e2ba46ec47d7a3020b74063845f08c2302c6438aeb0742) (ReplayFast.packedGroup 6 0x9c05f80cd0852109c223845d08561374393872b113a026403b80731a0a37946548187119122763a9875710ce215c3f0876d0fae34648a68e7a8faf1974235472b9bd6349456e8cf48e4f031c4768e071a12328466b8dd31c1e1c146bf8031027a01dc142923913a20234656463d818e02443778cf7228a352422c80990ea61d5c3ad886710ae20643f087d1108a18f48e183b107e212c426285551a85190e063809121d645146a4845901321d4c3ab875b10ce215c40c873b0fc21f44422863d2386009c1d883bd1a7200d495b463d818e352422c8d310de21bcc22e8d3f0cea350c3218600872b117c8d3433b8dde0bd40638091067602541d0845d0aaa470c60284b107620ef48758d391a7600d46e1806486770bac94986ef018e024419d8d3b1b6e43ac0c180cd18110cee17582f525260cec37780910d3e1a4c34e863d21d6060c1b2802708520e5422e8d191b7e3a0473d84dd06721c142628a968c7b4a4c19d80c71a9234ac8e3845925b61cac231c00b04710cee063809108be4a7c8e18027077a435469c8d3b228a00d4032873b10ce1d4c04c844b1a7d0bd606388ed05ea118c9028c8721d61c9c17a8463240a321c37780910306033417590eb250e0cec31e8d1519ca377c018813d00ee435c04c844725aa39aa31ec2f508c6481464386ef0122060c06690eb250e01e431e87d7013118f606388ed240a1c843a988670e7618f4305910b19a518f63a988670e76442c67a44638676303c87584630362344a231c2f5067622e460786ef0122060c06690eb198a0bd445c82eb0676303c31e84630faf115438cc4491d01118e8f880790dde02440c180cd017e43ac04c875710ae1db4231807911b9118e6848cd708c636a231ec6ef0122060c06680bf21d6396c660433b85ea031c476833b240a321c8758727190e1bbc0488183019a43ac943914b0e3218f45eb8dde8c7b1bbc04890eb0d261a7431e928700f202643a988670f021cec06388ed21d61c843778091030603347268aeb25b2182c86181cf11391c6664386ef0122060c06680bf21d6452c06388ed0e3201e404c875710ae1db439087d70c16344495d8cf48faf334c7478de48e431c8469247199bbe34546728e6f00ee04f4262828e874737ec6e9860b1c1d0cee17a82eb018e22e41d190eb06760e8460283951c990cee17582f511720e8c37780910306033405f80250d2643ac34e8ce30c7a0bd445c82eb074643ac37780910306009405f80cd19c6452c46580990eae215c3b6833b05ea0bac45c83a321d6232c3778091030602fc34f869306ca452c38c87d723e2237614e90da91971a7434984dd0d36174c03c8e751a2a39bc8dd84c511951f5e6fd925d1a12328403c871e8e330e8c87586ef0122060c01280bf019a338c8a587d70e32237403b91c899c702b414d8d1e87471a4c34d85d32296031c37886f31a9234c469e8d2b0b760e8c33a8d3f229e19741cb8c40874716ec03c919685eb0bac17a91a707453346302867887470bac17a83a3181e43ac04886ef030603349498db7180a30266898c0919c50e8e17a82eb234e0bd41d190eb180a0bac377809103060334949918b05c61f5c662cdbb1a2a3394604c339027a4592602c0c701221bbc349869d0c7a0e823ebc3b708a201e494986ef0122060c06680bf21d602643a987550eae219c43488570e761c743b687950fae301419dcd0319a20cec95d4c058dde02440c180cd017e43ac0f58015006233145eec33921c91f5e3778091030603348758aea87470bd417580c71a7a469c1db845105d6031c69882c71a56462c1718d2d03d60e8c37780910aa2155c2aa84b1018e0fc490f8d3e8747031c695918b05c634b40f5845100f20b1c1d08099255a1d4c2d588670c961e9c60242f585d6031c04886ef015a111c23083a105ea43ac0c18025019a0a6c39683a31ca6344c67180790fad0e8e17580ad0dde024417a8183004a0a6c39680cd21d6031c23083a1014e0e8c60485ab17b91cb6944872d1ba52f765ee8de11cd601dc6b84c098d3e1a4c37886f30c9a093433c825f06bd2bae669910b1a090e8e05686ef01220bac17a8183004a0a6c06680bf21d6031c23083a1088e4a4c575807701321d4c433873b074634648858ce887470bac94980c708c20e8405686ef01220bd40c18025053643ac05f80cd15d601dc34f869306ca41ac8f042f5818e11841d08447015a34c469e8d3f1a8634ec163807905ea02642d587530c9a219c32b87e108de0dfe2ac8d4085d7031c47680910dde0dfc1758d3717c639140c191eb004e033466e813d074601dc167860b1c6a10a4223845d1c7a06cc89c43a385d62ba416b8dd885d70dfc04886f50dde1bcc1d182eb240a0b646918c87084a10a470c8e4885d70e8c06380910dde0bac60484291a76009c0c14c0985d60dfc45c83a3018e23b404886ef181e43ac0c18d23017e033416b8cc1181243ac6ef8d050362396a660cd251bd6373c0d8833921f6330272dc6ef0122060c06680bf21d6031c476807908aa182c6d28cd31cb6341246ec0c707421bbc0488183019a02fc8758deb1d22330403b927122b91dbe3ac80988c7f0c0405742eb86fe22e41d180c701221bbc1758555096218fc2148029004e0ec486a8d491a56471c22c83f90faa20643cc9227018e45fc696463f8746))) (q (ReplayFast.packedGroup 6 0x399a464c4fd1d22236c2334771a2961dc2393c6930c56452c0ba82d7053600940108297053a2bcc15786f50d3e1dc4391c26f06ba04bc0a9819c883f1a4c34d85d301221bbc6328c9318f641e420f8c8a8c5705d416b829b15e6024437a869f0d261bcc34e84410e4611843158d431a7634dc69e8c591a5634fc64d88c9085e0d9467b84dd06721314540462b82ea1c8c23086f30dea2bcc22082d705360a0c04886ef0d261a743158c751c6a38e464e8e3d1c66232421784fd1a1e13742628b7e8e470b5c14d802125ae1942315c0750e4e05d416b8297053a0a6c57982af24224af43b888c90c5636ec68a8e531cde0b4419c80c50c6118ae90886930d3e0d9403a8af305ae0a6c0f28297053a0abc39180c5251a39ec72f8d9b197a02061db8039085e020400a862b0e951c8e37986f508821bbc3918d19193210bc5638b8707262a0a3b8c0910ee231fa464c02500421a7c349869d04de0d7426981368ee302446328c8318c231341688039085e072e8d5808082eb1a6c34981cb0e4e4aac0d68e351b623764722860b0ba638cc0ba85bb02e62bf2393c7271a6e48441d04727a422460a321d1e109fa1c8c19c8dc6839702440e5833b8c8631d20e5c69306761a6c2e9872725561a7c0e58365070a1dc46dd8d151cea46ec19c8a648ee31c9c19d92ab0d3e1a4c0e58365070a1cac3b886930d36174c3e68e031b9d1f3619c8d131a4a1c8484147718d261a6c2e98a6714ca182c6e78e670b6609cc74a472b8122319462a92af19251c9e19d92ab0d3e1a4c0e583651bb2369468283390c7b1a6c3498ddd0ba61dc4233c37d14c90cee34f869303960d9419d8d371a5a34ac67b83390d261a749088d3b09ba350c262837b14c10cee0e5833b0d3e1a4c1b2921108ce18f4321c26f1c2518f634e8693242213741c291e10e4618f46dd8e531cde0ce42628a608c7b1a7434984dd0e4613f46e38e5f0672298425d8e8488cf1a7c349836501221bbc6328c5518ea41e4531433b8d3e1a4c1b28dd91bbe369468283391a0a1bbc349869d2422377426e8de5098a13f454841cba28a0cec0e592ab0e4e18f405c805b0dea1a2c34f869b0d261bc4379869d0ba6190c0ab872b0962078c2ab919104ca09bc13985a307fa0d74337812f004e02fc06584a907d610ac23383851c6a36c472287cd1c71119e8a5879d02ee1dec3bc885710d21f443f18d6908ce398c32c8e668c8718f405c86f50dde1bc43218e351c66234427e88171c79190e349869b0ba602e402d83850c8636ec7298e750b76453c44ec2ff015d190e37a86ef0de2190c40bc5750aa1190e1c286430c162c24382912c8c871a4c34d85d31cce3a4427e82730c851f3672088db0c16196461c47278676072c22382eb228a1c9c6dd8e5323ce39d2393c1cb228a0cec31e844705d61c9c6d88a691c651e763ce8e568e4f0e1422387271b221da6434875501311c9e223805b0d3e1a4c04c875510d21de40bb80bf018633d40a98727025d190e377838515c62b9c6e785b31d2918f6048869b0d26319463a8c7f19260e1430585d3210631ea0e5c05b05ba072c05d80af03960244349869d08c218f43218c588c7b11840e580910d261a743b4863d0c86322a3b4c0910d261a7463f864389a61caa31ec447039602ec19d914509fa18f443487cf1026190c0ab872b096214d42ab81e28ecb173c326472b82ae016c34f8693026a1c9e137835c8c8713f4230844701221bd437786f118ea31ec1c283b715da190c2b58ae48c8714ac1f8463d88c202ec37a86f10c7a055c56f463d8ef213f404890df18e9072e0e5918087db02e405741cb85d6072a19dc09118d209bc6eb42eb85d60b341658db085d743f46ec41cb88c2111c8a280910132072c175833b072b31641378d348677111c04c875710ae1e542308091067631d46d88e3304e645fc2d98e4086770cdc04891e120f209bc70e82f589fa389a175c44701321d5c42b879505ba0bac8ea8d2a85d7111c04c875710ae1e54230869f0d260bac1ae90e51b6236ec9468dc685d7111c04c875710ae1e543aa88690ef2118404882eb070a0bd4137823718c90bd600781eb02fa36ec27e8dc685d702441378c7483971d644218817088e377c6968ddd1bc237946a984fd0aba0fb429a40c790861d92048c0c723d202441d580c7818e024437782eb05ea34dc6f98be321d6060c0128027017e033419d8e350852109c71980ad088e117c22e842b15d20a6c0e58e451c7a01dc0d9889d01310cee06382f517c634dc37780910306033466e813d05d647ac4768079067636c49028dd90e5a182c7228395227206cc71e846d88c2469a1cac4511c650cee03c80c705ea2f8c69b86ef0122060c0668cdd027a47ac8e7873d10d21d2419d81a51aba38e40c38cb3085e01fa19dc2eb05ea37cc0638be31a6e1bbc0488183019a337409e91cf0e76219c3b48753058a01e405f8099022e111c22984b10aaa38f217ac2eb018e024437782f506760174902872d072a11b404a83a108ba15548e18425180a12c41d8842b21d634c469d8d4907e234fc3e6907d0fad11b637780c701221a4c37886f30d3a18f47338df71a763774875818300ee009c2148427088e117421580991cae19d472f84dd0ea61974300870510ce30043f0852508d918f637780910d261a74321863d0306) (q (ReplayFast.packedGroup 6 0x74c2ad8e6c852339d437886f31bbe0e1455f8ac50c4e19d4560417b810205d40bd841f05160a4438d472786721c8e1be8a5e8e3735dc6a8869b0d26174c3918d6085234a4c0d680750dde0a4422a80990ea6219c3c087191306154238cc0ad11ba0a5a148c1ad00ea1bbc148855113061e1c42187590e320262148c0ad24c60a5c14e89ee851702040ba828b0e36373c1488dc68e371c6c148869b0d26174c72f87238b760df455e471ba52606b403a8e9124e213f404c872323c21d5c19b88570f2a09a411b81e71b450a2e04886ef192641e41458c8a883f1bc494981ad00ea1bd43778da91af6383c1488e07102e02b414d8df703ca468217ac6f322220a5a148c6ef0e350a2e3828b5282f71bc40408175252606b403a869b0d261bcc0bd82f50cea174c20f83850f3a190c3aa88690f3e0a2c0f58d911b9d0a2e1458291053e182c6d1826d1582197c74a441f9bd6378432e915885eb02446498c690c160e1455f417b874648ec55f4175810202440ba82e305ea05ec3938c7f072b09d470e42f582ea0b8c20f417b8de602040ba82e3052e0a6c0fa82bf02f602cc0109293035a01d43ed80af08c21c9c1ca872b04ea0bd4391472b85c60a5c14e809118ca305c7179160872b024463683951c0d1c9e34d86930de21bcc33c876482f705d41718297053a020494981ad00ea05ec6fd87db21b505ee040817505c605ec20fc0ab231505ee37982e3052e0a6c0fa82bf00420a7494981ad00ea02443ed817b08c202bc05890db18d905ee94981ad00ea436c0bd439589fa09d4391417b8dea1bbc3788d571c0e13f42b884671bfd05d60ba80ab0152462a0bac081252606b403a80910de605ec63f8dbb1bbe07ac1c28175072a107c2308771057209a470e441f870a4a4c0d680751cde107c43487550c5639aa31ec1631c3918ae2268098883f01d43bc8191083e33921cacddf1bf632dc151828b0f3e21a43aa80991cd6112c72941759bbe0e1437a86ef0de205d43778ab7158a1bd43788e6f0a4e15bc55c417b81021bcc1ca862b1b4a0e140bd863d08c21c9c3b882b904d236b2393cda91b4a36fc37a86f305761104652842f0546266231ecda5070a1cac6e3462b81020e5494981ad00ea1bcc0bd862b08c218f4393838503d61dc414e82b9051609a43d288190eb6190c7104771808602dc37a869b0d261bc4379808f087a0fec33c85cf0c9518f623086ef0aaa12c42a8855725261bd437982bb08821c9c1c2863d1bfe32ec151899f133a102c4cc463d835a01d4224877101321d5c42b863d19691dc622481ad00ea10bc92047698fc211a2393c4610dde15542589293035a01d46f0844901321d5c6ee88570c7b0edc92a462ba52606b4315863d070a1cac73d84490e4d1cae37a86930de21a7427e84d30ad646d2393c07501321d5443487790322107c676463d808602dc94981ad00ea1bcc6e98de51bc2114c27e80990e461d4c134886705721f8413a808f1bd210ac32f846a8c571bd437786f30576110431583850e4e18f46ff8e7b054613f44ce47278de60aec3778cad197a13f44ce8d9f04d21c8e34f869306ba478231ec6ef085e266456382a309fa381a315c6f305761bbc34f86931ba632a46f28de109fa10bc4de8ac7170e367c1c9826906ba2a0a0bdc081072a4a4c37a86ef0de205d40d680750c560e14391875510d21de431e8bd902f51c8e321925f1cf5190e22480988c7b016437a86930d3a06640658153225118ae37886f50ae21bbc6a98de51bc213f4233c55d168d0e5694981ad00ea02446328c8318d231b4224838503d602643aa88690ef21e7c14582a3189a0e540c88c51083f030c0bb4395870a1bd437786f1072a05d623088168103020405481a102ea34dc69e8d2b00f20b4493692ab1a920abc579829708aa34a464d829d0072072c2178d3e87eb10bc5c443958de21bd42b880910dde41e46458c8318ba1574572417582ea024419d41758d26020405591810d36174c34f81751b7639d48dd84670156460473a86f50372071c7378705220e0e1431e8dde82eb020405591810d261bd434f862b06ca107c0de86430c7a1a4c34d85d302ea0e5413983f51b6e36946e583850c1645b2321c6930d36174c04886f51926373c6928e6704e60ce474a85b314ca494c31ecaf30335107e34f86930c560d9404080ab2302107c13986428c571a4c04080ab23021a7c0e3841f04de0d7417a91e088cf0d9468a833914ed0fd619c87cd070a34121cac63d070a44720bac09118d20e143954081810202441ca408182ea0a0c0408c9d055e362c01c862b23ea38d403a88b905ae0a6c0f28e33076e0fd468780c5035600543b4871c87eb1a4c0488c7502ea0b5c14d802500422bcc37a869f0e4502060d680750c5605d434f869b0d26174c3938365010236ec68a8e7523760ce423340818de61bd45798441055e0b5c14b829d053601d40d687710d261a6c2e981e5050602041fa88c904de36b2464c6f30dea110419c8d191932344c2178acf0b760e4c5ca43f595e60a0c1fa88cb242a23246df43f58dde0fd454c48cb8b76395c65a88c9885e2a1c31a8a8887eb2a942058a84810301d46928e811bb60fd473380c50101190e32186930d36174c37788c91b9e36dc6e38dcb09fa16bc54c48c98d3a1a4c26e86ef11922a6454888db1a22) (ReplayFast.packedGroup 6 0x111c229855519150dfe0488c6918da1bcc0c58c4d05760a8c1bd89968677030409d811482eb02440ba825704b231c2175c02707d505d604090eb01221bbc34f869306ca05d40db8183004a489c175833b0dde06dc0c18025244e02ec0c3817111da43ac1bf829107421bd4379844107450dfe137837e87431bbc0c180bf003e05c447690eb0dea1bcc16e80af0882111c23083a1052e377c68a8e6f1ca601dc3184297852e4782148c2911a190e5e0488c7086ff478404886f50de6319463f8c550672102c2208a6a82eb024419d808102e243ac34f869306ca23b40ba826f072e2bcc37a86f308820dfa1bec37d23c10e5e04090eb0d3e1a4c1b2817504de0e5a22ac04508a90e8e1d18e1c88ab1bd46b643a3a3c21c842058a6b067236943058dce872f0204875869f0d260d941758e1d23c243ac0b888ed00f2103c6eb8d0d03620a446d690ed21c90dfe8f08e1d06fb102c686829114d50a5e2058a6a85230ce46d6417582e223b487580910dde319463f8c5d18aa0b4403c81a7067205cc64984550c1631a48f882af15e60b5c14d829d18c2313401280390396435420581c315361c14645417380f2024416e8c83089202643ab88570f2a05cc11f81e503d60a6c634417385ba02442d5864d0cda323c2d98c7a81030244040817318b2097469a4173810202440b98081240a1bc4379817506fa0e14148826104ba094c15c8e1d052e19e41bf83970de21bcc33c86930d3617247168e21161a453a1cbce0b0746383c6ff865916090dfe17391dc852f0e143778def1c4e13f44ce829f1b0d0a461be838502ea02049028091052e0dfc148825118e10a460488c6d0dde1bcc63082b905210e5602e81b9069e04ba1bfc09108da41e214bc09118da31fc37886f3192619d414b437d810248140488c6904ba375a0bac08104b205d2145c1b9015d05ee01483ea82eb024412b8c7082e731d412e8e1281031bc4379808102e634dc69e8d31252601e40ba817b1a7e11241458d490cea197469a8d491a56024462c869b0d2609a413a8d290b96351c0f385b118824ab41cb914e85171bbc69f8449037a34ac69b929308c215442aa8557096234ec1db907f07e20b8c90f81eb1a5905ee0ba81731a7a01e40408d3725260e846a1817b1a9234f403c8d3111da1bc437986751a7e1804315865d08161d4c43387e106fe422a0bdcd430f7e34dc1d08d2b252634c40488c590de21bcc69f862b0ea6219c3f08d3502c609a40bd8d290cf2351c0f3865f255a0e542d580a90c9905ee048827518b105d60b98d2b1a7a01e40408d37252634c44768d27034e05d40bd92ab1a92115404c875310ce1e9c86d82f7053a189489f829882f734dc0bd84511a7505ee0d3807901321d5c42b87d102f6069c86c417b88c21bbc32b86510c9602a42d58555051634ea0bac08102e634dc9498d351a62349c69e8079034e350c3df80990ea6219c3f08d431a4e024462c8d3d11da1bd437786f11a7e15c42ae8b470816422c32f82751a8d05ce04086f10de601d40ba8e351b6237cc0bd837d1c8a47d471c867502e618a470941739c8a36c434d86930ba638cc87f85bb02e6453a314c09118ea09a46c581e7058a4ab42d8920686fb36c46f9809118ea0df40de8e390c52362c1348e128c531bbc2308555096215442ab8449058a079c71983b7243e0fc21becdb100ea460c71e84531c2637cc0488c7504d2362c0f382c50de21bcc71c92ad0b560df417182750cf219321becdf31b16024463a8dd9053e458432f920682f705d40408e3502f60df4709809104ea31d21bece451be61a6c34986f10de619c42e591cd1c8105ee1be817a88cf0b8c32a437d88c237cc6ae81a30de236c416280750de638e422486430ea61d5c43388570fc21f441be84670152482a233ce390dde4ad42a8437d8892118437786570ca2192c05485ab0aaa38cc145c4b122ed05ee6ae8e3d09fa1bc437a86ef1c7215c4233417580ea020404881ad252605d40bd828b037a0df463f8dfb1cea39ac227865d01321d4c43387e10c7a0e5605b92b503c50df60ba80810de21bcc0bd828b0cea06f434f86930c520df41ca835d22622b045bd839314f50e56040817502f60a2c0de862906fa115437886f30cea4a4c0d680750d361a4c1ca82750b9627b48ac437d86fa37ba314d293035a01d47078e81089202643a988670fc238b40488c93016e058c13a81e31d2a155c20fc65f08dd0e560488c83013219746ba437d8de21bcc33a80910d361a4c6368da904ea172c70585b106fa453a14bc09118d2320c1c2860b24050a2e0ba808101220a2c63f8e751cde1c141ca8e751bf636ec34d86930de21bcc33885cb1ce6196c2d88c4085230a7c4ce417b82ea020494981ad00ea1a7c349817b01520a446dd8dfb1cea107c73781c706ca3454900833914be29fc1c2863b0c4e377c9509160852305ec054808102ea0a2c0e38291052e0a7434f869306ca478494981ad00ea18a4900840f21b518a634f869306ca36a492e872285231a7c3498365252647840d680752402103c39080990eb2210c3e082910c161c9c6d24291835a373c6f58339252905ee0408175252606b403a86ef02f637ec73a8d650522107c73787190aa2260c3c388430eb21eb404c862905ed1c662238718883f35940d6807524e202643a988670f02)))) (q (q (ReplayFast.packedGroup 6 0x275c11f48cba12e0052464c55b0972074490d811691730094117486f81e2084c015486b893203a2434c55f13a9219e0e4882490bf0cdc38f4857805e01f242ad093045d214e2ce827e909f1abc3548376909b0ba4329484587660fca421c1c51083032c097483f8af241c241cc1e30a36067241bd12b0fc920d601280d5066208ba418c73b00d11d3e01c81e9051a496c3a7807c905b0f041df86a6905706bc3ce482585d20eb23d0c2c300660a7c0f4828d0ffe1e82411c711210d206e3c8856090330d8c098481780fa1ffc3a5480fa1ee1d0c0324805827201a21b1c6d106b90d6e1ad869906c5200611e87a3a3120fca1cec7a324ce0e723ffc9f100c91fe603c8d708fe7069489d47e980ee48ca3efc44d24c11f7616382f68fb701e48de439f85a20e7a3ecc45322851f4603992388f9b069495c47cb834a48623e3c44b07e51f0e03992c48123024483c417780ea05da042c07301090a3603b828c82f301d40bc417d80ea05f203ec07300f9105603c8414882701e4209407f80e601fa041c07301050df6354837c872b05641ca47c190be214a3dfc85f0ff11eee42f87ba8f5b217c41547a590d61f7a3cfc8570ffd1e3642b878c8ec7215c3b1479d90ce4a6a3ccc86710811e5643387d88f232094411478f904a203a3c5c8250fe51e1e426883e8ef3213441a4777909a20b2392c86f0e491dc643788388edb21bc41847658f8620da3adc7c310351d663e188048eaf1f0c3f447558f861f2a3a9c81910891d2640c878e8e5b210c400472b90861e1a38ec8690e391ca643487c68e4f21a43c5468790aa1a1a392c84f0d0d005639280148e3b1c7400a4723818a438a390c6c721951c6e36490cc8e331c4485546ed8d521bb2375c6a92119168e35585a286671abc199424d80ba0932372c6a90dc912a635684a88a171bbc285450d8dde1432284c6ef0a1104be02d812e826b016c09a413780b604da099c05b026504c602d81308b431aac2d045a98d5616a22d2c6ab0b49169e35585a6895f1ab425744ab8d5a12aa253c6ad094d12b635684ac86631abc19843358d5e0cd2197c6af065d1b9e35486e68dd31aa4375468b8d521ba20b9c40902e5190e0aa924e8bd31b1c2f4463d80ba416a31dc091191518c60488c7e8c57024463d4629812231b2300c09118c911b60488c5488ab024462c4411812231d2207c05b0372056409740619a3a01821d1c1b900b6054486843a18abe476a0e7c785039d0e5e02d81b902ae04ba1bfc61f05710df636486e486770b1c17742f5a26a1e7a14bc1ad067248d2148c1bd0aa905ce040922f01020e9c04082db0d3e1a4c0b9918e82eb1f0c3ee417384de0cdc0b9808105b60eac0e480910dde41e45a6417382ea020416d83ab03924414873916f00f205cc1578af321d20a74137809118b241e46308c4d018a00e403e81790e8e072e433877682e7020488290e722de09bc0488c6518d20b2c3058173192505d604090e7012209bc62a408186fe020470e4099a1ca0a14893408181020dfc7094081813202040c2818700f205c434f869321d60dfc1af88ed02ea0e848f0840f08160a44902872d1a1a06c414b82531b3e361c66d8cb1007a072a14bc17506fe37ba148c08102e21a7c34990eb06fe0d7c4768099030e1bd4379829108820a5a04cc37f1c2602040ba837f072e01e40b8869f0d2643ac1af88ed23c2103c04c920504a61cb417a872d1bde06c489e90da85eb01e41d14099810205c434f869321d60dfc1af88ed02ea4784207839700f20a44949837d05ea09b420880a9034211546f7846d1ab6443c86d809914be1d5c142885719a61db419d446d81021bd4379818b0881115687591b71a111046875817111da0df422a86f50d161bbc34f869b0de6060c01280cd033e0cc4046822f07ba1682206c073055a00e403e437f810205d41bf809118fe09746dd82691b26079c71a929321d6345419c82370f22219c3d3869f0d260d946fd817111da297c1778285053a47c46ef437fa1d61a2c34f869306fe097413a826906ca10340b1818506661a2c34986f10dca0dda206c07902e20bd45f18db11aba37cc7208d8b034a0b140f3840d21aa02a405581c31c7a482495685ab0b621954722440d83ce0b1403c817111da02fc0668cdd007a10449568239081a18a2208c5b31c650bd6875869f0d260d9403c817111da4a4c8f0840f0822102c1d181b10c0202a417a8d51067243b493942f583624a4c87582f5031611b217ac2f50c56367c86d462b995a360c6e982a70072072a300d29307461bbc0c180bf019a18046a88d4d19920ce40f3803d046e18a600a87290f3118063778183019a06c494990eb08db11b404c90db0ea60a7443391f10f02073c09d8ccd053e334a236cda919ae360c92e81e720ca0cea1d1d0eb19f6342467f81a721b60a7414f91f11a090dfe03c817111da43ac048869f0d2631d46368c5507420b1c0d8837f23e2481414e836521b6103c8f043a180f206140c390eb012231b462a8c4d18a20b1c0d88037074201f43a488690eaa190c64143a181220a7415191f118d10dfe03c90eb0122315462e81b106fe3144060813b0742070c645845301321d4c3ab886710ae1e043b681d5022a045c19b852523c10e8604890eb18aa01e437781cf0f0a1e1c42b88430eda1d6408b80990962) (q (ReplayFast.packedGroup 6 0x13fa705c6b30dad381e380819b0332012c0474ddd8b023772701c6d109a537fe313883d8af620f43074dfb862e03d419944ff8a4e13fa3b8c57b104e1dc43074df78c4a15f43074df38c3e023415d4def87aa0f9401542eb80320baa6f5cf991f46182c7d64de984360ada6f2c21b06692b8e57180649bc33cf47cd83391fb5377e3fa84c89bbb17942d04ddb80e205b22d6c3930b591a1e3438dd98f16126a6ebc6150e05374e20590589b9f14842204dcb80e2371e2f984029b7f1b3426c4dbb8a2e32923a9c6450ea643c26dbc39320d136c62bd85929b531a8c1994da5881613fa6d1c6c52159367e23984e30939366e20586129b271c040cd4c1788a2305a398c73110e521961a0873710c936460178063246e1f0a345c6c90d151f063e088729b171bdc3788d8783fe08043534d8380ee0b0c8784d7f818a0a3a6bdc07908a61e726bbc2d1036a466a6bac1e7041503f607e83349ae302d4158808e9adb1aec3844d69817634a26b2c0bb1ac306f4057486d90da21626aec5dd0b32356e83786d89aaf016c26d4c598a36120462c4d538af6165a6a8c42f085a3baa6a6cc650c213526331873310c1351e2bc857d1541350e77981451db135063898d368cff02cc7784345889630241fb433d867a19fc1a24d378d9234da69fc02f085e01fa69ec4fd082534e61518d389a7701440854d3980fa484c9164d378c0e1b9269ac1ab018a05da435c03f10d51d8624c876100c534c606080c51db51d863b080e89a5b2a140314d2b8e3a1cf2694c1bb015d348e02a802a9a13161c36786a685eb0b0c17782f52459211e16181e9053e0a32406c4590b5e0fca3dfd15f05e50bde32e82f68f1f06fc06981368dbf1e3c43b880d0f0e189c307867b0e0d16d605a808e8b5b0a143138fd8898f1484046819e86e71a642da83731a460e1c51084c7070e1a641b986cb0d921b1c3588697143228444fc8a150a360e4c188871303ba15bc2548523141e42d42398a1b10e215f442844c78d9616d434c83731a460e1c1c48a210d921b1c35886890d260e9c50c8a1113f2261c2958393062247dc438887310ee1fb440487bf0f22342426387030c32187c30e8a1d141a211c50b44c78d9228443638a190d621a5c36f84a9141e11cc26f8851098e16b48154d098a3e148428a8a0f141a34245094d2785b60eba692c46120f5348e34c85b506e62b1450183751a460e2c4cb86cb14be0c343648ab50d8e2af435886890d261a5c2958d270e0e21c443988770fda20243df87911a4a34a438186df09522acc23984df10a2131c2d6900c9a53186430f861d15822ac455d88478bae211a693c635157d349628f85210a2a2acc5588ab71a1311cc26f849b20b210b42b0437386e60cc22dac6c90d62037c6848d25158a16d455a8ac101f618b45598d051a47348c55c4d059a2a14ac3f590630e0d16d66828d2514061c446928ac51a12037c36586c90d621a24349838b132e297c55a80fb0c320c34559870308e6145428d8ab71572149468a84df0fd6418c3fa87250e0e16d426348478c5a211a692cd051a49211e23288469a4b0e1c06f86cb0d9227e45108a11072603ec50787ef142a348e3898d1f8a3607742ba4d058d32341268cc5790b25345623984df0939344e2bc87248fdf11cc3f74d0f8af246fa684c6c70d3234246828d0e9a2314ac8fb85630f2221da687c38714311fbe26f91f7093a1fbc4394d0d8a3615ba684c6c7157934161b98d0381f20cc267fc21b065d33ee07c836f066133de28f84a899eb145c2534ced8d664322674c4890a153396313870899c7129c35085a099bb120c3de4cd78906129a669c4610ca520f62c887ad8f5a20f2666c08d057d332637286950b4533162888483095133063f688290b221a0424d4cbd88e61fb424d4cbb84520cca65bc6d109b932d61f084ae996702ec2b581bd1e5932c638a8702995b01c40b74ca98e2a15d2652c481095132861f385a6993b0f848474c9b8a3e129a64cc071080d324e39487e2991f216c36d4c8b820a12b2643c5850b0600aa641c4eb09360f242224c7f85fa4a7263dc1df03b202ba63ac107066531c607d84a898db07d414a4c6980f201dc62e4c6590ba20f2219c4650865202e918880b18c3217436d4c5d8af6184a62cc1070951315617091f288c71f548c990f708c6466a628c0b3015d20ce41985be989b472c3e74c17876e303e1f98c09981601923ecc4c50fb2426408e4c058a36067a5f1c03507e62f66605806297af034c1cb45478a8e12242844b898c3e110a2b9c0a1013e19422b6c5730df615b24dec07d137a07425c3c1a700c12dfe0d8833902292c36244850f0a7a1422582c16f025d2bce01d843101092bb603a82d1035a43e2575c1b903c52ba6574844d08ae40ca574d045089640d2573d24b07e12b9603b82cd24892b8e4c9823895bf12042534add83ce48f4567c993046d2b1e189832e953711343ce4a9980b607140574a91805e10c4544c063246e01fa542c74515071d5c2374a81838e04ba145c05b051529a6017806294cf0b3c8cd4a65870a06b40bb49838392260a531c4810f7929862af846893df0ecc1f849ed819604da4ded1cb0f05267e11c801307e52676230884c93330d5c1a986a693070ba4795474f854e1d3a476c43100fd2376073838b00f9236e2af81d091a3) (ReplayFast.packedGroup 6 0x17341278672a3eb13842758bdea3e715f431a860e8f1b1e3410551f1871626a28f5c45f015d479e12485cea3b70c0c8ed51e58f16128a8f1c6b71689162e1e2858aa3c316042f185a2a3bf0f2c5c651dd8d9a17228edc21f057147669128a1aa3ab1b342e9480781560eb2281c8070a05474e3598c60a39b009c00e810aa39311d404691c789d6320c36e51bf941e0e1c55951bd870e2ae28ddc387158546e61c38ab6a36f0c3419351b58d6643228d7c1dd0ad946b6245802aa193039486451a586060afa8d0c3dd08a9467e1e48454a33b075c05751998e2a15aa641c52110b61fb464151958d9a134a846c57d0d6a42328c8c78b105d080610081f50b45447e35a911f1bed463e2ed918da2fe217642e8872a317176c71051898d421a54269518787ba3772342c6850939461622f8650a307216c36c518190b61b728bfc6bb0c5a1c1a8bad175179145de36385c8a2eb18b45e051718c4e18d45e1516f8c4e18d4529516d891a1a9a8b5c48d025632da2b8c7150ae145a686384a293db27b40b651658152078a8afc625178d21b643686daa2bb1e2c4318e0aa2b3179c2d149a38c4e268a8abc78710ea1c2242ec85d222945561929070a2a718b46b65151836e02ba8a7c5f90b451ce62d98738a29b087c2d447ad8f5a164a8a5c6b320e1451e42d86d6a28b17cc2e6514380e2059a879c4e512754306302863a9adf43042ac855f1add43561718650a19b13ac26f8a3aa18335ac2ae8e82a06b13ac276890082ef0b1c0bb4b05838e2c12437c22110dd23260d488c895cb06b45724835819620d2463c5d9118d3f6e35d8fda9a0b1af468247d983661f62752c44f0fad38d605d8aea9c3b00e481a44ff8c4e13fa6b4c1af1c6934e63568e1c90bf116487947db85b635a233bc7150cf118ee30b86788c6311443ed462b88924332300c1c3218111b601b807e88ab14847524173837219da048c1c51a71008e2eb8d1880430084052829b003e028c86a914500b601642368455018a18ac01186ef014e10a4318845102e6017430082c5012218ec2aa84b10356020442f83aea27f1c4c3454e0f81f2383a89ec26f04ea19ca89dc5bb21fd44d63028400852b027c05082950052108a898c46105c602ba897c4650ac144b635b90c7225303946cf44d589aa380c1d15125894e1a5c3725123a59e00040068de2a23f319436d511d981e08ea888c6a30b9d443e0a38031170d27b609a89ed02dd442e22f910785c6193a87fcc0f224543f623081c90aa143ee1c388f295eb17742ed8af4a1f30f2c6a950ed8a2e12a2875c6c10d6e1af462150e9816a0ad418450e5978a0f2c5c947d1805e1f42871c55f08dd437e0f382d1046d4366241850aa1af1a9c41690d18b1200aa39cc6b30e721c1a866c3b5085a104a851c1fb2145430e0e082e12359430622e85070aa142b606991868c53146c38a86288c9b07cc126464b8c9602b432650ab858e197c92150a98e4e1e4a649c4310076112c1d98c9313de1f3c8c987290fca0f342768468992710c401d84e309ce0f3464984689c4f138c27384e91769231e35a85791c4e1b6245fc8c7117e139445e48c789d61384463508f8af21764846cf2b0db138e62dd8e38a1171a3c34484dc893711d424d5089a1821c1a841c793047141fe27c854c9b0748b492d8d82a0fb06cc83cc4c5022d35d615681e7058a41e43a5878d225635d411b831f066e0dda83cc2ad00f9365e0d28d96a0d701dc0f5871ca0cb1b441b2505b8a3e329282bc6a1095941162d982c508c60fe400680131c81410e02e90418d9a173a048c523014e028c02d80590046007c34e86930dde11b48e190d509ba131404888c48f970ce43e54d978282365c0315035855a02123b9c5350eb61dca819c1e7046d3f6e31685bc9f931adc36d4fc7859645fa7ddc86d22293cf639387a88c531864381417380b218a4053805d00b2008c8e181730c6107be6cb923c83db07bc0f687249e571c9442c4f1d8fa6464c84b919b0012045a78bc5810b453b5e350869509b13b4635790768ba30b4496545cd8ba21a542e64eb3801a0fe2756c6b30e0d3a9630f92c89d2b079c7204e91876e104a6bfc1ab1afd3a3e3c885629cbf028c04d813903c6397a607c013000a303a745c6150b413a162bc85909cbf016c02c8e5e989b313403f4e818c3a1c0a73dc0e5094539d602c8e738c0e10125f1c3b317c539be94b82f29cdb0e341b24e6b80b6016476b8eb309763b42733c6070dd1398e76481431d59397e72f8e631d4a016c02c813b1d59398e02d8e5f00b23ada72fce5f0282051c78b4e5f9e3a04f479749d7847e275c08e4e5b9cb63f1c7dd85af1f91396e72d90410b62410a72dc5b30b76415a40dc70b103621da43fc38710fd395e26490a90935394e2398d152152429a68ac0e51a2939363a087d32585390616292ac9c7b079c71cc2d304711ffe23487ff0fc934e617291688fd310dc3bfc3bd084105de1c282a30efe05dc001800f1a711dfe3bf877d24b61d343f4800500f938d627e817c9a730b0c69c4e3389160f14353467782a204c2339c6730df219da2a3c5130836151a717c45f078a108a716c05b015d389e42d88290b21388635a86d69c3b120470cc6d10d4d1a0e34183269c2715ec2c84e0f86d242fa27fc52709fe1a0433e860f21de1c1a27fc5270dbe))) (q (ReplayFast.packedGroup 6 0x2ada9c6c3131c31206640c835aa12b14542488181212a4e2e957850ca12b1454284850b0846060484a538982fe142a432c6b310ca42e2562c38915894e1e36793710d4d4e16562828516ed4e0e5828164a703120c284537f86c24df606b86a6a6f7311c1428b0ea6f3168c35185830b0a0ccc9bbc0f100554dd618a831700554dbe1ec936ea6e30c649b85373838e05b29b8c31b0055433e8678080a0cf1acc83350898d6642229b7c107160d4db628f84830a1a062c66243a1829a0e829b5cac3072629f29b4cff10abe3d8a9b3c52b17b54d96562838714412c1e6fd8333062a00aa580cb070c6a2c029b1d0090e0a3fc246cc1070669235646c88d50a4a233a9a3d34b268d4d86368848d06361a9a87ec51f20ba00ac07984a89963146c6585065a1fa15442a581c720c9431636890c49b9f02346e7535f81f20cd24adc6a506b9252e4a5895b0a5e25324aec95d0a4a25629aecab3072629b29adc1c706b54d660968cb6a63f1acc98f5357814202ac0f15355837a154a8cec1db23392e262908b88a6a71bec0cc45098a2a14229a8c4910a154d3e36c91150d6e2fe635a8bf89d5b27e41c98a0290bb2174756534ba69613849a584ef12394d0e297930a9bb70774093836b1bb5254e9a184e109de254a9a6c4e912894d2e59284e912354d265e7898109c62ffa9a3cb331686138c4955345871628724e0c9c109c213bc47349c1938213a44725343974e13a44a1443f99ba10fa9a0c26b0809273e4e289cf09c623ba99fc4d91502134a99ec60507f94cee53c892702222cfa99cc6052019300635986b718012ab635986b915594cde3c781988f7b17642ee8a52887f146c1ed87bd095e121421f86f9088a10f40c890910ad910fe28d85750ad60644848843ea65f0a0c9975335855a1f42999c7152663146c2ba532f8812184a996c42d0ffd4cae2bd860e8e171af43854b8588162e12994caa90dad4c9e0888f44a64b4c141974e0b8c4e352470553238be60ff2990c6bd0ff61c1a98fc6bd0d7e2a5298ec60720a9432e363871321954c6e3898574a63302842aa42a58bae1894152531792be13a45ef531389ca4c4a98ac4f1127d4c4e278894ea623041c82d52ab8d9a1a9c868c58721a139b62c492aa8e171fd4831847b0a5e1324385810d1cd94c3e1e4927ca61b13a44b347fb8ff61322985c5dd10ba4a1a97ec62725f94c263f691fc90db1acc43651d3a3ee474c4394ddf9bbe2162405c4e510154c1e1e49270a60b084c110802aa6071b3c12493018b0e173a954c6d1255147961e591e521f14bfe90b8468a5fb177415247ad879643e48c8849a854b1eb44248829107636c415292daa5eb4bd436e4d838586360a97dc65d05924582647c6b9191d4be61838672a5ef1b5c97ad06f1b614bce27784e112994ba641487ed1b624ba424e52f184d20cca977c8710fda367a976d241142922e602888b8a5d7137c8ef52e981be4b9e1028332a5cb1b2438c47ad8af6198c15082ab0f5a4b6a971c3711ccd4b861ba8e66a5bf4b6450e52dd8d7a1afc4fe494b8a4e14ac4a54b378a4e2cda8abd15725b715ec30852d9871626da96bc15502b2066296ac3db24e14b4e00d80250215481e9038a16a5a319e41328400a59f06640cd804b8096042a360c6c108e61a1a833d0670db54b362048df690171adc40552c988c21532963c0d702654b162ff92bea587037c19951fd90e247f2960c45d08494afe11185a4a57b189c93d52bb87521f3a116c103045a0cca8fec6bd0a5647f295cd2a5256f013c0ce50a788f6149485352b586da1ba2959c40b1bed4ac631386bf0e0d4abe22e8422a4eb05c493a52ab8486173a954c36b21894a9e36785cea3c318548f050c78d72431c24d52a583320674059808ea54708942d44d4d9a9a1b62950c6b50afa3cac8c551f1a3e2283a829c6bf0e113de68268f790aba414a729c52b1ca52aa635986b90d6a2aa294fc57d0c4a184294ec5cf0b92091c32844fb89f6423247cd29d11f213a451b529d89e2139447b50258a3e12ba7b9c8ef09ce273a7b7cf6f204a157c7b94f6f8ab615647b7529b9ee2408c2ae9028a52b29ec53c8df714ed4a4e35c86b714dd4a360cc819d0166078a944c3bd08454a1e3138eaca507120464d5281881613fa892c5fb224949c628f9270966f14ac59b527d88e2129a93dcd49222949e631685db0cc1461e30d9186a4ef17c437346eb8be21baa93ac1cd033149ce1de842689bb04bc26e527181f612ba8ccc517233149be12c85cca4db1b3c2c486a6a4cf14bc2938be6a4c70e2c4d952618c46173412c86729043208436d525fa0de1b5a92ec585042a168a92cc45f0ce543be31a91f321de35b292bc6730b9a096420252559ab6384a6ecd1f321de4912417cdd9105d494e23a847317b5494615290f8a3fb47f4383524f8e2a146c2b552478baa42ba922c6350d761c1a647c30d10a2323a921c3cb198149061c589aea47f288491dc38b137548e6344868d0b9148d628c856aa3cb479441752338a561c1a3b6c76d10b147b62bc86b523d9489e18686c30e49487e1838678a43748fc33c52198bf219e290ad2570cf1484e3678360a4231224701520d8b02482e36791e6a41326e41c58a1ea40f0e2c4d852038e22480a44ec3071139480e365860306da1b9a8fec6230cdd178e2f191e123f7) (q (ReplayFast.packedGroup 6 0x399e365836d1ccd4a6e7bf858f1f5d4a3605b8aea9edf3dbc94d528ba51a49260dc8198a347034c8d15231808a042a8e9c0b703c5177e2d88e3d0f361d942ef516788c60fcc8aec00d00264ab28acc3bd255d158622d844f0ac1420e2c09158a0d741ac84150d98c320ae282cc15520af032c099503b838a04d27e0c7ed22513c6e35a883e9cdf39bc0324e6b80aa05ec1174e5f889211aa4eec4d309b2071c4e7c0af138701bc20249c180aa08ba472c71306f9238636486e88dcf0dc4111832f0d321a8c37386f90b45237e27291d291ab11cc270915d0939234e08390be91a31a84285850d078a4aba210c45d0841233e0838cc49197232c47584eb11c923364e289dd09da23ba465c4f109de270a462c9c1139d204e29a81792236204a461c62d0bb636da460d05d094d22fe22681b5251521d63bc88749177123426c489fa2a64704011439d870607c41ce922c8f0f15ec3bb878720ae164a44dd09109a5224602a8f18911b1c4c3724889858a43fa442c8290fda166419284a090ff064c381487d85e611ac3ab87b090f706cc25c939690db115c4f74821889612ec4f7481f88a2492240ec55b035239fa3b0c0310ec1202e1d9849907991ce628890d88e633e9c19c8ff28acb0a7403e443580ba451214bc6bd0e6247da00bc0a70146154c453805b00b2005c14b816b086a159439c8e75110d1ce627393b28acb016c02c816b1cbe220a21ac05b00b205ac21a888309e24eca21ac05b00b205ac27293b3279a402a14bc017014e028c2a988a700ba016c40582970d6610d485c885920c6229429591f71cd640ec7e08f571e36377c16884c10e7203040d8813d022a07b44684435852e229c27288a4852f229c4058017014e028c2a9805b00b20a5c40e852b09ce137c73a8e6b110e23044478167039a20849388565103e1e941e483db117610d41c587d09043137c460805907fe0f6c46f88ba903b39d446642979016005c05380a30aa6016c02c8297119a0dd444193c31d4d0a5e453805d00b6016429586bd1cea39ac81d8fc11eae3c6c43d8031098204f4060888702ce073441088c1198a234c2b1881f103a202483181ed20b248c48fb83b711960a5a410c4c10d7a14ac2b1881f103a1fb483181ed171a47dc1d988cb16fd202e00b805b00b2202c0b381cd10420dd44704821919e229c02c84e51f92216c43187ed0f22158c4628cc522ce230a405c8cf114e028c04d805b00b2222427381e31d4d005e00b8891070e227a00bc0df014e028c2a988a700ba016c00f80171016042c09c88a50a5639ac73a88bf1f823d5c805815f1eee06942e8852b10da1fbc460480b914a21f446280a70146154c40580a70146154c7358e75114e026c02d80fb110e139c7ab814103c63dda405c6bd114e139402e8fc100b63d5c81d84c111aa39ac07d88210282069444284e50d7a21b4168880a9043229c27286bd104121f645380a70146154c24185110a16226c73a888d1cd621fc44784e500b63d5c638818527ae21f243fce6b1cea120c288850b114e016c43f93d518e206147ab888727af05047bb487f9cd6139424185110a1631c402d8f57030a3ddc0a0887e9137229c295888d911a0e1c44d53d5914e22fc2738c71110d4f4e73a88b4a2cf4f1c5c6480b8db6218c3c888590fea216c404847b101641642b084c900ea11248b353d1818211fc2644235846a16fa9e7c45903ce1e8a6efc05d00b63f0419c8f568e7316ec39c48d590da0ce46ef8fc8918b229c46a852b0a4e23129e6c8890a56220a46fc05908ca101430288dea79713ac41053c98d461a541b053c787920ffa9e2c30b0e494f0e051809b03c5415e96d820505060ae246bc61d20ae169a45fc4b1117e230426f88d6a7830b8c9dfcd8705350da61b483309c9b112c72642f785920bda574c52315d14eae2f693aa971302345c44c718a3e31c2981c5f32605328630d8ca099d3143c67441818a2a06029cfc61d273d335e2888cd682e7032c0b94099850e02623d1c5bb0f4638e26f1c1411c9a425c3e680110006378a6bfc0751afd011e02390b6a77b0a8c78453bb8b4249746f753b9862e0cc29dbc2050b314ed616e8d64a42b485433753b39e4e3b2409e8f44a76302a40558650a75f04ac76b53ad82560d829d5c2ff0c9219ca9d4c6970d3203729d3c0b1011d4e961ad824f0b461a8c34a835ea747171c35353a183920eaa9b7c3e926dd4e7e2c282190b450806100829aa73b192414d497b92f602029cdc09f22c94e660db8182a6cf067c0cd80cd1a7545b6029810a980f499c9b38c06a29f425401550eb89160f1a5fcd0eb17f13f2e15e82bf05fa0a6a674c53d19d13dce7b989dc9f0b03ec6624f818d9a45b2782c615229d3c0637793989df73bec7e58f05054e3e1277dcefb053e0ab47804efb9df60a8c7c05399a6e238629a8c0f903c506060c093509c33122470c51a3837e04c2476c03b11d93cce0fa82989e3f06fc069812e97b7245c1c38900970b2f6c5c28bfa804300840cd819f21c203348d1805301023c661de802a9d4f3ccc78f8ea702823c629cbc0c1022d3cce75d8eb1028e3cca75dc13b027a3aea574c45315d1470e305828ca1c300a401286ef0306438405591c301014e561e18420a7270d841ae9391838a04c298cc09d26314e3e1748654a6f74dec4fb4ab78a4e) (ReplayFast.packedGroup 6 0x200e302921f282e078a331c6a9110e25942ca86a90d5625bc4478981110a21243548957110e25944c289cf280213dc4bb82c1100618b43d7866311ef0e2c177488f8d561a2435486af0d1e40d447b888f147629345238595139e296452a8a5d0af216444139063196523de35786ab09de23dc48088fa917b00f417f86a90d5a1abc45e893b11ea28a451884f1145616544e78a33145e2f24516493b92761aa43568bb109e22cca5d8c03d0d5a246a49dc8bd12761ab45d089cf17620bfc35686ab175e15e43548bb50d6a45525dfc605060618ea45ec6ad23ea22f249dc03d05fe1aa43568595177e24ec4a38945139e25044a48bc9a11e44525dfc03d05fe1a3435486ad0d5e052c5df8bc9174a17cc7148c8d04ba4a9c1bb4bc98d561ab45d186a917560bfc5e3c3251e352efe2ca82ff0d561aa435689cf17922f445df8bc728022f4c78d838b040a271c35a86ad0dfa0bec15c82831a9a2f325e4c6ad0d522ccc17f86ad0b2a273c5969115211e445442c90630d5a1a2434784d30a4649145e4508f90b2418c344868f196745fc29184d28b2b181465943238af21ad436c908f10b60c8c4148594a1eb43d42c849cf8be6273aa02c6ff0dee501405749018d5e1aa4480941d0be6501aa0ec6af0d5224044e79407918e23f273cc1e71ac70b1411c4d5f991a2f7e1358c6e807b037c038940702de42bc1358bdf006200f462f4bdf80e204e4a038bdf07fe1aac356804f1ac60fac6af8e790abe39546408bd9283d39e60389407215e17cc9e386a90dfe1bdc2ba8b5d0d562d544638b569cd335bc73c8d668f8b44343e24d639abe10ac21b8d63190231f463c855f08963946840881e9ac700c4033873b221a358c40f8e550abe11243ff4d639ca239a42af844b0ffd357e02786ab0d5a357c62d803100ce1cec886881f283e50646b14e798ab6157c73c5419886e0faa5efd40701be2f7aa03c07102721a2434781dd280e506426c81591c2e31bc01880670e76443440f8e1b08ba50741ff4c4d903e10bc626541f903e0ec41de83f1089639a2a0ec73b221a207c06f941d1c364ade37f86ab0d5a0ef43bf83eb0a0e4adaa0ec6ff283a10dc300819ca83b443440f8e1aa83706c49cb5419a7f6501e35694071649503605d82bea80f07743548b3909d62d0a9fcc42f0ffd27760b3827502d1259e03889178c0a1012441c6f70dfa47d4344868f27f11f0605586f70dfa3cb217fc88323ea175435586a90d5e491c4e7931505fe1f04a0389668f831aac35486ad28110bfe4ee91f50baa273c98a86f70d521ab437e8cb305fe19c431193fb0a461f0459986a90d5e13b40728a468f831aac35486ad0d5e251c480897712de261448b84970af21aec383830f0f814fee344868f09a527768fa85d5139e4c54a0a940d243e4fec8fa86890d1e02ac4ee54178d121a3c0de81b909ad4fee8fa93fb015d50568fa94018dfe1bdca008c7b280b150c2b554018dfe1bdc2ba53158baa1aac98a84ef280232cca0289692827176c4b6540189de13aca0785d912bd4c562ea86ab0d5a500465994110bb24c545d75411976213c44a05407a80e29342eb8a58a81f13ac2778960a81b1aac35486ad28121aa43579407206a291aa02d4010bba1764a02540b89d613bc4b15409977a2f3c2eb8bc4a80f1aac354896701ca26042eb896ea80b13bc4ba49cfa3ea1a34344868f0b92173c26c84d305ce071c23089cea80717745b654018d561ab4a008bb78bb617745db54018d561ab45ddcbbb0bb22f0a90fc6f70dfa487a99bc5d5080947d6344868f00b613625efc6ff033d220e35488831685257617f824504fd220e06f940109de1bfc355888312ba01c45ef816f02ce0dac99b4bdf8d565004277895d09d62f7c2ee81dd23e92f7e0ee8be492bb253c2ee89549107500427784eb0baa500c4ae894d110632ca4aec1dd0baa1aac5ef88a70bb225745f0540389d6037c37f8ca925e601c489d816f02ce0dac3c754018d5a2c92659c6ff0dee1bf465953ffa76a19ba659c677196632a29fec4ef129d4fee34486f70dfa1a3c05093f99e5a134a4b3c6a90d5e25dc0728a5492bb1bdc37e921b0cde191c8ce480b807e202a4a5c94b12ba259a9fbc6cf06c935362be86250bb635329faccc1228d47762f991dc8e031c042534f178c3a08a478b53f3843e4fc630e85a28a3b14741f384a6a76b11849da53ef84f209ec0388376a7db12249ca53eb93662dac1428abca7d31aac43f843b0c3a46a2528c98d140e0a1452853e78356068c75553e5858607a4019829f05de3cf410553e38aba074a9d3c2c30edd4a5e94b923c824f1b4409384d88ff711cc35e91f70a56137c3fd48c18a3e2302021c043274d431e27590c69b4b11ec6d253e18c4e18429eec46127b919b6336910a8c37186c2d453df86ce2b1a89dc6ff03312fde5fb897709c62f124adc69712b541263668e6d260200aa81ccb71157a0e4c53b503788b244ea7dfc1a702253ef628e84ae9f733ee47de90370b7641227dcd0391f7216bc7df50398b6616c481c47a383d611643d153dd85d21942731ce63029a05047a253db88ba141c3bf53d9834a05040305297a52e0bba9ebc3b708a20fca9eac0d7026d4f360e38134a78707a414f82f4a76704ec77350db80ee0b0c14f90da8eab1d543a8529ba53616cc7c7858f2025)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x508e4eb8e96a52f513c7725073a89e02a47728e971dd20b1ca118edf252e0a7414f90731dc5513e12b8ee6a89b071409b511d8b664472a1fc46503a150c622483b5082942ae12c82611dca191477b49d784ba3b9a11fcef3283a3bdc77890ab1dd9003e1388ee6801706c419c800b23361c7c895800f047d002e004800b13ad427632e82c105ca0b847708ee3284a3b7c7e3909d28611fce76c85c786aa3ba22e1ceed0b863bdc050809d013e171c74b80b707da3bc476e8ee50cbe0b0c14f82f30f621d5c90b8ef28b8f170c77b803300ca1cec3a185c70f5e3b94161829f05e6197c77845c79de250fc05d8edd1de20274899910d006616ac03b8c97192a3bb41a287c7096200443f98093059a0b3c7748ef90b8a171ca268ed90282131408a8ef5066e219aa26c355026e4df606a937c8fe71fcc3ce8ed90346069c76d8ee906aa1e3aa1ac4b1098a50d25ebc1b3035e06a476c8edb1dba2f5ca1ed43d1d2d50b6886942d0c7a3bb42d583f6a22f113488b544b9d2e3bcc0a68068a8933b9c1288edea5974b2c76f43ed80b20fb2a23cef528663bd4886944102720fc400680071dce018c1a7834d13e23b846bb8ee8a88b069c163879ca88701dc166919a9327264c11e54419de250fe2258eec9a4720b46914e419dce0d3c76c4d51838e04c2576c1e7058a112c230845f1dea3bbc03c8aed1dba06a42ae8e410f3a16cc3f08ef7089611a41fd8d5095db01e42258aed0faa464c87b919b046e06cc0d783371db22f5c76d4aed876e2bb41f985b31ded50f601980650e764434a108ef908c2117c77a8eef2866207aa1dc0b7241e3a5aa1cc033182d50d609b8ed895db0edc228881f07e62bb477c85bb04c23b82576c4b1286a38b476c81b915d938b625d8ef295db02dc0ab91a3026a38b476d833705d20b8c1738ee91dc63b840f58aeca86b118477a9433896e3bca855c0b700b2112ca1a800d00260edc77794392866117ca1d85b31dc20b9c05781a1037a06ec77a8ee90ab242aca1b543b816e016422583f7096212ec25b8ed91dea06e40ab91a31c5a4ed44c18edb05ce3b9477481ad1c823b82a1ad43528733be43229436a86b02dc225943307e60fc42d984bb096e3b8476c8ef505ce06e42308e2ca86702dc02c844b0faa464c87b87e5287250d47729433083d50e68c987e50896118477a8559083e50de772943584de3b9aa19c5591dea06f405782c105c60b9c7718ee103d616cc11c50c38c8a3bdca0e90c31d2d50c614f82f2a85f0d3c773542d86963b9a94cc07725315096a149424a85716ec22c919322560fcc0098e38a8530b4c81b542788963bc2a12ce97259709a47734ae38002002c57147d79db2350c96546018fae3ba40d68edb03be18023ebc45d271d1e663d18ee68c8b0bdc2d782c90cba112c3d587a70f62464c3cc8757101a0fdc32287d708de0ec41db852b08563bbc9578ef4a8433b9416490371dc25084a11c2511dcd508677282c90cba3b7c019941f8e7e0192861c2c9206e3b845ecc25f1dcd1e8e3d18edd081e034c76d81ad074e3ba23d1c1a1034606a40d38edb1dea3ba43d18ee105ca0e923d1c78f21863b8c7768f1f02b63a5c25881390f46219c77c47a38f46217c0038bd8a83b09d47735419810e067a5d7c4ef09e22ebaa0bc619060622f2a03cb5509d62caaa00d0e50712280a9fdca7507262aea9c4c995132e0e4c4dd525fa4be4dae59a892d09da13bc612464d8c9a0a0275bcf691d6e051479752b5a6d62df292fd36b26ba13ac922ca7307262ae278ac54921f536360a2814b029a3c52466cd951b1a10c464f48cb91962332222c52108890496092816aa1f714549c450e587160e1c4cb443d8a4210f248ad0fb1225046e0a0811a91f724541c388fa98574394615521f834a12ec08d52178896438a8face931cc216ec6e4518d80aa0faa8aac04f0d561ab41de94189cbf10b472f417b8d561ab400d817aa22344442d885b31cc944466e685af1b69423e01e8c4ea0ef485c2355035851e3c747dfc01107e13c8e8de8a149d87092413f456788ca159a75fc47309c2127275ec367217d3a761f08ade9d370c0c3384e998c3e41da6ffc6990d461722668cf6302823d02659c13d1e452f2636592b4939f273c5e48e99053e3a725e4c2a3054e3afa5e3c25d0b9d2ed634c911097631d943cd4a5d8a1e1432525d24b1f7d292612485cf0d460d724e7ce9b1d7a0ab4761431d8052009c18e494f84364d7a49dd25f1c2524062228441079210246ff48bd84360ae2447c3cb1c25221e4b28465126d200e83780228f7b1a3434491e68cc71bdc37e8cd08b2b17644ba44978f7a29242ed8a4a864739242e541198182046211dc1e704750bfe4148598807b0bfc35586890d1e00f445e8499111e0394191849709a6253a24bc323117a0bfc01e8499111e039424b93fb12b1125e45e82ff007a126424b888f01ca221c3314323917a0bfc01e8499092e223c07286630d56148c4018323110e253a191c4eb01ca125c24c83230b2a221e35988852305165635589cf12d10c8e355832312be1aac8fa918d0b2a25b2401c8bd05fe00f424c8497111e039433186ab12b225c44e78bc712f1198e35586a912de255c33189cf12ee15e440189810b22209c83193fb0a4645fc4c248038aae18144018d730abe39f2424cc0b103d) (q (ReplayFast.packedGroup 6 0xb9477481b1022605d40be919b22b602b405f839f075e3b7420b828f0f9a4ecc12e8e9682fb05f476d8eed09f2141c3188eee875f035c76c8eed1c5a08fc74b80db01ae3b641728ee903620b7c771807701220eba06dc17d1db6036c06c80d71db2024405f8025073e325c64a88370a263be42e28463049a0cdc38f81b107563ba2289cef10a263a5c776944f284120de77680d71c5a3b62289d0ab1dd90fe60be8edb0a2620dc19b802507f23b84172824d18aa3b8c03b85ab01ae3b640d98eed012226fa41bc3f91dc2035c76c81b31dda131404880bf0e3e01dc9028ee28a273ba477680bf01ae3b64289913722b60fe477081b3098a024438f94431dc60b7c231451387f23b8406b8ed903663bb42628091066e3b9c12e82511d2e3b7c01980650e8a20dc932924b0b563aca1fcceed07f23be42dd80d71db206cc262809107090fe61fc8ee501ae3b640d98eed098a024405f839f05ba118c38f833706720e947744463804a01dc14d8ee287f3035c76c81b31dda131404880bf07f23a5c11f8edd208a3bdc2898ef908c634c41474463804a118a289c0d71db206cc77684c5012216ec1c243f981ae3b640d98eed098a024401283850b763be41fc846380ee49fc77143f981ae3b6404881b31dda13141d7c0bf1a860a3a1c2c46322ba0fe20beceed284e0e14774817d073e458c6b4438595c63b8406b8ed9067251046b4417d8a263be45718ee101ae05c49d48ed903563bb404880bf073e02b417482e31dd23b8c19c8385075e35a40be845709f23bd445d85548a273bb422c8ae31dc216ec06b8ed9035601d404890f1022643dc9258bdd1c7a3b942898e391d2e004c00283f9022244e271ec0d71db22b8c7708ee71dda11640d5809100ea43c487b85bb04c638f476f4bdd9dda116406b8ed90356024403a8ae31dc216ec7234ae382e22b8c81b80d71db206ac03a8eed01222f7477c8ee704be097477b8e970b5e465a5eec07501ae3b640d5809102e22b8c81b8eed017e0094173824d066e2f7281bceed01ae007c012839f088e116422b8ef91dea0b9c12680af06360374248848d26313a56a2888671de935a677680d71db201d40d580bf01222f76716871e95c73bb4a1385ab01ae3b640d580751dda0244773825d232e3a5a4ebc9d71dc120de048863d1dc601dc932477b8ef63b623ecc065000a08da3bdc77b20f11df65718e468ef708fc8398edc8b87513c77043af8ef644ac5ee4359867208da06bceed01ae0ebc77c82e71dc20d641718ee303d6024416e8ee5047216cc77b82e91dd23b9c0698edb070a09ac9e18ede86b3035c1d78ef901a63b6c1748ee905c63b8c1c28359015a01d404880bf004e1e4c895911b0b86466a1d7c3af1dc2034c76d80d705ca3ba416f8ee3017e517c57245138b763a5496543afa8be0d640698edb00ea02448cd942b1dd90d6606b809f01a63b6c048801f035e068c0d68ef51dba3ba44c1823f05ca3be474b8ee1206e3bb206bceed01ae3be41ac8ee101a63b6c04885bb08b20e0476e81a322cd0e0611f90371d2d035e1c085131dd20d6477080d701a60244013938f0ca216ac32b8eed0efa3bbc1d784230856219c7788337089611ac41b823c8efb0d6477080d31db60244228916703463b7411f90ff1d2d1dbe1a68ee687033bb41ac8ee122f23b8c22380d31db601d404880bf0fb23be4230845f1dea3bbc0d7876f0efa0e046b447d983d6111c0698edb012238e42dd879b2532492c0d787d91dea0edc22e8eee8fb3111c1f945c382fa114427c84291ddd144e0698edb288202fc012829b15ca3b8a1d7c4290846144c2854359a85e3bb464a8c9701ae0354012824d0b8a3be40698edb01220ebc4eb8e970b8606bc77a845d1dde3bc41ac94208b87325464b85c513ae3a5c77c84590b5601d48cb43af992a325c06b80d5004a09342e28ef9075e3a5c8558ef0875f325464b80d701aa009412685c51df211642d580d31db601d40489197003e0e7c05781af03463bd476e867f1aca50821acceed049a093c2d5926f1dbe50e474b4091a8c6024477c82c9252d04761d7811c8123518c16080bf004a170c230845f1dda3bd47778091049a0cdc1ac8ed9098a44dc1d7d099103d0d660129463058202441268c97192a035c1ac83551dd24f04a2e40918b8616ac22f8eef08c23bd47769463058202fc012839f05363b8c1668ee9075e024419b87d91db1170ea3182c1003e00941cf80af05363b8c1618ee52746170ca2453a3860e193a2e2c5c52745518e77082d11dd20b04a30c39f0755445e0d49116a8bf1164776545d859a3b8aa2dc44f05aa466aa2cc2dd07d9515e2d982751ded508e0a68062a4df09cc93751c3859e470a90fc077053e458278ecf1d07e141ce0a18ef2873f3bb4778844b073e3b640df8edb00ea06848398ee103723b740e28ee905a2466c8c981c71dea02ac05491170cae3bcc25b83f710be16ac3298ef8873f0e7c7794d3184ea4eca1cfcef1089641cc77084bb1a623b740db81bb1db60e7c7744d319de206840a18d3122b61e1446d4d31828641cc770921f1a62508aa29d41d1d2d508e19c8ee8a0f3350c74b5073a846514c773825d20e6515c8998eed1a6306840e281c103923b6469890791de9515e39d8069284551562269264a8a73bcc6a1814d03723b72a28c4c507ed) (ReplayFast.packedGroup 6 0x75474b80011dce097c77b865f283d04560ea8e970002004c76c8141170d044e77481131dc2078414a8eeb001601dc77181fb00f23bbc007809b11223b7c004833700263b640d881d51d2e350c08a434783aa019474b4115822a269491e429583c20024000833700263b640d8800f03aa3a5c14a8ee501763b740a089c8852b078403c8eef00ee3b8c004833700263b6400781d51d2e0a5433f91c51db90a560078ee705ca1d0c3a287af0eae097c77b865f08d60bcc215829d05290b960ea91ef1d2d07860098ed90362075474b879d0e7607848f78eea83c3004c76c81b103aa3a5c007809b0016325c64a8ee7068e0d440f092211dbd07860f98d228227004c76c8ee90362075474b85d10ef6004e00781d51d2e004c05d8edd02260534779411385ca3b84089911903c20cdc29d8ee3001e004c1578edf21be444c77443498aba14e2172d42f03c3004c2e18eed02264434007801301763b7477881e10962075474b800b0896217c40f83f71df23bbc2d585b31dee19b477182cb224606a43d182e482271cec007801301763b740ea944a80273bb40f084b102261cec8868ee506923b8416281d5001e44640058ef1017a112c1f88013046e0cdc2078ee68227075474b800b073e044c402812e8227075474b8ee506923b840f084b1001e026c0058c97192a0cdc36883551dea133c907806500d23b7c01a81132126348c7754355858a075474b845700ca1f640038ae70f350d2600781d500163b9c1ca80bc83c30d24776800b073e04dc0988139001e02840ea8e97017a0784034873b0aa6511a1a4c00b073e04dc1a4876f1dd10d26776800b073e04dc098944102720cdc0ea8e9706923b841688add1dbe0e042d983548703003c0ea8e9705a202ec76e81a70ef90d561338ef68693002c1cf942f026d062627284eb1649003e0078eec8227002c1cf8139025e0d24773400f9de2003c1aa8ee1058a075474b839f2852044c2258ef921fe16ac2d98ef707023b8c17180af00b63b640c4838500f23bbc302910a870b1e748cd92650eba1cec895800500d2044411b418983620624774438186aa3b840ea8e97001e0b1422590ff0b663bdc2d594291df2044c1c08ee905d20e140c48a991db1062664b8c95035606cc0d28edb1dea3b744ce866b0cd20624381438586aa3b840f580770896075474b800f058a002c1cf879d23361d7439d912b096201a411b813902220e121c0c3551dc207ac03b844b03aa3a5c00782c500160e7c1c0879d23361d7439d912b096201a411b813906720e160988ed88703112c0ea8e97001e0d5477082c500160e7c0d88ed9070208dc3cd91190e7601940348007027204c42588ae6870306c476c83370f310d561aa82e71df2003c77890c31dd90d56778805d001e075474b839f17b23bdc05783851dda191477c838108c2117c1268ef51dde0cdc1aa8e41098a047440f800318110e1677b8eed0b56111c0ea8e97001e197c1cf86451df2118422f8ef51dde45ec8c9924b0fca1d1420f87df00d2155c76e813903c508ee14e82f2801f3b9411d800e851f2a14032423b8b8608ec2d98eec8477075474b838500b6017476c8ee11dda0ebc11d889706723ba477382631dbe079c01980650e76443488c828f04723be404b8e9484770e140ea8e9700ba3b8419b823b1dbe098c77343af83aa3a5c1c2805d1dc2016c2ea8bb5075e0cdc367836104c63b7c11dc23b07f300cc40743af870a0ebc052839f07590ebe0ea8e9700ba3b8402d8ee905a205f21c2c5c3070a3be40ea8e9705a63bb422c90fe870b075474b839f05ba3bc4057844708be11847768eef1dea45ec03c87d5232643dc60b80331dbe093c77081d51d2e0e7c6bb911d22c63ba20ead4371de2275ca0e8ef703aa3bb41c1c2c5089616cc20f87e5232644ac4cf423f88be51620eac23f1dba157c779417588962112089ceed1dc2044c76f83831df250a4322817482270b14223800b073e509477c845f08c23bbc77a8079076e07548b390f10f3a466c2d990f70e76464c77b83f1286a0cdc3ec811283ab002c1cf81a903663b7476c823f28663a5c40f87d5249643dc3a280690fb204e40ea438385da2bb4a1e438185da3be422f8eef08c23bd41db807903ca111c005839f046207cc0fd8edf1dc60b0c14f8381243e43c48cd8d830cbe496c8c9884707e20fcc3069435098612f426288331db20e0c2e3438197ae0d560d981b50fe50b965828ef485bf002c1cf84b109763b641aa8136851f44648868e39002620320eac337025d05f676c81b10fad043e0d381d4801f003c77b40db835235ea06bc5d11dc102463c289f12845002e77694270016118c41b80db1dc23bb406b8ed9012202fc0878edd034a378c1c2828f1d2e515c9d9410f8016118c41b80db1dc23bb406b8ed9012208fc74b875d02fa1f5492590f70e8a1f64087806882fb3bb406d8ee1003e05f477c83f91dea4ed4772823f1d2e22242d58091106e002c231875d073e1184057881f0c023bba0beceed01b63b842dd883701ae3b640488385034a0e0476e400b906e036c7708eed01ae3b64048817d1df216ec0058ee905b63b9484e8ef082fb20dc06d8ee101ae3b6404880bf05d20b8c7748ee303620ce48694175a8a63bda089c26d1d2d036e1fc8ef501b60b7c77182e71df201dc04880d71db2))) (q (ReplayFast.packedGroup 6 0x493440f4eef8c3a17dc777939f1bdd3bf63528485090e4c1463a4ef9896e12e47a54ef78d321a8c2e54ef58c0a19da650c45f0efd147628e86a119413bce1d988049de315149ac4ea182863a82777ceef0b41037635186a102560372777cc87045616a2776c211043a00aa775c48119e92b5e06e90d095a72b5c2ed8ad29dd3308c2768bce8d170db43454ee7965a18d45974ee584ba0d92771c2d1059a3e6231fc2fb0c7d3b869fd8b689dbf1a64348869f0d4a4efa76ec0d528992b8635186990d3e1a946c3920524fe172a51cca39070e2b8276dd31f0d8a2aba07fcc07183103be07780ff00553b660d181d0903b180c40e4ebb806a02421acc2d106b13ade22b94508237069408d4eb38d7a48ca3dec5f30f793a6e03b93a69baf00946eb4177835a05da748c4511d213a5e216943093df112c4f746458d9a191274ac29d2801253e1b7894e9d1f00bc0324e8b82ae4a32740c6cd2601398e22f90d490f704fc43d486d896e21b2723c60525f12fe636a8bf88ecb185c3b24e41837e4372373c5fd0dcd38f6349869b1c73173c325404780b2011a716c31b26fd389e30c8fca9c3311848324de3889e4bea6ebc019212920d600c88349b9f04fc75d4dc38d5e4e326d4c6ef1c312fe63598bf89b0713ac9794d7b87c244926b4c61d23b51dce18c926c8ecb1c44859464d8ee64e5a296c64d04fd0fce02890b6861f06ac948423b83ce38e488c873b22561eac3cd876524961e4c39391b10b760b4c22c8205046205d47fc852d1e1a013c1f983f7000e0edc1dd83b900ca4004764843707f608ec021900d1ae20a7432c85e11fa6082c91686b71f920c3c795452d9ad2079c71c91190e761e6c925912b0b760b4c22c803900ca4ab4764852d201a2bb41398fde84773f7c13b865d0476010a6b4c00d279d14b63f2865908d611bc1f983f7085610bc29683b120024abc8054d618a0e4242464c14311911efe3df807c90030b4c4004753836a1c143a945e38c2a191c2f14d498a2e350e389856a9a7b041407990d09a631c5491a4d29879613ac9fa4cb58a3e03ec65a4d2388e6320a40dc52b1035341630a921899a31aac6eb41cf88e61adc27586db2796216c42c87ed0fea3afc5c684c927a200fc0d2813b01ce1d8c0e74ccd8c462172656c3e30955327630f8ccc992f0c446d1467f8bfe19fa64ac3d3094d31166a486d8987f11843284c3b8bfe4532604d367057d2f9e366848109a52f763c6874a97b31aac7404bd789d24c9a5d6cbad187e18d46224bad8c4e18b461d4ba1988631243128c46970f33447624aed855a449a40cc819025d200622c85bb10012b9e5d684ef12b12b8e9ff867895bb4da47f94a998176078a542c4d901964cfa43ac62d22a621d42df49d782220d0a4e4c6150b4526fe7b08f3902823b024d2c5790cd5267e10291ec927b03e46564897862221423aac03b079a1d5403f488989e242e243bc409270121967be8f8906723cd2174c2e92741217e37c8574908f112c6f14845834a074241bc14910d520ce351831b063237bc745481d8e223a6a30dc3dd0c351ff61968d3a812b13d43fe879f221a1e141f8809503a10246048881c8e5f052446d872f10d5114e2298d3c900b01942258dc28ff3302440f47f381a246b23eccc8704520e523ebc45f0fd11f366038c248f470dbc9af47998d7a48cc9908d0510ee04ec747477d990e16923bdc4650cc11a0e41487b30d06164a3b7c6170e2a41b238fc619043a469233fd3bb24ba321c6f792a28cdb36a42d2466b87961642334c249228919162c385c88c630c0c30c86768c1b19f424e460184364f7a29cce270a7213bc2788ba08ba3017417391ea8b8f503ca0845c388ba3582009c0131e0e3bf414f8f028a73389c5f38e2709da2eaa261c4c312ca251c26f89568a27070c0c144c389864bcc49e44c389d643ca25ec07305860a8c8b044639cc63ada20bc4810a39103e18b80f119750ebe8f483aa873f0f6c7de43958c3a169a1c2c6950d2e32721c0c76301d10d562708b2886a30d0425c90b4868f0e4c188811109d22192172c4e123bd0b7e19983c9276d0a560e4855283f7089c084833283e7187c6e741e18d461a541ae41d58c3a087c841417d889a06d43ce411585d234a2089c05921f9035e21b9272817b240c49683931225004e0098fcd054e3e1a009c2ad05463e0a007c6fb033d002e0058ee1289e075406b80bd001d002e773800b05a23ba41698ef91de2004c76c81d51d2e035c76e8141012e024c0898edf006648f43a087450e561d5c08a88671dea15743ef943f0ffd045600582c51dca09c477b80131db2075474b80d71dba05040898edf247a1cec88c8097066e4474776411380160b141318ee481af002c00780bb1dca0b1c77482c31dc60b1477080971dda035c39d942d05be3bca06bc00f01763b9400582c51dc250eca24400ba882002c007809f28c1002e0098ed9001e075474b8ee90362002c77280bb1dba050406b92970017075474b80131db23ba40d88115233644ac3ce873b00163b8419c87d88017044c0098ed91dd206c40ea8e97022a1e7439d82e51dd605f401680331dbe07cc007809f0136075474b800b049a16ac78c8eef0ff23bb20bec0131db23ba40d881150f3a1cec1a3411580263ba40ea8e97022a05f47704115801e3ba408a8edd0cfe) (q (ReplayFast.packedGroup 6 0x1bbc24190450ee6041481b50d786d6077412485d500e205bc07b80ed21ad21be12592a6803f1b3c70783130baa3af400f836727be0924437835d06c23a049c850458d5a1bbc241877309560f8c1ed83d32089277e4ef8b6495eb147c2ea90dc93bf434c2ed8ebd0c024f7c437930313be0e2457a50e9a1be2aea869d0d315752a2e12485d5260601c47618a8b04f9437e1c489b09517444c16d9105245e0c248748a8b1dd943769058d3d1949435e83992a6a1ab2d8c6728b68a1a70e1c50b4e2d9c5a4e4a836c48b20d9434618b90d08a331c5428c8574a1a3146c0ee8c050c521dbc02193830ae1430e0838efd21d942de046852103350a5e0888296a1673bf425448a3840a228a0b4c51b03ba06647208168a157197c811509d9e9a3b2c0a08f709abb361c14c48a387923572256cfc50951089e25688a3090e12141138217005542660dc81348837106c0ce50959fd6384a0ebc2171f8904de0b7816b03ae04da848cf1f2515420e0838ebc823b06cc060811c802f005c8985079802e4542248c0170921123e00b848e95af005c56b43f3802e0fca77ec0171df93bb600b8eec8c7f005c31f40ef802e03ba777c0171ddd34f600b8d3c95c7005c571489d802e22723bec0170ef920ce00b88328fb3005c3ec45c3802e170a3f9c0170fe541ce00b90d0a0db005c9554891802e224208ac0170229419600b9404a0bb005c9c34c87802e321a3e0c0170f81230600b88c0a093005c8245051802e4c52827c017276919fe00b867ea08b005c8a75043802e467281fc01726f13c6600b8f189e03005c7805037802e43f281ac01726e9408600b936e960f005c583501d802e4dc280cc01721ad37be00b8dee9ff3005c8be4d65802e35923edc0170fb531fe00b8c7e98a3005c6284c7b802e31ea437c01710dd260e00b89829e5b005c79640af802e02ba015c01700553f1600b905c9f6f08146d84d2985060bb46f9482f81f2131a340c6810cd519f61e58d290cf619f441785909f07490c8a34f4f840a1e8a779c61f011a0af240ec619103939d6205883c9c4f15e487a4ddf816a0c22695c1e51a5535ee28888d09aaf005c992441ba732067a182c01702064dda17ec017011a327417e83050a42131c0ce915103e6106c71380252731350e38a866e9a83032c0984ccda6fa04c2622c0351de522de1d983cc916b11cc44b48a391460cca459c10718ea1a9425548af8a56402a453c8a7066522ae2718b8c914f1a9487648a588960fc22a9c5db0aa5228e35284ac9127023c0cb4881843631d239ad02f1f6e16cc80e4731820e40922a9c6b50c4a311221acf831e9d02960d481d081471cc47a2409b8e6a3afa02ec10709561a94198405b81be3afa02cc4bb1f4d005e02c8017115e154c30385ff116a22ac9e388c6802f3fe445980a3014a026c02e805b00b217cc2e68bb5086a188c13f82ed0612075410d88ab002e22d444092131125005e86588e1002d22062ee86b91889154e02c8404886b028c02e805904f9028e05188b6814f189433040a3a03210d445380a70146017402d88a3114a005c2a9852b1cea22d446f84e521120e346ef862d1126220445748a380b6355c76b8523199a4f4a21ad019086a3504452488186264fda21ac8812032350c45a86b30db6216c3f68657014e029402d8435114635ec2d5862d0ca640fc2628f5a914701642ea85dd080622ac1e483e1171a228a6bdc05b1af63d64262903c9af717cc45747079f063d3221ac8812032350c45a86b30db62164831917f086a1c1a6a1c657014e029402e90cb115e194c316903f1f8a16cc98e44358c4610d44574881a032350444088a49a83016c6ab8ed70a4633346a088b4999b33348c788ae999b017482191d50baa3332440c05b00b235ec6a188b509c213a4451888103ba03ec0b34d438a36350a6bdc4b10a36406405380a30a46155481088b50e26432c457917f10e220a41ba888109c6228c66b8d7b079222ac814c5790bae1642810c4e109d2228c7c28880a03322cc7fcc059122d3b7e27490b885c30b8476f4ce38bf60f8437286f90df6338a7f5c6250c1f183c3304fd7a05e40843058fd69317262c2758988803f009c00f8ebd10de4f7a7f3c42f0f853f4e37e86f70cdd3f3632c865f1fd53f2e90282b89f1b1bdc37f856a9ef73dec2af90509f0f060c0cb4f1da06a003478e45058a0a11749ca40db8aba036a22cc45907ed0476262811c895f145c257453987262b02261c53909853e0e7c184c50972405a7c1d019097640a21e7c499007e0f3a248c6ef0d4e123e248848f00552b5e3508ad69e37069446d4eb5889e19742374d4d8aea06f42b5460d8fda1832308c6d910b620ec622829f0c210b2e35a8625051a3c6c9e18c44851b1ad46a641eb83d60b2c1464ea9a7ce3ad40d28ea8996732cc7624f7589c24d327a5c45f084520ae03a882a9e6b01d4884476989720c3a06dc44901b61da2307c42d0c1d31968c58c65253d2a5654a8f750ab23de254ac55b1ef12a2e0768196921f01241f5490793c627cc4fb889f13d124164828a8b121e13844834a8b89c613bc54a4905920a2a2c2748a8e9887413c32d8fe6986f310c62485d7186d2f4e5e984ed18493c364f489f30bae278a783d099061d3c0e03b82c3233508ee8078f8d20063ff411d8fa697432eb45d04e919d22) (ReplayFast.packedGroup 6 0x3e00f8ba3001e176c08a8b371431003e00f8ba3001e287408ac1150b4a176c1b4801f166e0f0c2ed8b2c878704e44a08bf90db6216c3f6838b1cf644a41e489cd071b187461d41158b4a176c00f81150b422cb208ac5a506d2176c00f85d50b422fe4492836b167a1384630887324c6187410f867f022a047c9d28b6b071a33945b84369801e007c2d0864b248e0da42d485850bb619b434284ef15ce2e8c86e8a1b14ae288c51e86270816411c96083c28d0b007c2d085a90b0a176c5d18a2c8cdb2e8c47e4585803e003c2d48369248e16843258ba31436294c5178a5b11fe45bc2778ae721ba16146ec90470a460f0e21383c31c0516a61b4801f248e16842d285db124a43745a58b710d66432459645a5a48e003c49485a509de2cc22d2c00f003e491c2d0838b16da24a41c385d515a61ad436d885b0fda039473d8327079208142d4861d13410da600f800f0b420da4111821f0b4a19b42ed87008b4b007c1b4821f001e168496c85db24c50da600f85a10b4a0da42ed868527be175430d8583143629145118a57250228f4380861d1bae19fa380c98d0712281a342c01f0b4217541b485db248e171c931861d0b520f244928b2d1cf61e2c43190b916e10da600792470bc64f7c00f86850c3a19fc2ea85a90792003c30d85a50b06491c2d08dd706d21ad436d885b0fda2cc424d8b4e8d0b003c96f466d931e0e2450445a5803e175430d85a10d564fcc2d283e507aa4f7c780866d0bb61a141c58a451436288c51e928114ad1a164d389db13d6274c94089e48cdb007c35585d50b461bcc2d283e507aa4d846f782410c363c0421393df001e4fcc92385a10c960da47dc92d90b09178ea058bb309e225122c2ca251436102c51f436994a62f0c6208c0d236a25d2112c225042a00aa080c31302020da2193c6db10b61fb43d98685064d065e068916c82d716942d486a10e0104a62ea85a50cda160c2c280f4823b1c5c5ec400f803e18542ea800f0cee350c4198715243604743558715242a117c8678cb0823b0c1c30a867f0d9e47842f1824904c602bc0948360801f007c30a85d524ba19fc00c800f07c23f1407984aa801f007c30a85d524ba003c181821f057249fc339411580e20dac140400f803e185433f8ae70baa05ac5d2800f2346032c20280431d16065a007c5d5003e20cc30a867f004e2e9436a816b0986497465e8ae7066e375c213898901be0474202806f04d2097489e804304de168c33c8695001e0d949ab8114823b152c8058f45200204747fe4cbd860a3af25d2c01f0c2a19fc095c6d1091a04ac26c49899d2a439448a9365142633b44c4416b803e185433f807106d6047c076816a9747088c9ef4b37803e16862ea920c86ab17546f78c870b4106260c4835516712b9e2ea83dd07f9277e7648f27028e3da24d9d04527fa2e8a4a0c9b3174a13a44a049b389de13844a8495f943225761c38abc927f26cc1c48abc923b0e1c55d488992be13ac49f401f803e2aec1c38a170c02437a3b9d1910b2d007e2ec801f157a0e1c50c8601071226ca287c50f0e0507ee2448f1483af07ec0eb466984a610022e2ccbd10e115263398109a34e171437e86f70cf103d608480f481ef147c69e401f8ee6007c2ea82490cd203dc5da8649111215144e180ae8a8b15142a48e189113175490586a1049203dc8b593592092227403590f0803f17543b9824901ee007c9d5823c90ef2b9c385c4e109d2252211ec51b18f632a207bc6470b99007e11e877301ee007c43b870b142921de12486cf06260d9c1b0895d06b91c2e12485d5142223e44ef401f847a007c510423d81ee08f45f4870b1676247459c8b3f164a13c4444885b1076442431190892656148c43b8b368e172fa407b823d1a2a2d544908b59165213a476f885b10b220ec98182490d9e442487f86230e1642249958b470a4621da68ac5d5049213944ef4be9863e4d924efd0b910b2418c75986230b9925664ef8be909e225624efc4e5261908f64ef823d06ce284450a91131441277e07b8d83149244b41c3891292bb07141d586490cd103de07b8772847b007c3b980f70492175468a8d83049216ac32b83371f4e435c14e83031fbe0b1484f823c81ef4c0c12485d506d601c44ae8ec301ee277a68aca11142a345451040f78d9e44141d5812306c2059407b901ca1af490491d82491a2a29261c38ab493bf0dac36785d514911dce3b989de9f930f4c0154773a1e61dca545c5d916d91dce3b989dfa23a277a3b9c9df0bba2d0454589df0bba007c50e89df0bba1dcc27489288ee74c0c12486cf0bba435c3b990ff169e17747e488590e162dea86bc5dd125244b45984a8ba1ae277c545911d8bb2500a889c52b039d34563678d14a1ff147c352901d19170f8c6454d15a54e1a8c0f08361071a04343fd4a8ba1fe2a2c00f89df0bba2f9485c885920c63454884862316b63acc5a051098a3e092436785d50b9634f63508d3d095134564ef85dd143a277c2ee8be52172216c3f68b5b12522d0468a8b3097cb44245f284e912c5442627884e512a943fe4ef85dd16f52a2e1b586cf0baa2a2c52450fd95820e1c50e50f38da217541249303241619a473693af231200ac61f806b05ba43c6201805504f5437629e921081eb03d4015504589d2138449f47738ee60f4c66b47738d5a)))) (q (q (ReplayFast.packedGroup 6 0x294a144c5dd21d10a1e143800f01de29ec00785dd14ea0a1e92380ef050e28cc14385db0bba2d82143c0ef050e43f4143828886f742645eb42898bba434a123c247276230fc26e428781de10cc2d48af90bc61ae45b2828715822dcc5a08b3120be15ec239889710b50a1e10d85ab0d7203bc2ea86cd13c239b4311927f1de62b044948b73163e2cc4188905f0af60f2c42d8859112e1fb441d87b708f211dc25192db01c60a1c144837b20d60cfa219c00f0bba43a410d8881111210cc33247a596763afc59546658d721b6c42c87b715761926188892316763b846d144338bba1ae400790e90436220444486db10c61e44430873310b61e942ea86cd13c239b4503862324fe086c7798b631632119489786650a460bb43248de908662d22503c5dd16a9220644088b31bf60c541f18fc88aff145c503447da6264c5a1a1c7b70222368c1a181e705a208e43c9871d0afe11f4392493d86de077449e47d9a73e103c6f787d89517148c8ca4a5780e2146c0ee914302de1e3c96b4a4f844616d41b7832e948730d42ec8c40946f24a45eb8b408b6b1a8c18a83171bde4afa15ac2b50b69007e1f0801e94672a2c5b24a278266415c24390ec92db2fbc2ec8bf48b2b16544b649cd9eea2ea42778954938713845f948c1801e2a8c2ec8aa68f5b13ac2708a368c8f189c616440787c20e320bfcf41028a3b12077c40702fe03bc2efc51f020e089c1f183d304362c1a077c407060603bc0bf8619001e1b542ea871f0f5a30ea18ec2c51cdd07060e088248213163c2ef40ef880e05fc35685d501de505c570888081df101c18185d50ce6191c30c86790df605fc00786d5178608741088fc501de0ddc18e810904fe23041e98112863b0c7481b446788ce40da077c0ef09511eb61088fc519ee03cc776846787a62302077cc9501dd05fe20385d502fe1eb40f983031be619cc92c84668f5b05fc20385d5011a0c0c5d2867282ff101c2ea89c302fe186400783030c621c7ca0b8673166e1eb4141862315521b6c42d883b15ce2da42ec92db1879270e20385d502fe3c5c38f941727560a6c01489cc82ff101c00786d50baa24744e1817e923b0c0c30c81d5043e30ea0bfc4070baa18c418186730c4605fc3d68ae7123a295c2ec8a4e8f5b1754857866e82ff101c18185d50ce6188c30c86790df61c7c318800f0daa4eac32380af178608440bf87ad080a01c412984c31d0227361f583fc82ff05fc247850d21f6108c1de81bd004e44d403892ce8f5b08144e68a1b0f5a422450a852714252736102936521720e1c844885b10522adc4e647ad948628cc51387ad149d247648e85d912b930ee9f78c0d8c7a0ae238fc0890e3d2f0e7e593ee95cf2b9c8334bb39f9609ea5d2c3030c320afc15d8211273926b620589ac824304848a148338d6a20ca59bc5d5166d101e20386150baa23f44e44b37844640fa57cc1071dfa33da203d0e9080e176449f466f8b8e1764444463b8c2e18ec76892150cde02ac22f8d2701012bc61e8840095cf003c7708ad38bb240e2568cb2d09de2492444cbaf11112b2628f90b1140d101e203851f1392041c8594a9387122ae2511c10700ba0cc4504c3e307a640d2503c6cd090226ee5428ca493174e144dd48df9412088410989ea8c9307ec244818109b9101e20385d5275608f43239256880f281c20391e10446262a203ca0711be003c5118a930312175436689e11cda191c3248a532086101a549c00f0daa2b2454984c2959317543668e6d14a62a4c203c407004e122c99f44078442101a549c36f1279294e3d18a3f0666040c3f98a84947f1a9418b933e9447281c4c5d0e51d2a262a503ca0723c2088c4e44a0793b6003c2ea88df13a61ae436d885b107620a4511862323f6281a203c5d507d627ac1348406940f175400788df13a61ae436d885b0fda21643db88291076288c31189c913c2281c19785cd144b09742024a078d720c2c77b8231067e43a44c78a07271128261978335020640d24f0c5d50d9a39b44f085cd04a22822511c9d320ce4e24770839326ba263455f925125b528262ea86451bfe0c141994a07872626341728ab493d70c1481a833093c317543228dff060a0cc24edcac5137527365648ad115de43e457848df93921b544e689db001e274c35c86db10b620ec414918713d64e244d789b1136a26ec46f89e1135527ae36a89cd13b6003c4e986b90db6216c41d8829063e461c562838921d2263c55c8abf13c2444c55a49e18baa1b3473689e107920f441ef8d53206a0c1497349e18c2e10f4200840924c24caa4edc5d509860ff420286cd00920f447369035060a4bc419849d394be0e244ca49cd80e233ec3d18315062e088401583d12269272687289879d2a261a4c7c98f13511d4e9de8fce88b7116c3a949a191c60e24489498f87122aca4c6c389156126263668ed70b9d25164ca820914e923fe30a88fd844640fc4e486a3045920ce35b86b915251c0632380ae886701ec20584328d0b191c339466d84461e8a2d4c9b707122b022d2c523235d16861b786af19f603e434f90d08b0b27841c48af8890b41cc2e543c3819635421b4c5c70bb6178a1a5c281069609ea094c3071a0904561f085170229007e1118128801f003c00f83e10a3e04562ea816b022a129a112ccf502d6045624284870449) (q (ReplayFast.packedGroup 6 0x1b54806837711fe0d0a2efc54f07ca40fa23fc40f1ddd0d0e00f81e525261b5c42d87ed10524cf41e48e1312462cec4558b2a85e30c7c32b829d04360c0ca0b8f971fd218f402082f11f861eac119878c83cb079400f834283cb079411c8833003e1b5c42d882914ee29e453a8d471c260f2439886d710b620a453a8db1040a384c430873310761b544fc8945079229dc2198a6b1fd629ec23cc6190606181461d41e5803e07941a1c5ff150d079611c801f08f228dc0f28343146e007c11c84791392079628f88330dae216c41488590daa11fc2ef8377151a07941e48e1317ae248a0f2d0d30a3e1b5c42c88610e66216c41d88291b6215ec7098c69040a010421981e5153649f49134a9b91e628340888feb1e8e181450e41e5943207944924a8d967a2cec508857d1c264c3c9134a3788f20dfc59f89270a3e1b542ef847f06ee2f5a513c3c90e6111e611c8833003e1b5c430873310b620ec41486d5218610fc5138377201a3d14302933b146e2a6c23c892512462a3448c4a9b967a2cec5898a8d8afa4252543c3e1080605ac134900c94c3225c16546378afa18dc1f785bc846b15f431c823494a726ac1c58a10948b0a3469485528b6b17fc2da45a19c1e168233ec4eb0cf918c635b8eda869311341a44197894a065a2fdc6050c610e162fd838494670b6c84247c181421f024dac0271bad008637a802093530d4c76e43518d7a0d424c6c2c515d924d60178d74822701240894813835e204a45ac1a915350d260d48348916725045fb48ad81664fa23b0c44b14c11b6e0d493e2873b117495b42cd859a0e722f3c14b0ec1160e59789271f822cfa255c6d506ee007c806447fa0ae424223bc38b132910ce779932f17110d1e2f9900c8473038c00f85f30daa0ddc80641e5861a11fc64740e381c617cc85740e38daa03840f2823901c64c44465898f071213ac55c4343a106041c77e89d309561ae41e4893b21d2088c810423983ca03840718c59131e13bc4d040e383ca007c1bf80e3040a088c97a90e881c703849ef80e283cb0384366821b0c0217cc21940e38be611da070c01f01c20dfc45985e715f24d2a070c2390daa086c07088810985038630092930436075411c85ab003e1b5c42d88590fda1fd444081e516aa2cec4918a75115a1e945b18b2b1576044485380df01c603841888b49068614548488f3683cb16ac10d86011102007c94986d710b620ec414885903ca0d1c7098db118d215ec20c8041156629b436d891a868f2afc4938a79068e2dda0f2c01f0c024a4c36b885b1052086c18f8b3f164a36c49218b130be628b40f2898c883315ec2c14239803e08e41bf88b30832179a459c6cf062609241b390bf06ba0d8407893908bcf4a4c36b885b0fda22cc87485e70b02088c95f83c9204222d41c48ab3171a2ad245ac9a9171a26aa459d2930dae216442d89d312764bdc2bd83c9040a22cc45a83891566160c55a48b5935226ac45a89968b0711cc9e292e886ff47fc4da423986fe08e220cc6d521864d1a1bfc5ed0c6108e6300821b03aa0a7418f85ab21864d2c20c8a33193a28b41bf8271004a04cc11c4419a526007c36b885920c6106409085830c932cc47c18b1e8b07160c7c18a448b072cd42c18a6c8833007c94986d710b21edc49a84191f062bdc3248aa0824304845b24419979a10645464935973224d45c18acd068e2a1a527c92709d22cfa522cb230b0629aa51ec6cd0d46174a519c21b19fe0c54516cef3193a0bec14d498d88560a740468f1300722f740424239a5260e9c00f934b04720f244c64a0785f609e24ffd27f0b99278602983ea84733f0c8158f972062079c1688041041642a411c437f8436481412b837e931b0e9c00f8f591f8640ac19c8ee1127647424a1c98d134d24f69ae8b348fb322cc5048c748f473edc3d144198832250a3bec22100a60cd236dc311112e11fe23f83428d0f15d426145838d721b5c42d883b25ee15ec4d18e0b27c20e4c9e1441995aa2e9c1b4c393192d0a262f98bc708010a1e59f84e1165d048677090d4822b106494e40f587c60f4c07a8fc521d903be7e68c42803f03bc00f90fd003e0a1c00785d50bb6045465a836909ba4e7c9f991a1071a15dc2c183c91bde03b46eb828903ba048452b428985122d5c53b8b2d16961ae418684eb08ea1a1a144ca2d148a27fc8638a3c822b176c00f828701de003c2ea86d506ee0a2408a851b06d2137410f939f27e61874350869518760bec325824d0476250476b8a8509a63c7c2a18d65033113769318a1886d307544e44289801e007c36a83770bb60a1c07789c903aa46841c683e106d2400c5ab84651635007e14380ef001e175400f8a4f044616d419980df051208b4078877d16620f24556916909de24a2144c287044617542da833301be293c00f85db045a03c43be83c905122b442ed800f15521b6c42d87ed09462cb2144c5d5050e16d4111833301e208b43be8def190e1f64121820320ea1732143c28901de28cc077828921fa0a1c49e800f050e430c077828909ba003c077828916ca2ab453d8ac116e624a45988b41062215ec83084731e5519969618d9e89bb175423b821b0b5111e65138bd68513177486985db0bba2d84143800f0baa0a244a7821b218611dc2ee800f14ea17744d9800f0cc911de36684339cda) (ReplayFast.packedGroup 6 0x484481428d808213bc2748121003e29bc5368ac925062aa41e483e124aa29d2090c28d02422682146c04109de0a34090898e851b048414688e307162be4479428d851a010427884e902420b9428b8e9d13560e2c57c8a1085cb147c1a3428d808213c42748121003e0b9457c86b90db2216c4148a53051a3baa172cb3926224bb2090c121003e0b9457c891b125a1ae488a885b10760ed411c8922876b15ec92a907107960f24102843312310b9636a804102422be49a384ef05ca08e459542e58d72007c36c885b166a15ec559935d112e36dc7dd847115163b9a090c915008213bc8df840704161ae400f83b508fe1b64172885920c60482105c30d041511fe21f86ad0c5246641d386ef08ef4b0404043b5808213c479143479d3a2ce2172c6d910b615ec92a885107920b92178c6d710b620a470983c91b6208142bd883b0c9210cc4db42e588e233d2053c10501e6321a04cca11141a0b945074041808229e402089d305e2029c0718041003e0a7499488610e6621648318895013229ea178c04113a6010405380e3003e11fc55482f114e9029e02080a704190a361e48e13240d083623b89f8814f0a74020801f112a029c53d86dd10c221643999063013329fc02dc6271c16268c94388bf0cc10106020837f013201045b986b900b6083411c8b62841b038c5b5801f0dae216c414902907921cc45978f8308aa2c7202dc041003e1b541bb8a1b00b608345b1405b8082249c00f86b90dae216c3d9805b051a2cbc07290c91f0646dc5a68b1d040a07ec2a3863f19390a3604c804116e6007c35c86d710b620a402d8481051a36ec77583c920522dac3668a84851b2d6414e8b731162007c35c86d710c61e444308733051a298c58e428da25e11943bd85670352199c2b09148813301041bf80410132038c8ec409980821b5404c8b630606007c35c86d710b620a45b58579051a086c64e8b1d248616445138b2e851b1b544cf8478845b2c442058b26808308b4020828d01c608e42d4893f18ca154c4c582a11186265a146c6d506ee007c1068040845b010430a85f911fa1b5402089c9013317e410f81d5045a11e2020c347013201044d88b651392038c5b08c650542154a105c311140501061a3809900b612c400f89c9063e038c2bd86b9127e16a436b92f712760a9443087790e66010204cc34721d202641a3820b01c61ae400f86d71f06216c414883b1c260f244a18617087a10249958c5d131618d49f5420b868e2722053c6d506ee4ce2020c0410c4a0a3405385bd03d2082c4f74347868e434c0718b61003e1ae436b885920c62da431a8ee11ad90d1e1a380e300b60264258801f04361ae416582f18dae4bdc178893a859715ec35c86d71f06216c430882910761de470983c908662c7c58d82cb0c4a447c2de889708ea3a421a3c01f01321ae436b885b105236c41028e13079220ec7c1857b086608d65068387156102661a3898f003e0264071834704690bc642d883b10c20c0ca0b86190c0a0a0c31e878718ba0ed47e193cf207908d610d86b916562cb42bd86d710b62184414883b0ef21ccc7098235079210cc58882f11fd62cc2178c60505e10d1e04c931100b5079634c8a3e8133272400f80990daa0ddc59586b90dae216c4148a0f1b6208141c3834701c31b5459682cb08f22cc204cc6d506ee016c00f900d0be6181428f86b90dae216c41d87b31052329456f80df0792384c5b28a1716c2154c94f91b7070e4f0a02dc09914f2026459f854f0b06007c070883301321b5c42d87ed03ca016c597458383ca02642a780e1003e20cc36b885b10662cbc5b58b3f16c615e42398897157d153e00f80990dba216c50d81e50b0512ae97b857b12760e4610282f5879210ca11cc2230bfe08b630e85de8417082c3a487d4841b17fc806405b844616d402d833283e318542a74099a526007c36b885b0fda07941068a6d120629bc04c80e3225227e204cc20d14de079453684732526007c36b88610ef229dc2be908d045a29ec14686250aa607c42df809905e908b600f820d14de0794536847314ee423418592930dae181411c839114ea088c30a822d207d0e4642c841910b508e630284aa841b08e41064343826a1e3c82b809d0372224a119c1350f1e415c924420da526007c36b88610ef2216c41d8343041a2cf45a0857d046a0a343128df70aa616f440f87d50f5e0a84177420d8c9e0d0c949801f0dae216c3f681e50466088c1068b2d07222492106c5ff0446186c94986d710c21ccc42d883b0fda15f4106891b125224647f58b8c841b17fc111858d063e4a4c36b88610ef2216c3f68611041a3e5a308c22316620e462da86648467007c36b885b04662cb45b084730af6225c55e4233803e1b5c430877910b615f44a28611051a18942a985bf04660e445958473112e0bd615082f487231b5c43087790aa60a3431b88590f6e4bdc16590db0722325a308c01f0dae216c5988473112e2b02106c57d046a0a34312855303d218441778f3d041925162be801f123624a4491847314c1193e1a1801f0daa0ddc80685ff0c9e2cf459d8a1116820e1c165464f803e1b541bb900d03ca277c5eb8945026a098413680a90156193c11d49df923623cc4948473061a4a84492494597ae04d482b81b913bd23fe479878d8716238a1a1c605003e))) (q (ReplayFast.packedGroup 6 0x216c41d882914ea27242bd82cb1c25026e10284328133026c20780988137026c02d80e1041729cc2758a6c81c3016c539801f00b6272404c80410dba218c3c888610e6604e436a889514d603842a98a7a8137106404cc05b0082007c5358a7514e619f453690b114de4a4c272828c80b7016c1bf805b0082026404d859123b1026e02d809900822ddc1168b730d72007c04d86d910b2418c0ea8b6b0b4a45fa04dc05b0082026c8588b2f163a2d8c4a783cb00b61ae400f8a1b0db2216c41481678d02221204cc05b003e08b45b98041013642c45978b5909d61ae436b885b10c21ccc09c88b110c61e440708b1d0c3e0234641816716c611d45a686d50131059e8cf8cc081c311943bd8567225e199c2b082c90352440204dc05b0d72010400f8b3f01c22d640ee8167098e037c07d86d901362cba0b3c05b167e03845ac8041003e059c1da8b2f16ee085c46a416780b62c7459f80e116b21ae4020801f16c605c459784e11f05038602d822d16e622c435c80410272007c27286d710c2218c399879101c22c7430f808d1a462cbc08ed2d5008103862b38465225e1dec0d486670a520b24880405b81c20104336805a81c30384020805b0d72007c36c885b10521e8c87440e18082253c02dc9c90082059c00f805b0d72082c36c40998a42047202dc6d502ce016c29080e101320476377811c8133007c04c805b02ce038423f841703aa08a223fc417166229140ea8b2c841743f427d936481c3010404c805b003e1ae410580e0872315ec92a82cb872236c2114c6b90db2216430f82cb148a2d2c8e48b5684171ae436c885b1076082c869857b24aa12ac24a885081c342c40708b2a82cf27240b3804108fe016a0b3c09900b6010400f86b9216215fc0b386170db2216c1148b551692472459542299052467c709416783f6151c63f8c9d040a1ae436c885b105236c4869405b81320104114805b0b6a077428d80f9180a066402181671c8214f48d745b5808208a402d822d0d72007c91f92df09f61b62116c9670081016e020894f04520264020801f045a016a27dc85920c616f2165c2cb16610bc629e8489232a0bc2116c6b912ce075436c885b10b208b441d9063141a2c8c58f8b1b05e237dc958830d09f62c52116c96710b6216441d906305e208b42da82cb0b7b169495842cb943a2d3c1658b6c8b6b2d4c5bd92b316e10bc658690fd259a257a02dc0410b6a0a7435c801f0b7a2c6450688a116222c8c36c92550af60c3442d886110b221443999063092a259c02d82f08b7b08a402085b5003e1ae44b3834716d22d942c1c6270b4a21721a3cd5b111e0382114c3470452026402090b108f3263c2758120868f01044a782290082026485886d50d72007c23c86d90b06075442c822d09d628542de8b56845b216c41d90b1045a0d1a23cc6b9280e1b642bd885b10520384275866b162d03862bd9071040a49541e48dcb01c10b2e2be8475244d08a602082cb0cda2724165804108f203e411445bd8afa489c23a8b468b07187435586ef0a2a26d42c1870288f31ae400f86d710b20b2c04c804108f2082c2de85df08ea1c942be81d512bd177e8dc8a128b7b26d40e745839dde1c5a23cd0b1237d0d1e59691f316690b2e02082cb068e160c165c9c90132010400f85b521a61ae425886d512764bdc1e482051b96038423c82ca81c3283c1c380e08b6b010485880988b230774417458d8af641c4102925507921b6442d883b08650d1e00f834721d1160e4a780408aff077428c45538bee24722a7d1a1139111fe2fb83dd1931106665a804087cf1eb451484e51455085e06f8a5682e303ec52b40f58af61644987872481db12bc07a8217114d026604c80410d72007c36c885b0fda05c4076851b03ba106406f80f91d7e11fa076c3b50a36077420c80f901da073c8f843b58a36077463880fb033e0664812878f07d20f9c0b38fc5008627749cf41718132146c02081dd003e1ae436c885b105220240b883b508321ae436c885b10761fb441480df01f21e9475f857b1c2636c41e58b130722294a1dac01f0082026435c86d910b620a4404817116561ae436c885b105236c470983c90a3607741da841983321e3c8a143b5840a03e450791f1070e01c41da41718a36077463880fb198a11c40cc902502e20f247098b490b4a1402090ca93135d026604c81210832103e3368040845308a42078cbb0d460c546f783948833007c0c489c9237e106423fca491421106630e86b90dae216c3f68b8d08e60f246ee841908e62864105908c883318746ee830d070e423455e41cf8c3a19fa04cc1210132007c35c81890dae216c5948b3916aa11cc2bd88971571026635c81210132007c0c486d710b2216c0e789c921d2263c20c8ab5071226aa0e7c6d710b620ec255808d0c3e2cac59d8473238d026600f81210312010404c831f068e2cac59d81cf0a562da21a3c6b90dae216c41487a28133007c86986b90dae216c3f688291b6202641928387068e2aca1dacdc701c10d1e36b885b0fda3e0c75f8b1282431ae4020801f0242460a172c48327161ce2146d147024349c41e48f851052202470992d5196a2c645aa8b3b1ba62d22020c121124e048402084ef165e0a3402084f10a3e120425383c902422d642bf8e9d16d6231c5b1428d808213a459f8121851a) (q (ReplayFast.packedGroup 6 0xd1a02ec05d0c0e08da090c3c50242163c80993cf1f5d0f1680a858f1f290d0e817901b1f264f3c7da4237877a0ff2090cf7f1f1e2194400405d877a01741e28409008200a400283a70d5e4ad4962823705ca2e840909015205e086c61586471f2a43bc2c78c3085cb0ef42e68649065e094c6e34237877a0f1400292c500824ad402e840900520e9c35785f3174204840edccff129e1a648168a3f0985048602092b51742391438b83a705320b2c3108fd90e064dec28a812106fe13fc5a841258be245da08ac5d7127d00160028115024a185c0ed843c824b237c0028115024a192c11286f907a210f2092c3a7022a010432592b5024a00140edc3d111bd049609286b91a05049602e88df0b0e43ac3bd4115800a237c1de933d11be010420e802708be1944325857327620b9c0ed81250be21b1c08a4125874e4ad438b81251da1076e0c185210872364c9a8841a824b1a7c71e841104da0cba002c0050cca049209bcee1127a40e440d84730af21dcc24f4125800a221400286e7074e20bc0408a230c0e04943be83eb05d60efc1e081370c96086c35786c70b9e4064173832b0ca215cc9d88c3f26ae46a42848f86826f0014303832f0d321ba2092c6070d720cbc198822101e204941fa86970cd238e2092d0730c9503f604f80a10ca500160028967000a03f441790af0cda340c3528c71129e1a8c34c935f040a0c5c07c826d026e05bc258812509a6076c8eb88df011e13e41e383c90be608dc1728479120e16a4874893f113e2b12172c479256908de1d384fb0e92103c80b87f9203d00160028cff04360c5411b8303282e4e7431e860504f108de57c800519fe1a9418b8699267e130c6f280df046e0ff41e4804116ea4ad4318877116862df41728b32846f17cc325400595f220bc11b8043000a084c132804105324ad441980a3874e16d47f18f0f05463f52002c237000a0e9c4178605008601ac57c8335065e19fc07886a50d32096499f80410686130c0518a7c8d731a9435183f5878e237a11bc917000b2be44178005080a01ac021806f07fa0f242de867f040a088c12982eb07d60efc1fa84c324be4cfc740823687eb0e9c35c8749203e408c81583f51e1d1d263a488948d730e9c74083430146274a33fcaf9066a0cbc07886a50d324cfc26185b504f2428c77d45bd85ba0c222dac3a72712407c8118f0f085e269a002c82f000a01ac1fd826d065e1a943518315078e27aa002c5ff15f217cc2ea882f07fe0f24175877d07d60efc1d88893040a099c12a80050986497c99f82378d6208dc2d685b50b7a227c87442378f0e171a002c205074e225480b901f20463b2c7f18fb3058a00142588343014605fc33f400580f2114440f875d100a1f540d0800521ee1ae40518236912b3b8495a859920de4ca2449caf9074e0cbc1858699147e130c7f98ee1256a24f440d9039252611cc7134887840a037c41a48859a0620fe34c92e2906b43a44c7837f23ca250a40dc81b168920ce465898f02420e242768912892300740148491084920be46f83bd07fa17cc302864a903729bc1c98ab48fdf0f4431b47cd97a2457c5e647b39e123b147c48fed1fde00e460b47ad8082159a3d2cbbb179d03f611080fc822b161c08a467d8cfa27123d1c83502650e0e8158fe31f66408c1c190168c8f191c61b417f82fe3fca3c3c66f107e22223bdc4c31fe51dc65e78c2317fe1fbc624476d8bae26023a4cee115a64ad2318c98112ca255c4c288870c62206a35cc835025d1a06555811117fd19fe486890b1212227c488460ba03e3f54305902c8cfb0e2456c451983721462287c6ef0a1d199e95a8ba11fed199630188228cc302a404e83088c9f30743f78bf08c9317cc6ff46479486176c2ee8c2c8c7f1a8c34c80c88c6f0ff413683fe8c371894323461180de09fa2e9c7f320921b3412386448b7b25dc5e284ed184116d65e989848b5b3ba44c045a5911247b42e340ff980e1f3407f8525180516461c489e885970b2c4f9458d89d213c45c0457f95521b622b3c9e307122bea2b0ccb31e81154e54e8aef183627642d68c1e8a9f0e8c26c45298d9a41cc2e9451987464ee409744fb9d3e3b547698ecf085e3a42275cf8120da00aa263c203002e174a255c697078d12567d381451e7111fe23f85b10b663ffa23fcfa10b5e3eb220ccf7d1dfe0a9c7cc44178ee236c2207c031005e002a1dac1e7131a358a077c0ef20aa3fa432e904c868f1a8c1e342f19756044454742e58d7a339443887ed11550a1614289c485970e24585428d92e62a940888bf2845b2ee426f8bec8453181c37642258d8e0dc493b42178dde14545ec420b8bfe0f8411241d5990e407469c41718eda1b6208ed1a9263215b2070c7151a62185c28c85eb15c5026624182e5077a143202dcd0920e64172020c05b14f2038402d820d023a468408e81d500b608b404c8041003e2aa436c885b10760bc494a8a6b081629c2070c40f02390106070809900b6010400f92930db2216c3f68a5701be29b475f8a6e823b007c020805b023a29d40b8857b1e9e41c208ec01f0082016c070811d14ea08342c681718d6629fa08ec20d14ea29ac53f86b3068d03860208099216205c204cc09900b601044a789d2813303842a7809881c3047402d820b01c1047608e809881c3026402d801f0dba) (ReplayFast.packedGroup 6 0x146c440932307d600a40ed81f104de0adc45e819110bd07c62f984048243086c2f9822d1de607cc1218e630b99038600283710be603e410d836f1102010495a83a702ca1abc38b84c31c7640ac7c88e990c62048482b81f101c23d32090c041000a0dbc1b883331e520c5c0998f4d024204f409d8ecb1ee209bc8e993b101dd07c698f84c300824ad41d380df20ae1dc47a682f10c9e163c2518a7d0fd604448318ce517f5076e90289fe82cb03e410d85f30d9a39b40b281f10665059636685f3000a0dbc35283170c7e091c6ff40f9808200141b880f9074e4ad40b2837106de16ac196826904a23ccc57c934703b50596002837100824ad407c8269074e10440b2832904a20884109820503ca17cc357818309d6173424685770c464654201852307921c348e0859683e300141b7810301e2174c182416580822df207cc0050be62894002836f06e22be402092b5074e17cc31f8333020603c40c1813301f205948158f4d1fc642ac09041e580822d9a0efc1df029a050c75741df9d72051479841db9f663ca47658fd50062203c7e341838be641220bfc9cd269104de78f819882431a044c040e1980626140888aae814705fc4dc4043a6e627b200eca6b07262ac2002c0050d5e00740208715074e0484021876f0d2642ec95a841104ca4302021c1210446086c002801d0b4203843d1851b1e6608841d380410e2a08a45118605256a04dc021818306624a946028317273224ac2b0825304ca15ac28380a3120a23143a98de0830700743028121026e038400282290da61abc195891704ca19dc37988df105a4cf209bc005003a010411492b50c0a0484111821b0b4203843d183a7026e0cc45da82530ac224aa09bc01d000a4eac28d81210442084c1958137030606140ed853f0479076e247850a83074eac30282210426146c2b8848f0a7e150444e80af0a92184209bc0f1003a181400280e10242086c1d387150a361abc09b856b080a0a441328684826f146c0ed857108ee32c2070c005003a1c54302813701c218ea09bc005003a146c38a856b0a7a150c29185a1195214640ec81210446316489f8041043604dc19887ad01be263c5a8847511be181495a82050916136444e86370d6219cc1e4862309421fc43f5877720c6354c3878c46826f088410d851b0d4a1a6418b832b026e4a94092c12508350486002851b0d5e00742d08715066a0cbc46c80f10d4a1a7c34c83150c5232c43b78cd1217635740c1860503be237c0909333030a29741de933c824301041d392b50e2a146c0ed87ad0cfa494c82b830b01be04841e483bd094215ac3f5829108c20a3445989050d86344a090c23707621094056845f049a04841a141df8c0a1abc34f862901e2146c9d581df0ae2076c29f8541015e2274037828083bf4eac0ec81df0e0219220edc51b0ae24c642898e068307001400e832f0b4207920b4d00d1ed6050c7a3401d803a00141d380410c9608a43334043856a023c021840e82cb05fc4624125811e02740c1401d800a05a4020801d065e33fc2f98331020e0494681816503b6094c20241dba56a0e9c9a38557070505fe1c48ac282cb093c07cc5cd0ae616f200ec005024a146c00e80f903ba06643c7807102c9007646f817f1bca00742f983170d4a001428d8dff176a0b9c9d88c3f230a142411b818307a24a920bfc5f31bfe2ed41739185046e30fc002816900824ad418a927f0656041c18b81250266146c0bf825907a215ac2b686f9032222f49a380a282ff010495a83a70b5624ac5c381910f6505a63898224824b04941978d030662084c11080f10be6174c46f41258d9a00143528137024a079209bc53d09a5049607c816880bb02b4403400591be01741a3800504360c0ca0b920504f1001602e8347024a1994002412587aa07c2002c3a7000a0d1c02e802905320f1c0bf80411c8e04941e891a9026e0e9c7ec8f11055226e2092c00500ba0d1c0208a230ace0e9c1e38029053205fc1d8812515e219cc132825906860f1494d859103b504961d38567026e40547ec8125050905fe0208a23004e191432482e50b9a0cbc6818253098604cc0bf43c780ba010433292b482ff05fc305897c868f181402e4137826e24fa0edcb01161d04de1bf8635158a27da02ec00500ba00a4116813703b60e9c08a8ff6850b2f2c1428ad885971f348b8917483b7017402092b50dce00a4116813703b508b610d8a2c83b73b8481c93890b520a941bf413780ba00142f983d105ca1072092c3cb128504562d4837f0c4a24fa02ec00507ea0d1c09281db00ba20fc67f405d87ea00141a3812503b6238401380291bde0f24511805d074e0a649718699065e340c19882050266037c09b828d080a099408a85850aa608b47eb861b204e197c7f24115859604542d442cb9fae0dfa146d02b205a3d3430590170b5e0a3209bc93d103602f4271813683b7009c0148def144601041d392b5174240bc0ed82cb022a159a092c02700520d1c6f783c114460014092864923ba33fc1978d030662130c443434794460fd402e8005046e0cbc111841d068e0f1c97144398b6216bc7d8441d8b0e12ac2e4440f813e14b21e3c6970d2a0f1a1fac041000a0e9c30385f30ccd0d1e0208ba1256a00a41d38237202a33fc1978c2b05320b2c2b382051fb2227c9bd42378d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc7b080b11d82001c24644879f4a02d47cd8eb51f5a113423786570f8e16ac07e400d81663d840588ec11f4a11343f287e12326122c45a84871056003409c89bf1eba0fc425891a2891702d47cd80a105920b0c7d68f990916108c014927e891702c4760843709151236a118fa6891747bc7cf44878fca1f844f888b50002018a242c4b91f4d11e6760802f1f4a11349fc4477845e3e62231c14d1f4d116e6a08f2088af33c46778702888b0234480443d843e029a1b1d01d06c5089e28f8107044d10d637d86f9010e5034a0c436f86de1c1a20ec0051435106e2838420882f1c4430a8cc885cb0b9452644118daa003c1bb407780ee299a207cd1d00d1100e31c841487eb1e0c88d878522b60314187817909620fa627c854a87cb2e4c5cd917f173d0f7e00f906887b3007c8a5422b803e4af210cc22b043200aa1eac1311e0204ba06cc6a72126036444843d180f211448cd43c7858a40ca1e2c82d07e5067e0cf819b019a48c2051c51f198a33dc812848701450ebe0e28d40872b010412485ed01ee4a9a117c1f5000a08ba154c2a922fd0e3626f852b08e61e621c4c4cf09a2424a0bac431210205d21c2c449085a11a21c1d133221a131422b8fbf20f90dfe9ab80fd22ca194a1b8cea71b1a0dc46e781491d550dc66c68ea11d45077e0ef909c86df3be421a436781ca28ea1a3c0cb08c501ae356806b095a090425482f18d2e0bc21a1c025003208ba19acfa108ae3ea2199c00f20d10ade77682b686231b441884315862a46ec50543318d7621d2197c5170ae90cae4c1935b1e590c6e3168c3281bb4b547c280dc862f1a9418c8c8b08cd0c561c38a1e86230c6c9d6430b88ce0c160828cac85e31a843528e2c85cf181c47042e594b2175c52a42e38b8a3aca15ac78b093d0aa68e09028854b291c8668a30853303f42de42978a1a1532148c6b323c50a368b78a1a850b1f1445b4245848a281a10ec0a90156195202bc089043a01ac1f1810500ad037693880fb21620372140d03b1fe9022e04583df0889091e78f84d6847b032c96742318462173211cc643215a0662116c8031c41088e80d85bb1f69085e1c588f882cb003c0b240998a220262100c38519c5078637886f50dde4a3a0e7c005143906560028854831f0b5422d416795ea2b22095c5231529044e1e98112823b20a41e5816681c7292c1f840dd83ba047460240a78082029c36785810bca479a053c22501ba0f8405340dd844a010406e80e3039e04ac0c440dd844a0e3411286d501c6078438b8217003e1b7442d87ed0c3a01041e483e50bfe4fc49cf822d190e48a40c7819501ba08f20f0c2250bee187402083031ad22ecc10081e105c644f2071c0e300821b54123822504464d1c11c838c8447088c12380411bb6001400f91af0a462fe436c885920c643f49b2885d22fe4a1c4e182ca848f08941c682250446007c36e885b0fda01041e483e5047217fc9f88c87136a08f6002864b003e41547cb82cb0936128c5c68325146908e61f285ff27e24ebc64342378b4e0fec2d141d587d20f640ea41e1a40a4fc49cf917303c108b635585a30d361c0a112c005139108062ff8200814f147c1ca80a711ad088e30a86ab19621a6c78240818da21a9c26c834d01010886381819f03ba1c5a109c7150a1d080e0d9864c83e31a9c1018fc4822b04547b9416b8c2a17dc33b41258a7646cc0f5404d809a0ad2090c6a315ad045608a84f109ca239a08ac8eb09d2272a051c41b024a4ae2002c121000a028c36592e28147048400286010145038e1f085ff02d503865de84ed1839028e05180e30c020382078c02b0fe6032c26b40e381c62e8c02040e381c6038410986d1022a07c418981210d5e3af4078832f1aae185c30283d1087a4b443788e328427038409088d3022a084c4b3934a8427045430280e1001e048480641f181c2048446981f083e70ebc04041f181c2003c18986af03e2081410981f31c1e3af406f883521d2276c4c78479127e0dfc4a184ef044218d41e58e75123d08866d4858b161907ce0f8820501c2003c707934b17f243a436b885b0fda20a497b8d1917e62e3c8ef8bc0822b038409088d3022907961fd84a6822b038c070812103ca07cc9a58313065e081408a87ef11bd045600785a521ba16a4874893f022a0dfc4a18417054a26b210dcb4509c22cd20f9ce0f01c107c69ef80e083cb038c070831302420cbc102800f230220a42d490e9004624fa0edcb3109c22d020b2caa30bb62a7a092c04f024904861b380e1800a0dc402080a30472038207cc0412569038607081210bf600141b880f88243038400283710082028ca0b92050506086c5ba836f12564ad45b38a7d16fa2b0c5ae86bf0622455c14b86230c6a2d0c38f8b6f147a17b4366833301e21212081d24516bd0386070800506e208e407c40e1800a0dc40208b79000a0dc40208b7d01c20104002837117420e9c95a864b01f2086c7ca8371063e2dd45b78b670d76175c8ab902f04e209d47f293e51d9903e602080a281c300141b8804116fa00141b8836f02ca17cc07c821b110204840f28041256a4c7c07086a506161a64351863f1bfe4a741188623276215cc2e884610e120a24284887110e60f243f6883b0f762dd4995892b067e2e144558a8e81c317cc00280f904360ccc08180e10242) (q (ReplayFast.packedGroup 6 0x1d6c3c481d0808f3e940068fa901663d842ae80b11e7226fc422878513e201b2006c0471f3e000400684031ec2033c7d2805f01623bfc476874d0e56074c2af8fa680bf011c7cf8001001a100c7b080cf1d82116c01a8060808f3e9c06c805f1d8202c477f8001001a100c7b080cf1f4a236c3c487570692011c1de8fa11f4610bc3b043499f4a03642018f6100020034067855f00be3b040588eff01723e6c22989bc819f069c0d28f9d13523ce2023c0b11dfe000434c86a51b5636b401c80371efa3c84067804681b3100c7b0800d00021a8c34c809d1b5636b409c8143199a3ce202fc4031ec23e9402f845b06923ce40d280d91f4d11e625d88468693000400689a91f3a100c1a48f6088b7100c00680010d461a6404e8dab1b5a04e466689be8807003400086a30d3202746d58dad016e3b0420180a1013e35947cd809d18a23bfc05b8ec10fa2114e000809f03ef0a7415682a31efa3e640fb8292880704e46668494823706147b040e38e562112006c0e3001a3e82087cfa702863ce2006c00d1f3e02c477f803b1f4a10c425889ef0f9e472c22940e3896200347cf8fa51d8231147d0400d9f4a001c00640d98abe043c036c0691d8100367d3800d000201b476080d9029a12540a58f6106a60e8c790406d80021a6435284d900021a64352835301aa01b499f40d9801a000476080e301b23ce2071c0e3212e1d0403440e381c63d8425891210235038e25880a1013a027c6288eff14d21cec89980e31e720c3c8fc8f5c81c7000406cc3531095003625880010d461a643528fa50142027c6d58dad1f3a003477f80e31ec202dc6b28ec11f360b1c7d3845b035a3d747d0847914d21cec88688a5103e0ec47d1841b01b210ac201447982960614790445ba4d23b02071cf9d06923b040248fa706923b0405c8f9b058e069c0068eff00e612c40008fa5013a157c22d81390292050c7908f3910823e8480e83b101c5116e03989d48693069c0068eff1f4a00bc7d3855f2846043e3a0872b1cfd00367d280b101663b047b081a707423e9a003c44b1f4100067d380071d820d2477f80b31ec205347d2855f016a3e6c7d0844b001a3eb4164865d1d6a34b43f0800100621e7479081a303163d72006c3491dfe3e9c0038ec101663d840a680691f4a3e8422583491dfe3e9c0038ec101663d840a6855f001a1d043a2872b0eae438c32b93dd021e3e721a4cfa71f4a116c7cf83490827324c7d0434988260284006809f06923d846b28f9b000e11e4760445b88260284006809f06923d846b28f9b000e3b0422d84799b220a7415682a31efa31b47cc446d88923e8a22dc4130142003404f83491ec235940038ec11f4e02746d58dad027212540a58f211a82032c26884cf105a0fcc2014413801a3e94215842f08623e8c8ac8f9e8693001c760802f1f4e00347d2855f2846053439e874123961cac76c8f5d08263e7c03f842b085e0d22209c0071d823e9c01794230e7a472c4768fa4800f3e840588eff1f4e00347d284131f3e001c215842f22b23e8a003cfa5089602dc7b080b11dfe3e9c04e87610fca1f8c8c991cb08da3c84229800707e212c425d8f3902a63502229c0b100fe3bfa209c0b71ec202c477f8fa5086200ec3b087e3239601fa201cf9b1efa121c91b8e1c86af3d741a4d3db1f4500367d28fa9001a036e2ac8fa6801b3ea47d0800d1dfe036c7b080b701fb03f423c8fa281fb02dc760802f1f4a11343ff8fa5014210ac21892891f3d036e0398fa5089a06a406d9117116a466c3f080fd08d23b0421880b91f3e3e6c32f817587f63eaa06dc0db1f4a11341a48ec101723e6c1618f9906ae1f943f191932446472c0ba8fa3076e10bc40f8453082613147ae84f91c823ce20bacfa5013e05d470e8f7d18da0a740414175885610c40ba43579f4a02846d5846908de107c215842f0cae3eac2478fa28693036c7d2844d01fa1f94234842b085e10c47d181759f3e0ef47a540fd805e27c424640db9f4a11347d680fd1f3602ec05c8f611d8205d47d183b7085e11a406d87e50fc6126c911840282eb3eb407e8f9b01723b0405d8f611f4a02741ab81750fbe1f943f089f1093620445348641069204e44df81470962116a0bac0fd1f3602ec7b081a901723b047d2844d014218bc31981751f3e126c3f2881508d214dc21584f90efd126e04e919313e2116475b8a6909623ce409c814708b50d5e760802f1ec201cc7d288b50e76123207ec0731f4a1134050809d1b5636b4164865d1d6a445c3f287e30fc23d844f891cb0f3a05f441580b7090e06cc7ce8f5d1d8211e479c802f14d23e8c069807f027210ac218812f23463e7c1ab93ed21262242006cfa11f523e9405a80b31f363d840068fa300f203f47d682c90cba445a07ecfa301623b047d28fa9093603f47cf449b889a00d499640fd9f460edc0598f61035202d47cd8fa5089a03f47cc8f0323260fc4248c4b71f4d03f60278fa3016a02c407e84870566214c11744879d82483c7be40fd9f4a113439d8745221a1d5c8bd846f0b56195c07e400d816a3e6c7d2844d001a1cec3a2910d0eae121c2348eb5076210ac245cf4b1f5900360598f61035202d47cd8fa5089a02846d5800d08d211bc20f8eb50856195c7d58fad091e3e64781848b2326121a247ce2f1e96442c2e084908917) (ReplayFast.packedGroup 6 0x3ce42138d7b07a904ce4f7803b08620a12075c0fb026603ac7d58fa71f4a00a47d0818f125e253423289551046007c4ab418f896e12ec7d483c31e7103ae07988e1096204cc1fe83d307c2014c7d58fa71f4a124c01490491f42063c0cb8fa308463eac22f801f01d62e847d641978052207c21787d31dfe0656396819109ea157c7b0418f926224dc2ec89328267298c66e8132831b0634a09896e831b17643b641338052152c4a58fa881d73eac41185cd08fe035600f8b6e813b0c3c7ae4075909229a2035cd7f1e7100a60148fa480c3117c7d14029805202747b081911e420184014809d1ec20644790806b1e7204fc7d3406b805202747b08e8b0452155c0dc800503223c840c38f5d018601d47d0844b1f4e01ac2588ce9019e3eac1fe80d50fa6464c39687e5083e3e6c07580e509de2904099926f08fe2dba099d04f047e3ea427e8fa281d7155c06984f281ab3e8440f83f71f461f5c23f40d3803e3eaa067c3fb04da3e7c7be83b3007e12644f787cf0e520ea438e83cf040e03aa035cfa7005204e404e8f611d1608a40dc8193032236b409a813100d6009c06782730be618147cd817f0cba192c7d640cf805204e404e8f61032606446d6806b1f4e08a40028f211f4236ac7d583fd001e017c2b48fa9096e0d9c5d5405f83261c0c456843b121d00a6014805f092a3b0202fc09d1ec2017c0de8fa900523ce406980d51f3e3bfc09c82651f4e00147be813f09723e847908197007202ac87d8c4d1f460ef4214405f80523ce406980d51f3e3bfc04e8f6100be3e9c24a8ec107f63eac0678d271f39033e7d084bb019e01cc0d881331f52413c7d6847f28b6464c22c41339f4201cc2ac8133047e3e8c2178e5082673eb423f8659031d017e04e8f61220a0d6a014c029027202747b081b9234605cc000883880533bfc04e8f610052034c067809d1ec206e409c88411e4200dc78f8f5d025e02fc01280491f3a06b45728f9905ae017a024c05d0fb500a625880d301aa3e7c77f809d1ec204e4368831100523c8401b81331f56003c0c687db1c6a44fc7d080491cda31345b78fa308be11fa0c6c1331dfe03547cf80d300523c8401b8311096202747b081b90272206418c80499f5600047d08c4d1f463c640248ec1068a11fc0c1c2dd08be0a2a099c0d51f3e00a479083fb00c3018476041139d8200bc25883bd1f46043e6268fa0805303547cf80530622034c04e8f61027236b406c8029077e0f046e1846722d9036602981b922060d8a069cf9b01aa3e7c06c83fb04f2034c79c809d1ec203547cf8fa7027e3c847d084bb089604e41fd8fab0cbe001477f81851eba06ac25e8f9903ea044c8e6810f121e10ac5c580fc821f166c9f98f3281a703547cf80d9000204e41fd8fab04f202747b08049000a36ac6d681b901b6043c2cf859b042a4fcc1aa80d30266078a0b3c5e30b5904ce1ee851b2549043e77f8dad1b5604e404e8f6101aa3e7c00280d907f609e47d580db1e4200dc0dc8fa108963e6c32f80fd0856043c098802502260baa087ceff01aa3e7c7cd80d907f63eac32f8fa108963c8401b80fd085609e42588c4d1f460ef482d918c81fb41dc03f40db809205cc065810b032e13541c4811281b303547cf80051dfe02747b081391b5636b4760827704fe00bc03280550b3a1cf48e58fa7092a052c79081730746065c36885650329035677f84131f4d033e227844d1f5a413c7d4409d813a043a050c4310ea902762318ec10272027406991a301423eac1fd8fa702923c8402280052506042a050c139013a3c7c00785d523461b440df80d308c63b040008fa711c205247908045000a060c0858b6f031a120423f831709a6260c40c409d813a3c840a48fa6813b118c76081390002011406580052462147c04e8a811aa2399c267928303ca0f4c7d5800f02ce0d8c5b7898308fd027609c84631d82001406592311f4207347d48739013a0fec0cb8fa51f563e9c2b6855d096e0284701884302063e72050c13317aa399c007926718490276065813908c63b0400292310a3e4a0c1d7813312b6129a02fc073052649fc14e8fad00fa0b548d54047800a042a006c1a9089a3c0c4f88068800300040238eff016a3e6c7d2800d1f52113402f8f61035202743958e9b1f3207fc04f8087052502760068fa900be3d8436d8fa4808f00347d4805f1ec23e942ae844d008e11a43f3872b0db5011e7d284311f3e011c7d280a1085610bc3bf8fa280bf0004050809d013e314405d8eff1f3607dc02f874b013a027c0508c511dfe02dc760802f008e3e945798fe7010a3e7c7d1842b0efd017e02f8f21013a027c0508c511dfe02dc76089f114d201860a58fa680bf00347d481851eba06bc000809d013e02846288eff00e602dc760802f01763e6c7d2800d1f52113493282c705863e741708f98808f13e47d2800d1f52036c02f8f61016e011c77f800d01fa3ea202fcfa5001a3ea42268001013a15740d480611f3a017c79c80cf0a6a1d6c3c481d102863e9a067c00d090a3ea2058c43125fe23b2030c00d1f523e9436d800d1f5206a47d2855d089a1e043c488110eae14dc3ef87050cae15cc7d640479f4a00347d4844d0002027405a80b31f363d842ae804700be3e7416386db0f0205f42b688a880bf03540d489a906a612c409785350272))) (q (ReplayFast.packedGroup 6 0xab47cd82d70611004604e80031e4201ac0618f5d01823ce40088fa5006e01f43a5919300e23e848d184b11149027604e80c59d8200a43e8409d818a3b040018f2100d6030479c80c31eba06fc0088fa5006e01ec014800108323fe4031873b0e7a44348e58d3f1f4611747d08fa909222292035c0031e4200dc014806b1d820274534406b9f4a02847d380db00063c8401b80291f42038c215806b01d21d9c3ac91591f5212dc2ac84f480d73e9406d80a1077a3e8422580e308560fec0358fab01ce196424540e79f4a3e8422580031e4200dc014846f0fca1f8c3b191cb11b901ae2158fa7005200042ab855f0ab2137c7b08fa90b8606f420d82c103c63d740ab806a81c73e947d0844b01423e9c06d80031e4200dc014800100fe03f43a5875123261d8c3ab80e908d21d842ac84df1ec23ea41fb85c307f63eac32f847f05ba3e6a06dcfa500063c8401b80291f4610bc03f874b0ec603a40018f21006e3e947d38fa3085e01fc3a88757089211a426f810e813b02743e840a19f4a3e7c01480031e423e9c476874b0ec612644358011014103667d280031e4200dc0148fa701b23e7c24c88ed01421d2c008838081b33e9c32b8fa500063c8401b8fa1089603f4215842f1f460ef406c8f61255e3e947d0844b1f4e195c0148fa90ab234b42378ec10fc20e0c79c924f1d15036622580031e4200dc07e842f1f4610ac014855f242e1f9c39581d11db206a47ae841b1f51035e225843101f903167608f7d00524cd47cd40a58006416c052851501ad0296000804f086e0ef41f58fa51f4e46a40528fa90ab2113406b8fa90c3a12c40018f21005236ac27c848903f6060428582030432321c0c38f39046e05bc1ea40a5886e4562039c55d00e5027639e83a90716039a036c86d257621aa003d26b243a0e12001c0071dfe06447b0818b1eba068c0018557005207443c289f100da3e947d0844b000e3bfc0c88f6103163d740d180030aae00a40e887850f3e3e9c2b680b11e72065c0a981c70926350425884f480c310ac21b846d08d1001e0018557013a3e7c0308ec1000e3d847d28073805229a407187411f521cac052400780c23b04017809d1f3e000c014818503b23d740038f3902e633a47d28113151210ac21784271f45001e0398fa501b2001c06240d99d8200a439d8a68818b06ac014913303961e743918d3505820e3c19b83a51f39018604e8f9f000600a46d58dad1f4e3e940758f6103ba06141fd8f5d1f563e8422580d91e7212ec0d580c51e3a426c3cb82c1189a11fc0308c7a81b300141fd8197074605cc06d83d301b209e2075cfa5000602747cf8fa700a601ec28d8557005236b40e6856d0aea4c6c38a819b019a070c7d0844b01623ce40cb81531a8221040ea83fb1f564124007818d16dd02c60d28845097604143c0409d9f4e027479c8fa1076602c42188fa4816300ec0148a890eaa3b042498196813b043405887d3013a3e82058c0030aae00a484b872b061e211408d8f5c813b20847d2409187ce0a9203ac0710985011e16080ae800701d47d28fa701623e7c02980910abe3d8400180cb02a2011a001cf391f4a3e9c0588f9f1f4212ec00183fb01d63b02001cfa71f4a02442af8f6100063ea40de800103a61012048c0031f5202c47cf8fa500ea36ac6d68091022e3ce4003809c822f014c0658151074605cc08586d106262b1c26783c4813b3e9c04e810d89763e8204ec0911f4204340d5809c821b3e9c7d280292136041439d810d00c63b02086c0031f5202440de800103a502460018fa900ea3d840488197032a3ce2082d10d22660fc4008811681233b047d28f6100063ea40588f9f01c6024477f40e3805200bc534873d0e82472c395807f1a7e3b64215835681233b047d38fa503163d740d183a080073e9c7d2807500063ce40cb8ec101c602447b040e38002000c79c815115d502460d483a080073e9c01481b30972043476081052266038c08b8f6100060242086cfa7097204347d285590a4600a47d084db026625340ae8f60820b00a441840e3805244cc3b4809c81633e9c7d2807501c63ea40828f6101623ce40cb8ebb1d8102c6226855901623d7406288c88163062c0588efe820b02740718fa91f4e3e940828f39097200a40c78fa0820b01d40cb810481c700040718f61037a06bc0e9c15d03c506be0718f611f4a04160828ec081c70f2403a80e31e720ffc0cbc0cb008a054c02340e381c63b040cac071034a3e9c7d280750052001491880cd11b60fd47ae40e39f4a3e9c2af802924d6038c3a0418f9e0e27ba099c55d07061e044224105805206445488efe81d700a47268479212e3d84187809d830a3d7203acfa71f4a124c08280751f3e3e841ff80eb0266027477f40eb8976063c0a98f38813b3e8403a8f9f1f4e3e94249802913de06543e94075820a03ac7d38fa5092600a41ed84a507a60fec7608fa100ea3bfc0c88f6118e2157c0c7894c80eb00a453487410e8a1cac3ab8075096e12ec7d48f3902e63d842af8ed90ec23d74217841b1f4501d60148a690e821cb439d913300ea13d47d1855f0ab23d847d481730836027479c410581d63e9c7d28493005236ac258848114c63e84638810501e64a0c1fd83d31d82393484b872d09ea157c2ac8f611f5206440de81851dfe3d7403a830f1f46) (q (ReplayFast.packedGroup 6 0x33e19288f2818f09bc20240c5800a0dda058c0051229029e28e80a6814b0e4c82940a18d06216a04fc7d914461cc4083832905bd02763898102812b00bc544408f8b1221ba03ec589098d01ee5d780e080f300ec06b4077866e0dea039c033101e0f1a031c21f00c501b636f8da480d7120418540638bea105a02cc62d0bb649ea027c00f0022013c02c8b6e80c3003c18a405f91de264407289c480b303940c6404f801e5022021c61500861aac109404380861c540278d0c8087013c30a8715000a17e46a1816b0252118416e865523c21604865824f04ca098c82080590392071c1958041256a2e1c0218bda80b34c64796404f8bf2185438a8ae3249d0136290861f088900fe8d0843c8053286c013c01f24a90066146885c802b1ad40b885be8023125c172400989863a1a003c12b1ef63de2001c09f05ba0c8a000c0011f4200247d180031e4200a440f924b0e8a001c8e78ec0800f00247d180011f42207c3e9872d000e3d8400a855700063c840088eff030e3d740618fa500f200a47d384f7019e034a00ac0091f4600047d0881f24961d140038f61009a000c7908029239e3a2c7604001802a3b0425880071ec201347d08fa7096e3ea400080191aa207747d080111dfe3e9402780611f3d000625880151f423e9c25b8fa9004e001c7b0804d0372002400093d50f1e00fc28a850c807f3e9c25b8fa90962152a000c0071ec201340dc8001096200547d08fa7096e3ea401381e31d82000c790803100123e8c1db80790052047c01f80111dfe061c7ae80c307fe0efc0318d2b005500fe01f80111dfd00fe0038f611f423e9c25b8fa9096200240c381930a1a152a013c0071ec201340dc80031b5636b40ee851b0ad204d4098801107fe0bc40138eff095222b443f843b07d5005625880071ec201340dc8fa1000636ac6d68157026a04c417890bf004e3a2c11490ed1f4e12dc7d48569002a004402f8efe802b3e9c02680071ec206e409880bf00123e8c7d083b700f2000c79080291f3e00fc4358499018e0ff431b894711ea00542ff8f7d040e26ca026cfa11e7201640268f3900123e8c7d0881f00063c8406080091f460edc228802900021f3c3e99223212e105408c907d061e506c19b8fa91eba3e744c18c551bd501860038f61037a00247d18451005249ac39d874517c61e543ab8e970c56397c31284f925923eb2026cf391f4a10ac0048fa3000e3d84000842f085a3bfc7cf91a9030e3d740d580031e4203047d080071ec200247d1804d0ed6456c88d83d102f20b0427e8fa9037a31442308fad05920b3c7cd82b11f3101360d580031e423e840148059272d001e7d080071f4a06a40048fa300520edc7d384b7114a1f4c39588da800f00247d1800708a23e82003cfa900c23eb400080071f3a01347718017038e3ce47d380291f4a157c0588fa0809b001c0268f9c80c3001c7ce82d5009b3e9c7d281a700123e8c03c802910d1001e7d38fa900123e8c0018f21005200047d280110abe3bfc4c18fad00d63b040188007284634b47cf873b0e8a197402791410eae3e6c030808f1ae2013414e8f991efa07a48e1406b9f4e3e940048fa300063c847d0806b1f3e10b4039806c80d73e9c7d280011f52260c7d68fa100123e8c1db806b02e901b6216880a80d7196440691930fca485a023c7dd288a1e9a004c0471f523e9c7d084b7066a01ac0018f2100123d7406180111dfe00a40368f9f014a10dc7d2855910260fec27c8fab194211fc2e68951235e2f82035c0471f521024035404780223bfc023808d00063c847d380111dfe011c21b8f9f09323ef44c74047a2b23e7c282845d00063c840048f5d0186004477f8fa7005236ac6d6886b0ebe072c0238f61032610944da88d109f205e40d581ad0bce3ce47ce8ec113320e5a023c0031e423e9c0048f5d0186068c3978fa48013004477f80091f52061c7b0850708ba1fa47cf8fa51f4e011c2158d6100063c8424c803f07620f347d080738f921f943b0404780123ea428392c080133e940088eff1f4e10240018f21005215640c38f61035201cc0e887850f021e248ad879f0eae21ec79c81bf00123e7c21b87df00ee108a004c559005206a40e887890eae1e143cf87630f0210240018f21000220dc3ef800900ee011c45a40738ab6000c790802907620ef47cf8fa1093212dc04a406b9f4e3e8c0018f211d8200c40148fa50ab211340318d2d0e761d04886872d00ee01cc03540779022443422685591f4600a422f8fa11f5a12dc32c84590b7218b445284f70c5e1b6429983b91056140a039cfa71f4a1564760844d0052000c790803100c61d143ab846908561dfc27c8ec11f4e3e940018f21005200c4031873b102244342ac844d1a5a3e8420284b70baa22941fb85350a660eec0da833080d73e7c4368fa0806f0ab4164865b0f7d004603d803704fe00dc7cd807b1d8202840088055005216743e8829d054611da01bc07b018a0a7476080a1002201540018f2100d6030c7ae80c11e7202fc06c8fa5006e00a40008a8914d210ac21789f11f460ef478c841b03ea3ea47cc844d00e63d840c18a331f5a3e740da807680f700440018f2100d6030479c80c31eba02fc06c8fa504da3eac01482651f36197c0df8071234604bc470800f1301004606c807b00023df4008829d0832) (ReplayFast.packedGroup 6 0x63c0c38b6f125606341028181109e04346e48c8d0066060c055812d1a420d940a087db1ae5060e646868f113a111c3e08e8d196e0d3471f82d1036a0412086c16b02ce1aa40c7818716de06341028181109e0434631803309621a443478db522221fe46dc845f03062272086c16b02ce1aa40c7818716de06341028181109e16cc0ca812d069a22743e08c79006638c472e82d1036a043472a41958d52061c5b785b10b66059c0b58307031e06341028181109e1a2434883651cca260c845418d860606240c68263032735e42d98d8e831b12c435586ad0d5e09f41a18d3b013d061e0b3818f030e06320c7c26704e206020c6c01f031336741318e28830f059c0b583070d221a3c1028181109e09c44418fd3030715149ac41818c0a09f20bec35d008105ae0b583030d521abc0bcc041241105d618181718d5e1aa4904416f98c631e42dd8c9082d7059c34892a882cf096412d840482cb00148694153800a08d20a8cd0f0fd60c9424e41378bfe4fca09ac5bb000104ce2f9904082630dbc59e811f823e1cd2097d3570515018e03182248257149c55c412980a615fa08fc4390445005631685d70af20cdc0298015231e01648f6833310c20f1c3bc873322563f6c93c844b01f5046e1e483fc80a7003c88a805280c32b6c27780b0808f0184023411980c2511208bc06111690456030817c82270184a2d410f80c2445a086c06128a904160309264820301846f140fb80c235da07ac0610f3903ce030919a81db0184956409f813e388a075c53916f5038e02e829481bb00bc18e40d381a60a9c1568dd081a735f41518d80814f1ff435683f2813f00f466c4099866e0312047c7fd065a22e2040c01f0bc101ee06d81670cde01ec2eb8b6e80fb01f47f0865f201101f632c865b1fb901ae0728b2880c322641c380051115016e55a8387000a2842029c00526c9013600291be8057339c66a865d19e5008600c8ac90042001494183e107920c54869802b118e2862015c31521a6231c4ae4021a162006424086c91a6e1bec4dd401980320844035401b84c60aea00cd28307a61204182905b01e600ac12084811c061b4424084d92506120418283d30a3e04b40268363003209bc1388404803312040968021080e298c82d931125060f4c00d830501e600ac35686d122b207cc6c3852307920adc86c936d00c2034c02d936512ba0062026c34d2742440c12281e504ed006e94183d309020c1482d80f300a636fc5f3812d0056092c00d40218902013402986d100fa1bc434d86ef0e3602041eb808d113625ec010408189021ab4939808080fb147c1b680530da21ab4026882d1a7232942408c8b01e61c6c01586f903f2361c0fe836305724f2416d812d0755016e46390d280a70c64035404d95be1bec345401b8d9a006c047807d0a5217ac2b9404399b2336c3814027809a016c029804301ba016c013821f014d009e026805b0082040493883c923b21adc01390d28087013402d8b450d662cfc0218b3b260e009a021c04d167e014c00f80430b062d0202dc05b09c22cbc029805b09c2013400f821b0b06259c598405b80a6013400f8b3f01321c5402d8b4081332cfc04c8b3b00a601340ee851b0ade148c10d896726162d0204cc0530086013400f828703b6016e2c1821a80a7062402680fb000a272402d839f087a014a02dc05b003e2cfc81283c90522495202dc4e50d6e2d6481283c9004d014e5aa84e5167501369a5804d00a64d2c105804d269610fc8698107013e028a029c0050daa11f447c80a70716087c08a404d949e014c14e934b009a145c04c857b00820cdc00f805b0d664454313930b10b621641ef8829107603d40da82cd27c1027e08380ec80a7026402992fd00b5014e029934b0132013428b809f09d223a49a188f0813f007c4e886b3222a189c42d885907be266c414837901e9013636a80e3013215ec029801f12b21acc88a86272616495442d8861129620ec399804d0c1e163204cc57b2696007c04c8be50a3e0e544ac8bf9222a0f6442d8859105203d404f832111f1038e08a8005042d02662bd934b003e145c04c8c010db241c442d8859105203d419081ce81334d2c04c8027072a2fe204cc3c92679016e49684e91689014e9a58cd707c2014c4678a3909d223ea029ccd707a633140718099019a0f2402984830d5a03ac377801f0082384c80e805b0eee21849a740eb81c6254c66b83e1020a03ac4bf84e917f904165f684e912d503ae6628cd7013203341e983c900a6120c35686ef003e010488a901d00b6216c41488cf14360e1c7428afc81c733749a540e1800a285203bc07716ce2dbc2eb8b7880ef036c002801101ca038406f851f194a039c0718077118217740b240778a3e329488e807712da176c5f540778a3e329406d800f018a01da073c0eb0bba039c46040eb81d605940888bea81d717642ed816501cf04444b640e381be036c002801101ca038400780e701c600142088f2e81c7036c002801101ca038406f81cd029204ec0a380e3001e039c7a280050821039e28f813681c72dbc0738eb11e8a097407140e78a3e32940e691a30331038e79d85b31ea103863d28bb72811036e0c6897512d217745b740d989022a1206bca1b003e36c2069cb6f17422d9c742882720c60f940698e7516e9034e60a82a91831)))) (q (q (ReplayFast.packedGroup 6 0x4c3d08125907a083a091d3370175043615f8d9d22aa00cc0328e71181645ea07fd337000617cc70440d59b2a094470f40c7a2aa4f5c63e40c58006034c6558c9f053e329a05dcc8d04be31ba057c19108ad02ae0c88c9e8137082450f4097a22247d2033c5b316dd008e67085b3199d0026162899300c9000e001826704b60024038827100ce05b401181c502460352011c02313da0cdc6ac800118de3614711809b01260e8470f4067801204e400180230d121a4435486ad04e2181403885f304b6099c63780011b0a079c01980670e76446404b8e111c9e0d6468581731c46027c49e84e12569025e02483372066192c1698e2a80b3055c0ae8d0b1c2e388c25d809e80130024001802305da1aa4356827304e218142f98c6f1c46025c0bf88b31256016443b40978dfe1bdc37e81450296342c0b980428013000c138827304ce31bc6c2803318de356401186ff0dee1bf404b80430156002204bcd5900461bfc06f8199234600269ec8d0a800742bc001809704de002401180af18b603148d180ba818b025c13780af0006316c8578009004644ec05580bb98a6050c64240afa15e000c04b8009004602bc05d80ab19f205146b540bb8dfe331c0cc813d234633e2057d0af0006025c00480230dfe05040a380af0332468c66140afa15e000c04b8009029a05040118d1b01571bfc35686af234608f2004c26f004602ac0c48d73191a00242ab80331b2e07bc69081a323463512055c6a91256003c427409780061aa48578e29012e02bc05c8c6f1ab21bfc37b86ad0dfa1abc0558147037e08f402140af9c52008c346868904b2000470b85b30b9e1aa43568b6f1282388a04bc6a9215e38a40018023015e02ec04b8259000203140b58b6e818b007c71440bba15e1aa405c40af80061aa48578e29004602bc04b80b9803e24aa057c68d0d1209642e740979ab21bfc37b86fd18de02ac0a38d410085000e34686890176025c71480b9003e000c05785ab1c2e173c91c824f04b2117c6c28c6f2872386a057c0bb012e42bc35480b91c52007c001844716de05ac000824f04b2361463781e31c3e155c907921d01fd000e3468689113a02bc7248003021902e601186ff0d121a4434781bb037a06e40db835f1c4a142c0ec80ac812f42bc3548257018a025c05d86890d222a649cd812f03760d9204bc2570d1a1a242e786a901722dbc857825703b2155c062833704de098c06381250326025c63185b318f1025e907873b0e8a44643ab8096824b36f42d98e54812f03fc2238097089e227483d90331b9903fe3548b6f0d5611bc2eb8b66818f062464680c70066195c44e8447051e39f205cc0230171002635486ad001103e608b873a8173009c05ac01f1d0d02b6354804101fd02ae0938d0a804702ac0208175004617cc07c8661004616ac258868d015a0c2405c80b52082095c1278e1f18de32bc6c28e1700720d12056c68d0d1202b400140f9815603e409281c50392422a092c2fb075903e607c80230d1a09c412b904081f302ac06ace110d5203e2055c7bd004702ac01186a901aa09c43258166821b1a2434886a905b60b741ae92b51742390a055c0d50046096c13880ab282a1a4402090c5002a388a055c6890d220b6c0be40158d5a1aac35488890b8e178c9b580150081008e01180d50156031e354864b021902ae01180d5024a031c35480ab1a4e4ad4708416b8b66385a055c6a9015641ec0b3cba11c55049e63781411ab1049635586a901aa049434486ad0d1e1014269812704ca09641378d2500f608ea092c02301aa1aac354868f024a191c85781671de2060c14c816a83070c0417d906482d71abc35586a900221a243488f0d02d60b6c16c835d175a098c6d0818184122d9a0b5c6ff0dee42142ba416789621a24354868f018a2a1404f4125818e38a2086cba11d25026e0f38acf241d008e35680d50d561abc00f864b1d260b2c01182af05ae367404d812500820cdc0298e2910b620a441d89a502ce286c104825704de372464682d320661e4c8e587c3021a32fa0b3c57905061bfc37e86af0c6a18943098e1314b62e7420483c90412110c15889f4824b05ac31a86251869026e00f864b1d261aac04d8125184d026e00f82d705061ab43258e9305960bb437f86fd0082014c42d882910762dac709888f18ba0f2404d8409088604361588dde80470354356801f0c963a4c16582ed0d561abc6f38023021a286c6138c3d18720e2c359911513ca216c08e8b8f1de6228c22a410d8d560434092c61b1851043635682cb003e1abc020805310b620a4447809b003e1824020805310b620a42c982051c260f2441d843313ce0e2c528409b972a08ac5c84023803e1aac35780230c6a15f43128c3514b60104029885b105220ec1c58e13111e34644fa83c901362e72011c01f1bce1aac3578a1b02d60104029885b105204740b38125004606042a3810c83032e5c3168b98824b010400f86af14360e2c19b8de705b204946e44023815e008c05a8cbe82cf07ec0864023859e0fb4646874f1cfa00bc011844f01f90436355816b021a11d40b3416b863630ba0b3c6af14361ad400f80410af2014c42c8725064241c2086cc130c5a304206ac16b021a059c354826f1c52385c00085b301a905ae139810c825b065c04f410d82ce1a2434886a902d6) (q (ReplayFast.packedGroup 6 0x1abc00082c505de0a74023838b143e47b450b40478d5e1372017c00300760054008802f04ee09fc10285f30002014435786a9143a1ab45bc804d12522db427780e50d6a0c9a017c015002200ec023802f0d521abc50e86ab0d5a013c427833700e62de40268b651252003c02980e501410146162813900d21d0c3d7805105e5013e01d80150022011c01782c5009d00be6de8d4f010600d4017807f1b66328c09c915500d237046dc87450abe1124541408380ca1d0c3a287af0eae1f743ef8daf1b8a020c1b5886705ee3732041c84f069a34040a0892880ff1aac35686af005a00c401a802f0066333c6d98ca31af2042c0c5808f216e0baa023c03b002a011c028807f00ca1d0c3d782f880ff00c401780330156332a023d341008d01e6017881680a31abc9a24047800600ec00a801104ee00041628047009f04e439f8068808f1abc50e86ff0dee1bf4023804300620e2c18e40478d561ab4357805102160d0c0c8829d01ba32ba01dc03b0106313c03f8c810dee1aa468f8c6f02be0dac6428c5b0abe0104611403b8106313c03f804f18ee00540088c63058a320435686af239a00ec64480471922113c042842b085a10c463e8c4b0842106c025819109f2315c05f80cb27ce3cd2023cc810022318c00a82c5009e31dc03f8083189e00ec6448c6f0d1a1a2463c8289089601e44ce8c4b18e606440238c5a810b31bc0418c4f00fe00540088c63058a320435586ad10fa11ac14e87e5011e44ac62f83c7066e213a01dc44d021e316c0c88c4b086200ec07e408380fe013c63b86a90d5a321424c803d179e12c4013407f9902005432f8c8d0be619743258c9080ab0d94427404f99020054027865f01363232027c015009e015403f8c4b0166004463182c519021aac35682f30f52472c0418211010a10ac21782eb112231f2042c0030dfa01fc6408015009e312c02a80b30022318c16282f30f52472c3d8875701060aec43e80851d4a11248508c9118fa16ac88540838d5e1aac3568e6b0856020a059c6ab053a0a8c1178c6680ff013c6af807f1902455463e80150022318c162865f05e61eac8c98c790b664f5a04dcbdf009d01fe0278055002a1aac14e822f0542319a027c0150022318c1628c810d521ab46428c790896013c03f809b09624d1a04dd15518fa321435686af007a207c627919322da062c0c880f301963aa204ac017057101fe64280030022317c63180150dfe1a2437b86a90d5a1bf434782bf18960ab44c688cb118a0f1c2ba84b1066e153c847404f8022000c13d807f02de318c63c85bb04ee17cc2ea8c5f07920054162804f0812455488589cf1896319c01c80950f520bba04ac1e723621c9c09281ea809f0dac640844b190a00540088c63058a31f41db8095007a2294627919302be055402780f2812b321437f86f70d1e12c425d84b718a632240ac878f038e11842ba829680ff004463c8c6318be079c00a8d63076a1e6c625924b018d00560018dfd18d6026c3a0872b00221bfc37b86a90dfa1abc03f80951bda02cc49580c304f617cc70080150aea064415f88fe81871aa449586af000637b413584111c1102ce001815502be38046838f1b1aa902560018dfd18d600446d3807f0166000c655809b0e7a472c4f886ab0d5a1f4454880951a7e0a746fa842b1bf20ef40bd839d231a3814069844d01f642946f840b3800633546fe8c6b0022369c05980c3000637f4635807f0dee347c3548b5d000637b4018809b0e7a0ea406a8d07018203a470080ff89be00f206ac00302b238042af8d5481870104001836b1bd902ce03f86a91256000c66a803101361cf41d4873b13e202cc68380c101d202ec0018e008177138401e40b38006335405991a3096200f470040b3800637b466a81cb1a5e44ec06180b30372439c6f882d1035a045453281131c0a374400b8e0c80ff026c39e91cb000601fc66a814b1c0101fe09c80030d561ab435791cd017632ac01788ed00fe37d421589e0817704e435686af0006012c0c880cb1aaa0504683409b80061aac35686af23de37d49078e8f00ca01a46c08cab006204e466a8ded011e473404689e0809f314c0d28c5a802700440018c811b7a37f46ca83f91cf1004600986ab0d521abc027809b1cfa004400f80d50302000c0918013009e026c73e80bb01aa483c3a187af04a237f437e8127057218f41a5833b1c6d02ee0278e1e8137097c70f404f81760434027829d2146097c00186a901b6007c04d812f1b01026e00f809a81b7000c7048d9d053e379a027c10d04be02ec001812300261aac35486ad0dfa1abc07f863d06960dac1a78101003e049c02780db057e0414097c65f16f104160018cd51a0e06440a08d548203000c7048d9d1c7e348401982c703620404749910b1ce2112408240ff821a097c00180130dfa02ec15c812701fe048a093c6ab0d52007c78640ff800638246ce80ff0c963a4a086c0bb0006048c0098ded1b0a03fc3258e2a81371aac35486af01362d9a05dc00304a237b412882551c52007c32f86a916f1004e99b80bb0be6000c00993370b561bf473e8e61080238a4128810c81ff00cc32e82c9055639ba009c0030246090c07f93370b561aac35785f31cfa398491c84010896188c1e489c1181e367401980650e761cf4886872727ae39c48aa90a31bce) (ReplayFast.packedGroup 6 0x3a1c32d8e5909b248e42d78b6f00e2039c2ca40138b5e2dba008c5af1679003600482751c45002e004800d04d2002c00b803d09620054009800d0012000c35586a90d5a1bf435780111256130c0a484e314622ef413a806f1b3a00ec6b9820903b2025402f4017802a007c006401580161754006800900061aac34686890dee1aa437e8679002a173c0388076802b0974004400b80260034004800b002a09746e08e870d1a1a243548e590b9e019a00ac00d04ea0022005c00d001209d400480030dfe1aa435686fd0d5e004400a82bf0016067c0378023098623140ec80c5002e3e32011c0090d5e1ab4037800d04ba48c40658025239a0114344869101e2260c02a400b8dfa000c00a82bf0022004c00680090dfe1aac34686f70d521ab422b800b1196231412e867702663c3200ac01100121bfc34486f70d521ab437e86af002a115c0c89231032e22ec34340158012003412e801300061bfc355868d0d121bdc35486ad0dfa19e42e7807b16de15d40c880228017000c6658cd5055a002a009c00d0026005200fc0310011004e00f8f8d003e0034004801302c600b200fc6230a4600bc00f885c805f000c37e800d0012004c13480b7037a005c15c81630d5a1abc0178411008609d406d404391e213bc4e3402f801a0056004801302c61abc13a84111d0d004e00680090dfe004c01780df008600440cc8015234609d4258803d1d0d010e0068009001e01c4427403184ea3a1a017c00d001200bc0ad8161228500be0098009001a1bfc37b86ad0dfa00544278275001e065c22b4015801a0024344869105d23b944274013801a004c00a86ad00121bfc34486a90d5e1a3c008819f005e062c0cb82750a16135c03a8e871d06003c056401580261ab431180030d561abc00a80311c0235ac7418e77035211346b78b29142a03940e887810f121d5c23483cb183e0464833403b9d1a3a1c73084b7007900c635684991cd22ca2017cceb005b1a2435486ad0d1e134c2614015802a1ab400486890d521a3c2698074802b002472583fb0169004e37f86f70add003600680090d121aa435686af0d1e388c00884c30962136404f80cb246100460388008801b387c0018ded0c46002437f86f70d521ab437e86af001a38a41fd8e170aea3534711856b1c2a02dc02c80170a463754008892b192632bc0c8826d0086361415c829f00bd00460048e230d121ab4347885d10ee1c2c09684d8801b000c6f68e1f0cbe0034354801f16f1003600186fd1de9002600480030cc500260168009001a057c37b86a90d5a01340088ce71cee03fc05d8d1f16b900460168009001a00ec09c80690e861ebc01780150022197c0ac815f06d61bdc35486af1a3e004c01882c505de0a740bc40319b9209ac6bc40138d121aa435686af0d1e0aac17782c5199e370426c832501210036016800906d604e401d8015002201040b8829d00d21d0c3d782ef01260b142078d4e801300b401780030076005400886af0012003401880650e861ebc009827b0baa17cc0238d671b2a051c0674047806201943a187af0d52011c6a780511a95011e32e86ab0d52051c495812910b620a40238971221e41a2023c6ad0d5224ac35788f300060e2c19d9069129225e447889a5193a24e2009c6af04d6004c32f8d731b92051c16288f711e5004e3548d671cfa051c05c400d801200b4017803b002a004435686af002609ac0068d6719ce34ec0658d17028202c2006c6ff0d561bdc35686fd0d5e197c32e8d7308ae37247498d3b011e4d9c06582b3010e34846f387cb0282003471f89831d19004e004802d005e000c01d801500221ab4357827b0baa17cc0098d4f00fe35e466780650e7a472c2068ca30096032c9ec8d0080270b14009865d00061bfc35586890d221aa435686fd0d5e01cc6a58da11996013c4278d8906ca069c06583a10096042c8b68c09011623340238b19045a2c82027cd4b0dfe08e44ce8cfd1b3203e494240138d52004c6de4009805a00ec00a80110d52013c6de800919ce01e40c88d95126a32e2004c009002a00440278dbd005a00ec35586a900ee39f4135801380a23652004c011009e36f4016803b002a16ac00980790012339a03cc6ab0d5a023c0c8829d00f232e2027c0110d1a1a24064804e80131aa401880990011013e00a802f0cba197c016803b00221aa4027864b1b9a01446d040738d52014604c8072809f1bfc37b86fd04d63724749804f0e763a3c0328cbf006202ba027c2c504d6013c746844d022a20ac07a8e3f1a8a06cc8568d20809f44641358461109e0cdc29d91071bcd00b601780030076005400886ab0d121a4435686af04ee09fc2f9804f1c3e000432e82c51c5600b439d873d2266472c04280831c4a26741ae80511a7606441a18caf053a215a028c6ff0dee1bf4021809b00a24262041c44d0105026e00086890d22342c1b080c1027a2dfc70881bb1049021601687430f5e1cec0088015007600bc001827704fe17cc0278e1f0cba38ac00082c50d561a2434886ad0d5e35641778117053a38941a1899d1a7638441ae8b050f96342a016c011002a00ec001827704fe17cc02786ff0dee1ab437e86af1d1e01940348caf005a00c4021810b03220d1a041c82b01ea34cc0d981851a16468c028c4b1013d013e09c80690e861ebc10286ab0d52))) (q (ReplayFast.packedGroup 6 0x16c490804d08e61b0442883cb23fa185c48c4001800202dc0258077018202d4013805500560044003804f124201bc5aa85d716b501be1408168809f012c008804f00ee0e9c7b7404f809600ac9e680b50146009c02780e30022015403b8ff31ec62b747fa8f411fee050c32c8962800f004402a80870df602d4013804b0056028c5b68233000e038c0278ff50cb23fda003c0b501462db459e80070c9601ba003c02b00aa009c03b80a3016a001c32c8168800f25d44b08659000d004602a8087009600ac05a8011012a02740548b41017a2dec27388ae8153015402580770182001c2eb8ee0812b012c05190388023015405a80270146013c0088ffd201a403c2d7865916d90046025802b279a02d40518027009e01540438077012a02742af8f651eda3cbc25d8010812b3dac0b4855f1241014e02e8052809f013c669407780aa01da020c07d09b2136c020803081170e8c84840778146022c05c80870df601dc34b809526ae4d5406180a9213202d41bf86f9044a101400f825304b23032061c009036e474c2024095812a01da060c07300ee1a5409b8224817f3ab451040bba096050c7aa406389da0132001c0630005027604e80028173238400140b785ce000a05ac665000502ce1008002815f34dc00140ad9a92000a055c81d000502a65e48002814b4c6c00140a38dd6000a050c88d0005027e47280028137432c0014099a5ca000a04bc765000502561b9800281270df400140918e42000a047c5e90005023638c800281171bb40014087a10e000a042c6e50005020e371800281031c4c001407f8dc2000a03ec6c9000501ee363800280f31c4400140778dd2000a03ac3750005000601580010161012e7338002807339cc001402b8006181c857400180060004763813905ce00ac01c8f43028a400a01cc0031cce4262015c0011d8e01d47b34001800600140008f670272400c0a181491e863c940659231002a399c82b40018006000409c80052406009c8e98e8b037a06ec802835b04920dfc9b19364804f08a40014001800608a47458f4300020644792813f20050006001813923a606f48028e8b1e863c2c01580391f160b9c3038253200e400c3758ffb000212e4013402b9e1604e48e981bb1fe206f48029357016e4e6c83c8f5f034201dc000826104a609648038f8b1fba012c206802b058e05dc3df874720123f4432b80f51cc62ba203bc0030272474c0dd8ff1037a40147458f430672199480186eb09720dfc9b182e7152d01d60a6900280e717f4001406b80d62852038cbb1010101be7a490110972403a034c0030bde2622033c51f20ae4b1c254406189ce138c594405f89ce14947bb40598be2000a02bc60300050156303800280a707240214051806e003c0f2404f815242f201fc627014a04ac958402188e61af43924019807e4abc0044015800a006401080148033006465286fb1a6d01060de804080331b2497086c901b2001473380190029012e7858fdd055a3e2a023c00f006e12a2022c1bd20fd010e27c8554808313e42a840098a16002201fc50d001100ee28a8008806f1444004403189120022015c039006d00a626f82e2804f16cc59e4003800a000c18a401580064822007c4830011000e112803f02ca010402988630f22216c4048829001e00a401884830012120423882250a3e0054102800300621a94014820518ea4762001c04100a6216c41d80290062120c00486a50d421a7434b8003044a15ec6cd828300ae00aa00acdb10b320f2411380d70d06037c2578027002900ae7e282410055005602d8b590a4a0052018c0410052326c007805310b620a41e480051c264762014c0290081000e00181528053000c026815300a6216c414800f0cd619ec029885b001e0f2c08e80050051000e01d804100a6216c00782250daa00c4001820508aa0f2417f40038a4202340ce861f05fa000c870922a80630894018804100a6216c1c3883b001e037c34182051de60a0c04685210c3e11042048c5d157d00f6072804c80770104029885b1076003c1128031070e20a401d86b307222afa01dc0310082014c42d8225070e02c4009883b1052003c56d806101ca18341c88b0880630104029885b1052001406b82051076286c112857b001e0bd4709401d803a2c8a017c1070e621f6467b80a31412075a016c2b50f69000e00182208057000c0f84025800618a2011c0030e05007e1d381311036040c81c85251cb5005e36289d6802b140493a856280270f6c0028455139100360028f2280174c249754009800a177a001c00900261ab4001819707fa0024038800d00161a2435486ad0d1e09d42f982611c56385c26c801680070024038800d00161aa435680030962005413a85f304c238ac70b8017826a22ca00ac01307f9000e0048013001a002c00186ff0dee1bf401e809f19e6337c015826904ba09d46658ccf0212115a009c00907f6002c91c800d0dfe1a2437b86a90d5a1bf43478071002a12c426c803d032e33cc670845720a2004a00ac00900e20fec005923900061bf437b8671001a1aa4356817f1166025c12e807d1c51003600580030dee1bf433a800d002a002c00486ab0d1a1a2435486ad1d0e01c40cb8e2319d609742e58076802b002c00186f70dfa19d40068d1b000638040058e8900121aac34486a90d1e) (q (ReplayFast.packedGroup 6 0xc3423981111f821dd43dc87f7029e368c00b84c909960fbc07d89f100ca00cc01a802d236d004e00a8922801b012c0018a750002013402a800900f2012c0068bbf04190036008838b002600341e58055001200dc03c80af0096265402d85fb005229ca009c04b14d500460088a151442020401588f300960154057800900260054035924f10ce4f347568f4c802300040018a17005623cc0268011079601545068009012e02643118a21071a016a008c00f005623cc510809900020134276805b00260042001c00300e60022007c055001300ac05880050002003c01e8008801f00740078337017d003e00f800f002b000400a804c801f007400f8a1d066e003c00d802100ba01244268139066e426401180131eb1008e09c83372132008c0888a1080473cfc32d8f5a804304e4007801d066e007c84c80131e99007e0078139003a0cdc04f809326ae013c020400f8272007419b800901be003c04f80930df6007c0a4813f21220e9c798401f801e024c37d809f0272007419b800901be42441b8808900d2288409c80df066e1bec8489353003e04ec50c8f4d006e07047ad401f874e3dc2007c009003e2854007800100860184514400f80020134510800f00b5007e0409330803b012c4fc400f8ff604ec68840098002002402580051436003c04f80bf26ca4b7400e8a0113f627f49778ce4803b0004007809f000a012c0048a1b017e4d9496e801d145e28a467288730f760da4502401d801e027c002804b0012286c05f936525ba00740888d9f0fd6418c3db8709067a188c118916e803b003c04f805a801f00240078005009602fa00cc0010099003e02583a7000204e4002801f25a6012c0078021011e006400d939b26ae0dfc126935502610066000804b003e003c00480050042023c50a8a1d027247340ef808700ee48c464e80d1019a0064048864b00e1006637d801d003100860008005009604e404986f90042008c78f80268047000403e80050272077c45d92308043000400292d327360644914829b00f60aea00fc0010012001450a80631e510056271805a8027001402589f90222016a007c005130e0026004804b070e297a006c04b14fd00265f48001009a0c7c00487eb1b3e016c04f800d09da3c8a006c001009a046c73d400980021afc026830d0f6e1fd40068009013e016c01081111b46005c23984c907360e640f684cb0a6216dc0764009800201348de8e5300b60c7c09c90fd23b2418c19b803f256200c401d852300110036000804d063e138c276805b013e3c8a004c07d048e0022000c04b0072004c0178001001a147c0228523002a07842ab83e9001e129c1e4801f01663b84048903926ca0aa401180051392186487e401f80a600540068557008a0fa4023808f074e00ac05881df00a2007a029c01500b5011600683a71ede0114009800d002a206c295802f26c9011600683a71ede0054022813900ce0034009881b09ce3d5c0888a5f14fe00bc1c38eac808b00341d38f6f005602f201cc51f000200e4253869700aa0212006c045001a015402983fc808b011407091bd008b0004197401f83be139c03b808701120112000c04b005601b400f801500ce00140098001003b02041f4807900de0e9c7b780bd1036007405f805f0a4a0e1c05d8a5f08ca03aa000c01300da0f4c1f1802b000a1bec378807f0df2003c0238019019a062c81b80011b160af44e4407181de139c02d406d81060ff2035c08b080900de01b862d0c46012c0028a7b0156083201bc635083a18d43168b7300ae01b42dd85b100d615e418683370c6a18b435d80370e0a0ce45b9807110a21fdc26680758132016a01bc06d0b6201ac31a862d00ea1ee443886bb061a15e401b804d012a016c04c8b72812b15e418686bb08e60d440108150806f42d41a0801500b612fc29790f5001e00dc1e484a680eb01b42d8806b0af20c3419b86350c5a1aec4288b7300e3026402d847b08e60134023808f00e240f425a8f5280e313042598f5880db01ac2bc830d063e18d431686bb00da0cfc3dc873710a221e42388071009a11cc02d809921f901c600a851f00b6129c8fb8039014a2d62036c3370c6a4802035c38b0c6a18b4311806b16ca02ac4d8406b80062dca022cfb3204640ac7c88fe3202e16cc73c865f00e1010e276806a807300ac00fc51f008612a434b808d0036014c1bf8015008e4d5c01c81b9008a006c0258055080a022400f4039a3a600e2029c0430a3e12a434b80550141010e1e9801502e601d4252801b00720fec0438089009600140c28095008602b48e9821d003d010e00980150036148c0de80530086118422e867300da027408f895e813b0e1c05f406d80da3ee408f801d017e102c912406d95fa2cf457f8acb1606102c03640958a3e004c00c4001814e0002047d0590001022e89e80008113097400040838106000203fc07f0001021e137800080f7098c000407784d2000203ac15f0001006e02c800100ea01ec042808100364d5c07b808680370004112800500f60214040939b0df201dc0c892d30536006c914407780f60214040939b26ae0894025804f00ee10d483c86fb033a0224090807b010a02049ab8087811e4a7203bc00104d21012037c0811e45013e04086fb0115009e37d823d26a5004635e84730a56395a003c57900f2) (ReplayFast.packedGroup 3 0xa000c0038059001200044e4800d177d001e003895e8003000432b800e8003001c000800900b22db2000c001001a026402d805721a600440268007139218640098b1b16ae002c5b84013801a0242008c00701362db40468693004a1372006c07901060022003c055001201d4003801100aa0024015801909c6137c00b8920800f004c006805500220054000800900f202bc361830d005624b400380178bf61e3200ac055001201e4057800d0022006400a805a802700040068055001201e4001802b002202bc009892300b6013400ac0e50d86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43895 : (runProg 6 (evenMask 217) (s43895,get4 s43895 0) p43895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h28 h30 h32 h64 h69 h78 h84 h93 h96 h99 h100 h104 h108 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s43895 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R (R Z7755 u28 28) u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5324,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u104 104),(R Z5815 u127 127),(R (R u100 (R Z1867 u99 99) 100) u104 104),(R (R u100 (R Z1867 u99 99) 100) u104 104)⟩,⟨(R u100 Z2709 100),(R Z6518 u108 108),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3998 u32 32) u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1022 84),Z5455,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2112 121),(R Z6010 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),(R Z6688 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z482,Z4797,Z482,Z482⟩,⟨(R u84 Z1220 84),(R Z5579 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6182,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),(R Z6978 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4901,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u30 Z1455 30),Z5718,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2535 121),Z6358,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3469,(R Z7508 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,Z7785,(R u65 Z26 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1919 u69 69),Z5845,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2821 u117 117),(R (R Z6552 u28 28) u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4427 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1078 30),(R Z5495 u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6048,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6731,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z523,(R (R Z4831 u32 32) u96 96),Z523,Z523⟩,⟨(R u30 Z1293 30),(R (R Z5606 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6226,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3321,(R Z7097 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z705,(R Z5232 u93 93),Z705,Z705⟩,⟨(R Z1578 u32 32),Z5754,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2607,Z6398,Z2607,Z2607⟩,⟨Z3521,(R (R Z7590 u28 28) u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R Z7830 u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),Z5395,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1974 u104 104),(R Z5867 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2843,Z6596,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z389 1),Z4582,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,(R (R (R Z5518 u32 32) u93 93) u96 96),Z1129,Z1129⟩,⟨Z2204,Z6100,Z2204,Z2204⟩,⟨(R u57 Z3032 57),(R Z6808 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z551,Z4863,Z551,Z551⟩,⟨(R Z1364 u28 28),(R (R Z5622 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2431,(R Z6280 u108 108),Z2431,Z2431⟩,⟨Z3355,(R Z7248 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z5268,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5779 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,(R Z6434 u108 108),Z2644,Z2644⟩,⟨Z3610,(R Z7627 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z3862,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1006 84),(R Z5422 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2023 71),Z5976,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6646 u99 99),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z444,(R Z4730 u127 127),Z444,Z444⟩,⟨(R u71 Z1169 71),(R Z5553 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,(R Z6142 u99 99),Z2245,Z2245⟩,⟨Z3104,Z6888,Z3104,Z3104⟩⟩,⟨⟨Z586,Z4884,Z586,Z586⟩,⟨Z1391,(R (R Z5638 u32 32) u96 96),Z1391,Z1391⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6324 u99 99),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3413,(R Z7413 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z802,Z5300,Z802,Z802⟩,⟨(R u100 Z1752 100),Z5797,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6476 u104 104),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3689,(R Z7696 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R (R Z7762 u28 28) u104 104),(R u1 Z12 1)⟩,⟨Z882,(R Z5337 u93 93),Z882,Z882⟩,⟨Z1871,(R Z5822 u127 127),Z1871,Z1871⟩,⟨Z2732,Z6526,Z2732,Z2732⟩⟩,⟨⟨(R u78 Z290 78),(R Z4046 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1041,(R Z5463 u127 127),Z1041,Z1041⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2949 121),(R Z6698 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z486,Z4807,Z486,Z486⟩,⟨(R Z1232 u96 96),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2342,Z6192,Z2342,Z2342⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6992 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z5198,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5738,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2548 121),Z6366,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3475,(R Z7522 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R Z7791 u108 108),(R u65 Z33 65)⟩,⟨Z908,Z5373,Z908,Z908⟩,⟨(R (R Z1923 u69 69) u117 117),Z5854,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2828,(R Z6562 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4443 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1084 30),(R Z5502 u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2185 u108 108),Z6056,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6748,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z531,(R (R Z4835 u32 32) u96 96),Z531,Z531⟩,⟨Z1316,(R (R Z5610 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2406,Z6240,Z2406,Z2406⟩,⟨Z3325,(R Z7141 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5237 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5758,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2612,Z6408,Z2612,Z2612⟩,⟨Z3546,(R Z7594 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,Z7842,(R u65 Z65 65)⟩,⟨(R u84 Z952 84),Z5403,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),(R Z5872 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2858,(R Z6612 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z405 1),Z4595,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1139 7),(R Z5535 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z6112,Z2212,Z2212⟩,⟨(R u121 Z3047 121),(R (R Z6844 u28 28) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z559,(R Z4867 u127 127),Z559,Z559⟩,⟨Z1370,(R (R Z5626 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2440,Z6292,Z2440,Z2440⟩,⟨Z3373,(R Z7256 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z5277,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5783 u117 117),Z1712,Z1712⟩,⟨(R Z2660 u99 99),Z6442,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3635,Z7631,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),Z3868,(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u84 Z1010 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5984,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2905,(R Z6654 u104 104),Z2905,Z2905⟩⟩,⟨⟨(R Z462 u14 14),Z4776,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1175 71),(R (R Z5562 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,(R Z6152 u104 104),Z2252,Z2252⟩,⟨(R Z3120 u108 108),Z6892,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z595 u108 108),Z4889,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1423,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1423,Z1423⟩,⟨Z2490,(R Z6332 u104 104),Z2490,Z2490⟩,⟨Z3422,(R (R Z7449 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),Z5305,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5801 u127 127),Z1758,Z1758⟩,⟨Z2697,Z6488,Z2697,Z2697⟩,⟨Z3696,(R Z7728 u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R Z7767 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R Z5343 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1888,(R Z5832 u117 117),Z1888,Z1888⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6534 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4310 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,Z5473,Z1049,Z1049⟩,⟨(R u121 Z2128 121),Z6026,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),Z6708,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z503,(R Z4812 u127 127),Z503,Z503⟩,⟨(R u57 Z1248 57),(R (R Z5598 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),Z6204,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3301 126),Z7008,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u78 Z689 78),Z5206,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1565,Z5744,Z1565,Z1565⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6376 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3498,(R Z7535 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R Z7813 u108 108),(R u1 Z37 1)⟩,⟨Z917,Z5380,Z917,Z917⟩,⟨Z1937,(R Z5858 u117 117),Z1937,Z1937⟩,⟨Z2833,(R Z6574 u99 99),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R (R (R Z5510 u32 32) u93 93) u96 96),Z1105,Z1105⟩,⟨Z2189,(R Z6064 u28 28),Z2189,Z2189⟩,⟨Z3018,(R Z6760 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z541,Z4853,Z541,Z541⟩,⟨(R Z1337 u94 94),(R (R Z5614 u32 32) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2418,Z6252,Z2418,Z2418⟩,⟨Z3333,Z7193,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5241 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5769,Z1659,Z1659⟩,⟨Z2620,Z6416,Z2620,Z2620⟩,⟨Z3551,(R Z7598 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R Z7846 u104 104),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R Z5408 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),Z5960,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6630 u99 99),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4630,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z5544 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2234,Z6120,Z2234,Z2234⟩,⟨(R u121 Z3060 121),(R Z6866 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z573,Z4871,Z573,Z573⟩,⟨Z1376,(R (R Z5630 u32 32) u96 96),Z1376,Z1376⟩,⟨(R Z2451 u127 127),Z6300,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3380,(R (R Z7274 u99 99) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R Z5284 u127 127),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨(R u100 Z1739 100),(R Z5787 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2664 u99 99),Z6450,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3645,(R (R Z7647 u28 28) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3882,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1014 84),(R (R Z5435 u32 32) u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2083,(R Z5992 u28 28),Z2083,Z2083⟩,⟨Z2926,Z6666,Z2926,Z2926⟩⟩,⟨⟨(R u78 Z472 78),(R Z4783 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5568 u93 93) u117 117),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2261,Z6164,Z2261,Z2261⟩,⟨(R u126 Z3195 126),(R Z6896 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z599,(R Z4893 u127 127),Z599,Z599⟩,⟨(R u84 Z1435 84),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2504 u104 104),Z6340,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3428,(R Z7457 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5309 u117 117) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5805,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u84 Z2701 84),Z6498,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3712,(R (R Z7736 u28 28) u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7779 u99 99),(R u65 Z21 65)⟩,⟨Z897,(R (R Z5347 u32 32) u96 96),Z897,Z897⟩,⟨Z1898,(R Z5837 u127 127),Z1898,Z1898⟩,⟨(R u126 Z2813 126),(R (R Z6544 u28 28) u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R (R Z4371 u32 32) u93 93) u96 96),(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5483,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z6717,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z4827 u32 32) u96 96),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u121 Z1276 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2388 126),(R Z6216 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3317,(R Z7049 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5224 u93 93),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1571,(R (R Z5749 u117 117) u127 127),Z1571,Z1571⟩,⟨(R (R Z2586 u54 54) u58 58),Z6390,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R Z7822 u99 99),(R u1 Z41 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z5384,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1960,(R Z5863 u117 117),Z1960,Z1960⟩,⟨Z2838,(R Z6584 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5514 u32 32) u93 93) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,(R Z6082 u104 104),Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z6784,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z546,(R Z4858 u127 127),Z546,Z546⟩,⟨Z1358,(R (R Z5618 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2426,Z6264,Z2426,Z2426⟩,⟨Z3341,(R Z7217 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5245 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),(R Z5775 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2630,Z6426,Z2630,Z2630⟩,⟨Z3574,(R Z7612 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),Z5415,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),Z5968,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2884,(R (R Z6638 u99 99) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z430 65),(R Z4670 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z5549 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6130 u28 28),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6884,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z578,(R Z4875 u127 127),Z578,Z578⟩,⟨Z1387,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1387,Z1387⟩,⟨Z2459,(R Z6310 u28 28),Z2459,Z2459⟩,⟨Z3386,(R Z7288 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z788 78),Z5292,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1746,(R Z5792 u117 117),Z1746,Z1746⟩,⟨Z2668,Z6460,Z2668,Z2668⟩,⟨Z3661,Z7659,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1018 84),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u57 Z2093 57),(R Z6002 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2930 u104 104),(R Z6678 u104 104),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u78 Z478 78),Z4792,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u32 32),(R Z5574 u93 93),(R (R (R Z1208 u8 8) u20 20) u32 32),(R (R (R Z1208 u8 8) u20 20) u32 32)⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨(R u126 Z3201 126),Z6900,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4897 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u30 Z1448 30),(R (R Z5650 u32 32) u96 96),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u57 Z2509 57),Z6350,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3443,(R Z7484 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5314 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u3 3),(R Z5810 u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u84 Z2705 84),Z6510,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3719,(R (R Z7744 u28 28) u108 108),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,(R (R (R Z7759 u28 28) u104 104) u108 108),(R u1 Z5 1)⟩,⟨Z859,(R (R (R Z5327 u32 32) u93 93) u96 96),Z859,Z859⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u108 108),(R Z5816 u127 127),(R (R u100 (R Z1868 u99 99) 100) u108 108),(R (R u100 (R Z1868 u99 99) 100) u108 108)⟩,⟨(R u84 Z2710 84),(R Z6520 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4014,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1023,Z5456,Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z6012 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),(R Z6690 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4800 u32 32) u96 96),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1221 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6184,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6980,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z4902 u127 127),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1458,(R Z5721 u117 117),Z1458,Z1458⟩,⟨(R u121 Z2541 121),Z6360,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,Z7510,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R (R Z7787 u104 104) u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),Z5368,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5850,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2825,(R (R Z6554 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4430 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5496,Z1079,Z1079⟩,⟨(R (R Z2162 u46 46) u58 58),Z6050,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6733,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z525,(R (R Z4832 u32 32) u96 96),Z525,Z525⟩,⟨Z1296,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1296,Z1296⟩,⟨Z2401,Z6228,Z2401,Z2401⟩,⟨Z3322,(R Z7128 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),(R Z5233 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1579,Z5755,Z1579,Z1579⟩,⟨Z2608,Z6400,Z2608,Z2608⟩,⟨Z3522,(R Z7591 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7831 u99 99),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R Z5396 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1975,(R Z5868 u127 127),Z1975,Z1975⟩,⟨Z2849,Z6598,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z392 1),(R Z4586 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2206,Z6102,Z2206,Z2206⟩,⟨(R u57 Z3033 57),Z6818,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z553,(R Z4864 u117 117),Z553,Z553⟩,⟨(R Z1365 u28 28),(R (R Z5623 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2432,Z6284,Z2432,Z2432⟩,⟨Z3357,(R (R Z7252 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z5270,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5780,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6436 u108 108),Z2646,Z2646⟩,⟨Z3613,(R Z7628 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),Z3863,(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R u84 Z1007 84),(R Z5423 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5978,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6648 u99 99),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4771 u32 32) u96 96),Z455,Z455⟩,⟨(R u71 Z1171 71),(R (R Z5558 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,(R Z6144 u99 99),Z2246,Z2246⟩,⟨Z3115,Z6889,Z3115,Z3115⟩⟩,⟨⟨Z589,Z4886,Z589,Z589⟩,⟨Z1392,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1392,Z1392⟩,⟨(R (R Z2477 u46 46) u64 64),Z6326,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3415,(R Z7444 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z809 u96 96),Z5301,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1753 100),(R Z5798 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2693,(R Z6480 u108 108),Z2693,Z2693⟩,⟨Z3690,(R Z7701 u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R (R Z7763 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5338 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,(R Z5828 u117 117),Z1879,Z1879⟩,⟨Z2735,Z6528,Z2735,Z2735⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4263 u32 32) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1044,Z5464,Z1044,Z1044⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2950 121),(R Z6700 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z490,Z4808,Z490,Z490⟩,⟨Z1235,(R Z5584 u93 93),Z1235,Z1235⟩,⟨Z2344,(R Z6194 u28 28),Z2344,Z2344⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6996 u28 28) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z5201,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5740,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2556 u117 117),Z6368,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3489,(R (R Z7526 u28 28) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R Z7792 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z5375,Z909,Z909⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨Z2829,(R Z6566 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4446 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1087 30),Z5506,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2186 u108 108),Z6058,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6749,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z535,(R (R Z4836 u32 32) u96 96),Z535,Z535⟩,⟨Z1322,(R (R Z5611 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2407,Z6244,Z2407,Z2407⟩,⟨Z3326,(R Z7155 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5238 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5759,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2613,(R Z6410 u28 28),Z2613,Z2613⟩,⟨Z3547,(R Z7595 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R (R Z7843 u104 104) u108 108),(R u65 Z66 65)⟩,⟨Z958,Z5405,Z958,Z958⟩,⟨(R u7 Z1984 7),Z5954,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6614 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4603,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R Z5537 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z6114,Z2213,Z2213⟩,⟨(R u121 Z3048 121),(R Z6852 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z561,Z4868,Z561,Z561⟩,⟨Z1372,(R (R Z5627 u32 32) u96 96),Z1372,Z1372⟩,⟨(R Z2448 u127 127),Z6294,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3375,(R Z7258 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z754,Z5278,Z754,Z754⟩,⟨Z1729,(R Z5784 u117 117),Z1729,Z1729⟩,⟨Z2661,Z6444,Z2661,Z2661⟩,⟨Z3641,(R Z7639 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3875,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1011 84),(R (R Z5432 u32 32) u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z2053 u8 8) u36 36),Z5986,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2909,(R Z6656 u104 104),Z2909,Z2909⟩⟩,⟨⟨(R Z465 u14 14),Z4777,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1177,(R Z5563 u93 93),Z1177,Z1177⟩,⟨Z2254,(R Z6154 u108 108),Z2254,Z2254⟩,⟨(R Z3121 u108 108),Z6893,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4890 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1428 84),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6334 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3424,(R Z7451 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),(R Z5306 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z5802,Z1763,Z1763⟩,⟨(R u100 Z2698 100),Z6492,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3707,(R Z7729 u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3752,(R Z7769 u99 99),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R (R Z5344 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R (R Z5834 u117 117) u127 127),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6536 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4318 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5476,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2136,Z6028,Z2136,Z2136⟩,⟨(R u121 Z2954 121),Z6710,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z509,(R (R (R Z4813 u32 32) u93 93) u96 96),Z509,Z509⟩,⟨(R u121 Z1265 121),(R (R Z5599 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2382 126),(R Z6208 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3302 126),(R Z7032 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z693 78),(R Z5207 u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1566,Z5745,Z1566,Z1566⟩,⟨(R (R Z2582 u54 54) u58 58),Z6380,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3500,Z7537,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R (R Z7818 u99 99) u104 104),(R u1 Z38 1)⟩,⟨Z932,(R Z5381 u127 127),Z932,Z932⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5859 u117 117) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2834,(R Z6576 u99 99),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4458 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,(R (R (R Z5511 u32 32) u93 93) u96 96),Z1108,Z1108⟩,⟨Z2191,Z6068,Z2191,Z2191⟩,⟨(R u57 Z3019 57),Z6761,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z543,Z4854,Z543,Z543⟩,⟨(R Z1339 u94 94),(R (R Z5615 u32 32) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2422,(R Z6254 u28 28),Z2422,Z2422⟩,⟨Z3335,(R Z7198 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5242 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5771,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6418,Z2623,Z2623⟩,⟨Z3564,(R Z7601 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R Z7849 u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z5409,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),Z5962,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2876 u127 127),(R Z6632 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4642,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z5546 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6124,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R Z3069 u127 127),(R Z6870 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z574,(R Z4872 u117 117),Z574,Z574⟩,⟨Z1379,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1379,Z1379⟩,⟨(R Z2452 u127 127),Z6304,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3382,(R Z7276 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u32 32),Z5287,(R (R (R Z782 u8 8) u14 14) u32 32),(R (R (R Z782 u8 8) u14 14) u32 32)⟩,⟨(R u100 Z1740 100),(R Z5788 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2665 u99 99),Z6452,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3647,(R (R Z7648 u28 28) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5436 u32 32) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u57 Z2086 57),Z5994,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2927 u104 104),Z6668,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4786 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R Z5571 u93 93) u127 127),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R Z2263 u36 36),Z6166,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u126 Z3197 126),(R Z6897 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z615,(R Z4894 u117 117),Z615,Z615⟩,⟨Z1436,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1436,Z1436⟩,⟨(R (R Z2505 u104 104) u108 108),Z6342,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3430,Z7458,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),Z5310,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5807 u117 117),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6500,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨Z3713,(R (R Z7737 u28 28) u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R Z7780 u99 99),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R Z5839 u117 117),Z1899,Z1899⟩,⟨(R u126 Z2815 126),(R Z6546 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4386 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5487 u127 127),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6040,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),Z6719,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4828 u32 32) u96 96),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u121 Z1277 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6218 u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3318,Z7050,Z3318,Z3318⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5226 u93 93),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1572,Z5750,Z1572,Z1572⟩,⟨Z2596,Z6392,Z2596,Z2596⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R (R Z7827 u99 99) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z941 u3 3) u20 20),Z5388,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1969,(R Z5864 u117 117),Z1969,Z1969⟩,⟨Z2839,(R Z6588 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z368 71),Z4546,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5515 u32 32) u93 93) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,(R Z6084 u104 104),Z2198,Z2198⟩,⟨(R u57 Z3029 57),(R Z6789 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z547,Z4859,Z547,Z547⟩,⟨Z1361,(R (R Z5619 u32 32) u96 96),Z1361,Z1361⟩,⟨Z2427,(R Z6268 u99 99),Z2427,Z2427⟩,⟨Z3351,(R Z7223 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),Z5776,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,Z6428,Z2632,Z2632⟩,⟨Z3575,(R Z7615 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1003 84),(R Z5416 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1997 7),Z5970,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2885,(R (R Z6640 u99 99) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z431 65),Z4699,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R (R Z5550 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6132 u28 28),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6885,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z580,Z4876,Z580,Z580⟩,⟨Z1388,(R (R Z5635 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2461,(R Z6312 u28 28),Z2461,Z2461⟩,⟨Z3388,(R Z7289 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z795 78),Z5293,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u100 Z1749 100),Z5794,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2671,Z6464,Z2671,Z2671⟩,⟨Z3663,(R Z7688 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z247,Z3967,Z247,Z247⟩,⟨(R u84 Z1019 84),(R (R Z5440 u32 32) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u57 Z2095 57),(R Z6004 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),(R Z6680 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4793,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1209 84),(R Z5575 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2306,Z6176,Z2306,Z2306⟩,⟨(R u126 Z3202 126),(R Z6955 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4898 u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u30 Z1449 30),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2512 57),Z6352,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3445,Z7486,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z5317,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1860 100),(R Z5812 u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2706 100),Z6512,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3722,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R (R Z7760 u28 28) u104 104),(R u1 Z6 1)⟩,⟨Z864,(R Z5330 u93 93),Z864,Z864⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u108 108),(R Z5819 u117 117),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u108 108),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u108 108)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6522,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R Z272 u14 14),Z4018,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1032,Z5459,Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R Z6014 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),(R Z6692 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4803,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1224,(R (R Z5581 u93 93) u117 117),Z1224,Z1224⟩,⟨Z2332,Z6188,Z2332,Z2332⟩,⟨Z3231,(R Z6988 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z679 78),(R Z4903 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1461,Z5723,Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R Z6362 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,(R Z7518 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7788 u104 104),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z5370,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5852 u127 127),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2826,(R Z6558 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4434 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1081 30),(R Z5499 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨(R u121 Z2963 121),(R Z6738 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z526,(R (R Z4833 u32 32) u96 96),Z526,Z526⟩,⟨(R u30 Z1305 30),(R (R Z5608 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2402,Z6232,Z2402,Z2402⟩,⟨Z3323,(R (R Z7132 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5234 u93 93) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5756,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2610,Z6404,Z2610,Z2610⟩,⟨Z3524,(R (R Z7592 u28 28) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R Z7834 u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),Z5398,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1976 u104 104),(R Z5869 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2850,Z6600,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z398 1),Z4590,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6104,Z2207,Z2207⟩,⟨(R u57 Z3034 57),(R Z6839 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z555,Z4865,Z555,Z555⟩,⟨(R Z1366 u28 28),(R (R (R Z5624 u32 32) u96 96) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2434,Z6286,Z2434,Z2434⟩,⟨Z3359,(R (R Z7253 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),Z5275,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5781,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6438,Z2652,Z2652⟩,⟨Z3632,(R Z7629 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),Z3864,(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u84 Z1008 84),(R Z5426 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2044,Z5980,Z2044,Z2044⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6650 u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z456,Z4774,Z456,Z456⟩,⟨(R u71 Z1172 71),(R Z5559 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z6148,Z2248,Z2248⟩,⟨(R Z3118 u108 108),Z6890,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z593,Z4887,Z593,Z593⟩,⟨Z1393,(R (R Z5640 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2478 u46 46) u64 64),Z6328,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3417,(R (R Z7446 u28 28) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z811,(R Z5303 u117 117),Z811,Z811⟩,⟨(R u100 Z1754 100),Z5799,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2695 100),Z6484,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3691,Z7704,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R (R Z7764 u28 28) u108 108),(R u1 Z14 1)⟩,⟨(R Z886 u20 20),(R (R Z5341 u32 32) u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1883,Z5829,Z1883,Z1883⟩,⟨Z2738,Z6530,Z2738,Z2738⟩⟩,⟨⟨(R u78 Z293 78),Z4278,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1046,(R Z5469 u117 117),Z1046,Z1046⟩,⟨(R u121 Z2125 121),Z6022,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2951 121),Z6702,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,Z4810,Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5585 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2346,(R Z6196 u28 28),Z2346,Z2346⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6997 u28 28) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z5203,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1553,Z5741,Z1553,Z1553⟩,⟨Z2560,Z6370,Z2560,Z2560⟩,⟨Z3491,(R (R Z7527 u28 28) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3780,(R Z7793 u108 108),Z35⟩,⟨Z910,Z5377,Z910,Z910⟩,⟨Z1925,(R Z5856 u127 127),Z1925,Z1925⟩,⟨Z2830,(R Z6568 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4447 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R Z5507 u127 127),Z1088,Z1088⟩,⟨Z2187,Z6060,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z538,(R (R (R Z4837 u32 32) u96 96) u127 127),Z538,Z538⟩,⟨Z1328,(R (R Z5612 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2408,Z6248,Z2408,Z2408⟩,⟨Z3328,(R Z7167 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5239 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5760 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2616,(R Z6412 u28 28),Z2616,Z2616⟩,⟨Z3548,(R Z7596 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R (R Z7844 u104 104) u108 108),(R u65 Z67 65)⟩,⟨Z969,Z5406,Z969,Z969⟩,⟨(R u7 Z1986 7),Z5956,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6620,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4614,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2215,Z6116,Z2215,Z2215⟩,⟨(R u121 Z3058 121),Z6855,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z564,Z4869,Z564,Z564⟩,⟨Z1373,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1373,Z1373⟩,⟨Z2449,Z6296,Z2449,Z2449⟩,⟨Z3376,(R Z7261 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z758,Z5280,Z758,Z758⟩,⟨(R Z1734 u36 36),(R (R Z5785 u117 117) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2662 u99 99),Z6446,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3642,Z7641,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3880,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1012 84),(R (R Z5433 u32 32) u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2054 u8 8),Z5988,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2911,(R Z6660 u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z467 78),(R Z4780 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1182,(R (R Z5565 u93 93) u127 127),Z1182,Z1182⟩,⟨Z2255,Z6160,Z2255,Z2255⟩,⟨(R Z3123 u108 108),(R Z6894 u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z597 u108 108),Z4891,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1429 84),(R (R Z5644 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6336 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3425,(R Z7452 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z825 1),(R Z5307 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,(R Z5803 u117 117),Z1779,Z1779⟩,⟨(R u84 Z2699 84),(R Z6494 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3708,(R (R Z7734 u28 28) u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3753,Z7775,(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z894 84),(R (R Z5345 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,Z5835,Z1894,Z1894⟩,⟨(R u126 Z2809 126),(R Z6538 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4319 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5479,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2138,Z6030,Z2138,Z2138⟩,⟨(R u121 Z2955 121),Z6712,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4820 u93 93),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u121 Z1270 121),(R (R Z5600 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6212,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨(R u126 Z3304 126),Z7038,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5209 u32 32) u96 96),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1568,(R Z5746 u127 127),Z1568,Z1568⟩,⟨(R Z2584 u58 58),(R Z6382 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3501,Z7538,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R Z7820 u99 99),(R u1 Z39 1)⟩,⟨Z935,Z5382,Z935,Z935⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5861 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2836,Z6580,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4462 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R (R (R Z5512 u32 32) u93 93) u96 96),Z1114,Z1114⟩,⟨Z2193,(R Z6076 u99 99),Z2193,Z2193⟩,⟨(R u57 Z3020 57),Z6764,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z544,(R Z4855 u117 117),Z544,Z544⟩,⟨(R Z1340 u94 94),(R (R (R Z5616 u32 32) u96 96) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2423,(R Z6256 u28 28),Z2423,Z2423⟩,⟨Z3337,(R Z7205 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5772,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R Z6422 u99 99),Z2625,Z2625⟩,⟨Z3569,Z7603,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R Z7851 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),Z5410,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1993 7),Z5964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6634 u99 99) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4646 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6126,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3071,(R (R Z6874 u104 104) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z575,Z4873,Z575,Z575⟩,⟨Z1384,(R (R Z5632 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2453 u127 127),Z6306,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3384,(R Z7284 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R Z783 u8 8) u32 32),Z5290,(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨(R u100 Z1741 100),Z5789,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2666,(R Z6454 u28 28),Z2666,Z2666⟩,⟨Z3649,(R Z7656 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1016 84),(R (R Z5437 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u57 Z2089 57),Z5996,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2928 u104 104),Z6672,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z476,Z4789,Z476,Z476⟩,⟨(R (R Z1206 u8 8) u32 32),(R Z5572 u93 93),(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨(R Z2264 u36 36),Z6168,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 Z3198 126),Z6898,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z618,Z4895,Z618,Z618⟩,⟨(R u84 Z1440 84),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2506 u104 104) u108 108),Z6344,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3433,(R Z7481 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z843 65),(R Z5311 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1789 u3 3) u36 36),Z5808,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2703,Z6502,Z2703,Z2703⟩,⟨Z3716,(R Z7739 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7781 u99 99),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R (R Z5349 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,Z5841,Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6548 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4402 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z5488,Z1076,Z1076⟩,⟨(R (R Z2159 u46 46) u58 58),Z6044,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z6720,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4829 u32 32) u96 96),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1282 u93 93),(R (R (R Z5604 u32 32) u96 96) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2391 126),(R Z6220 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3319,(R Z7072 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5227 u93 93),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1574 u32 32),(R Z5751 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2602,Z6394,Z2602,Z2602⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,(R (R Z7828 u99 99) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z5392,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1971 u104 104),(R (R Z5865 u117 117) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨(R Z386 u104 104),Z4554,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1127 u94 94),(R (R (R Z5516 u32 32) u93 93) u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2200,Z6092,Z2200,Z2200⟩,⟨(R u57 Z3030 57),Z6794,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z548,Z4861,Z548,Z548⟩,⟨(R Z1362 u28 28),(R (R Z5620 u32 32) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2428,Z6272,Z2428,Z2428⟩,⟨Z3352,(R Z7238 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),Z5260,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z6430 u104 104),Z2634,Z2634⟩,⟨Z3579,Z7621,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5417 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2018 71),Z5972,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,(R Z6642 u99 99),Z2888,Z2888⟩⟩,⟨⟨Z436,(R Z4707 u127 127),Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z5551 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2241 u99 99),Z6136,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6886,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R Z4882 u127 127),Z583,Z583⟩,⟨Z1389,(R (R Z5636 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2463,Z6316,Z2463,Z2463⟩,⟨Z3390,(R Z7322 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z797 78),Z5296,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1750 100),(R Z5795 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2677,(R Z6468 u99 99),Z2677,Z2677⟩,⟨Z3670,(R (R Z7692 u28 28) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z3986,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u84 Z1020 84),(R (R Z5441 u32 32) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u57 Z2097 57),Z6006,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2940 57),(R Z6682 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z480,Z4794,Z480,Z480⟩,⟨Z1212,(R (R Z5577 u93 93) u117 117),Z1212,Z1212⟩,⟨Z2310,Z6178,Z2310,Z2310⟩,⟨(R u126 Z3204 126),Z6957,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z625,(R Z4899 u117 117),Z625,Z625⟩,⟨(R u30 Z1450 30),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 Z2518 57),Z6354,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),Z5318,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u108 108),(R (R Z5813 u117 117) u127 127),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u108 108)⟩,⟨(R u84 Z2707 84),(R Z6514 u104 104),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3725,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R (R Z7761 u28 28) u104 104),(R u1 Z7 1)⟩,⟨Z873,(R Z5335 u93 93),Z873,Z873⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5821,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6524,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u78 Z287 78),Z4042,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1038,(R Z5460 u117 117),Z1038,Z1038⟩,⟨(R u121 Z2119 121),(R Z6016 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6694 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z485 78),Z4804,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1227 84),(R (R Z5582 u93 93) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2336,Z6190,Z2336,Z2336⟩,⟨(R (R Z3232 u61 61) u64 64),Z6990,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5195 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5731 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2547 121),(R Z6364 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,Z7520,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R Z7790 u104 104),(R u65 Z32 65)⟩,⟨Z907,(R Z5372 u127 127),Z907,Z907⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5853 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2827,(R Z6560 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4442 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,Z5500,Z1082,Z1082⟩,⟨(R Z2183 u108 108),Z6054,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z2964 121),(R Z6744 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z529,(R (R (R Z4834 u32 32) u96 96) u117 117),Z529,Z529⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5609 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,Z6236,Z2404,Z2404⟩,⟨Z3324,(R (R Z7133 u28 28) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5236 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5757 u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2611,Z6406,Z2611,Z2611⟩,⟨Z3545,(R (R Z7593 u28 28) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R Z7839 u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z5401,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,(R (R Z5871 u117 117) u127 127),Z1977,Z1977⟩,⟨Z2857,(R Z6604 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z404 1),Z4594,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1137 7),(R Z5534 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z6110,Z2210,Z2210⟩,⟨(R u121 Z3046 121),(R (R Z6843 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,Z4866,Z557,Z557⟩,⟨Z1369,(R (R Z5625 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2438,Z6288,Z2438,Z2438⟩,⟨Z3372,(R Z7255 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R Z5276 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1706 u99 99),(R Z5782 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2657,Z6440,Z2657,Z2657⟩,⟨Z3633,Z7630,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3866,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z1009 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z2051 u36 36),Z5982,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6652 u99 99),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4775,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1174 71),(R Z5561 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,(R Z6150 u104 104),Z2249,Z2249⟩,⟨Z3119,(R Z6891 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z594 u108 108),(R Z4888 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1422 84),(R (R Z5641 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6330 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3420,(R (R Z7448 u28 28) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),Z5304,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5800,Z1755,Z1755⟩,⟨(R u84 Z2696 84),Z6486,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3692,(R (R Z7723 u104 104) u108 108),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R (R Z7765 u28 28) u108 108),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R (R Z5342 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R Z5831 u127 127),Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),Z6532,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u69 69),Z4306,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1047,Z5471,Z1047,Z1047⟩,⟨(R u121 Z2126 121),Z6024,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),Z6704,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z499,Z4811,Z499,Z499⟩,⟨(R u57 Z1242 57),(R (R Z5586 u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),Z6200,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3237 u61 61),(R Z7005 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u78 Z687 78),Z5205,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1564,(R Z5743 u117 117),Z1564,Z1564⟩,⟨Z2576,(R Z6374 u99 99),Z2576,Z2576⟩,⟨Z3495,(R Z7532 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,Z7796,(R u1 Z36 1)⟩,⟨Z915,Z5379,Z915,Z915⟩,⟨Z1928,(R Z5857 u117 117),Z1928,Z1928⟩,⟨Z2832,Z6572,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4450 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1103,(R Z5508 u127 127),Z1103,Z1103⟩,⟨(R Z2188 u108 108),(R Z6062 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6755,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z540,Z4850,Z540,Z540⟩,⟨(R Z1336 u94 94),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2413,Z6250,Z2413,Z2413⟩,⟨Z3331,(R Z7192 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5240 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5768,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2619,Z6414,Z2619,Z2619⟩,⟨Z3550,Z7597,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R (R Z7845 u104 104) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z5407 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),Z5958,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2874 u117 117),Z6628,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4618 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R (R Z5541 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2228,Z6118,Z2228,Z2228⟩,⟨(R u121 Z3059 121),(R (R Z6865 u99 99) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4870,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1375,(R (R Z5629 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2450 u127 127),Z6298,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3378,Z7262,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u32 32),Z5283,(R (R (R Z779 u8 8) u14 14) u32 32),(R (R (R Z779 u8 8) u14 14) u32 32)⟩,⟨(R Z1736 u36 36),Z5786,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2663 u99 99),Z6448,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3644,(R Z7643 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3881,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1013 84),(R (R Z5434 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z5990 u28 28),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R Z2925 u104 104),Z6664,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z470,Z4782,Z470,Z470⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),(R Z5566 u93 93),(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨Z2258,Z6162,Z2258,Z2258⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6895,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4892,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1434 84),(R (R Z5645 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2503 u108 108),Z6338,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3427,(R Z7456 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z827 1),(R Z5308 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1782,Z5804,Z1782,Z1782⟩,⟨(R u100 Z2700 100),(R Z6496 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3710,(R Z7735 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R (R Z7778 u99 99) u108 108),(R u65 Z19 65)⟩,⟨Z895,(R (R Z5346 u32 32) u96 96),Z895,Z895⟩,⟨Z1897,(R Z5836 u127 127),Z1897,Z1897⟩,⟨(R u126 Z2812 126),(R (R Z6542 u28 28) u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5480 u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2140,Z6032,Z2140,Z2140⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4824 u93 93),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u121 Z1271 121),(R (R Z5601 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),(R Z6214 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7043 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z5222 u32 32) u93 93) u96 96),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1569,(R Z5747 u117 117),Z1569,Z1569⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6384 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3503,(R Z7562 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R Z7821 u99 99),(R u1 Z40 1)⟩,⟨(R (R Z938 u3 3) u20 20),Z5383,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1957,(R Z5862 u127 127),Z1957,Z1957⟩,⟨Z2837,(R Z6582 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5513 u32 32) u93 93) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2194,Z6080,Z2194,Z2194⟩,⟨(R u57 Z3021 57),(R Z6783 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z545,Z4857,Z545,Z545⟩,⟨Z1341,(R (R Z5617 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2425,Z6260,Z2425,Z2425⟩,⟨Z3339,(R Z7211 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5244 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R Z6424 u99 99),Z2629,Z2629⟩,⟨Z3572,Z7604,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3854,Z7852,Z87⟩,⟨(R u84 Z1001 84),(R Z5411 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1995 7),Z5966,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,(R (R Z6636 u99 99) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R Z5548 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u108 108),Z6128,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6878 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z577,Z4874,Z577,Z577⟩,⟨Z1386,(R (R Z5633 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2454,Z6308,Z2454,Z2454⟩,⟨Z3385,(R Z7287 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z785 78),(R Z5291 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1743,Z5791,Z1743,Z1743⟩,⟨Z2667,(R Z6456 u28 28),Z2667,Z2667⟩,⟨Z3651,Z7658,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5438 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2091 57),Z5998,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2929 u104 104),(R (R Z6674 u104 104) u108 108),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u78 Z477 78),Z4790,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R Z5573 u93 93) u117 117),(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R (R Z1207 u8 8) u20 20) u32 32)⟩,⟨(R Z2267 u36 36),Z6172,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3200 126),Z6899,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4896,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1443 u96 96),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2507,Z6348,Z2507,Z2507⟩,⟨Z3441,(R Z7483 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),(R Z5312 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5809,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u100 Z2704 100),(R Z6508 u99 99),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3718,(R Z7740 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7783 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),(R (R Z5350 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1918 u117 117),(R Z5842 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 Z2818 126),(R (R Z6550 u28 28) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4418 u93 93) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5494,Z1077,Z1077⟩,⟨(R Z2160 u58 58),Z6046,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2960 121),(R Z6727 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z522,(R (R Z4830 u32 32) u96 96),Z522,Z522⟩,⟨Z1288,(R (R Z5605 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6224,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3320,(R Z7078 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5231 u93 93) u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1577 u32 32),(R Z5752 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2605,Z6396,Z2605,Z2605⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,(R (R Z7829 u99 99) u108 108),(R u1 Z44 1)⟩,⟨(R Z943 u3 3),Z5394,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1972 u104 104),Z5866,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2842,Z6594,Z2842,Z2842⟩⟩,⟨⟨Z387,Z4562,Z387,Z387⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2202,Z6094,Z2202,Z2202⟩,⟨(R u57 Z3031 57),Z6795,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z550,Z4862,Z550,Z550⟩,⟨(R Z1363 u28 28),(R (R (R Z5621 u32 32) u96 96) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2429,(R Z6276 u104 104),Z2429,Z2429⟩,⟨Z3353,(R Z7244 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z5266,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5778 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z6432 u104 104),Z2635,Z2635⟩,⟨Z3609,Z7622,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u84 Z1005 84),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2019 71),Z5974,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,(R Z6644 u99 99),Z2897,Z2897⟩⟩,⟨⟨Z440,Z4722,Z440,Z440⟩,⟨(R u71 Z1167 71),(R Z5552 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨Z3102,Z6887,Z3102,Z3102⟩⟩,⟨⟨Z584,Z4883,Z584,Z584⟩,⟨Z1390,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1390,Z1390⟩,⟨Z2472,(R Z6322 u99 99),Z2472,Z2472⟩,⟨Z3412,(R (R Z7357 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z799 78),Z5298,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1751 100),Z5796,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6472,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3672,(R (R Z7693 u28 28) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R Z3994 u93 93),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u84 Z1021 84),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u57 Z2099 57),Z6008,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2941 57),(R Z6684 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z481,Z4796,Z481,Z481⟩,⟨(R u84 Z1215 84),(R Z5578 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6180,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),(R Z6961 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4900 u117 117) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u30 Z1452 30),Z5717,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u57 Z2524 57),Z6356,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3447,Z7492,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z854 65),Z5322,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u100 (R Z1866 u99 99) 100) u104 104) u108 108),Z5814,(R (R (R u100 (R Z1866 u99 99) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u99 99) 100) u104 104) u108 108)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z6516 u104 104),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,⟨Z3727,(R (R Z7753 u28 28) u99 99),Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43895 ok43895)
