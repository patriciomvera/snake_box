import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28892 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117015862219309152) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 12080414772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198023) (lf 138000118136854) (lf 13893198023) (lf 13893198023)) (node (lf 2023639) (lf 936839987327189014) (lf 2023639) (lf 2023639))) (node (node (lf 81000834017446539126980612) (lf 7822284264148849655836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 1008922871206674490) (lf 16040583343) (lf 16040583343)) (node (lf 1108004270019068102) (lf 1130522265135022122) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211559) (lf 8191210143922015158310) (lf 3211559) (lf 3211559))) (node (node (lf 14295474325) (lf 864783494143279144) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244535) (lf 9150593979034708475980) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 134705745428568) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309935) (lf 8781587038866296668234) (lf 3309935) (lf 3309935))) (node (node (lf 2080595991) (lf 105564659515436) (lf 2080595991) (lf 2080595991)) (node (lf 5973254153) (lf 15704342628) (lf 5973254153) (lf 5973254153)) (node (lf 16175177901) (lf 8191237149027105013768) (lf 16175177901) (lf 16175177901)) (lf 12080021511))) (node (node (node (lf 1597579) (lf 756690503197851676) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 7822284278442500816950) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556881) (lf 138004682096662) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056411) (lf 972885277557686294) (lf 2056411) (lf 2056411))) (node (node (lf 1187979) (lf 119857237147676) (lf 1187979) (lf 1187979)) (node (lf 93091568025196665124454420) (lf 819258) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384981) (lf 16846094424) (lf 14564384981) (lf 14564384981)) (node (lf 3359035) (lf 7674728333653995716650) (lf 3359035) (lf 3359035))) (node (node (lf 14563942549) (lf 8265105207707556298792) (lf 14563942549) (lf 14563942549)) (node (lf 1441187619047702560) (lf 119860995244116) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1013430876934635680) (lf 7231790284410349322248) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375485)) (node (node (lf 10625756950164884652048) (lf 819754092120686644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129206375243971) (lf 16442785800) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192107241) (lf 81373255860236) (lf 132507192107241) (lf 132507192107241)) (lf 116557561364538))) (node (node (node (lf 10000375941) (lf 8633850931400998748188) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8265105215404137693238) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 1130507970812559392) (lf 14698602707) (lf 14698602707)) (node (lf 3482023) (lf 7010510433512864399392) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 7895981175048344272936) (lf 1140957193) (lf 1140957193)) (node (lf 135252212596902) (lf 9150539929242110165056) (lf 135252212596902) (lf 135252212596902)) (node (lf 9224371956933029675210) (lf 138004280098878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440973) (lf 130855440597066) (lf 3440973) (lf 3440973))) (node (node (lf 711654513434574986) (lf 131952670539816) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 9150566962934502342742) (lf 15235375299) (lf 15235375299)) (node (lf 16040927399) (lf 90169080578056) (lf 16040927399) (lf 16040927399)) (lf 810740301231980584)) (node (node (lf 11208532131) (lf 1116991671687921716) (lf 11208532131) (lf 11208532131)) (node (lf 1495239061920055308) (lf 1130491476795719692) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811059) (lf 118756651761676) (lf 811059) (lf 811059)) (lf 1116998269764829248))) (node (node (node (lf 9740061023700435124228) (lf 7822239228152575868956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983303844) (lf 954868679756480570) (lf 129753983303844) (lf 129753983303844)) (node (lf 9003002018649834406036) (lf 1103486373450989606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195157) (lf 7674728330355460833316) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 7822239234749645635624) (lf 1812127763) (lf 1812127763)) (node (lf 1405189058732654632) (lf 12885721152) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1826911) (lf 1103503967784779846) (lf 1826911) (lf 1826911)) (node (lf 3375457) (lf 8781623061066245931070) (lf 3375457) (lf 3375457))) (node (node (lf 88521223397525) (lf 100067101294636) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924366468) (lf 14630551642) (lf 116561924366468) (lf 116561924366468)) (node (lf 136355549880488) (lf 104462731952136) (lf 136355549880488) (lf 136355549880488)) (lf 11274616843)) (node (node (lf 55528357404677) (lf 8265096207105371308084) (lf 55528357404677) (lf 55528357404677)) (node (lf 8707854109071898083468) (lf 1130496974890811412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 93468420816916) (lf 1728691) (lf 1728691)) (lf 14228185172)))) (node (node (node (node (lf 548899) (lf 136348770959460) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 136351522422836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 104461859536918) (lf 16040714439) (lf 16040714439)) (node (lf 8121147481) (lf 909820588183601174) (lf 8121147481) (lf 8121147481))) (node (node (lf 112710479093893) (lf 8633941003393546321948) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 117654455763002) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1130534359763107882) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408169) (lf 7969876236634862157862) (lf 3408169) (lf 3408169))) (node (node (lf 99516339626117) (lf 8265060171711282511912) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691372719) (lf 13691027532) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 1130534362850115672) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3482023)) (node (node (lf 6375596055) (lf 9150539918246993887276) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 136355146301546) (lf 1663051) (lf 1663051)) (node (lf 1648379043718479918) (lf 7969885227341442498568) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 100064618299446))) (node (node (node (lf 7158066364012550996100) (lf 7895963154052764991516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 9150449851752004452406) (lf 92919941079177) (lf 92919941079177)) (node (lf 1080978823360118928) (lf 16845586458) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056413) (lf 999917870841004054) (lf 2056413) (lf 2056413))) (node (node (lf 1695889) (lf 1080949679992897564) (lf 1695889) (lf 1695889)) (node (lf 1098977826827436180) (lf 16107044922) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272277) (lf 2056424) (lf 15101272277) (lf 15101272277)) (node (lf 3375425) (lf 107764890763326) (lf 3375425) (lf 3375425))) (node (node (lf 118757994430600) (lf 8634058103580927934504) (lf 118757994430600) (lf 118757994430600)) (node (lf 12953567392) (lf 123159530176596) (lf 12953567392) (lf 12953567392)) (node (lf 1859779) (lf 765686706262425608) (lf 1859779) (lf 1859779)) (lf 3473789)) (node (node (lf 10805813393) (lf 7896026217641687826484) (lf 10805813393) (lf 10805813393)) (node (lf 129207314768067) (lf 1130511267736879112) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507124990184) (lf 7231817308207136849932) (lf 132507124990184) (lf 132507124990184)) (lf 136348502523962))) (node (node (node (lf 13221666949) (lf 7084360458003596869660) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 119858981978166) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698569875) (lf 1103473179177041956) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 7231979448788838760480) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 6715425583125804515368) (lf 5435957257) (lf 5435957257)) (node (lf 3691421737) (lf 8634040102376557953088) (lf 3691421737) (lf 3691421737)) (node (lf 9224371956382669815962) (lf 936856482887630916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375445) (lf 15571075166) (lf 3375445) (lf 3375445))) (node (node (lf 981871590588432522) (lf 7896017206044386557996) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021443) (lf 9150593984532266614870) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040648871) (lf 7010510420318724866056) (lf 16040648871) (lf 16040648871)) (lf 954855489039663144)) (node (node (lf 11476983971) (lf 7896071253637961613364) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 16442818572) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1044953870201716748) (lf 2007267) (lf 2007267)) (lf 12886040640))) (node (node (node (lf 106507) (lf 864776894657544220) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1053947873035026490) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1130512369261789222) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 93469628776486) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 9150404808059149271080) (lf 14161240211) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 131954281152576) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12913153249393756454942) (lf 1130534361642156102) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490145) (lf 1044943978355015748) (lf 3490145) (lf 3490145))) (node (node (lf 121506840682645) (lf 94564711350316) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165251) (lf 131956025983066) (lf 13893165251) (lf 13893165251)) (node (lf 13355992207350703931434) (lf 114358336749576) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 1116987274916986924)) (node (node (lf 99517413499043) (lf 8265105214304626065460) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 1103489670777962516) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 7305793440084505690132) (lf 958565) (lf 958565)) (lf 1008923973604081750)))) (node (node (node (node (lf 1204357) (lf 15704612970) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 963870381587251254) (lf 11745435815) (lf 11745435815)) (node (lf 6510223437) (lf 134703462531094) (lf 6510223437) (lf 6510223437)) (node (lf 136905708437736) (lf 1900566) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7526974222789667537028) (lf 112160655638556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 119853479051322) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 16845930564) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522861) (lf 8191246172719034187814) (lf 3522861) (lf 3522861))) (node (node (lf 7822230220957683957892) (lf 112161460944936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565935550622) (lf 136353133035596) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025179297) (lf 630578716099051528) (lf 123710025179297) (lf 123710025179297)) (lf 3375481)) (node (node (lf 14966595743) (lf 1008900881242652716) (lf 14966595743) (lf 14966595743)) (node (lf 58829979607107) (lf 2056309) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194319) (lf 7969930263337716285448) (lf 16175194319) (lf 16175194319)) (lf 1008906381149601846))) (node (node (node (lf 2483134469) (lf 92369446043676) (lf 2483134469) (lf 2483134469)) (node (lf 92919873962120) (lf 9150503894947532996662) (lf 92919873962120) (lf 92919873962120)) (node (lf 1728595) (lf 1130517866014703642) (lf 1728595) (lf 1728595)) (node (lf 137455329968348) (lf 7231844337501482516506) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302663) (lf 128653330300956) (lf 1302663) (lf 1302663)) (node (lf 4228309015) (lf 918839883811356736) (lf 4228309015) (lf 4228309015)) (node (lf 1794139) (lf 1130512370872401982) (lf 1794139) (lf 1794139)) (node (lf 3227975) (lf 108864805060676) (lf 3227975) (lf 3227975))) (node (node (lf 118757994430600) (lf 8855446054063609479208) (lf 118757994430600) (lf 118757994430600)) (node (lf 13356277955) (lf 9150639019429028773972) (lf 13356277955) (lf 13356277955)) (node (lf 1603345245797105732) (lf 909801896485765128) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 756690508365234204)) (node (node (lf 123708011454621) (lf 100067638165556) (lf 123708011454621) (lf 123708011454621)) (node (lf 8634058124478159274122) (lf 1103500665089097736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974965) (lf 7231862344203410636812) (lf 974965) (lf 974965)) (lf 1138746))) (node (node (node (lf 188423) (lf 810733701544968220) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1116992771199893558) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623812) (lf 1103489671851704356) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178765) (lf 91270471270436) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 7896017203845363302440) (lf 14026940557) (lf 14026940557)) (node (lf 8120623145) (lf 8265123235300205346880) (lf 8120623145) (lf 8120623145)) (node (lf 14832853149) (lf 1130525565414785092) (lf 14832853149) (lf 14832853149)) (node (lf 3490133) (lf 1044942878440718398) (lf 3490133) (lf 3490133))) (node (node (lf 33537319477275) (lf 8633886968994110799916) (lf 33537319477275) (lf 33537319477275)) (node (lf 6778560517) (lf 14362116182) (lf 6778560517) (lf 6778560517)) (node (lf 1071984269831225510) (lf 7674593206973476683784) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 1008898684568207400)) (node (node (lf 15235113123) (lf 8855301945472603127860) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 1130512367516958732) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7010456383720266088468) (lf 2023651) (lf 2023651)) (lf 1117004867103031372))) (node (node (node (lf 1155211) (lf 981870486714007580) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 954875276826345530) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 1130525563401519142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3490077) (lf 114360350015526) (lf 3490077) (lf 3490077))) (node (node (lf 10182836931262867980292) (lf 1008898681950650408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094124061) (lf 9150539935839179931724) (lf 4094124061) (lf 4094124061)) (node (lf 122610245099727) (lf 1130534361910591562) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424613) (lf 1044953873959813188) (lf 3424613) (lf 3424613))) (node (node (lf 990879889489084556) (lf 7527136367765052981292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5436399685) (lf 1117015860944076896) (lf 5436399685) (lf 5436399685)) (node (lf 9224444023324234498218) (lf 130851011411976) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 864790093830291508)) (node (node (lf 99517413499013) (lf 117659824472116) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731147) (lf 134705744871444) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 8191291198819703324692) (lf 2007253) (lf 2007253)) (lf 1117010364661170262)))) (node (node (node (node (lf 1335431) (lf 16644137080) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 1053942375476838454) (lf 12282355879) (lf 12282355879)) (node (lf 123709085573325) (lf 138002668584982) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007723) (lf 127556100014102) (lf 1007723) (lf 1007723))) (node (node (lf 253969) (lf 116558702215196) (lf 253969) (lf 253969)) (node (lf 1482805) (lf 1117015860944044090) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 16845979722) (lf 8120901717) (lf 8120901717)) (node (lf 3522869) (lf 111062083518506) (lf 3522869) (lf 3522869))) (node (node (lf 10256777044238822162438) (lf 8634031081983163662376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592317) (lf 8634040113371674230868) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764496) (lf 7453115184498247565320) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473785)) (node (node (lf 999903581619609754) (lf 11543543852) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 113813212455107) (lf 1103472077786349576) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913600174) (lf 8191327221019652587528) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 12214919222))) (node (node (node (lf 9463472261) (lf 7084324429206577840156) (lf 9463472261) (lf 9463472261)) (node (lf 127554691563656) (lf 8265096208204882935862) (lf 127554691563656) (lf 127554691563656)) (node (lf 14430150867) (lf 1130494776672829472) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 7674728324857902694426) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 6641602578033813061672) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 8265096213702441074752) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844703002650) (lf 972881981371777086) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490121) (lf 114362497499206) (lf 3490121) (lf 3490121))) (node (node (lf 85232590831888008332066826) (lf 1116985074618499112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 136353669906516) (lf 13624729795) (lf 13624729795)) (node (lf 15638225095) (lf 6125012661583527231496) (lf 15638225095) (lf 15638225095)) (lf 1116978478823964700)) (node (node (lf 8265006124671624773776) (lf 1008905279020417076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 42336231399437) (lf 138004279656456) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 7674593209172499939340) (lf 1007715) (lf 1007715)) (lf 1008911878707740736))) (node (node (node (lf 1368199) (lf 98966515908636) (lf 1368199) (lf 1368199)) (node (lf 1351112876580175884) (lf 9150666024534118629430) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 121510599237829) (lf 127554355683364) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211535) (lf 111061680865316) (lf 3211535) (lf 3211535))) (node (node (lf 936836693155217544) (lf 9150395800859894513704) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8120705065) (lf 9150593972437638709312) (lf 8120705065) (lf 8120705065)) (node (lf 14832804045) (lf 1130514570432561222) (lf 14832804045) (lf 14832804045)) (node (lf 3391835) (lf 8191291221909447508030) (lf 3391835) (lf 3391835))) (node (node (lf 18143888187405) (lf 7084369473998944649260) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561924366530) (lf 131955757547606) (lf 116561924366530) (lf 116561924366530)) (node (lf 16712081641) (lf 8781397851398063046664) (lf 16712081641) (lf 16712081641)) (lf 1080956278606266408)) (node (node (lf 29140078370853) (lf 7896125296833490157620) (lf 29140078370853) (lf 29140078370853)) (node (lf 8117504253868195217548) (lf 134705744805900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 90169885884436) (lf 2056403) (lf 2056403)) (lf 1008922874092453972))) (node (node (node (lf 1155085) (lf 1080949679992553500) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1053954470104891450) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415303) (lf 1130507971483648042) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277089) (lf 130853024677926) (lf 3277089) (lf 3277089))) (node (node (lf 99516339626131) (lf 7527136365566029725736) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074925) (lf 117661435084876) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926708908190) (lf 138004280246352) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359083) (lf 8191327255104513048646) (lf 3359083) (lf 3359083))) (node (node (lf 2214846491) (lf 8265006130714777223212) (lf 2214846491) (lf 2214846491)) (node (lf 5436399625) (lf 9150666047623862812768) (lf 5436399625) (lf 5436399625)) (node (lf 16175177963) (lf 7305793433487435923464) (lf 16175177963) (lf 16175177963)) (lf 1053941278180196404)) (node (node (lf 810740302977712260) (lf 9150593965840568942644) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027448523) (lf 134701180551190) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 855771894291628054) (lf 7986667575) (lf 7986667575)) (lf 1117012563684425818))))) (node (node (node (node (node (lf 286725) (lf 15033491552) (lf 286725) (lf 286725)) (node (lf 10846892702916925472774) (lf 128654940913716) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14966972619) (lf 2007062) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 972868784883023894) (lf 2023607) (lf 2023607))) (node (node (lf 112710479126669) (lf 7896071240443822080028) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 1117009263874179130) (lf 1466419) (lf 1466419)) (node (lf 1108007568621101254) (lf 1130525563669954602) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3227943) (lf 1044939578295173158) (lf 3227943) (lf 3227943))) (node (node (lf 12147925125) (lf 9150449844055423057960) (lf 12147925125) (lf 12147925125)) (node (lf 96111964126363120197550110) (lf 123158993305676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 127557845344344) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408241) (lf 1044953874765119568) (lf 3408241) (lf 3408241))) (node (node (lf 4228112411) (lf 9150503889449974857772) (lf 4228112411) (lf 4228112411)) (node (lf 5973352457) (lf 16107044964) (lf 5973352457) (lf 5973352457)) (node (lf 15906480301) (lf 1044942874816839688) (lf 15906480301) (lf 15906480301)) (lf 12080701492))) (node (node (node (lf 1335443) (lf 7084306414808068325404) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 7896071254737473241142) (lf 2751782921) (lf 2751782921)) (node (lf 132505178579089) (lf 1130491477735243802) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007677) (lf 936857579513495574) (lf 1007677) (lf 1007677))) (node (node (lf 1187975) (lf 1008892085149630492) (lf 1187975) (lf 1187975)) (node (lf 99517816152213) (lf 1117021358502264890) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 16443490398) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522875) (lf 7969876238833885413418) (lf 3522875) (lf 3522875))) (node (node (lf 14563844233) (lf 8855401018067335692328) (lf 14563844233) (lf 14563844233)) (node (lf 12953567392) (lf 1008922871475208276) (lf 12953567392) (lf 12953567392)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (lf 3391869)) (node (node (lf 10805829789) (lf 7084369478396991160372) (lf 10805829789) (lf 10805829789)) (node (lf 129207314784459) (lf 16845438984) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192107217) (lf 7010429357724455305228) (lf 132507192107217) (lf 132507192107217)) (lf 119855827861562))) (node (node (node (lf 11074117765) (lf 9150359765465805717532) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 963870382527004726) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430134467) (lf 1130525562998865952) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 104464342564896) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 8264916056523206393896) (lf 2214731789) (lf 2214731789)) (node (lf 135252682399910) (lf 116561118134336) (lf 135252682399910) (lf 135252682399910)) (node (lf 9224371956933029675162) (lf 1130534361105285182) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457357) (lf 118761215164496) (lf 3457357) (lf 3457357))) (node (node (lf 8043492070650799079562) (lf 136350717116456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 119861129461846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577798343) (lf 7231862342004387381256) (lf 16577798343) (lf 16577798343)) (lf 819747500218302504)) (node (node (lf 11476967587) (lf 12080070708) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 738667312957390860) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 8191210129628363997196) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116998270033264704))) (node (node (node (lf 11342520453) (lf 7896026204447548293148) (lf 11342520453) (lf 11342520453)) (node (lf 129753983303820) (lf 963875879145439290) (lf 129753983303820) (lf 129753983303820)) (node (lf 9002984002601856041108) (lf 855775196920397862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162391) (lf 8191291207615796346916) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 7896026211044618059816) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 9150639008433912496192) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1130525565549002822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408225) (lf 7674737355146901635140) (lf 3408225) (lf 3408225))) (node (node (lf 88521223397517) (lf 864785690750566444) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 8855491117547673960538) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 107761266884616) (lf 61030076604459) (lf 61030076604459)) (lf 11275427880)) (node (node (lf 88253503491431971867082756) (lf 954862083760619572) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695823) (lf 16442884116) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 111060607123476) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14228217940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1106020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707747) (lf 864791188308705334) (lf 100616656707747) (lf 100616656707747)) (node (lf 16040845519) (lf 138001460477974) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 13153894422) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112711552835717) (lf 9150449837458353291292) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691405331) (lf 1117010363385823290) (lf 3691405331) (lf 3691405331)) (node (lf 5973401685) (lf 16443228222) (lf 5973401685) (lf 5973401685)) (node (lf 3195179) (lf 8191237165519779430438) (lf 3195179) (lf 3195179))) (node (node (lf 117108525670533) (lf 918826689671823400) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372703) (lf 9150639015030982262860) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315872) (lf 138004280361054) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359091)) (node (node (lf 6375858207) (lf 116559775957036) (lf 6375858207) (lf 6375858207)) (node (lf 50033081294923) (lf 136355548954736) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 8191246156226359771144) (lf 16175194347) (lf 16175194347)) (lf 954863185889493046))) (node (node (node (lf 872488965) (lf 8264898035527627112476) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 105565330604086) (lf 128104447402149) (lf 128104447402149)) (node (lf 8855446076609906966672) (lf 1130511268944838682) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007277) (lf 127557845057558) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 1116978477548732444) (lf 1302667) (lf 1302667)) (node (lf 134152566636692) (lf 16643981370) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711885013) (lf 16443621486) (lf 16711885013) (lf 16711885013)) (node (lf 3506497) (lf 114361960628286) (lf 3506497) (lf 3506497))) (node (node (lf 14496825492) (lf 119858042454056) (lf 14496825492) (lf 14496825492)) (node (lf 1581216) (lf 1080980466318475348) (lf 1581216) (lf 1581216)) (node (lf 1859747) (lf 855758700152012808) (lf 1859747) (lf 1859747)) (lf 3506557)) (node (node (lf 12953329821) (lf 8264961099116549947444) (lf 12953329821) (lf 12953329821)) (node (lf 8043708269824413548682) (lf 1103490769484300296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507124990160) (lf 6051252709085342334988) (lf 132507124990160) (lf 132507124990160)) (lf 136348770959418))) (node (node (node (lf 13221798021) (lf 7527082315773431414812) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 1008906378800791606) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 48933972369477) (lf 16443015204) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227913) (lf 7674701306558673305632) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 7084360464600666636328) (lf 5436088337) (lf 5436088337)) (node (lf 8120623157) (lf 8855401031261475225664) (lf 8120623157) (lf 8120623157)) (node (lf 15101305051) (lf 1130517868833275972) (lf 15101305051) (lf 15101305051)) (node (lf 3391829) (lf 7305793463174249873470) (lf 3391829) (lf 3391829))) (node (node (lf 1286173) (lf 8043591158634331406380) (lf 1286173) (lf 1286173)) (node (lf 5704884293) (lf 123159664394326) (lf 5704884293) (lf 5704884293)) (node (lf 16577519783) (lf 7231871349203642138632) (lf 16577519783) (lf 16577519783)) (lf 954855489308098600)) (node (node (lf 12013854883) (lf 8265006135112823734324) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849485) (lf 16845471756) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 747678904554274836) (lf 2007251) (lf 2007251)) (lf 1008918476045942860))) (node (node (node (lf 221195) (lf 918820090991296540) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1080969471201902650) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 1130514568285077542) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293463) (lf 7453250308979743342630) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (node (lf 4362575931) (lf 136352327729216) (lf 4362575931) (lf 4362575931)) (node (lf 123710025195735) (lf 1130517869235929162) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 7969930296323065118788) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682637) (lf 1053936877918699564) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430036163) (lf 136354072559706) (lf 14430036163) (lf 14430036163)) (node (lf 131407546245323) (lf 118756383326216) (lf 131407546245323) (lf 131407546245323)) (lf 98965375107124)) (node (node (lf 99517413531813) (lf 963869283015376948) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449747535) (lf 1130514567077117972) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 7674728321559367811092) (lf 958549) (lf 958549)) (lf 117656804687958)))) (node (node (node (node (lf 1335429) (lf 1117024658043895920) (lf 1335429) (lf 1335429)) (node (lf 12282306727) (lf 981884780365168694) (lf 12282306727) (lf 12282306727)) (node (lf 7583965261) (lf 138001997414422) (lf 7583965261) (lf 7583965261)) (node (lf 136905708437720) (lf 891817184522125334) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7527046280383705464964) (lf 7896161312436369653788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 1117012562409111610) (lf 12282388643) (lf 12282388643)) (node (lf 8120901719) (lf 16443293766) (lf 8120901719) (lf 8120901719)) (node (lf 3375413) (lf 8191291208715307974694) (lf 3375413) (lf 3375413))) (node (node (lf 10256632915856606773254) (lf 7896161319033439420456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 8043744303011894837332) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025113761) (lf 6124949611188743929864) (lf 123710025113761) (lf 123710025113761)) (lf 3408249)) (node (node (lf 12819095707) (lf 9150593961442522431532) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 134699301388296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 8191291192222633558024) (lf 16175194287) (lf 16175194287)) (lf 1080963975187660854))) (node (node (node (lf 4630618117) (lf 6641602571436743295004) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580068) (lf 112162400469046) (lf 127554691580068) (lf 127554691580068)) (node (lf 5839167571) (lf 1130525562596212762) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 91269800181786) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 9150666010240467468316) (lf 1433735) (lf 1433735)) (node (lf 3691307031) (lf 9150503900445091135552) (lf 3691307031) (lf 3691307031)) (node (lf 52232909840411) (lf 1130514569895690302) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260743) (lf 114362363281476) (lf 3260743) (lf 3260743))) (node (node (lf 1269787) (lf 9150593959243499175976) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 128657088397396) (lf 13624713411) (lf 13624713411)) (node (lf 1603345245797105700) (lf 936823494652641288) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 963856091224653852)) (node (node (lf 12953329809) (lf 864790088797077556) (lf 12953329809) (lf 12953329809)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 91268860657676) (lf 1007735) (lf 1007735)) (lf 918839886428602432))) (node (node (node (lf 319495) (lf 8633886960198017777692) (lf 319495) (lf 319495)) (node (lf 1351112876580225060) (lf 12214632502) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12544308436063486623764) (lf 1103496268921569316) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195149) (lf 7231871364596804927524) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 8264952085320225423400) (lf 10805715081) (lf 10805715081)) (node (lf 4362510377) (lf 981890278594658368) (lf 4362510377) (lf 4362510377)) (node (lf 15101305045) (lf 134705745264708) (lf 15101305045) (lf 15101305045)) (node (lf 3539285) (lf 7674737351848366751806) (lf 3539285) (lf 3539285))) (node (node (lf 15944730714125) (lf 9150395803058917769260) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 9150639020528540401750) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108013066850189478) (lf 7969741112153366380552) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 92368037249064)) (node (node (lf 8338730055520019054755) (lf 9150449850652492824628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301325) (lf 1103500665357533196) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 8191048004439824875540) (lf 2023635) (lf 2023635)) (lf 963886877550231636))) (node (node (node (lf 1269899) (lf 1008892084880883740) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 963882476215304250) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1130534359494672422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522845) (lf 118758396592166) (lf 3522845) (lf 3522845))) (node (node (lf 10537312403) (lf 92365688094760) (lf 10537312403) (lf 10537312403)) (node (lf 4362575925) (lf 116561923440716) (lf 4362575925) (lf 4362575925)) (node (lf 1008928926708973774) (lf 1103500669920936016) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3457381) (lf 7969930297422576746566) (lf 3457381) (lf 3457381))) (node (node (lf 990878240020267148) (lf 7822284272944942678060) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973270597) (lf 15033204832) (lf 5973270597) (lf 5973270597)) (node (lf 9224444023324234301610) (lf 7231979435594699227144) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 918833289358835764)) (node (node (lf 6641602578041397330052) (lf 119858847760436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989319) (lf 138004279754772) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 1044949472692011028) (lf 2007221) (lf 2007221)) (lf 14362402902)))) (node (node (node (node (lf 1597575) (lf 6346436651858344083484) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 1116992771199549494) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 132505178595533) (lf 134704670638102) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007707) (lf 891820483057057814) (lf 1007707) (lf 1007707))) (node (node (lf 385041) (lf 8265105201110486532124) (lf 385041) (lf 385041)) (node (lf 4094074917) (lf 15033172026) (lf 4094074917) (lf 4094074917)) (node (lf 8120967257) (lf 16443375696) (lf 8120967257) (lf 8120967257)) (node (lf 3178809) (lf 118758665027626) (lf 3178809) (lf 3178809))) (node (node (lf 10256777044239291965446) (lf 8855392010868080934952) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356260897) (lf 9150548947436481200212) (lf 35738356260897) (lf 35738356260897)) (node (lf 1013431976714764448) (lf 7674476113383164837896) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506553)) (node (node (lf 1318945) (lf 9150638997438796218412) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1103473177297993736) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 1044953869933281288) (lf 1974385) (lf 1974385)) (lf 12214255627))) (node (node (node (lf 10000343173) (lf 7527046286976412385308) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 954863183272247350) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1130496975696117792) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 7969876230037792391194) (lf 3293443) (lf 3293443))) (node (node (lf 1695919) (lf 774711498777133096) (lf 1695919) (lf 1695919)) (node (lf 104465887019174) (lf 954868680830386240) (lf 104465887019174) (lf 104465887019174)) (node (lf 12765696388194831515674) (lf 1130522266477199422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195211) (lf 118760544075846) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897477251082) (lf 11275108392) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 981902373222563926) (lf 14161600707) (lf 14161600707)) (node (lf 15638225063) (lf 6272586614173472079880) (lf 15638225063) (lf 15638225063)) (lf 10470088732)) (node (node (lf 1335331) (lf 98962757861428) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1130484879725854732) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 7231889365801174908940) (lf 1007699) (lf 1007699)) (lf 105562445217856))) (node (node (node (lf 1630343) (lf 819740897981153308) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 131953610063926) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 1130496976098770982) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244303) (lf 118758262374436) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (node (lf 1405158271735988264) (lf 123158187999296) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 14832803997) (lf 1103496271203270726) (lf 14832803997) (lf 14832803997)) (node (lf 3473755) (lf 1044949475510583358) (lf 3473755) (lf 3473755))) (node (node (lf 33537319477261) (lf 7896026213243641315372) (lf 33537319477261) (lf 33537319477261)) (node (lf 954875284410613892) (lf 136353804124246) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175145129) (lf 93467615510536) (lf 16175145129) (lf 16175145129)) (lf 1116985075625295912)) (node (node (lf 55528357437477) (lf 9150503893848021368884) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707800064226900869260) (lf 1130488178797658132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 7010510426915794632724) (lf 2056371) (lf 2056371)) (lf 1053958870366240852))) (node (node (node (lf 42334217805837) (lf 1116978477548388380) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 1080976068271767610) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 1130512369530224682) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195173) (lf 7231979452087373643814) (lf 3195173) (lf 3195173))) (node (node (lf 117110136283283) (lf 7822284270745919422504) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074909) (lf 9150566957436944203852) (lf 4094074909) (lf 4094074909)) (node (lf 1008928926440472734) (lf 1130534362313244752) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391851) (lf 1044953874094030918) (lf 3391851) (lf 3391851))) (node (node (lf 2214846487) (lf 864785693166534700) (lf 2214846487) (lf 2214846487)) (node (lf 5973270537) (lf 131956428636256) (lf 5973270537) (lf 5973270537)) (node (lf 15906726093) (lf 7453367386077380771848) (lf 15906726093) (lf 15906726093)) (lf 1080962875676033076)) (node (node (lf 810742502000967812) (lf 123157382692916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027448519) (lf 134701314785302) (lf 14027448519) (lf 14027448519)) (node (lf 2040055) (lf 882795691481792534) (lf 2040055) (lf 2040055)) (lf 14630838362))))) (node (node (node (node (node (lf 286739) (lf 15033524320) (lf 286739) (lf 286739)) (node (lf 10846928731713944436742) (lf 9150666023434607001652) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 16040714443) (lf 2056214) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 999890383049900054) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552868493) (lf 8265006121918684200988) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 14227767354) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951430) (lf 134705745051690) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260711) (lf 7305793449980110340134) (lf 3260711) (lf 3260711))) (node (node (lf 14295408773) (lf 105564391079976) (lf 14295408773) (lf 14295408773)) (node (lf 11732417495893935505438) (lf 1080976068271964236) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332689952801) (lf 138004280311896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3441009) (lf 1044957173300052048) (lf 3441009) (lf 3441009))) (node (node (lf 6375596059) (lf 112161729380396) (lf 6375596059) (lf 6375596059)) (node (lf 1477229061658427460) (lf 16643981412) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1080994218401956012) (lf 8781532959386884407304) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 12080021515))) (node (node (node (lf 1597587) (lf 7527028272577902870556) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 8265006136212335362102) (lf 2751766537) (lf 2751766537)) (node (lf 1080987069898670284) (lf 1130494776270176282) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 208915397509180) (lf 999907975236206614) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 1302673) (lf 9150593952646429409308) (lf 1302673) (lf 1302673)) (node (lf 134152566751396) (lf 15704342586) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101272279) (lf 16846143582) (lf 15101272279) (lf 15101272279)) (node (lf 3211583) (lf 8191291210914331230250) (lf 3211583) (lf 3211583))) (node (node (lf 14563942537) (lf 9150548923247225389096) (lf 14563942537) (lf 14563942537)) (node (lf 1581246) (lf 8634085149367948017748) (lf 1581246) (lf 1581246)) (node (lf 7181475939) (lf 7674512142180183867400) (lf 7181475939) (lf 7181475939)) (lf 3416479)) (node (node (lf 12953329823) (lf 7527091336166825705524) (lf 12953329823) (lf 12953329823)) (node (lf 120410416439491) (lf 855758703843328008) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192074449) (lf 6051225687487578062860) (lf 132507192074449) (lf 132507192074449)) (lf 119856096297018))) (node (node (node (lf 13221601413) (lf 6715425576528734748700) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 9150548930943806783542) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134419) (lf 134705744969760) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 111061412429856) (lf 3383707) (lf 3383707))) (node (node (lf 5435957261) (lf 9150359772062875484200) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 8265105220901695832128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 1130512371275055172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490125) (lf 122059750096976) (lf 3490125) (lf 3490125))) (node (node (lf 981871590655615114) (lf 7084360466799689891884) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 1008923970986836054) (lf 1613893) (lf 1613893)) (node (lf 15637995687) (lf 6272640657369000624136) (lf 15637995687) (lf 15637995687)) (lf 92368036905000)) (node (node (lf 12013838499) (lf 7527136372163099492404) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301387) (lf 1130494775330652172) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023669) (lf 7674728317161321299980) (lf 2023669) (lf 2023669)) (lf 12886007872))) (node (node (node (lf 11342585993) (lf 9150404801462079504412) (lf 11342585993) (lf 11342585993)) (node (lf 1062944631225090188) (lf 1008911876090232890) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 1130507971215212582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 1044949473765752868) (lf 3211543) (lf 3211543))) (node (node (lf 14161191059) (lf 8264961092519480180776) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 128655746220096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 134705745281094) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440993) (lf 7969885260326791331908) (lf 3440993) (lf 3440993))) (node (node (lf 86322065875085) (lf 954857684640153644) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 128657491050586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13355992209000575549514) (lf 108860778528776) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 810742500255236140)) (node (node (lf 95119098552483) (lf 9150539922645040398388) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436465227) (lf 16845537300) (lf 5436465227) (lf 5436465227)) (node (lf 2007157) (lf 130851816718356) (lf 2007157) (lf 2007157)) (lf 1008923973335646294)))) (node (node (node (node (lf 1106053) (lf 1138788) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 918834384642457654) (lf 11342766243) (lf 11342766243)) (node (lf 8781650092566125297862) (lf 134703328296982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456473) (lf 13556596758) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 14362001466) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 16845881406) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244331) (lf 7674737338654227218470) (lf 3244331) (lf 3244331))) (node (node (lf 117110136348821) (lf 8855355982071061905448) (lf 117110136348821) (lf 117110136348821)) (node (lf 864796144030826654) (lf 128656551526476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401054597152) (lf 1130534363252768862) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391859)) (node (node (lf 10805829787) (lf 117659287601196) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 134700912828448) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090831) (lf 1044943974328483848) (lf 132507192090831) (lf 132507192090831)) (lf 963870384875814966))) (node (node (node (lf 1409359877) (lf 756690506016423964) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 7896125297933001785398) (lf 128104447402121) (lf 128104447402121)) (node (lf 1080987069898670224) (lf 1130512368456482842) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007261) (lf 6051252716781923729434) (lf 2007261) (lf 2007261))) (node (node (lf 1433739) (lf 10469802012) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 7822338327135587500096) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 16846274670) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 118760007204926) (lf 3547567) (lf 3547567))) (node (node (lf 14496727176) (lf 1008898682219397160) (lf 14496727176) (lf 14496727176)) (node (lf 1597507) (lf 1117009263874310228) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 882780298318888968) (lf 15772442819) (lf 15772442819)) (lf 3539325)) (node (node (lf 15100813469) (lf 819754094939258932) (lf 15100813469) (lf 15100813469)) (node (lf 8634004080183119200394) (lf 1130514566271811592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507124957392) (lf 7010483400919983849484) (lf 132507124957392) (lf 132507124957392)) (lf 1105978))) (node (node (node (lf 7231862348606289805445) (lf 7822230220953321111580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053937981793255562) (lf 9150593966940080570422) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 46734814781461) (lf 11006861348) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 7969849211738563002400) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 7527082322370501181480) (lf 9731940489) (lf 9731940489)) (node (lf 4362526761) (lf 9150548936441364922432) (lf 4362526761) (lf 4362526761)) (node (lf 14832853205) (lf 1130522266879852612) (lf 14832853205) (lf 14832853205)) (node (lf 3424597) (lf 7674728344649111994430) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236565) (lf 8264952087519248678956) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778626117) (lf 1080981565830103126) (lf 6778626117) (lf 6778626117)) (node (lf 1108016365787955398) (lf 7305658325498614562824) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 963862688562855976)) (node (node (lf 15235080355) (lf 864790091213045812) (lf 15235080355) (lf 15235080355)) (node (lf 130305886871693) (lf 855760903269236748) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 855765297221779476) (lf 2007219) (lf 2007219)) (lf 1080976070084001868))) (node (node (node (lf 352267) (lf 954848888547131420) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1116998268757737530) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 1103496269055787046) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 107763280150566) (lf 3162395) (lf 3162395))) (node (node (lf 46731190509587) (lf 864783491727310888) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094124085) (lf 8265096220299510841420) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162959) (lf 1130522267282505802) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375461) (lf 8191291225207982391364) (lf 3375461) (lf 3375461))) (node (node (lf 720662262378037388) (lf 1116987273641410604) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14430101703) (lf 1053965465221365856) (lf 14430101703) (lf 14430101703)) (node (lf 131407411765419) (lf 122054918258696) (lf 131407411765419) (lf 131407411765419)) (lf 864790088797028359)) (node (node (lf 95119098552453) (lf 8855401024664405458996) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302214727) (lf 1103496267847827476) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 8191237155624174780436) (lf 958517) (lf 958517)) (lf 1080981567373705302)))) (node (node (node (node (lf 1597573) (lf 1117024658312331376) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 1008906378532044854) (lf 11745419427) (lf 11745419427)) (node (lf 62128917192781) (lf 138002265882646) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905574121688) (lf 972881979022753814) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 7527046286980976582794) (lf 8265096193911231774748) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 14630469690) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 16845946950) (lf 6510288981) (lf 6510288981)) (node (lf 3391797) (lf 8191327237512327004198) (lf 3391797) (lf 3391797))) (node (node (lf 10256777031044682629126) (lf 8265096200508301541416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015575691422) (lf 8265105231896812109908) (lf 105015575691422) (lf 105015575691422)) (node (lf 123709890896033) (lf 76974940848136) (lf 123709890896033) (lf 123709890896033)) (lf 3424633)) (node (node (lf 14966579355) (lf 123156845821996) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385855918090) (lf 137997836271624) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040943823) (lf 1044949471886704648) (lf 16040943823) (lf 16040943823)) (lf 1116992772206690358))) (node (node (node (lf 2483200005) (lf 6715389547731715719196) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 7896161326730020814902) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6107603027) (lf 134705744920602) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 111061009776666) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 131951865233436) (lf 1695879) (lf 1695879)) (node (lf 7986405415) (lf 112163071557696) (lf 7986405415) (lf 7986405415)) (node (lf 50033349713947) (lf 1130517868430622782) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408201) (lf 118760409858116) (lf 3408201) (lf 3408201))) (node (node (lf 50031738724379) (lf 123156577386536) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 9150666041026793046100) (lf 14161584323) (lf 14161584323)) (node (lf 13134604253569890156580) (lf 972852292208476168) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 1053928084040663068)) (node (node (lf 15100813457) (lf 954862082686664756) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921925) (lf 1130525561388253192) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 7010510422517748121612) (lf 974947) (lf 974947)) (lf 954868683447631936))) (node (node (node (lf 581639) (lf 8855247889082935050268) (lf 581639) (lf 581639)) (node (lf 1351112876580225036) (lf 9150639002936354357302) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12544308434414017740820) (lf 1103500666968145956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244301) (lf 8191102056431446442020) (lf 3244301) (lf 3244301))) (node (node (lf 14026940553) (lf 810740298614734888) (lf 14026940553) (lf 14026940553)) (node (lf 8120705077) (lf 119859653066816) (lf 8120705077) (lf 8120705077)) (node (lf 15101305037) (lf 127556503167044) (lf 15101305037) (lf 15101305037)) (node (lf 3359063) (lf 7969903271426765963326) (lf 3359063) (lf 3359063))) (node (node (lf 33537051025429) (lf 98967589650476) (lf 33537051025429) (lf 33537051025429)) (node (lf 117111747289283) (lf 128657222615126) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365787725990) (lf 8191102041038283653128) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 92368305684520)) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 972854493581082636) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 6051252713483388846100) (lf 2023603) (lf 2023603)) (lf 963886877818667092))) (node (node (node (lf 1400971) (lf 85768618328092) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 981896874993221690) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748167) (lf 16443064362) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178785) (lf 122056931524646) (lf 3178785) (lf 3178785))) (node (node (lf 12147925139) (lf 1116985074618155048) (lf 12147925139) (lf 12147925139)) (node (lf 4362575917) (lf 963882477154910284) (lf 4362575917) (lf 4362575917)) (node (lf 8265145767599913156766) (lf 1130525566220091472) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506533) (lf 8191291226307494019142) (lf 3506533) (lf 3506533))) (node (node (lf 990879889489035404) (lf 7896071249239915102252) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294601) (lf 9150639026026098540640) (lf 4765294601) (lf 4765294601)) (node (lf 9224435015574619766954) (lf 7305766411889671651336) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 963869285364187188)) (node (node (lf 810742502202319010) (lf 1008905279289163828) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7449731143) (lf 137999044263958) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 1044953870738587668) (lf 8121147479) (lf 8121147479)) (lf 14362435670)))) (node (node (node (node (lf 1204363) (lf 6641584557038233780252) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 12214288438) (lf 1384489) (lf 1384489)) (node (lf 132506252353743) (lf 138003608223766) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007675) (lf 909834881834975254) (lf 1007675) (lf 1007675))) (node (node (lf 385055) (lf 9150548916650155622428) (lf 385055) (lf 385055)) (node (lf 4094074901) (lf 131948912345146) (lf 4094074901) (lf 4094074901)) (node (lf 123709622509781) (lf 16846028880) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211577) (lf 7453340383171314171946) (lf 3211577) (lf 3211577))) (node (node (lf 84023517546408279781031942) (lf 9150539916047970631720) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592289) (lf 117661971955796) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714698912) (lf 666607513118081032) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3187075)) (node (node (lf 53330676293661) (lf 9150666019036560490540) (lf 53330676293661) (lf 53330676293661)) (node (lf 129206509478091) (lf 1130494775062216712) (lf 129206509478091) (lf 129206509478091)) (node (lf 202317723713616) (lf 1044957168468213768) (lf 202317723713616) (lf 202317723713616)) (lf 12214951990))) (node (node (node (lf 11074084997) (lf 7822194192156302082076) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 9150539923744552026166) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 16442982432) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 1044949473094664218) (lf 3318163) (lf 3318163))) (node (node (lf 7600842271574581133446) (lf 7084324435803647606824) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974220161190) (lf 8634031095177303195712) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610379350219) (lf 1130525565012131902) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244363) (lf 114362765934666) (lf 3244363) (lf 3244363))) (node (node (lf 85232590957989897410068490) (lf 9150638995239772962856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 8634058128869695373398) (lf 15235342531) (lf 15235342531)) (node (lf 16577847529) (lf 84671522357256) (lf 16577847529) (lf 16577847529)) (lf 774711504212951080)) (node (node (lf 2617548835) (lf 1053941275965210676) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104516) (lf 137998104707084) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007667) (lf 7674611223571009454092) (lf 1007667) (lf 1007667)) (lf 1053947875249963072))) (node (node (node (lf 1122313) (lf 7084369465202851627036) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 136351656640566) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 16443031590) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260687) (lf 122056797306916) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 819747495050919976) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058061565992) (lf 1080969471202197568) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 14832738461) (lf 1130517868967493702) (lf 14832738461) (lf 14832738461)) (node (lf 3277151) (lf 8191327250706466537534) (lf 3277151) (lf 3277151))) (node (node (lf 10478020867438799962132) (lf 819749696892747820) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 112163408068740) (lf 123159932829786) (lf 112163408068740) (lf 112163408068740)) (node (lf 16712016041) (lf 7231889363602151653384) (lf 16712016041) (lf 16712016041)) (lf 1116985075893731368)) (node (node (lf 55528894308389) (lf 112162266251316) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898132620) (lf 1130491477332590612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 7305658332095684329492) (lf 1859795) (lf 1859795)) (lf 1117009264881107028))) (node (node (node (lf 80999653353768227677749252) (lf 10469457948) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 1117004865827602490) (lf 12819226791) (lf 12819226791)) (node (lf 999917878962176198) (lf 1130514568553513002) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3309861) (lf 7305766428382346068006) (lf 3309861) (lf 3309861))) (node (node (lf 10537312389) (lf 7896071247040891846696) (lf 10537312389) (lf 10537312389)) (node (lf 4094009373) (lf 119860458373196) (lf 4094009373) (lf 4094009373)) (node (lf 1004422578034032798) (lf 1103503968992739416) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3441003) (lf 1044957172628963398) (lf 3441003) (lf 3441003))) (node (node (lf 4228128799) (lf 8633941012189639344172) (lf 4228128799) (lf 4228128799)) (node (lf 5973352517) (lf 136354475212896) (lf 5973352517) (lf 5973352517)) (node (lf 15906726061) (lf 7674728314962298044424) (lf 15906726061) (lf 15906726061)) (lf 1116991672695062580)) (node (node (lf 810742502202318980) (lf 1080962874132430900) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14966989007) (lf 137999849668630) (lf 14966989007) (lf 14966989007)) (node (lf 16712130775) (lf 855775192826560534) (lf 16712130775) (lf 16712130775)) (lf 14630871130))))) (node (node (node (node (node (lf 548883) (lf 136348502524004) (lf 548883) (lf 548883)) (node (lf 10846928735012546469894) (lf 131953475846196) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14966972615) (lf 134702925594646) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 127554489204758) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 864776897073512476) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959857203) (lf 981902372551442490) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 138004279935018) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 7674728331454972461094) (lf 3309863) (lf 3309863))) (node (node (lf 14295670933) (lf 7822338313941447966760) (lf 14295670933) (lf 14295670933)) (node (lf 11732412989545260630046) (lf 1117004865827799116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287299617) (lf 1103512765085892696) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457393) (lf 1044957173836922968) (lf 3457393) (lf 3457393))) (node (node (lf 4228112407) (lf 8265096202707324796972) (lf 4228112407) (lf 4228112407)) (node (lf 1477229061658411016) (lf 131957099724906) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999)) (lf 12080734260))) (node (node (node (lf 1597603) (lf 7822176177757792567324) (lf 1597603) (lf 1597603)) (node (lf 1333088032240467976) (lf 864791190724673590) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1008921229322190992) (lf 1130496975293464602) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056429) (lf 936859778536783894) (lf 2056429) (lf 2056429))) (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (node (lf 134152566751380) (lf 1117024657037197370) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711885015) (lf 2007272) (lf 16711885015) (lf 16711885015)) (node (lf 3277119) (lf 1044953872214982698) (lf 3277119) (lf 3277119))) (node (node (lf 10738630792) (lf 117659019165736) (lf 10738630792) (lf 10738630792)) (node (lf 12953567392) (lf 9150593983432754987092) (lf 12953567392) (lf 12953567392)) (node (lf 1925347) (lf 693629111150755848) (lf 1925347) (lf 1925347)) (lf 3441021)) (node (node (lf 15100813471) (lf 7822239241346715402292) (lf 15100813471) (lf 15100813471)) (node (lf 129206509461699) (lf 1130507969201946632) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507057856721) (lf 7010456379322219577356) (lf 132507057856721) (lf 132507057856721)) (lf 9060515898))) (node (node (node (lf 11074183301) (lf 810733698726395932) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 117659958689846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569923) (lf 1130534359092019232) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 118757993938976) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 94569274638376) (lf 2214731785) (lf 2214731785)) (node (lf 4362526773) (lf 963875880085143616) (lf 4362526773) (lf 4362526773)) (node (lf 9224362949183415074970) (lf 1103496271069052996) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3539277) (lf 15571026008) (lf 3539277) (lf 3539277))) (node (node (lf 981870491076804746) (lf 7822230229749414133804) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6778560579) (lf 8634085150467459645526) (lf 6778560579) (lf 6778560579)) (node (lf 15235342503) (lf 91268592222216) (lf 15235342503) (lf 15235342503)) (lf 918826692289069096)) (node (node (lf 15235063971) (lf 7822284277342989189172) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 1130496974353940492) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 8191237151226128269324) (lf 2056437) (lf 2056437)) (lf 12885426187))) (node (node (node (lf 756683911430455428) (lf 100066027552796) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129753983254668) (lf 105559827677242) (lf 129753983254668) (lf 129753983254668)) (node (lf 9003002018649834291348) (lf 1103489671985922086) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227927) (lf 1044953871812329508) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 819747497869492264) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 9150666030031676768320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 138004280164422) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473761) (lf 8191246189211708604484) (lf 3473761) (lf 3473761))) (node (node (lf 88521223348365) (lf 1008900880973905964) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151171) (lf 9150666044325327929434) (lf 118211393151171) (lf 118211393151171)) (node (lf 13355992209000575549482) (lf 111059801817096) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 94567328596012)) (node (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436465223) (lf 1130507970007253012) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 8191210134026410508308) (lf 991349) (lf 991349)) (lf 1008923970718318603)))) (node (node (node (node (lf 1138821) (lf 1117021359777448042) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 954863182198292534) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 138001863180310) (lf 1712209) (lf 1712209)) (node (lf 1121531563521933528) (lf 13959299094) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6346382602072256233604) (lf 9150503880653881835548) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170915) (lf 1008926169741606970) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 16443277380) (lf 6510288983) (lf 6510288983)) (node (lf 3457325) (lf 7969885243834116915238) (lf 3457325) (lf 3457325))) (node (node (lf 117110136283269) (lf 9150503887250951602216) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935550638) (lf 9150666036628746534988) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025179345) (lf 138004683096174) (lf 123710025179345) (lf 123710025179345)) (lf 3252619)) (node (node (lf 12819112095) (lf 9150566939844758159404) (lf 12819112095) (lf 12819112095)) (node (lf 58829979639883) (lf 134701181263908) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090799) (lf 7674755336560062316552) (lf 132507192090799) (lf 132507192090799)) (lf 981884783385329718))) (node (node (node (lf 2483101701) (lf 9150341751067296202780) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 8633995060882726027318) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080987069898653840) (lf 1130514567479771162) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1941725) (lf 7010483408616565243930) (lf 1941725) (lf 1941725))) (node (node (lf 1695883) (lf 9150638988642703196188) (lf 1695883) (lf 1695883)) (node (lf 4228309031) (lf 7896125303430559924288) (lf 4228309031) (lf 4228309031)) (node (lf 1117015867454570708) (lf 882809988421550142) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162439) (lf 15570812990) (lf 3162439) (lf 3162439))) (node (node (lf 14496825480) (lf 8634085125178692206632) (lf 14496825480) (lf 14496825480)) (node (lf 5033746499) (lf 14227898452) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 891787497707847688) (lf 15772442787) (lf 15772442787)) (lf 3383707)) (node (node (lf 106113677893777) (lf 9150404814656219037748) (lf 106113677893777) (lf 106113677893777)) (node (lf 8634058124478226456714) (lf 1103496267042521096) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506990739664) (lf 7231844329804901122060) (lf 132506990739664) (lf 132506990739664)) (lf 475147))) (node (node (node (lf 73735) (lf 8264952078723155656732) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 16845668388) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 8191210140623480274976) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 7822230227550390878248) (lf 10805715085) (lf 10805715085)) (node (lf 8120705079) (lf 117660629778496) (lf 8120705079) (lf 8120705079)) (node (lf 14832853197) (lf 1103503967650562116) (lf 14832853197) (lf 14832853197)) (node (lf 3473749) (lf 7969876249829001691198) (lf 3473749) (lf 3473749))) (node (node (lf 18143888236557) (lf 810742497637990444) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778691653) (lf 1117010363385938006) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365787955366) (lf 7453232278088559411208) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 981877086803935272)) (node (node (lf 12013887651) (lf 8633941016587685855284) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323589) (lf 1130507969470382092) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056439) (lf 6051225691885624573972) (lf 2056439) (lf 2056439)) (lf 1117004866834595916))) (node (node (node (lf 614411) (lf 963856087936090140) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 12885426234) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1130517866820010022) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 111061815083046) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 918826688061063208) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124077) (lf 8855392030659290234956) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162911) (lf 1130525565817438282) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391845) (lf 1044949475913236548) (lf 3391845) (lf 3391845))) (node (node (lf 990879889489084564) (lf 11543199788) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 963883583311200390) (lf 1080987063388242016) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234498250) (lf 15570370568) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 864790088797028363)) (node (node (lf 99517145063557) (lf 9150548929844295155764) (lf 99517145063557) (lf 99517145063557)) (node (lf 6375989323) (lf 1103500665894404116) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 7674737328758622568468) (lf 2040053) (lf 2040053)) (lf 1117010364392734806)))) (node (node (node (node (lf 1204359) (lf 16644104312) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 100062269489206) (lf 12282290339) (lf 12282290339)) (node (lf 7584096337) (lf 134704133701654) (lf 7584096337) (lf 7584096337)) (node (lf 2056315) (lf 999903577189629974) (lf 2056315) (lf 2056315))) (node (node (lf 7527046286980775231620) (lf 9150539909450900865052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 819754100241744018) (lf 123152013983802) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526963769429) (lf 16443326538) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424565) (lf 1044953871946547238) (lf 3424565) (lf 3424565))) (node (node (lf 10256777044239291965458) (lf 954855486690852904) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1581121) (lf 963886875201421396) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 7231754255613330292744) (lf 123709622460577) (lf 123709622460577)) (lf 3449251)) (node (node (lf 14966841503) (lf 1116987273641754668) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385788735498) (lf 1130488177992351752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 8781587002582412951560) (lf 16040943791) (lf 16040943791)) (lf 1116992772475125814))) (node (node (node (lf 4630683653) (lf 774704901707366428) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580040) (lf 8043735279319965663286) (lf 127554691580040) (lf 127554691580040)) (node (lf 6107619411) (lf 1130534358689366042) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 8191210137324945391642) (lf 3219847) (lf 3219847))) (node (node (lf 1433759) (lf 136349911810076) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 7896161332227578953792) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 972881980969123902) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3457353) (lf 111063962566726) (lf 3457353) (lf 3457353))) (node (node (lf 85231410240267290920763402) (lf 1080956277062664232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 131955623329876) (lf 15235326147) (lf 15235326147)) (node (lf 1603345245796859940) (lf 999873890375352328) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 1116978478555529244)) (node (node (lf 15101075617) (lf 963869282075623476) (lf 15101075617) (lf 15101075617)) (node (lf 44535388921869) (lf 134705744773128) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7231871351402665394188) (lf 974931) (lf 974931)) (lf 963875882702389312))) (node (node (node (lf 1122439) (lf 9150395794262824747036) (lf 1122439) (lf 1122439)) (node (lf 11068316684945203691532) (lf 128655075131446) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308436063486509076) (lf 134705745002532) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162383) (lf 107763145932836) (lf 3162383) (lf 3162383))) (node (node (lf 14027071633) (lf 8855247895680004816936) (lf 14027071633) (lf 14027071633)) (node (lf 8120606761) (lf 1008911876358930496) (lf 8120606761) (lf 8120606761)) (node (lf 15101304989) (lf 1130534361507938372) (lf 15101304989) (lf 15101304989)) (node (lf 3359067) (lf 7969930293024530235454) (lf 3359067) (lf 3359067))) (node (node (lf 33537051025421) (lf 819749694074175532) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747289221) (lf 9150666042126304673878) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365385072806) (lf 1044926382142177288) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 1053934681110429736)) (node (node (lf 55528357404707) (lf 7822338320538517733428) (lf 55528357404707) (lf 55528357404707)) (node (lf 8707854109071898132676) (lf 1130525561656688652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 7010483405318030360596) (lf 2056419) (lf 2056419)) (lf 1008922873824018516))) (node (node (node (lf 1663115) (lf 1053928081825677340) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 112156897542202) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881991) (lf 16845717546) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244321) (lf 15570616358) (lf 3244321) (lf 3244321))) (node (node (lf 14295408787) (lf 11274764328) (lf 14295408787) (lf 14295408787)) (node (lf 4362575901) (lf 9150548943038434689100) (lf 4362575901) (lf 4362575901)) (node (lf 1008928926708973726) (lf 134705745363024) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3539301) (lf 1044949476047454278) (lf 3539301) (lf 3539301))) (node (node (lf 1302559) (lf 8043645201829859950636) (lf 1302559) (lf 1302559)) (node (lf 5973352519) (lf 128657893703776) (lf 5973352519) (lf 5973352519)) (node (lf 9224444022773874507946) (lf 7674701293364533772296) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1008905281637974068)) (node (node (lf 774711505958748292) (lf 8855446060660679245876) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7449862223) (lf 137999446966294) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 747682203089190934) (lf 8121147447) (lf 8121147447)) (lf 1117012563415990362)))) (node (node (node (node (lf 1335435) (lf 6715371533333206204444) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 7527136373262611120182) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353741) (lf 16846225430) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056427) (lf 936856480001851414) (lf 2056427) (lf 2056427))) (node (node (lf 81605370723245044590002182) (lf 117658213859356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557072917) (lf 136347495727162) (lf 3557072917) (lf 3557072917)) (node (lf 136903762043093) (lf 16443441240) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277113) (lf 7969849217236121141290) (lf 3277113) (lf 3277113))) (node (node (lf 10805747849) (lf 116559507521576) (lf 10805747849) (lf 10805747849)) (node (lf 4362575905) (lf 9150566961834990714964) (lf 4362575905) (lf 4362575905)) (node (lf 1013431976446263456) (lf 6124985639985762959368) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3219847)) (node (node (lf 10625612834976808796176) (lf 136350985551916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 120410282221763) (lf 1130496974085505032) (lf 120410282221763) (lf 120410282221763)) (node (lf 24696987728) (lf 6051198665889813790732) (lf 24696987728) (lf 24696987728)) (lf 112159246352442))) (node (node (node (lf 13221568645) (lf 774704904525938716) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 116560447045686) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 16845635616) (lf 14295916691) (lf 14295916691)) (node (lf 3416479) (lf 8191327230915257237530) (lf 3416479) (lf 3416479))) (node (node (lf 1187857) (lf 7822194198753371848744) (lf 1187857) (lf 1187857)) (node (lf 135252682399922) (lf 8855392024062220468288) (lf 135252682399922) (lf 135252682399922)) (node (lf 122610245066907) (lf 134705745215550) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375437) (lf 15570911306) (lf 3375437) (lf 3375437))) (node (node (lf 120407194837147) (lf 128654135607336) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 8855419057754612645974) (lf 14161633475) (lf 14161633475)) (node (lf 16040927431) (lf 7674539163777948139528) (lf 16040927431) (lf 16040927431)) (lf 810740300963545128)) (node (node (lf 2886000675) (lf 1080962874132086836) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 1130488178260787212) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 114358605185036) (lf 811091) (lf 811091)) (lf 1080969472745799744))) (node (node (node (lf 2751602697) (lf 7527091322972686172188) (lf 2751602697) (lf 2751602697)) (node (lf 95119165653132) (lf 918839882200645690) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002018649834406084) (lf 16845684774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293455) (lf 15570599972) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 7084369471799921393704) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732671016) (lf 1116998268758032448) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 8265136760400524181660) (lf 1130522267014070342) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3318163) (lf 1044953873557159998) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799912972) (lf 9150404810258172526636) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 116561454579844) (lf 1117012562409193562) (lf 116561454579844) (lf 116561454579844)) (node (lf 136905372803241) (lf 7674611221371986198536) (lf 136905372803241) (lf 136905372803241)) (lf 11275395112)) (node (node (lf 55528894341157) (lf 7896161325630509187124) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 738671711003901972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 8191102047635353419796) (lf 1859763) (lf 1859763)) (lf 1117009265149542484))) (node (node (node (lf 81000833945388945089052676) (lf 7527136358968959959068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 13690830906) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101266) (lf 1130517867088445482) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3162407) (lf 7969849215037097885734) (lf 3162407) (lf 3162407))) (node (node (lf 12147990677) (lf 8265006128515753967656) (lf 12147990677) (lf 12147990677)) (node (lf 1564735) (lf 1008918473428697164) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130525566756962392) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 1044949476315889738) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 9150449846254446313516) (lf 6375612447) (lf 6375612447)) (node (lf 5436383241) (lf 1117021358502264932) (lf 5436383241) (lf 5436383241)) (node (lf 16175177933) (lf 7969876220142187741192) (lf 16175177933) (lf 16175177933)) (lf 1116991672963498036)) (node (node (lf 1368103) (lf 1116991671688265780) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 134701583253526) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 882796790993436694) (lf 16712130743) (lf 16712130743)) (lf 1053965467436007520))))))
set_option maxRecDepth 524288 in
private def p28892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187c1008fad037631dc7f7c27904993fae7fd8fe91fb73f5c61f4faf995a3f3c3198c5f04e6014c3108fd517963ebc0348c771fd60c3c7f78ff91fb6027c18a80bb1ff630fc6028fe903123f2c65281b109f13fee0bd8c049ff306fc1398053043a196c31c868304053fbe7f58fa1061e2f2c31980c3018a30fc64e85d70b9e153c2ab855b036e3cca7f5c63306213f6e0348177031e027c0618c3e9f9f188430f83f107ea18de64c8f5f192918ce3198fd51f5e18dc63b4fc780c200040894665807a3cd231bccad0c6609f402c8bcb1f8e063c1898315055a18dc602805104de01b43108f2d193a03141f5866518523fa40708fee8c6f3014137806d194a0fdc31b8c290ccb06ac7e546378312014407086650cce18dc31c81530cb62f9404f80c1023e2e8a332c1891f6d18de33286670c6e18e4337865b0272027c25980bf018a326464e8fcd80ee0fe405e4fc784de01b413e832b187e0c4c0618177032e064c6028ca518520fdc0a78fc68c673f3413e80711fb632b47e7863302ee065c0c9818f06560c3c1568feb045208ac60f8d0b07ee3f8c0288c3f185231dc5d180e104de031c7f74ff79fe6027a7f7cfef013d3fd638786669fd701c47ed804300b23faa7f9c6671fe31c3c32d4fef8cba3fb67ad81129fd73f8c61f8c2918ee3014652826f00a203841fb81130cce18e432d809f018e3faa319c27d1f9e3f3402180711fb601646568313062a02f418b832b055a0f8c7eb8fe30c6608747f48c2918ee3014137805101c2019c5d181130cce18e432d805f013d3fae0338ba28c673fa43194fe79fce30cc0c48bf49fcf06040c28c1c8c670ab46148c0501c218cc1158ca88c6701440e081130cc618cc34d82db053207e27f1c06b00da309a7e6c27d00e23f6c7e68313062a0ab47e7832b1fae3f8c7f38fe9985206046024fe78c4e09841958fa9062e30a46278c0517ca03847f34fa980e2059c7d44fe780a20a7c16d81130d363f9638e86629fc73f9c01c8fe49f9b01640528c4f1fd208747e68fe29fd332b413e80711fb631dc137806d031e064c0cb8177014a189c13086210c3e30fc6148c05194a0fdc7f48ba30072024c047814b1f8e032c64e83c71932158c2598929045a32a27e3c0511f8d3fa6028802f018e3eae030809f1f56191a7f3c62704fa01c47ed826106263f3c19581ab011d3f966278fe3844a2e8a7f0c1ab06553f3e0528fce9fbf0c3c7eec315031e0caa7edc61f039209327e4c5db0b9e0b047e44fd98302044a7ebc1631f9519fe38e867e9fab189c30f826304ce01d413c8fd09fa7099c7e8c1c304993f3e18980cf06553f3601c80669f9718840a2c07302893f26195830e9f47176c2e7805905823e8a7e3c0e1013e195c32c865b0c6618dc31c86750cde199c0d0813909c604527e2c1931f313f0e1008fc18cd21bfc3424fbf822601847dec6630e3a191a7ddc72f0e153ebe30f80751f5d3ee61e383ae9f6f01440894fb5853e00d40f1463d8c7a1a1a7d9c31304fa0b0237dc7250df53ec6343809f0c7a197a7d7c279049107f60d684f883eb07d400981fc9f5b06fc1004fab8e3a195a7d4c041011d3e9e310861f07e60fbc7d2cce91ebe33c27d1c0b101660c527d0c0a51f3f029c18a470780b209f40e0821a8c8319043834f9d807e3cc27cdc0cd00cd3e663108f9780e60522188c5db0b9e0b02187c311016e0c3a7cac1b706553e4e3028293057d127e2f8849f0c2507360e581cd0bc53da626e8f689f2312ac7b946438c861c6a7c7c5f10c613c9e032812e8e4704d40ae463f8c7e1c8c7934f8d8c16179c7c5cf7b0e253e260d481748d2b1c9434a4f8781fe3e0e2f98f828c8b1914390c7210c493e167be85089f070a341534f79832e3de41894f818bfe3dca7bfc50b1efb1b8c7bdc63f0e461892307c5ef0c1d1aa632286a89ef302ec27d4f538be210e425084db0202118234bc6251ea61a5a7bbc4cf0c613dd62fe84a71ee717bc3094f71884616aa366c7170d993dbe06b832a9edb17bc2ac85fb0c211b5e39786d68c1f156430746d58e5e1b527b5c7170d2d3da60d7808302e13d9e13c82449ecb182c284842f8e2a1c5c3724425884a02a42174f638bd6122c21984509ec301d40e18279048d3d162038f4489070ce42414f4588ee3d127afc07708020ce41d842a58be60a927aec3771b193d6e37f86689eb302bc05a80289eaf17a429b8f558c4a1bc47a9c7170e4d3d460e281c70bc53d3e02d840106dd3d3620580bc9e9713541ee4f498ba2177423f4f4787fa3d160c884f49e87009419a833702220a8c2f14f4189aa0f8279fc5830c6118562f786149e7b144c1fe842c9e7702dc0dc4f398c3e2a9279bc5610bf6184a79ac057045e019a795c0f503d200a2241c07708020eaa23ec4830ba611f25d6cbad09662ed227bc07706663caa279c4f7017213ca799c3fb08593cc602b8f2f81aa019a796c1910a260ff427c4f2b87860fe41d54f2987f60dba793c5e70c493c9626e86309e47186c1c68f21896e189436b872f0e413c7e0e482449e3b1c4c377c7250ddd3c6e26a86309e3317842e98f1784260b0278ac5e10ba6064c15f44bb8c360e3425d4f13887a10fc0144f118c3a0a2418082eb05c93c3e30d84e3086e12da786c49309362b12785c49309362902305c5e70c153c2620984171601) (ReplayFast.packedGroup 6 0x20d0c6290c42173c30f85d900da01a40378c3b178e31f48168f5f1f5e11bc242851d18fe14143f34001800240ec63b4001860e1abc607819302ee013c0d08001206e044c1368ff683430c1c66086af181e064c0bb80b90156013c310861f0342051c01280db0762044c33486ff0cba1acc04f826d04de32cc66185491ff632c2183c18d188106860c68c4103262f040a58cc10d5e04cc0f98177009e027c32e81a10dfe194c353823d060e32325e0c26d191906863578c0f031a064c0bb804f0c42176c2e7865b0cba1c3c37f8667022603745e081a1057e29225e0cbc1206a2f72329c0c119821abc607819302ee013c03e86550ca61c3c38f86670cb2046c04f846f04da09bc65885491985330681d86af181e06340ca819302ee013c65e8c431906031c036826d1982027c32b865b0e3a1c3c33a8667063a40aa660c195017202ac310861f198233bc7af83b119c60ccc1ba8cd08d5f303c0ca81930d5e0ac465e4cc187da0fc467185491a191abe0ff8c5f0d5e2f9e1fb83f3183e3e9a357d03b181e064c68786af0d621acc38e870f0dfe194432d86691f8e31e45f3826f198615046604ff984ea32227e3c2b1181d343e6078193009e343c15880b90156188430f8cb31ebe0ec4658832d1ff13efe2378a8c9a1f40ec607813303e6064c6878563056231e2687cc0f0326013c7fd8d0f0a920ac46584d0f8562330a673cce90a8a343a60fc5490a82339a607c1ff026607cc5fe903b1802303c60a8563183e3082607c0b90156188430f8f5f0762304c1998375181d307e2a08c1e83ff30140c681ff1883031c61f41ffa0b2064c2ed85cf03fe0b140c68195016e013c6208221194a30fc7e890550dfe068433c4c41a0b205dc6208271000b013c7e386df0d0e080400280031f7d3f1e027864f0cd63f1a7f8c3f71f4d081e7f88206988341640c985db0b9e07fc162818d032a013c3109037188232f406380610c9a1bfc0d08a488cf3188452441a18cf219a40bb80ab009e1884089811b01b6138c0a3814b034140ae0bb80ab009e1884089819f01b640aa82cc19320ad40ae0a5814697cf064c0c68c41018e065465e8177009e188430f902b17ce037408a846f19623d7c659806f07de027a815c193031a31040638195197a05dc05c80ab009e188481a80e3179e051c034814b013e0fbc1f483f3205632ca82bcc8d056e301282ac26b037e1a1410450538d5229a27e8c61f189e31dc03a8fd0a0a307e4324c1c304c503c632480f0a09f31dc1718c8ca07701d480c464b8c96195281cc0e102253f1621b84e3097119de2718b7283e7204461481f30cee176c2e7818d1fae3f5415f43119f32038c0ba41f383e640e462741f3985201cc188821d1022171c31085db209e3f140f9903b0ced3f162ed85cf004607047e282c4a09f01cc31486210022011c0218147029206340ba5039844a0c4280cc61f203119de4088c2900ba176c2e79039024d05ee02780c702f6067c0898ff50ced413613e8312a0970de461850498bb6173c15e5045836e148280cc1c904ee0932619c011007205d40a346438c861b42408c81120311b6639286d890230c4430f881105a22e22408c61f102218845b283110b8e176c2e782c90c26280c25384ad054e2d542798b7701ea03fc271814718651c5638b87148623187c188893e8d971c9436543118622323482490450bb6173c15f50498bb6173c79cc2bf0d530c5c3548f38a08b0c9430f9044a08f083c15e50458d5229a2821c21305791aa630f901906022b92350c6a90d414106313841f0b5540fe65983f1198540f60c98314a0770a9c0c680e3029140e65df82bea06b01cc3109034a06f01cc310802b005a2f3c5f3903581c605940a34fdf835605d27d4c2810c7130be0678fa88c8b191435046618c3e0a041ff85a50b311926330871f0c91309e6138563185d2e5e5d68b9698471884313861f1e5a102c2d78598862318e41408fdf18460c42819c3ff017940c61bc8c7ea037102c27c4c238c720a04611832b031e084c18a4c2384260c3a5edc0cd20112efe0718fc49777308c5ed8bbb029a2efa5edc159029e2f6a611cbdd1846054c5e04bf5a0362fd40bc8bf6a05f143c240502d8c42187c63e8f5f18f540ae310861f075e2f441d9802b00fd40a60298206a04f1c3c341502582263002325c70f0c95408e028809f1fe60472810c62108d211bc27e8c70a03f1cbc350501d81720c525e8c6210c3e01dc7af83af17a20f1c66e501b82f6060461150198c3e295a80bc5db0b9e063c7fe4fbb8b863eec376501589662d92809cf550a651c9e39386249fe33fc4341501183620caa807c0531ffd40361a68f56a0173cb4195500980e200e404750078c5200e401d81729f5f0fe47d7500587e20fd466c50038cb6027a800c70f0d613ffe0df82029f730cbc1b24faf80e2188430f8fb88c7318cc62f8cad1f5e40047ff8c77037e301431c809904e6014c10e8fc905663f5c1008c291fdb1a140708feca00318cc0c78fc89ff70cbc7fcc46f06c918e67d78071195a3f3c3198c5f04e6014c10e8ff902ee064c6028c2900d618e27fccfaf00e218cc62f8cad1ff63fac7fc4fff8bb6173c13c8ffd85820c527fdc61f00d601b46148c771f3209e4011824c9ff330147e7827300a6087431cc09f0cb618e434182b300a6)) (q (ReplayFast.packedGroup 6 0x311e1bd837919da143c6754005865a001c004866907fa0012358c5410b5d001e64c832d04da01ac0c1804f013e196c38786b10cb21c7c345866f0cd2001c1bc8001009e188433c84fd08d20d9233cc3fd081633ea196c1830cd201ac310861f188e01dc7af840307620ccc1968c73150e325430f86211ebe0fd433c432d8c42000420184fd08d201dc30f83b1065a3d7c17f804f18e6406454386af013e196c38786b1192a013c1b24c7388060e24640902c988f311c63983f1193131ce6238275030619a40358001009e188404f865b0e1e199c639903b191231ec20386a71801322681d8c891903000431084f906f60de46404c8987fa40c2639cc470cd231cc6448669030609d4035804f013e196c387866719a231a6000804f0c4231a42038bfd0d4f1a9c27e4cd184ea013c04f865b0e1e199c17f80010c42334405d811b89fa11a4027905702363012668c075000218a431086270c3e092412680190386099c64a840709fa13e405e8b3d08ee033c2904c8984ea060c64c806b065e013c04f865b0e1e1ac4000862106f20d9423484fd07fa3272639c27500d6060c027809f0cb61c3c35880010c4231f462d8c7318f6101c6848c0098e700040278621065e0d941bc846918fe0ff427e4c478cd21c3417f86210bb6173c30f8c8919e201d480c8c7319a20f941c78cfb058a308479686a901c20adc6238a19026a05ea668cc8900ea406463982ff0d5e060c03580010c42334467484071842342627e80e1056e11a48114cd1800218841bd83791a1233ec1fe850f09f11c36386800108163ce46688fb11a1e31da7d8cfa519b231ec1f2824119b93e961b183ed07ce31f41208cea9e7309c462f4cd18002060c035804f013e196c38786b119a23254310840b09fa11a40c1806b1a1e316c6618c009a1f189c30f827b0b3214fc59e85ae99a31884000840b09fa11a40278fb919a1320663f850f190133461b18c7d04820012661c0e1056e408a334cca5186e19a2659c633191930de30f86211ebe32cc64e84f7186d32ce30f86211ebe0de464a4c6b84e6317a33cc67919d10206015808098cb01dc20286210c3e0ec400d8bd197a2166261bcc37192931060608bca986f0dd46484b3d8c3e01d4126801916792f46310861f00ee2f441d74b3d8c4e187c03a8249049a02f40e18b3c984f0de464e4bd1884602f259ec0d104cd2a1e03a861f04f609340138621080a0ec2392c2210ca509061ff85d70b9e187c03a901904f616642d28552800b0de46754001800230a41208621000a2a52182c46902290016620818f000a40ec8274241860a02e412080c101922f4464c8305188206440028241018203243928cd1207631940c78c6b05c6176c2e7861f0ac6069479c8a688e4b15246598cdc860b31040c8818f048203240608005207618841828725150e338c59e4c0f9a1a11bc6104b3d8bb2173c1b184850c42187c65e8c0b198632d45e7846f1f5e30dc59e4a878bb2173c1b184850c42309a392c5d9188206442e78363090a063c12080c90182001481d8a871a1e1c941718fa5181e3e9e2598ca49f4b3efc5eb8faf19e9303e6078cee8e4b32f465a8bcf09661c92687ccd7177a3ebc60c4a8799062f1c63f84b31f5e31f2182c5d9188206442e78363090a063c002903b0c423014182904f194a11bc5434305848231040c880c1060a32ce5e58ca51f5e19a2620cc41048100be0178cb2872f001c1cb4cf98c42338e1718a9480130b8c30f800899af30742598c1499a334342598cc18c42187c7d24c6b8c42187c6588cbd1ebe12cc6594c65a05a12cc6414c378ac632ca613cc01190611bc5a14c2588de0452607c5d909c2173c1b184850c422a5454684b308de30525f3c1f3184e30da1cbc563072d2f761368ff88d4f11a41c8c0e102290c16002854106f233e2120c005048232341828632848300141208fcf195a0c162a08ca88483001481d8c77000230a417186210c3e0c1464a8f5f1932152465680098ac62a92003c26d05c6001c004813d07220902182c001000a40ec7f18c7704da05dc027809f0cba1bfc35380011852001481d8c7705c605dc5ee8c3f207631dc13682e3063a0c125eec3630b9e17640c88c05090a3efc65247e7a00a33a41f68cf08e4b3ebc659470d8a8240ec64346b3995214fc64a46af8d5e09cc13a8c648d5f31cc1388cc28cf30dd466b466989663262331c33306ea30aa329cfb1040500be2b18b64800b30140178005191907fe392870d0b85001600280b7202e30fa017c02f000a176c2e782ff058a07fc6528191187d07fe15b81ff05fe000427081990cf2287409a81a310cd00be0028001017202dc05586210bb6173c30f85d9184a30e480b8191058a3194638802f060e12cc6358f5f076231a4242802708de093462d82e315190c1e310867906022a52181c62115a900be0028c39016e405c6328001184a00bc62d82e3034a29ba017c0051872064463880b7202e31942ed85cf058a000461280b90156188430f824d004e0ec463584b305622922002c00503363f22002cc5f005e0012137c2e3060500be15982b118c900160bb804f03fe40e433186690e3a1bfc3238685000a088405b8fd1037e09ac1044005818e05dc05b804f000a0184135802f1fa107fe614800183fe317c607818d032a40ec66081a117ce) (ReplayFast.packedGroup 6 0x31dc2b18cac865b0e44196439786f204f21c8c6b3048200043148621071e01cc7e58149002e038c1c8800904fe02f406b80d102e90e461208363071e0fcc063839104f60e5c64c43f3800218842e785d9030e05f40038bf709fa13e42888480818f00040638fdb18810e5e19783ed00de3ce431080730002052406d804f013e196432d871f0e1e18d43338c77072e2ff48108114872f188403980010292038c06d804f037e002c0168be487230d8c2eb85cf0c3e16642a985a5184d0e3e0028c28848310241208c9484eb2f0463b424187fe309a100c00517cd062e600817b187504f605d80af000a07cc00086210c3e0ff433c8403186233ac0a485630046093463f411b830e308460a805f8ac63002017c2b70225001e0c3818b1839001600086210c3e001400380bf019200bc6208c9d00e23ebc64c811b195a18e413a8c9507f60e5c63b856300be24a208dc28107fe0e42017c11b000a001c06080c9027a3274310861f04022f3c6568faf005d08060028cf902371884003813d0192031c0028c9d188201c463b9019065a325408d892b07f630fc05f85d70b9e153c2ad842d0852145c1e88ca10702324209ec005191a0fcc000813d07fe001c0648241191a0b8c0028621017e310403887a3017a09fc824413d800e032464e411b80be001e08d84ff027a001431084e919c6046c0038ff10402188430f903f195a32f47af83f5071d162682483f3864a0c0a003c11b0402000464e800704fe307c632830787da3262003cc8d0402327408d80050c42176c2e7800704420fbc6528f2d06520b14181c3070605001e08d820107da0fcc64c8007194913a608d84e909ff3f3c65644e9823600042748c7909fe40b41c483ef0e1a320a27fc3f31f4a31cc64144e987c62a1c6878fb08483327463b827b1679046e10080050002188430f8c9d0236090465686330c72317c13a8c9504420fec1cb8c770ac6088c494439784f22cf213ac6330659090608d813d840232743308ca88237080464e800500d6013c6468183027a32b413a809f0cb2196c32e865f0e3e1c3c37f86df0cde1a2c35d86670dba1c041208c950442046c81d839718ed046e1fd8c8d195a09d40c180050002317c08d8ca518d231dc2748b3d09fe029c799859b0b11090609e8005065a40ec644413d8402327430f83ff027a09fc2cc85a5195104f61008c9d07fe32340c1800500d6000402786211e72027c32c871f0cde04f46358c94827b32340c18201193a001403583630482413c09e80e11809080610083e707d60f943598cc0872b0b8c15b8a128443188430f863684030de465887250c6632b464a8c0b081e189c2d5806b0266013c62f82011fd2027a100c001009e187c32c865b0e3e1c3c35d8683072a31dc03a8279049a0c547e881bb055a088410043958c3e18847af8c99000a01ac2b1839508262d8a392ccb1000a01ac0278c8d195a32240c1827500ea406404f8c5f0cb61c3c3338725023632cc652411b8002188408d4cb3830601ac0278275013e197c36f87010cba1bfc36e800509d2105c2c4472580ea406462f823b04ea060c035804f0c3e02ec1268fd103761c92658c3790d6531ae6878c6a8013189c30f800899131884635d04f152931a667c8c8c981731ac65646698a0a2d72103c207013d0ebe1358fac871f18841f1800109f21f9c66e84f70a1e33141c08cde871701dc1d740058cd20e2c3348001000a322413e863306261504611832a800b0e3c3108669000a32747968fc8800b32cc2c38c69000a188430f8cb118163d7c81f4cb3871e19a46448c9d195a0a0400083130c42402a644c00519190e3e310866900020e3c27c84fd000a322465985cf0bb2152465dc4a509013226310866900020e3c27e8469191232b41f58c6b00d604cc62f8fe9180a0384159902298171abc334862100020e3c27e8469000a01ac0278c0b01c2060465ac09f1fe60452644c6b318d319a43108001071e13e40028379191232d4319837b18d132d61b186210cd2000427c84fd0b9e189c30f85d904fe16642a0902f0b5d32261b185d70b9e155c1bc83630cd21884000838f09f200142eb85cf0c3e0dec63482810b32154c2d28c9c98d332d42878cba94f3129429046b18c42187c353c07707610e467d180bc871f19a42038c95000a19a4205840707fa175c2e78379196a18cc2ab40058cd200141c5c0c70192188461f8f2d19390cb61b185d70b9e155a136c6270c3e103c1f58cc1001309fc3588598800f01dc310861f08060ec41998001000e13e2002c6210cd20004002840309f201dc30f83b106663d7c64a8379000f0dec1ba8ccd0a1e332a002cc990cd20cb400280070c4200041f184f905c6187c1f883e507160e3c53c826d195a09fc004426d8c4200041f184f905fe176c2e7861f058a1aa453481b706510026313861f0b32107c66e853f0b5d001e310800107c613e41f68c46800b0cb413681830cd201ac000804f0c42027c32d870f0cce0014003800919b2101c3538c14800f0014196826d00d6060c027809f0cb61c3c3338669000e307c63440078c42000400384fd08d2013c1c88c2098d318843348001000e13f4234832d04da01ac0c1804f013e196c387866718d232043598c209903060c0358cc2800f101c2058ce8800b0cb433480010c42001c004800509f2))) (q (q (ReplayFast.packedGroup 6 0x32740dd80cb030d036e3108bcb0186017c05d84fd08d205da02fc0750c4e187c7e9824880bb001430f83f5209e2a92002c00501b63262002c6270c3e001403a827b049209340e1826700ba033c02f40db8c4e187c002807504f6092412681c304ce01740678019017a102c09d405d9932187c002807504f6093402e80a500bf02e42cc81bb004e00640098f39030600042eb85cf0c4e2e8c62f8c0520ae05fc02980e1041216bc2a986871e521b7c234866b022d0176313861f00ea09ec124824d0386099c00c8001005e102c05e80cd174500be00086290c422e8c61f8ca5019a12cc05e83ff0a3a19a464e40059932187c09b80b9016e16642ed85cf0bb201740c882c500be036c1718005024a183c23f81a5060612cc0178cff1436124c50840db814a02c40008b9f0226321a02fc18b00bd017609b80a5016204ec06d805d023600e4033821d1e72060c62f8c0520ae014c7f68ffe822700e40bf405d8172187c05b85991e7201742d28c8681b7176c2e781370172187c05b8599058a18a40b880db0b4a321c17185db0b9e0b1462f8c3f20ae044c5e5417f8ab6019a09bcc99026e05fc0c5c6211e5a04ea0c3c067043a194a0bfc13702760ca41ff862109f205fc63b82e30a1e30fc6508589063a187c534838d14be0f4464883730d6505fe314817118ee0b8c61f8bcb029e0c74434417d8c5205c463b82e30c4230fc5e58ca5029e12cc4384137826e317a0bdc2d114d904de08d8621026e04ec20584f90a2205ec63b817d01a606b4804417d837e0b8c0298f39030601ac2e385db0b9e093c11f868d0d160af4309870f0e3e0abc34186a504de3eb416c8a1a82f7102c31084fd08d23ce464e8bcb07ca03140bbcc81180904ee09e8ca480bf18a431383dd00be0b8c0bb813b193905de5eb813d8966162209dc621076e3e9c53a405f8c422f1c6418c7f0966017a09bc11b1e7218a4310813d026e102c27c8a7909f904de0668053030601ac63b82e3037e05dc32c871f0cde1a2c11f824f2012052c09d813701c2335a0bbcc9d07ca027c0658c3e827b176c2e782c501b5046e0008ba28227053c42d405d832201ac0bb80a5016200045cf8c7f1876316c600803907ca032c02982b700ba081a06dc6290c4e0f740b8811b05c6036c09e82b718de30e40898bc4827b2fdc60c81131779046e63f8c3b18b62f1c60083b7029e0adc42f4113829e0edc43540db8c42187c50c8a13071a2832063c3fd0179017e1db8afc80bb08740334007855e001a017c4b319ae0adc638400785622ff2002c5db0b9e0b140008621173a2e545d38b970729000661b8005000e18cc000802f00e609f402c8fcb06260cac0d78241017900be002903b00ba18845fa8fe7005e0802002c0070002188430f800500ee0e3c0a48025076202ec2018313062a405c18b82ad00bd001600380010c42187c1c780730292008c7f7838f000a07cc1fa8007177e00047e5805d0c520a0480b8feb02e9017e31080730002052406d8fcb0296017402f817b0312310a02fcbf702fe307202ec0070002017c02e813d0c65017602f861f0c423d7c2eb85cf00ba155a02fc00700be000413e8313071e3f847e5405f80be031c1c7405f800e00042ed85cf00be09a47fe405f800e0004310861f071e01cc0a480231fde00140f983f500be0c1c359405f800a07cc003838f00be09e414083f480bf188403980010292036c0118fcb0296001c027861f06260c5480b824d062e0ab40c5806d013e195c32d871d0e1e19d4333819f02262fda017c40b1e5a0022003cc8d0c42187c0178f5f023640ec13a80070712088430f862100ee0004027805f0292031c01280db07620f8c1fc840302fa027c03680691802320c5e38fd7034105f6027865b0e1e199c1bc8c19184a33d209ec0590c3e101413f8bd10011001e003840307e5046e0178389044200bc30f86211ebe01dc00085db0b9e176402f8149058a00941d8837907f2100c60c8c6f19ea121415b846f148d017e002805f0cc61ac202fc00507f2412a02ec61f0c423d7c0028001080a1ac401283331f3230ac1ba8c2c805f00140f98391005e40ec08d8391005e40ec100862100e600040a480e301b6009401180c717ba04f4027805d00be336460a8beb18fa00b4036817d013e0f8c1368ff119d6061c677417d80b2013c32b865b0e3a1c3c323866700c20454089821d08d20ab40be405f872200bc81d82010c4201cc000814901c6036c0128023018e2f7409e804f00ba01bc02f809f07c61f9c1f783f107ca343467d818789fa3cb423b812880bf00140f9903b00be016402786570cb61c7438786470cce339c2b18c7b17c2409401682ad00c2045410e846902fb086c05d836e805f04f40008621071e3f2c017818702fa001c6098bf7080e07f2017c13d04420e44357838f09fe01bc31080730002052406d80c7009e027c32d870f0cce013c602802f18bd04f61c8800503e60cb481d8201018e046c100862100022f741b187e709d20c141bc8c47027a13e2182c62100e600040a480db17ba00140f9804f00de017c04f865b0e1e199c1cb830509f913a6100862100e600040a480db06c61f9c00281f3009e13a4037809f0cb61c3c333805f0c6e158c60781148c6f013c6128c8280bf017c61044e9809e31f460a8cef00da11bc65a43f59932) (ReplayFast.packedGroup 6 0x1a2e01c809089e313c422082488d0f160c1ef468381ce050233ec441099613ac124467b81c606340b081408cf307d40fb828f034119d60a0814501d2092208ec52f023919ce26c8f8e8ce30cf419d85e28cdf088c1cb466d866a0d6a334c4390441199e0c783128cc70a34152465f82d618c232ec57b04dd196626c863087d7065c32c43e78b320e56293826e82f3163405e40539c6a3a64737805300621972065c02d00c1014e7378e9904d638d43318e450cbe087c75f8e5902fa3af402983e707d63ada029c0cb02f201ac02990031fea0e5470643eb87d614fc76046639cde034c32f821d043e3964330c03d00f9197e74c8e6f1c6a19763098e0c8c8b0cd41af42e58c8a0b9232dc331030d19661408f4c8c4b18941cb439585660e5203fc3bb00fd195e26c82a68ca70fec21345a78b4e18c2328c33108ee061a327c33106b518ee013835c8c733d440fb46378bde18c231acf5103f5189634283f105b5185e7aa83648c270acc308c3971f820e52307c28101790c36140830c8b8f3f941ca45c3819a01f22c4c33106b915de198835e866b0cdc19a85e28aeb0974318457380c23ef41ca45718c7a193c03042c381ae109a15dc2bb0baa0b0a033c01500cd15be02986528ad301247a1417f82063caa040c05702fd01a60348080800300045cb456787063d722b2c0011759018602780608a6f18642b445358c32159a25bc6190ac90e4e30d84b686cb17a429a413980d604e202ac05506c9081602982048413014c104420380a6080a08ac05102290466028811880df01bc1c9407f80d201fa150c5ed0541115e2f5845688ab17ac22a44538bd6114a172c61d05c912e630d84b885d3187417442e78c3a0b9a228c5eb08a114ce2f485368a6317a429844ff8bd214ca274c7170de1132635686a2898f1ab434c44c58d5a1a42261c6ad0ce5130637586e8896b1bac368449f8dd61b12233c6eb0d711196375867088c71c2436144618e121ada22fc7090de50eb639783ac87eb1cbc37c43f38dbe19f21f8c6ff0d3d0eae38f83aa87cb1c7c33d43e38e5a18921d8c72b0c490ebe3948624875b1c2c2e1400b8c76002a1d5c63500150e5e02983ae872b03840288fd88723186c7e2438f8bfa127a1b7c0751ecd0cb62888f448653012c79a431b80b63ca218cc0d51e650c1e06b8f3c860b01dc1d5409780e2025a049c07101250aa62f982a88437016410d430380ee0eb2162c61f0ae1093603a824c848b01d4122424780ea091a155c0751e3d092e03a824a854f17c423042758c42130a137c61f0ae909b631084c484ab188426342498c421302048c0710121023e038808e812b01c404a42418be2119a11fc5f108c508862f8845e840f17c423242018c3e15ca0fec61f0aed07ce30f856e834317cc153419f8be60aaa0ccc5ef0c21050e0398142828301cc0a0414780e6051a0c5c6210991061e02d836e83070ce47a7417d81aa19920bbc001176905260008bb2827b00045d4413b80022e9a09bc001177104762968028822f15ec31841138e121a3a06dc58304c1030e2898f4680cf009c0fd405f8a2e10b202ec4f909f6110426340318446359a003c6510e3a19b2002cc99191a0014192805d031a3f5c09985db0b9e0afc40880072076301408d80d30c4201cc0a480170c52189c1fa82b104fe00c405e83ff07b9001e00281330bb6173c15f8811064a017408d8621031a3f2c7eb86290b8e189c2ec800700620f7479681250c2611fc0d68c05194a32842358f0b14890176646805f000a046c09985db0b9e0afc40883250c4e019c81d822904c2301461f8c7705620172033c5db0b9e0afc1928007187e0c74515405f8236001402f80570186029403340c3800a017c02b80730c5218847e5814901c63e6c0ba409f804a00441af403180620c0a03ec05700cd017e01d80730c521884619405d863a282c11e895880630e345194005800a30a2004c94b131e0b544bb4005991a0024002903b0bb6173c19282bf022609fc2ed85cf057e0c0c2a08c23193212cc6854009991a326419480052076176c2e78009057e044a017c1c103ed0026002811b030640ec13a8fe300b2189c30f827f0a9200241ff85990b4a00bc64382e300be3cbc114826100fa027c02e8031187e030c5e5409f87da325203ec0551929017606a86290c42173c2ec80712012024c0b7841f02460172018c09f0cae1c743288c3f189e2f2c0a7803104a201f202fc6290c42189c30f803b0072401c01f8bbb07be21c443b838d10d500be13f83ff01aa40ec02c817d00e2066405e4009800a09fc81d8059001202bc05c840b005e05f202ec48109e500166148c8d1932001402f805d04760c9431386211e5a18a42ed85cf0c2e317c5c882bd0b120abc51586a906320e3431287290e121a3c51983dd00f2095450e811d12c1017e09d8c98800b326406d80b701560ca4002861f0276138408b824900be30fc2ed85cf058a0c0c25a8c5f1722415c515831b0d523c8c50e811d860604d4433808d1465045e2ed85cf058a0ca4089c61f07ea413c82940db9932001402e8f39030601ac00086211746317c61f84ff00ae014c09e8ca501b600e4066811309fa11a408b8c0520ae019c070821d1f86047208bc0750c3e06ec0de824b04b6313a089c05300022e8c02b8c3f00ea187c05d83fd049a)) (q (ReplayFast.packedGroup 6 0x135c3dc47e5808a023a3ebc7e50fae12443e947e5892e12343f24d1b89ba05d2677ccef06ea0de470f4d0f89b2081a686c5cb0b8a1212685c3711b25342621a845099ff1b2c67dc6e30a1933e67be850c99eb1d2439880ef0e7d33c602d847d016a02c439284f8806f3ba41bf8ef6800f00dc0034cef80ae34b4676c3711a65339e00b800d09520442321c6430c1533662f085d5090933161bd83791e051efe135900e8f731604318479380ae046a3c8c5f106bd0ee66c783b91a351dee77b83831df51dde2ee85d1090115562f98f248aa315542e885508eb30e8c0f9406f865e01ba028c18100a11d460ef85328e5315fc2bc830288db1ca42ae872908da33143a887590f721ca466282d30eee1e4420b85590f251dde3948cc5197a1ddc20b85590ef51ee6394846d198a1d4416687598f72105c2ac87be8ea31ca466287590ea111b623684ab19cd1ca6662819919b21ca2673cce708da33ae090832a99cf339c662801b001a0d7c6714ce7862e33146738ceb198a016c02c837906fe337c7424ceb805a0324303805b0036003411180610c9a0fc416f82b306be0de41bf8e1a99cf11b42538ce7016a02c402b801b001a13ec1af8d8099d3133c37c4ce7998a02d4058805b00ae0dc427d8d8a99c7016c671837906fe37a2671c05b00ae348c1b88d208eb315742ac875899bf006c006835e8e53016c02b8efd06f23672236c46d198a016c02b87291b320de477c4759882e1d62661c43308a111b666287291ee6016c23e85ff19860e0c2364cc38f1a0ddc6614cbd8bfe32f2668c0b50162016c27d8cd109f1337602d84390901336605a80b10bfa13ea236c05b00ae366469b846d1b1533166628cd78bf63dca668c44109011ca605a80b10e5213ea666c621016a028c2138f77199702d4051842d0afe109a662cc6b016a02c4051805b00ae006c00684ab094e13ec2ac842d1b263bd41af83751dd9330e02d80591c4a0acc7484cc18bfe066265ec059051a0b020c2c059030a0894728418580b2015c6a340df8daa1b82003c0c5030a054c259807f000e037a09cc5950a4e153206fc0df02a604e225fc4bf1f2d07360e6821a841309ac10444f1899e0e6c2784cb58be63cfa659c2d513d932c621e835c995b0d3c654c5250a6132961a685309943063c5da4c9d892a32661a7871e889b16fc2268364991b0bf46464c958a620ef4648c49f0de9323603d8c89875e118c1e04c878a4a1bb41fa84b69907160c04682629903011404b439580ee01d41ca470589d21c1263fc07100ea097a63ec1eb04bd31ee1a2823e98f3067c63bc11f065531ce2b18e7898e31dfc077873898df37ec1598e5298d717ec0cc4c699c2e0acc74047fd900a138c3fe4c658822142262fc0af015601dc03985d309f6062a62dc19b0655313e2568f728947128c3944c3189aa30c2623c07700e20084007857b1871310e0ea8f56988312d42284c3f89ba0f7261dc58b0b5130c62bf8c3098730d7c1ef4c1d80e201d460e41b180e201cc0d84c3789a612743844c339baa053c6cf4c3180ee01c420f83dc985b149427f41b189ae06c40b84c2b871a0e4a613c43508a5308e03b8073099a308a612c5b708a50ade11e838d1d3a382415b8e6a984710ec12a4c218056018260fc3af0c82167260ec58104c530661d7845f0a6130561f38200982701c403a826283a3187417781d0981f02ac0568c0b862a0c92602c1eb04c9245e0388073120f245c4838dd702a636b23f1c4990fc5245e48b8e2e81e303040788060980310b41ee4bfd803a003c2f985f102212fde03b807317eb110412a4beb83560c9a5f3c07100e6135c0d6817097cb190c22946e98dd21c9a5f0c72b08a12f762f3860b0e261bbc7bd85b909fd245e6e881591b4d241e0a6814f1b450b9648b834d120d074611e82e4839f073c0e885e28a23144427d405181c201425ebc3030d4e25de267897697a3040c0cf4bcf831e02f25e5c19101792f1e6b78bc5844639da5e0c34f1ead2efe2928364977b378c6f285631bc12eee0fe857b06092ee602d847c976b01d413c80bc97673d7c2418bad8af60b125d4c0e71f2d01460288cb4974f012c0144ba38a52180c2f14b9f89ba02340ba4b9d93860be44b74b9785f621f25cac86d05ee29825c8c2b11c052d8e219848908a52cf607f81a08d87136c3614a878baa286608381a0942717540d0498f89a608824bbc44104e9252e0718140925310ec11048718af218c242fc4e90df920460ea82a486c301241ae435986b200541b047e7882e1e8e1d786410b3d1cbe06880928e5b01141adc3c906660d6a395c4b507611ca62fe8f728e4b133421d82a68e3f1b2c37785310b7e114238ec43b040d1c5e30f86308e1f1814242470d851a1bfa385c439047d1c2621c82a68e030a3415446ff8c0a0afa37cc5f30c611bce26783a304911bc637185088dd71814250847e8dd31b3422946df84f20c4a36ec4c307c51b6e0f586628217042c10346d18b8a18c2362c10d05511b0e08082a68d771c84143901f05d11ae623186da848f070c12346b7821a067a359c27920791abe03880cf01791ab626e8f69017a01c40b846a9899e0952352c04501211a8e1c586a706663d0234fc0c9018236fa34cc19101ae031a348c52703e51a3e26b81748d1b1a3475d83811d611a361ba837b1d69) (ReplayFast.packedGroup 6 0x138c4f84e4b9ff2274a4e7c9d505ea25524a8c95105ea273a283c18f02dd140e83289d48a03140476c85071c9d140628185011c9539367268ed70a0a3b72867c07300e205ca866c5f70bea288a865c4170b3d43161c690c4a19323a41698a289fcf3f9c1ef4a418bea17dc52050c78e421b5c25d50a389b6428a862c4e30de23c3a861c2f305f226027efc1011fbd410e3019042a18310c411050bfa06a0b2c16a8a24a17b154c2a78409030d42ee1658a48a1730b2c52750a38956428a85bc55d033142d630d8b64a167157430a50b183be0be47ab506d8c3641b2857c751215b1c142cf50ab82420c9a854c4ab1711429e2e98f909deb17dc52b4eed9dda3bd41ba8d92a14b0bcc17c897ca147040412050a18afe18da2dec5bd0541427e0ef81dd118542767b585c10541426e17c8842a1330bcc17c897ea12f180c29585e2a06b40d456c50878bba174c843509585b22342849c2cf1e1526f64de89d4a123128423d508f85f60be441f508d85960b5c473508b89b6040410350899e3a182a843c2170aad4206266843b210142161658a3292bf0b1c4af50838c02178a840c2210e4a0ccc1b0507f899a10ec0258047040d41f62bf85aaa0f716042d55079886641561a790549883310437a4b4188662d0283bc1df03ba22f27fecffd10660bd4424507585e60bec17c8838a0e70b2c5295071892a0d3c228506f86663d12836c43517c141ae1a9871ea0d3235416889aca0cf0d4c82ad0550d9e1142832c2d911b53d0630c8f40a0c70b5448050618b8a17242a6505789aa415a815d02b0de9231e0ee88c6a0bf180c1604be18bd62f8282ec2cb10cd416e302847ea0b317fc8245057883e146281dc60320753d067a08726a0ab117c6545053859e2732827c043012d412e16a8886a093157c0cc503f8a4a186460c503b8ab2066281cc2fd12a93ff617e82f712893f4602180909f733ee44f28ffd15813ee67e88fb8a06f14946525035858e2932818c2d711fd3fee16a8ffaa05f2b9416a8a02a05b0344048502b896a115a812c5f5159d28c61638a30a0470b44465502185a6243a80cc2d711f1233616c88cc9e7b0fe479e500f85f622b2805d00b092a2d1a805c48916ed40262dc85308e571cac22b500788661ba2661c3531985401619c84010605400e30c8f7a9fff0b5451e4ffd858e28f27fdc2d312653fe646c82cd135d3fd67fa89e6967710d42198b3a9fef123444d4ff595860b5459c4ff38c3214948094ff18926182a7f7c5fb0aad3fb630085569fd717d42fb8a469fd313a45df4fe78d4e0fe41f0442f8a1610bc3054ad795ae0b3c525485f90be2efa085c4d906ae042a37ec6fd09d232a27f2c5e70bd227fa7f1c49b09262d1a535c2ed14d53f6e0c983128de31b643784fd985b2233a7ebc2d505ae24127e9c01503f13f4616a8fcf859628827e5c2d515a9391616a8e449f8f0b4c49d4fc5888600a27e1c45708a20a7c2264fbf85aa2b827dcc9c7059e269a77ecefd139926ae4d589ca9f6f068c05e4fb18b6a182a75bc42d01ae05c25cbc2ed172d214e75b88529f5b180423d4fa7896a1bd27d2c2d515c93e8e1638a589f37035c21649ab859e26aa7ccc4c10a193e3e17d82f311153df642b82f713a53da617d88b69ecf129423d4f5d882e33e27aac5fb0a993d3e16982c711d53d360d28326888b11142f14f47869e1c7c3894f4580960d7a7a1c5250a6e1bf47a0c4e919591b8636b86e09e7b10142d54add95ba0b4c49b46bb8bda1aea79cc60b0bea27c279ac34f1ec53cce24a89e89e5f061c2ab4cff891203bc0ce8cff16c53cae009824c9e5317b407786e89e472b7c1638a509e3f0b545634ef99df22b82564c2d515913bf616789ac9df30b545c24ec185aa2b5a75fc2ed05f621ca75ec19d19f13ade17682fb10ed215642a82f1137d3a762d98f7a9d330d3c5df4e918e26182a701ce0313660bc44244e799cf20bec17988809cf3213417b89c69cd706740ae4e59891e2c5a729c48f163139161658a269c6b072413b824c9c5f06745734e2585da0bec43646bb85da187435d4e1785da0bec17988689c1b17dc4d84e0993760bc44284e0385ee0bac42349bd859e26c2429c9bd05e2214a678c619140500de20780368e470bc4391407f818a01fa288c1910a21317e61b8cf0988f135462345fd8bfa317a186c197061901a60608068828b18840a380250c3e051405c86a703260012074c19501d11ec630e87b08b8700e42e142ab84ee0aaa6fdc04303f537a61c5830308760ccc1034de586ba08826f1c40b1bc309ec05e4651880e1942284c4150a112eee2f6861d05da0eba335c1b70a35095e0ef82568c7b15746354571804600440fc409d8bbe154a04dcbbb05890266159822301ba00b404d8fb7013a02642b89028813700b4111866b1eb618f43269029013601826ebc5e1058137462058dbf832e13e2104c1bf041136b60238110972b2e5417582f11101369e17582f111052a3644f82f11519368e1a98bbe9b3f0bec17e8952998b1dfc40487390fa203bc1a98be88ef7134c153403786f200da2b3c77b1b2a159c6cd477b998a1dea25fc605058103a607484be8d1703343454d9d887609d26ccc52b005135be198831a9acf15ec29683a103e534866908d671066077441f4d6783b2076c4284d21903620b40ef881c8f73)))) (q (q (q (ReplayFast.packedGroup 6 0x476626686309c0b0ac41578e04a3af044409651d5835604ba8e9c5f71e3947462ef85d10581473e14183ac97cb2f9430551cd8b0216a2888c09104cd3e3e159846f1d09385e7c181f89c07385c7014e6b85ee39aa7becf8f1ef93a6e2bc8e9a8d0f0234343507589b644427fed0751ff924a626689289fcb17b47f243db8bfe313a1ecc3db0c5e0f62001c6850c9a0184001820280a301ac02851cb8bd23dea8e4c1eb054940ce06b9032a38f0754299477b89521dea8e2c61d05e23dea335c4a90cd5470e0ce850aa3830114024816ca37f0b141558556a37b01c403b83dea37701cc03b8254a2e745ac8b951b98c06084c85e51b7858e2822066c0cd012546d609281749c8f391c75649aba17e26aa8d9c2cf05aa26c28d8c123046d46be0cb8312a35b0fe421350e98c06154a864d0c921d146ae21d843f1f2d46a626d8101219d469e2c585930499469614a8f96a313462457551a3814602d421351a188860d0a87ec60521f9408681089daa03340644e2519f851a2e8a8cec58f0b55466611e8252a28f12648a34aa58c3a18645524f898c36187454a4e9b8b160b12222c6010889154615585509cb701dc8cc4dc181fe3e22128ce9b1b82094472d510187fa13ea2a8c551214a060a86cd0a521b10c46318831102e109b602e826c80ff02948804033806601fa8cdc1931f2d466619980289503126c24c8a80a32f0bbc1768954a3232ce48c88b7ca32b037408a51939e7a1a9a8afd15f162146465c48b1121de2daa8c7c4090909463613c824ca3171ac400251398bc20682864c49b219133460529138977333445dc50dba1b609528c4caab0602297289bc2d9059e23aa75ccd691d660dd475c50f7a1ee09525a0d13716822c7a8b6c5af22da16a2499c91d092a24ca8c3c9330822243a8c2c60322d6178a8c1d16f16794606198916ea2ff23ac47b8301120945f621d9148a2f724941698acca2f342544e4917785ae23f27ecd0dd1fb2271a8bac0a7014a0c4a8b9c605088945c6137858f048903e607c8028a2df0a3c1488028a09b065c826516b852645aa46fc0590166237a4c9c993092a26228b6c3ff084d45ae14a8028a2d30ff4213509585aa42528b3c4110a194596581838d16b93fee21385aa9c973fec725516390061fec27187f29faf12543f045038a063f5c4a182d315d5458687082d522a905ce0ba817303463e5a8a9d15321d71264875515f86962ce28aec08d187d456e07f819ea2b3178415e5157a1c2455416a82c721d343a451e5155a1c62b0424a8ad8a1c712648715153967212545be5151835a147a723c31d1c8d453e48e82d313c904fe09f8254a29b064427d4fb783523eda8a5c171024205ca281c50314111a1e26e8686a29313441244f4f91b63d3c482503185a223c27fdcffb20622b62725c9f911a60b644e549038822240a46fc0b106260aea464c8c911bd240e1a584951dd51c5e2be871691bf240c72548c991be2322564cac91405447688e8ac29f973f2c4f94b198932124c58c514789262ada589c49909262c4a852c6010a9d386e70f8d2d06f2386a812c60b05aa409229bc23b0a6d254685289508a6f0e2429b514583be077446251438baa3dca59fc43508662cfa8a0cae905aa281a89fd121054944f62c28630933b26740ef8a048dfb08ec37e513b8b2216aa83ec41f20f943ee87d8720a27302a427e5137886a10dc58d44198842106405e513585aa28027dfcfbf140144ce2fa8b509dfb2b841678a529c8b391477e50c78c32431a898c5dd225f10f485e512d8c02178c6ccc5291b310836295820d0aa544ae84b8028a1830d148605129892627a2893c355040d4496025835d2247009c0fb512183ce07bc014511f91b60b2c47549bd937a0b2c16a8a2aa1872b941678a56939f430c4e7511d85aa279a88dc2cf158544665048aeb058e2972518ca311565445e09084809b470d4c8158da2a21f110c5d14ec19d8227d281ad03513f1257e4bf895f12a53e8e7d18a049fff3e9c6844a319462276a7e7cfcf059e3ffc4d34fcf9f9e271a37ec6fd221d3c763058f1d1859445637786cb185a44542294d1b8daa1c42463c1df118d1ae635c83bc8113022468d48c7918e2552850c4dd2141445607581d50551444e5b4839116b140fe2f4903ea223040425582a6a21f149429a510d892a415286ac35321a9442e2f48ff2a2133e9c299510788fe120420384f8a20b09fc0e65103815213ea880c0b9084d037e06f850aa1ff100c1c550fd8886178a87dc6d7097143e630c8b88a1ef100c18150f58bea190c7b150f386963d8a878c2c7159943be21a838d092a0d2c2088451077a118c36750ed886a12ea85ac5b717c1426630c90b4a04742644e982f512a5232646482cf2045232646482d9134543ae24d8b28a1d3125452650e7947a0b2448e50e585ae0b2c47050e389362ae2870d0df13f212544f250df893612644f050c9893228e2481d0c9058e0b2448148df85aa0b5c16588dea1bb0b5416b88faa1b7100c27d4c0180e201dc05080af180143562198be096932d2424a849b21a92d2686d84991691436e58a8493164d43660c38550a1af015c0964b4989162d2286ac48f1635434e02b8059046d429e26d81010956429c15346f18722138c37850d18bee17d44d450658bee3e327fcc5530a9a08442cc4e4f93e6) (ReplayFast.packedGroup 6 0x3bc24a849911490fe62f9803d03f2070c0fa862b0b86098a1e3c3c701a20fe4214444f9f7614c218cc5ef0be248ea171c44f05c617342f785f10be632fc91680651f2a43845a483190a8a199425f90c9053e31241598bf8863348b47ca80632462334c18c837d19ed48b624380eb026206dc916523d99a6012c918523ba4822cc265fc44f0656121c2e285ef0be2172c655c1b718a312045a4444fa476018c227923118a248ec031844f2462121c07585c50bde17c42e5812b09022d240d684ec98a3121c2e285cb09024922227d23b00ca015c171848701d618b42e285cd0bde17c431585f318a2334c227837306fa3ee46728cf702560b0418c83fb0852069c10791bd0831314691d80650cca08b465585c50b9a17bc2f885f318a2113c1608fb8995732ac14f8cbe995717342f785f10be612fc655844f1f7132ae2f785f10be6319c14f8fb9093226bc1598c0c84e709cc6555047842208c27d1c08504cd3c8e2a28230997f17bc2f9924913dd32161e88358986b0f44352489d8bde17cc7d147a18bde17cc79189fe89db17bc2f9889c85c748b47ca922d247a121c921924720660b8c27687a1208e02f23d0c62d034e13bc28d44ed8c5a13b420e851885c717c40398075001e00842ad835f19a630d46428cbf089e0b8c3d05047a45a490c24380eb0bde411c917924b116e17bc2f885f3141249360778b38a49717bc2f885f31f9d49262f891470be60b5424c89dea48f17bc2f88b5b248b126458e50478b8a17348235243890e48b41878fb3a48617142e68fb29f9f12647e752438c5a069c0cb851a913b27bc2f785f1163603bc44e52418bde17c42f28ff3165948fe45280ef164d11ee91590330b8a172c23d80bca47b019491dc48701d604b24c9c5f30bde17c4870899303be48e6596849516e148d624c9234a46f06cc1954fe78c5a17242f8862b00ea003c010807100ee02840578bf704de0d7c7f38426a46b126c5915233807e15da918c5f10aed48be0d6812aa4133edc05e8195241148b62f785f122a548ae2e285cb032211fa638c0eb0c5a17bc2f885f3219e31c43ef50338b8a172c02d8480962b164c81947758be217cc44d89e901de2c52399c5f10be61f4c39980ef0ee9220e2f885f3156e27240778882a4530a1c11e82e8a44f149c16252258aae488415c85e2a44709f438381cb8436072c152522184fa073290fc283054946661779198a43b1c7c748521b8b0e307a31dc0130c7548661bf8eb4a2e745cc01450ad844a42b429952178872181424051d98be218848ec4f658bea138c7b240cd8c5e098a01cc039019948568c5833300091bae21c86eaa42732b424c9088a42330dc269849d241f01241104c2b886e30aa74dc5271d35483626d8206a417162c3484271855e09c2904c62d02dd09c61389028a2b3174c8ac520784fa086a902c27b049939de72f821f1ced480e10982328abf157c30a4e318a32035c28d4daf8bd63dea6d4cda902a605346d74da99b5205647185201927223640ef88c4a3ff07640ed89fea3fb0a042cc411580420d72070c0e1022947ee0e78244828712c40a151f983be3f5a8fbc0a5017210a28fac4a9026139360088e4ca3e70a241734e7d832a0502726c02506b9080e0de82028a030acc73e42778a0239320e4c1c904ee086a8f8c1f5005e47be1468047034147b62c08260a3d70e8c35449a5a3d6287c16a89a4a3d70b3c16589c4a3d31634307450b89c6142a8f3d19f22d612fa8f0c04b03f547768b7802901ea06828cfc52906d6154a7ebc5e917ba16d42d990129e9f17842ea847e9e0317cc8cf47058c3e15ec31b459d88260d342ce87050a613a56083819e9c7f0c241924e29869e12646eed0890a65367610982ba9a47149c2a74ce99e7a16340f947fb834a0c2c19147f3875209223d6c62119d10fbe0258e5a87d30fbc1f483f71e011a667a7869905920b4c515469993aa0b344d8447b8d320fec23d4795831a0502369c1c1043519be159866e818f035402b8197018d1b2603a82770179196616087948ae713346ce44c380ae479a0b4c61d05e23e320b0c6cb0d69057e2bf865882bb1fcc0ae81610f0617d424387ad0c3a0bb47c6415d8fe647740b0815d024203ac05a80b109f6476c4018017001a458c40b878309561f840888b6309a21b2480f815f0f320b1c19587c482bf016415d82c105fe178413a87ad0266478a0aec81700ae049c0b0880308da12ac3f0878302ba1f1416388df0f3105760cd805b00ae06ac39d82fb01de2d8c36984c302ba057c0b48d1d08de348a0b4c059018200ac0b48dcb044618f43af416980b601642378ddd04460acc2b9416180ae04b40b087f323b6200c0b484911f22205a0b4c1610f0602d405884fb23b601640b4846d1d2a38a440b82b305aa1e643e28101058247a439d85e123c21eb471f81350ff505a68b184cd016a02c427d843b04ea005c080814082c31fcc3c180eb016a02c427d91db1006016402b8017001a3f5c3f0811116c61b2c371812f033606ac0b081690f8a142c8b18275058e178416087988faf121c36187d6a3d302c402b80170282479e0d58101024d479609a8390a3c70a1c17682e6a3b71e0c8ed82cb0c061e628f0c057002e0034096812f035619ec08884cd04e9477e064850c9cfb0ac473e51dd88da205a8edc5fb102d)) (q (ReplayFast.packedGroup 6 0x17542ef854c8bfb084c11b45e59866373a2b7cdab1c5a054c6ea44b9886e12e204ec5d50139141630a812309db284c0cc43f380ee01cc2e985fd099609520f1cd450ac63562005c00b07e6078a18ec1eb22b50a762fa81a8837f009422386a91cfa09220d4d089195104660d58101173d03160f58260806b155c0c181f28023046401a82d705aa0044075862d0be20cac06290dd01de0c340ba8822818b00440758119006a0b54171829d053e0b2c19580c51fae289a01ac119053e0a7400880eb0c5a17bc2f8862b0be600d41958acd15be2b040df80ef15b2222c0ba830d069e06a4021831d198e1cb41af80271bf645741ac431d8bde0cac315841715ce16bc18cc22f024d06a62f785f115822b7c1a78b8f1ead031606281a918ad0c362e18126806b00d408c829f0022312c07581a98b8a1734160812704520fe201ac119058e0c5c14f829d002217bc2f8862b0be629147dc87a1037e29341a780351936105c52c85ab03522e347ab411982320c620dfc62d14f106a62828c8b061a328a08cc011065603ac316862b0be6046409383f90b8606fc62b817504ce2f646248c448233329c062832b0be604644ea40c58b8a1734160822d024d02661a98ca880c32edc4418cf6806b0c7461e4011835200d400885ef0be20c640308b3501de22cc0d58ae7018a2272030c011006a01840d48319053e17bc2768125094a03142b080990ade06ac20b90be8adf17bc2f88417247d02665d78c53182e08ac04c8c6c89db0b8c64f40698c9601a218cc5f30bde28220d4c061002231c42f7862b0be616ac0d4877d06320c940d981a505020fac05e84091a190c6601a855b037d06a600885f10bde06a43ee829f053a18ac2d58c710ade13b418c456f853e00d400885c50b9a17bc2f885f315823ee416382d30ade453a0d4c62b0b56018400885c50b9a17bc07781a9115606ac0d187a105821bfc13f831283530a7c14e85e51fe603bc14f862b0b56018401a801118e217142e685ef03521cdc45784ed11160b1c1698865105e15be160822b045a15ba276c325036606948f441a98c5616ac2e485ef035613b416387c103522b8a276c5c50b9a17bc276860f1f6e016432c460f8b9a17bc315919d04fe12fc52a44ed8bde172c2c6840908161c3c52a4061802231c42e485ef0bca18ac2f989ef169e13b43f7829d053e3fcc5a98061035346746748fb680c317bc00885f313de1dd456682c7148a031401ac0110b8a17342f785f3006a27bc3998775159a0b1c78b8a44806b18ac2d7801105c600d414f8d01024a301a01ac5ef0be620a2008c1a9002200d42f989d4806b00d42cd8061018a04662f991b280c300d416c81a90be60464030909482330b8c03085f31a0233dc20b84a511a501861718060806b0b640d482e30c5617cc01a85af11ae01866808125180e075411c40358be646cc00881bf059e0b642e285cd058208ac116856f006a2e84601909f023201822b7cb99213e2e646308bf8837f17142e685ef0c5617cc4648561058215042d541a985aa0b2c00885c50b9a17c42b78ac7144e1eec55d82c10dfe03bc13e8887035206fa2b7c2e3053a0a7c7eb40c58b8a173406282c087ef0e740f941bf8b8a17341608059031e18ac05e8f330b5603146534011997e0b8c2e285cb037e049423f8011090106fe6538c9b1742300c04c837918ba151464940c58bde084c2b04011836606dc192818f00b611dc20391bb1942303c307862b0b0e172416281ab03660c940c7862d0cea1efc18a80bb04d209f40628095011e004400a80450f2a2f5c1eb40c58b0e18ac2d585ef19460fdc6538c9b18ea31745e4856100da06fc0628c03043a06242b747bf864a063c18a827d1a0d19d6192818f062a06cc0d5862b04c6098402180910b0e0c940c7862d0b8a172c13e8d070cea09d4242862d0b9218ac5d9923107ad19d631685c50be6172c33a814108fe0f242b88125043a1efc5cd8c6d06fe319a3dfcba1213e032c04c864717fe19fc3df4d078b0e327c2e485c508ee155a307d0330c1e341a799c0b50b8a172c1f5918e997f06ac2f885f313e22c74077889e93db105c4f64c618196046606e8fbd0231301e67b8c57176e2fee1bc837f247a3392441c37919c920a65028d0119ee105c25289f88e6717bc7dd873301de1dd416b81ab10511dd60d584ec8e6745ec16a91768ccb199463082b3180d199615882af17f50b8e171922d11061ccc33287748faf17bc2f885f30fae439c4f247d78be243942f885f3134e0b44467466581d6121c3eb8f33036648ac8dd85ef0be217cc8708665197d46ee2e285cb08fe1204203862d0b9a1bfc18480bd2376441a799d22b0372034c09647d78c5a17142e685ef0be6172c86781ab0352232437f82c120b6120413e840724111dd6441922d05c617bc2f98fbb1e661dd40d58e4b092e45ea3bac2e31f76220c3ba47339106121c2f785cb20661ccc3eb87ee9e6717c42f98f3313bd1dd63ba849709d9427e0648c9a9f67126c48a4883a45a06dc17184870b9a17bc2f9888311923ecc37f4883a45a06b40db82e30be613b484a8882929b234c4fa81db1299076684f899103b224b2648c3c1192214ca916c0eb1a413eee2f785f10be6244c58d82d713bd3486243812a997f432416482cb123931260ac8d208ccb17bc2f885f321c2) (ReplayFast.packedGroup 6 0x26e2073c0e7028d346e1768f7a88e317d421b84e30c16346c238415f8be2057a2fcc5f914b911861c286b508c21bbc38c8fb08d73138c20886b8a17f03dc08280289f7b035c7de414f89b6053a3b9c5f10ee506fe1cf81bea15306dc8fa4ce98af233a2037c3ed00dd425e2c187ac9b1318046c4509589b2449a844c4a1242d1b26300919e82cf0164364415782ce055a843c5792415420e21c92108baf187c2e785d70aa610243108f5f23fa001261ac0d1186933162f98cc4a0c715e48b850358b02099a819c5fb1e5d231e14c88c69dcb0a4c84b4ee386620cec1034de1830635bc1ee4dd783e609bc2048de09b0f07d40fc81c30199060606786a481c306040704d7d89aa14826bcc04703f5092e1228ef9049602ec86c424784f615b41234cbf8ba6375a571ccbf15c60dec1bb83731af932fe65f8d7907020df46c34d799dc60e0c6bc4cbf997e3b92816c353092e4872813c107190932962f387271f1a13a42da8ca498cb126c63286e30dca1bbc38a8fb19f623292804c6ef0bce32942dc8f7a8c931604324826683a7085c0e946e98bd61ba27f9c10102613f1625486c29f8704d487d4fbd87fe2f3a7d3cfa70a613bce17e87268cd7134c3354cbf997e3bca718ce31085214627ddcb69026a22d27d4c9bd22313e6630084808497149c1254f3f8a4e14ac1264f3389b20882793c28705da0a82792d14305493c6e09a91f29e2300e40934ded83aa456a64acf830cc6040c0174afd892a0d3c7e14aef869e1b0254ac4911e39242e1a2829c8c9307d40fc85810c9122c61a7834d15dd228617391e305de255241cc32b107121a621985f517c920e614091ae8e57123c2718f848dcf1b9c41c82eb106d1b9e17a82ef10d11b8617e82f112d91b5602d91808d8317ac39544bb8282051c0ca8248876f35f41db8d7a85cb12ec172890a8d7f19c40c342e586960b92285c0490c8912ee1a782e4896f15746604463819e025222dc0a1015606e21fad0090e4d0efe1bf8d9a81cb03947e2439183663c9a107c20f06120aea154c4d3020e0a9c2f0843d087e4484154438d851a3c04895415b8b024762020c0412059055e0678151808202420a7c14f02a212ac2508b5a82a3053c26c815109562c420a8c151029e1334269848702ae12ac20890c516d5055e2558b7c82a342a40a7c14f099a2d9426c8b0d09a62ddc24384a116aa10447b2414f9142053c26c84cd21320544269845b08b2459457e8487094213cc57c85f509c610dc7b2860b0e261c4438d86d90daa13041c884710a1605341b88dec82a3134c26684d922ca179c243838d0822232c56a815118b633e20a8c2f11529053e45084cd2132053c26c848702a23e341788a7e82a317d42508af8829f133484c81510822053c64a8b6082a3134c3178151081e104c5bd8b730a4a329437683f5096e161c2d5415189a605441de834d16e505462f38463075e0bc454d414f899a426424384110bce05441df814f0b6e182c7c6871b02b63e620a7c15719f2053c863415782b6055c28686e1097505462f386c10d7e118c38a86d70dce0ebc305850d02a216dc25d48a19162136444884d3114e104426688a1071a22b464ac34d0a4a32526d5c5f322de462c2f149ed8c0236aa4d5c9ab20691a864f689e886030c0478886a106411d662bd87589df3009c122824b04f6359a75ec4971f1939f61e985a69c5b15fc78d4e05887210f48dc48718c3e21c22c7c5810b5d05e62c781789bf70d5c6874dd5a3de198a6e7c5b70b661ba26d5c2131e32120425f836b22d6018c6bf82309b2312946a28213042e198c6c8844306d612026c8cd7f1ab13626294836b0a9935fe023803d0259356601480f51c2d351614684be9a47160c1334d0789a614825e5c07708062f2a5acc4e316b1331e0ca8f969987174c2f082be997f2b8c1bf8d88985716042c184288d730e3435c8c2a99170d140d44257850e0bec0ef9229047a095c0a982a0990b12843844c719f520c4a636c48d198531a61a291c698cf175459e4c61832e13ea629c3a30cb931260148f1306aa4832622c0d1011d0af62ef85d105792ee60ae91db17712f3e1408bce987b0e742bd86909867124424b8ab6982f10a46028f3e8413409c1044c0781ae16941ff805e980b10a426a842c97ff15f41334bf9881614425ecc56d24090c0e3538303099e09d22a5c5470a96178a5ebc293210e425a5d3c1cf04992e6605c80a508592e3e19a8ba6971b0a9c361894a95c72b8c6bf83791dd52b8e1b883751b21274e77c8a00818b160406247db94a62b841808aa088f311e423a85e28193032470747799582222c07789d28e6b1cd43ed80ef0ef1235683188d486b701142f8835a94f317c46424a5980920442526c5c50b9a0b02509c03f00f92606022923091970bdc75e48c98b16348a44ece0518d1145628a82c29107069c28d482989f209b405e47ef83be26023e0ca3f150a0c0456147bf919641dc48047bb8bda32323d9c37906e2360a3d2c4ad094e13ca391c19d0e451dce21c90828ed71dcc16a87b28ecb04343d2472d8e5a1dac17787648f4b136c86747a181fe433a3bac433091a114a3b3c07100ea3012399c61b0c3a1e92396c2ed05f21d9a33ac07700ea01cc136818b0c5e1774137426d8c4202bc055807700e609b232cc57d0729192e2c18f248c1f))) (q (q (ReplayFast.packedGroup 6 0x101405d82450589259e025867891df1e9c50c82910bc22534083819f03e200a484a88ef1dc60ce426d83250c5e177c0cf832b036606947e88dd70d720332477c5f1143217842ed85d50bbe3e443d38107233a23bc7c188f38bbe17542ed85e10aa6441430748ef8ac20cac19281b3152e48923d3c1071f06303a3a2c5610aa50fbe0838f8321ae303c0838a190bc208fc15384d90d8625340cf8f830baa0a4402586d507de177c3a287a70a9a21ce11585568f4f1e9c3d9cfdd06491e9e05d91808f3f07cc137827b23f51d16317804b0bbe07dc3a281f304de4604192827920391d1619286b90656060413146b984f221e2238c0bb0629118630e8f5681873e5450c85d51f220a442f08107033e21cc3a2823f040e483468784a1099a051c230919d03de025c2388a9f14fa21ec5458a9312da0d3420884e300f637146e38da1018636a2238c107033e118450c874510e63e0c60781d50bc2041c687823f090e128410384cd0d720a443d3879f14e611c489047a7882223ba35cca9114ea10443d944718bea182c38986d90bbe17842388f0f06c60e241a14461943217840838745040e133411f84a1090e343c43985d51f22067c0ea8f830f4e118420788ef153e29f45458a93069a1ae42998aa30dda1b5c84383891e1d23be3d98a911eca2a223d9c7b3142229cc2fb87888f6717d47b28a750f130d346ee4461943217840838745241a0a4410384cd028e343c43985d51f22067c0ea87b3020e08fc2438d0f1f061e242308a1705a223ca3c4c4110f122832230c1071f06118453d834d0f130b4447744618f1228344b3836308c11ece54f8a7d10f610441a68c911c72054c6f5403794ee00dc3d98d8c94ef365477783751ded1e9e7c184250ac21e9c53b8eef14f60b44479834d11dd29ee506834d142d29de208841714f51e9e54f8a7d069a1044777474590e6041c7c18c0f143217547c8819f03aa0a442ef85db0bc225342f8834500961b543d3919d0e8a006c84a8a77153e29f42088c910a6601e4377870317aa3c442cf8aa69e23160483d91a704c52f5619583251f7a489253bc873020e067c4a68f83143217842ea82911f22303c02587a7233a1d1484a86d5068a075424d878912cf126c5068a171bba31942fa84e1212228423c4c5f705a23774479474580521e243a287a88f4f041c0cf804b10e63e0c6078a19052225344b38a770f4e00a23a2c2d10e8929de0838345143217547c882910bc242541998a77151e25a454f841110ea320424d85e700f6323430d8bd51522116425d4967820e067c025834510e63e0c6078a190baa3e440ea82910bc225344b3896d0f5200a484a8a8f14fa21ec208807b1921259e083819f1f06303c50c82910bc225344b34a978b222f3a547c10709b628560d58f1102e9259e025834503aa126c50a83ef00524254547841118ca259c64884e109b645f403c8172942b28543c44a8f941a28562fb8ddc92cf126c2f485331bba117c2d985f7075e255c17e885a90e7041c7c18a190baa3e440cf81d50bc2285454c92090bee0d1454b90311bba259c1a284870e4a1b0c54788730c360bf47ab5031820e28647c185d51f222a648188a14a41328640838f83142a17547c88a99241240c68ce9030a413041c0cf8a190bc217547c88a99047e4834439848712ce0bf454b8da583aa3f5a4a6c28f1431179626d82408adf049428e41d983b225320acc5e50ade05640a68da4a3eb393c4fd51ef8be22d2468051e985da2592114c1c1007a08a410d91e923de08a48f9d05b065547be01e807d22ea475a77dcef11df60dc478151e9807a070411481f899a3334428f517381560c4a3bbc60509021ddc2ec85e122e52cb62f485eb1659476e7898206a2e743f48b94acda3b647a456682d111f947a616782cd1249476e4718a4505b2288a8ebc6031e01408685f823e9e030a3415f4a958bea2a5256fc6210bc611262248447005105ee17b82f1141605ec47649019202294447382d9144d24064808939059a2b7a480c2d1059e240240fc81f1e022174168888a9e030b3416c8864903f207c41782cf10450cfe19f8f009567408455951c7891a125c49045198a42064428c51bb8bfe3e42425c84b05e60bec43f484b938a0bdc42551b385e20bb442b40d980ca06d406c519f8c3a2aaa8cec1eb033d378e03a8de2a31f064c3415181864a0cac0d98bce8a5f14b429790be843701f4053821a9c330acc70c483785da20da8bdc8c722ef236c8b8c1db03ba25528b2c48b16b545764f8848d13cd453e317826ea2870bf44b24e6b82da05d4268919a8dbb1b747354f638baa177c2a747e587ba1f941eb416189163d8c0b08384a25717a48e24c3b8ab630ea893c4150b3d446621c8c850942422485f8331044143ee24b8c26a0b7034c3304115801e0452465c417119513be277905a9f3b3e740974917922e1ce2873c00d002e015c8eb50e594560b4448250dd8b2e1a4286cc9c310fa03bc54250c7809615da862c1e503da00a2610c0ad062503060608c20a03310e44c748cda0320b544664fb1883e16ba75fce3504bd28c64d28a3099bb476c66e4e2f96f238bc45948798baa17342ed85e1174d215642a82ed05f621e24dbc2fb05e226da4dcc5df0baa176c2f081cf1c6a48142a7484f9d7e26e442744bb897609524dccebf05e2) (ReplayFast.packedGroup 6 0x378a3bbc00d0eed256e0068ade88930034224494d801a4082455c00d230114be006852e829f00340a74829801a4462409c00d2189202e00690be900f00347de42a9801a0aa2401c00d1b211fde0068d588fe700345e540e5801a03923f6c00d1b311fae006912c8fc300344f647dd801a479a3e9c00d1b550e36006838c82f300340bc47cf801a3f323e2c00d171d1ea60068bce8f3300346244793801a46123c7c00d10511e360068b148f0700348c1477d801a47723afc00d1f6d1d6e0068e5a8ea700348b74419801a10623a7c00d22d51d2600691208e870034650473f801a2ed2357c00d0d5d1ab600686ac87d700341f5417f801a05fa05ec00d017900a600680288e7700347894737a00a062a398c1d5185914361a9850d09851c1607f8b9e8c6f160c31b46e586a640b4286c5b50b6e310429844c3a0d63a42236c527237d10be26e8704878333ac8ce43b78b0602341324305842635120c2cded1859057600684490fe600a208ec00d023903e625087248187003489f40b5899e045a051c61b1e41016e1aa8f3280b3003408480f88037149c2be81fd05563fba00bc3b71a2d00363e2875f0656005c00d800d1e4a04840cf401b929a005a006c01714823dd4006815c80330dd4743400d802e3dd4061805b09561f4c65e878d1482200c2f78793016a028c02c801b001a006431e8c6b03ee0d7c3f58559182e0f041a787ed0566105c743405b802e290406184ab1eea005c2368cbd0bde458c3cc8ccd0fc2016c02c801b001a0d7c40583c1069e3e3a061ccd7002d02c62d985bb17c9017e1a78c6e80af0bc430e86e8802f02c40c2830500be434c3ad842f09861b9440184870e7e103c3c98057002e049c0cd850d0dc61b2c061874919ea0b2c87d87430e9e332c8d188ab1eed030e372878f0185005e09080168dcb1d7c39b901119cd10be50c8bb880bf06142178487060a103c058875f0986005c0cd81b700be200c0ae878f0a1a1b8c37286cb0e2a156c3ad8cf50e923094305401780ae005c006812719ce04443c7815c89871d7c0d58a88885f1d7c02b91d50986061450c842e8987439c182c75f1f2a0c12217c793199619cc8d14305860a10bc0c24461865632640cd8cfa885f434c05a80a30ab610b2182c75f030a103c05887930eb61f144018ccb2346126c33987ad06561d243a7819b086a143437186cb20e21d4a0c2c185145a0c121e0c05b00ae33bc70d8a731c450c160c2878f08c210bc0c280b10187015c09684870ebe130c0ae819f1f06030c0ea83c1060a1cc41788bdd0ea50c16182875e88c310bc0c280b10ebe0c143ad442f830a1e3c0c2810702b9061602d80570efa1d7c675875f00ae049c0d5819b0e6e04b425784871006118466f81850e763e0c0d08a7709c210bc2fb87988e771e0c3f080ef0e751df666f8ae28e6f1d7c02b81b7024d11863af84611fc21cda230c7dd00b6015c02c80b10eb608c466f8ae30ebe33ac0ea80b10eb60614077877d12b61ea43708807069e11820c2c05b00ae338c6f78deb06ea3492058c75f00b6015c05887c510060614317832506561fdc4b384170822204c3e785ab09b213742678dd10fba337c39b8ae3095e048453b8ce3034203bc3be47f7816206143af832b033618b43e28803081e468c66684d90fee1f7421a84950a1a1b8c3659071100d259e02c80571ce2088c6b44185843a016402b8bc7030a29342b047c58f8a1d7a058c75f01621f160db8a88816302c402c8967095e1f1453d82231ce5259e168879905ae01646a28782816302c4516878f02ba0b440838f830f191e3e250896718bd02c65168803092217d4234875f0162015c00b815d05a2130c0838141024e3e0c0cd842f09c2138c3c746c5821a1b142f082a6949b1e4c0068019149a217c0fb4a8b9c6639b46d98e711cde001c73a4a8986561d7a53dc0571ad529de02d8cd894eb15fc37c4a4d801a00640fc48ab80b229320c2c8ab044606124adc05900ae256a539c37f1a5d29062568a18945b12a450cc75f00ae06dc097471d899a1c72508c345125128360468d2292cf041c66e495b83d608c23c7c5730f1d237e08691392419205e2f590068ebf237c3af47c58932124c3e9475f8ebe1f1440b82cf0f311d7e46f879918d61f14166855d0ebd14062808e12929b3dd40ae48ab80ae061410f8d4080bf02d4051805e90bf160437c47a785620abc70346ed9c323a0a363c1d510bd0fbe847894f05fa214212bc6ed0dee407c26284c704ad0c16059805721ae42a4250815c816728640cf87a71f060a441829121016602c460543c18bea17dc3c64305a33a067c50c85e1212a2a3c1f784a1095612a424381d501860c14431894d16e22c1c5a78997115610441e08345040e13345af81350de10f0603d841107821b1c2628258929b030c8ce83ef0956067c50c85e1212a2a3c431861d03aa403458848ef8c5e1e7a431c2ef05e2210a182d19d1432178484a8a8f07de128425480c30c3a3e0c2f383050bea17dc5208a43145a256c4318411069a3232182c19f233a28642f09095151e0fbc24380c30c3a07547c6830505de0bc441d834d107d0c1630e8f8d05de0bc46ee883e829f23bc50c85e1020e067c0a78967040d053e47783ef020e28642f085d50bbe176c4a6819f0be218bc26c84cd03ee00540a7879f060a)) (q (ReplayFast.packedGroup 6 0x8f40f5831d1d2a1f8c5ca8a6714bf484c2db905492cb25944b982ef14c1259617a82eb12c9256642e82fd12b1222629288889417282c178885c92fb22141788a6492e3369c53148898866473c88a4881910225f41778a6891030bd4175896a90ff25cc17e8880907720ec43f82fd12e120ee17a82f7107521ae3ce84c317291e763ce8a5f05e221fa3f1c7e314d20bc444447e385ee0bac43b479d85ee0bac435423d847a1e743f180dba39246740f580db1c6a1ae4118811f06451f8e11e919d02061e742c18767018607ac8e485d50bc23a5436d8a9106d632ec748479d847a07ac74a91c90bbe3e8c1ac86db154a17542f0919d0206179c7bd87131d223d9c06187e30c1617dc3ce4f6786d646847b384eb21fd3e8e11e81eb1d2a1b6c5488f951d212a4611e86db1fd62a940f58e95146b3e345488499092628d27a1c5831f453c5e1a185d30aa5258630085df12c21d4a63ec55b1d7e15141168343078e2b8a4dcc23913721a2c63e4e5b8ab6396a788c57f0b5d37ee6fd8f8c94e30d3c1a68a709217124c4854c6998d2237a753c1d51e3908f611e8bf7851a2b5e3018f1694af02b48b9496186d6155a154c62117ee11043f5423d847a3fac55282a901663e3433ec49324890aa67f5867d092612646fd87f505522c7233ecaa51f1908f656b8f111f2a363477e867d1d4e0d3c52b8a1d12c241b411e4f11893219f66c68a3f059e3e54561423d847a292433e8f429d4f17dc30587131d4e0b3c5724ea78dde32b488d4ad7954a2b5c748caa521d63e342db85f71dea28fc82a8a5295af12840598107033e1c2c0ea83451eae2b5c529849b20c9386608391390ef537ee8498f0c81f703ec3a4819e9b8b0a3c07d8dfb0ea536be75386251d2d36466d78ab681871d4c0614a6b87323fe245dcf1110420bf445d496992d2251c17789b492d30be48f448758202136c0b7483f907e21d417e8968907f0bbc178883e94cf364443a82f714cd26fe4df8a6b13a126fe17582f3137d2f962c18be49b230bac178888681871df401180c29b1b041c61b4be58be607ac8e489b904c12e760f78bd0908f047c2904833a07220cc17788469487125c24689e8947728ec2468a4290a32f94428497b984e1dd45a148f38026079488848ed8b0237148f648dd8b9a23ca45ec8ed11b922e67488d8c904736444bd8886903722f441182f51035207640e82fb05f2206a40ec81d05fa22e24ddc4410492401423e494ba31e064c4a581a08213465c5ce4059821207bc0f3805882130a940cf81090ea5253e70c89bb05de253a02cc75300b206824abcfb705ea0bac4ab4fb794160bbc4ac4fb185aa288a7c7d13721c923b616882cf11d93dde6e28260819f033c1314e079c0e45b2174c289047a04d417440e381c61c92339c5830ce53d967dd8aa8942b136c0808a149e77128421c84d900b6202c6424f31832a13ea794c75301f606824bdc2fd12f52a5e54b90c888a316ec22848bd85fa0bdc45e4f2194460b544d44f1f899612ea28ac51506553c4e17e82f9108d3c4617882ef10353c3e2498499162d3a4617582f512d1396e72d8324960b0d2c5824e8389322aea73ac2cb20a5396e187832b1f2a16b60d283150176164c2d64e1985da0be44b44e13807205d2703c0d104c53816224824899c7471c671442b9ede10aa6f7c80b0ef537b641882f7120937ae30e8a849bc70c2c15d4dd781e604a26e3c6030b2608642a74c3398662b142468ab8912b3fdc44a4dc59fa2098a6d9c03f025936ae096905b025536a68e6858f100f201c1924d998846106c05e40b9815202e40dc4d9185ea0bdc41f4d8d92f60bbc5334ca185f63ca24b1c4cb0c611b9e3738ca105e20bf44b14d7d804e00540fb4d59825604bc01d8f309a0f12a40db8d0681c710ec26684bb01c60952692c0a5015213e268cc0a52205345e46388da90df0bdc43745e38be2188421d85e299eb29640934cef9276339e16b8a0099c7244c248891499bf09e479f4cdd85d626d2087c62b0b5d03ee08780fa999b136466582a704420d544054ccb89b210f439d880b06ae0902659c52b196532f627d819504a932ce2ee852910160a9a53bc26114ee098a650c2f70dcd31ae8418c6a991b483c1534c6fa1061274635c35d2031317e3338047024d042e080810a981710ec6054c49835a3fca612cc71231530666598aca81f703ec0144c17852a0b02605c5f10c4241fc31a49eb9e3e27aa428d04b10a12f9617b82fb13992f7630c8b8097ab13843754bcf83aa03ac7934bcb851a3e0c0bf82a49773039407a87ea976b110c3f545ad8b5216b42bf82c2855312a41544b8f8afe3ec25afc49d20312c5617e91ca960f107c6be467d871219f256fc0ff02551e662bf855487731e6404683b8952f0b3c8aa4a91859e451a547c35906852a2626a8cb4880316542cb80bc8273165409c84010d2129ee1318f5114ef010c0fc4a738bd23062526c04b0e75053e1a280eb0e1502ce08380b3029d1c0608387009483041c7c14a199bf600a221fcdfb0e9d0eee0538f3a8773136c39282a7087e05ca1dac11d03f9005e00b83b9076a0eec68c479989b61c941538241087e10f450c410b82161e62516cee3013928661ae804502e527b62ee8e048a0f064c28340e989b63f1408084a9035a146c074816e801b00348ed4967801a) (q (ReplayFast.packedGroup 6 0x29941d7845f0e211bee37d86071356269472286e51f711bee31f800b0c32179c7a986fb0e4e1c5416a89a921a23fc2388c9a5206e391237dc2f3136118fe0058a1f144e268c0d4885d05f60d3481f41a9944a1b945108f531446433424881a887eb1c4c38a86ef07e9002e167800a89d701c4131400b80162b92174c5310b7e1152005c2cf0015026603a807104c9002e57089bd001602640bd8ac30bee484a0bdc4d9204d055625084391e650266167800b02f60ba40aa83511b1a18642f386e7075e117c561809915690d4625281ad01fe1a3c01c81288133026457042e9859e13aa0aac2cf06a2055417486190c0e179c39382d109d21f8c48088fb013223e2275c2cb13a9055631f82e902f6002c2fb81551102182a0aac5f70e2613ac37786fb24261bbc37d85e7110e3a0c0aa8ad289d7129426584eb137518fe1a8831d21c90d463038a3105d217dc73a86071f9e06a61a681a885d30ba40bd800b16be0d146c6903f1ce90ba60bd800b1ea636347014185861e00120bdc2cf030a181c8aa817b06a2002c0c286e7093622144bc86190c0e179c1f189ab0992041c07c82e886a30b3c0c2800b1ea6438a0bdc2cf02f618fc00581850c0e45542438607020e46743858345207e24020bdc63f06a20614167817b172a125c4be417b8c0e041c8ce817b103d18fe0c28607093626aa1a8c2cf030a0d4418e863f092e0b4447f463f863a002c7a982d111f50d460058f53030a181c4d584971f7106162fb863f030a002c388835114cd05563658155184d0d462fb860b0e263c740ea886b09420d420c2c6190bee3e3438880ff0bee22e430587130dde0612388c7110bee181c4d58e751f7240b44d247118bee18fc0058f530bee182c38986ef1095002e167800a8e0b06b438243518bce041c90f8964868f124c44941ff9486277c24889e08017181c00581ff047b1f8c48041ff868e002c11e85f70c0e179c1a881ff0e26182c24683ad8fc62b321a8c2d106a107fe30c81ff086621bc6c843518fc623ea0ffc5250c321bbc0ff8c2d050620420aac6d91562400c0aa90ec868f002c70c87748517134c0839139054d002e2fb8607001639d49098fb8801739d416587710eda1dbc4e4823d10920b443ba84d3095218642fb86070bce124c14e8f1d0c160d141a68351068e1c4c388822114621bbc66583ad03760a2c58a800a875b1864292853121820eb23bac23d0bee214416889c51e1a186430587130dde2a043ba8dfb104632b443f47759e1a182c38986ef13661b2c30c87751bf52a063038901195a23ea4e2c8511e1a08f42fb86190bce182c38989b90dce3dea4dcc1070c0e467474a8ea7120126ce5638cad156d1dd68ce80eb0eea2e52428c23d0bee3c3416588490c161c4c2f391c51365212e425885092cb149430c86ef03fe32a42188c7a847b08f40d684d712ca03fc0ba81270fc6170a4b2c2cb047a17dc4e48e750926181c9098fb9020212a464585e491130ccc8a44731835a135c0ba8087173e3f142548cb10bc91bee5968aba847b17dc11e8c3305a2222430587130dde1b2c37d8a910e611bee16886fb1113181c4d587e311fd1cc630c85f70c0e3af47dc8abb0e62067a37dc5f7047a30cc30587130df61bbc4448ad1117230b44dc81d522b6273a444c5f7047a30cc305871311122a0456348898c0e08f416889650bee30cc30587130d961c4416586190bce2d8c07588b9111227124b2cfb911f603fc8ce8964965b40dc5564ad18d962a4607580ff0596271c5b189c895032abc8358ab6847b3c342fb823d0c7f182c38986190c7d25c64b881a08d6f10ec87b8572847b17dc30587130df61bbc08086071172149478e8ca90d6e07541a289cf047a40dc51848b98c0e22e473a919d1201217e31084cb10bd1ade63486b6928b1604053887904c11efe83b87bf03b625124e2c9c9138a31b44e34a6585ee0bcc42242e995a20ba4532484ba06e212a531c41715fd26e678e8525035207541a2823c907b0bdc17a883c930f0bdc175885a906b0bdc17a883488f717bc23d49718bc237124b5c57f1ee122562548c488dcb125c37240b58c4202d22fcc5f50bf121b61778f128d8b136c36241bf899e06fa41fc5e71659200e21e909484970aac12547f78c3a3f0a3eec60110051cae3fb81f887eb17a41fa467d8c361caa2d8c6050fb9013e0278faa8a6f16c46e7438d8be60e3223dcbfd19890c061758300878346ac5c6429d89260a721dbc0d708f508f61db85370d0d036e11e87e30166036c14682130db6198c7c18f87097e0754075886d108220fc61686f5096a1dd454640db847a1f8c05980db0cfa0f047ca8a8105de126424d898690ef225424b8491112519f606d87e3016619f206dc7e31fc21f8c06d823d016621dc1e0c7e3173a303c061836b088618041e0848081b71f8c059860701b603fc0d58f95095e04aa06dc7e3047a02cc06d8877908221b452f883e81b71f8c5ce8c0f018614a4059860703d646748e48f9501b625c42f084af06b231f463b823090db21b4178914290db21b4177883c9083210417e82ef10ed21064b582f1108125c68e481eb0be62f944dc47e3847a1f8c24389710dce2cf42f086c3093225924b8c1eb063a3a54440c499172921be6d3886f12e11f8e11e87e30dce22047c3915b1172255c0ea91d28fc7) (ReplayFast.packedGroup 6 0x3ddc73e907a80073e540018c790192000c37481cd095e141437d81eb11fe20fc5bf899b115e2d4c5988d031e6a1b3477946fba3e631e2282c0030a0a08bc63c4505800631e48f98002839b1bec425850480073e540e680030472032437487e3095e000c0e681eb1a06078c374873190821cc45c441e383d62e7410e831705320ab416d83f10c9a1f2c1c8808e803300640f141cd9f2a07340cf80c919d63c94374884916fe22bc5a98b3115460d3c219861d05e22f820e6c84903aa03240e687e399ae000c7ca863d095d1e9645c83228e633bd47c6460990c222f21f0cb191711000e0018cd70ac2220409740038fc6000c42883e10acb448c1af43e187c2000c1ac8565095e04dc544456590220f860018851019217cc2bb856106b20d7c2948027004a07dc84b814707c2176c14687071fde481444943e186be0ccc2fd864518521e942b28b6480071cc40ea80c9000607365a98b310bca2dfa001c8111092000c2b085fb039a0cac0d981210342177c33c8324839b0a348f882c08007242c38380030bb606840908fc92155014e1f0838a800715844858707019212b42fd81f103d20a6418b81d50be6248c0c18539126e06842f081cd064a0cac35c894b08e20694029818b062a09a400189450c122e1a4a2cd93202a34fa49bc5f3054603d42a149238bf633ac0d085df0aae18fe31f83248e0f1c1c192490b99d63e0a480ce8906ea3a3a45cc70517323e7c21640c9819222e447fc6071f2a21ba47cc4af1d8d239e11791f290c306dc0908860917b3e54257812e9173212406445c785b6189434d8d290b8e34ea440c1b710df12bc430cb491d8d1cc630387309093181c06d8560906b38ac74b82b31b5d1cc67ca84ae81933e54064873116f91f36146905e8f97366c0608dc88edb0c6c2ab46bf93121db44cb45438a8619c47ac86be8f17150c33840c98c7a1bec064881e8df747cc42446af844a088c72841e383c6354231fc70523f90326064832d833e33ac79242e1990e30b20f1cd4b06e23532064c5fb1ee618f419583250242068435c85fb1ee60cac09081a10bb617cc19281b31f06177c33c88930e0a07c4383894b1f2a18fc0d28487062e0a64196807101221abc2ba87a904d20f2c0f180038006088c064400385c21a6c1f8867f000603264378e708007000c81482b30191078e43081e3106a1bec018c0311ae2158c6ad46fb8df6105c496834f12290cb62fd8f73065604840d085db11260c940d98f830bc2177c3828f950c7e0c5c14c80cd0c6e0cb429f87a9110201dc00b8d690f96105c3e6432d8be60a64912818304aa0cb445c878b04462a2c5de48b990c2078c41a82e51a2a00c45de8d3d000e35b2449c359196a0f5406646798e0e19e460780150e0a1ea4819401980320dfc1bc8e848033006474648879b720dfc6db402b805a00ac6d048859cd231cc73748818f16088c75c886f86fe39b2435cd6306e235920f1c1e31a9d21866ae8d850ac635ea42ec37f06ea388a3c5c78b0c9a0fc417048518092012c0cf484b845e21267928123033d18fe5cc832b064a04847c1863e906b365c6c785631abd207e30a88118332175467581a08fc733ac0cf478b8d3e1dd606080cb1b411dc61aa89708e2b1c545bd476f8bbe0d0a3b6c34f205632b2398cb3916b62e14219910c8e473e6c195471596b22da2382c0bb203911c60cb847118c11bee48d893720f2248a374d00b1ca62c9231fc4710859182620b8b47164a2db42f2c34f22123cd20e6c17d024e301c7cd80bb07f607342ab44978bd60ebc22f834f08cb14c42df8be082c30d2c0b0444b82021cc21d6cba30fda1e4a1a8c5371f1908f62fa84911f19002e00590c28227251404890348017002c529823d0016179c0898f41147d044e08983ad137a08f4005835108961bec3b88a2a86a3044c00583510eda1dc42328a1f0b6e1824833435186a21bea232d2130ed90eb64de83ad047a18640058465144e28ec7c682f50ee22572232c00b137a0eb411e81130c3228d438881ad01fe456c0ea8d211e39112e3828956847b044c70c8e450016044c225823d0c32179c81f8f7b068a1c4c5af8f210bea3fc2225c4a91ea60404790890b0bc906a61a28154822726f400586190bce044c4ab872709d206a465689bd0e2a002c51082d90c7d044e38a89bd0226002c30c85e70ede119424b8a2514960b64292903f0dd22394390844b0c12473c8e444978016044c4de87150ede119424b81a90dd318648858f8d03aa16dc0cf80eb0dd1119630c85e714421e2c51c82d911c20ec48ce831d23921194075810310c2283c3918753037e28da3b7c76d0ee2289424b876e8ee30bac16c8711063a22f23b7ca5f144d1db651082f705b2218418e88e08e2b26f4089800b0c32179c0bd83ad1e16182c4dc871312ae3dea31fc00b0ed90eb62fa8607075908f653289a305f62172089c63f022606a6303823c822718fc005871503520b6430c81130e22181c88581d5033e03ac864800b1f1a14dc3b6c7e311c11c56005863f02261c44303823d2216075474a4711930e282a37dc83512b106a65128a1f144e1b9451041138c7e002c30c85e701fe06a437d83af02260b648ad81d52216285c473919d2332257237dc00b035218fc1758957063a0b6445e41a9943e06a4513463f8c32002c2f3863f0df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fc2b081f7038e11e41df426980060dac13442e19f361e9206dc5f3012a011c15181e7088a14e42a38236812b3c8c11c408f8afe374479685aa8047303c011403789323eca011c003000e00dc2bf87ad00a2023c0d082a5008e1c1c1f4802300ba1644455408f800618042f085df0656445c0d2808f033e1c1c80d855680a30cac192855b031e08dc13e8314806f000c3008051006e02540d0804707d2071c0e08744812b0254028c003000e01440f381ef07d206842ef875301b6027410887b281b7000c0f58ef903aa1804439858701b6197431f40db87120e8406d8b8505c22e221f4c5f305462ee2028c0030c02067c15285e1222e121411883230422065c18a4037812a0a92003c0031eea000c003842500a2375401b83e9051a17cc6a2854b08ea15142b343e9851a17cc21c854b20bd00de00180510c0a0a346ea8007084a17cc059866d006e001c2b08051060b0c14001405180a23dd40014269854a040c3a9424786b200da111c6590b3107367848b0f08222de2028c223181e08740598007084a000c18b82990c0207340cf81a1233a07bc2ef829106b2413c3a9836b234200dc1158873048e049c3ca8050839b303c00185f3039a011c15181e7177107360018601054a08e411885e10a8a0732111c223034217cc00380b30baa17842b082690b8e2f1a134c42506b20b9437d8eee844702cc00384250206158419581210acd073688b832a812b158446e408f811e33640d0408f824211f202ec6010fda155a028c0190ab20acc1118504802f214436a4007800617cc19580070cc63e0c6ea828d1a8a04843278c1d042647c2003c0b306b20cac19281b300061c14161818f062a0a042d5857904f223b404a827d04d2252c2348317011e067c09680170f9e11dc80280070f9a382c1bf8e0e800f1a7c0e6888707d2001c0288e32800f372c3e58dff1c02001c6fb40178af218bc14c872900ba005c3bb87a90a0a0acc0188a2e8e5315e439490051afa00642ac821d0a09023e1618121011d1f3e3c58eb88f9b0a6415982228f97389c1bf8e1c8f5334746988d371a5a344469380071a651dde0e68d511a3e34e46a78d13000e352a327c605058207043bb80e50a95023e047864f07020e0c759464f9ad20df46b1408f811e35aa2b2c04b0ac9159e2b3864f077d0dc63d4837106ea0dfc76947a99d9a35cc1bc8eca888b11145da80288f170dfc1bc8eb08ee3187c2938772877f0efc3b8838106fa36523b8cd8307063bba3b2c53f0b551bee37d8411082e243237dc93108262422362c6010d921fb43e940039fc2000a346c765021a1dc233cc62506b2045431d810d0d8a293415343c797321094012839f078e0e647cb8eb6877f3bc41df8f028c4b136c26e83588c27201c195446d8b1611b21b8cd7506e235da001c0b300051826428807706663ca22b5c56b0aad0936126832a8b8f488419245599c3621742ac41cd839a3a4a2accced1a5d0b1689c823e83c713641ef41cd9aaa0dfc74540038006067c63b81e28007078c16281cd00050c6e03b83a1018507367ca81cd169212bc117831b00ca07ac0f38229007a1f3460780c30ab210941ac86090306171a304c5271e2e0da4192836f03fa1ea419545598a4e15ec1d08395a1ba091432e41e3858a078c3318c0f046218f445e81b3034a084405e87050649078e00185f30ab20b145ce8003072a3e5411b863d095e2d240f188bd181e06cc0d280c3064a14b413e80bd08020da41d3854d1ace174c54743b588520ffc3e780af07690e5616281e7173a000c30f822b1f2a18242578395065606cc0d2812d054624dc82f8c0f018610046b3835915c50e561628f95173a000c2128b990af60cac1ca81b3018610046b346098c7a0b1637d82c48b8f3b0c75a83711d7516b67848b0f166a240c5bc42c580060b142f9855990e20cac0d981b7065b15e42c59087019216aa162c2c5033e0cb43048561065b0b1419645439b02342c6c542c58656150c40f888084030b1410080770239150e2b085f31e6e0cac0018527064a06cc0908f8303421c1433c87430afa07c47bb865904de0e843a943c5823e067a128c04906bd023e90c8ec28007000c0478251063731dc7ca832b064a3e0c2d64251811e094419582a5063617540cc886084a3000c047831b04a217f472d431b834217540cc8127036e12bc0964251864a000c047832b024218540db8047053209347b08b49062e00bc5e38834849b30746d440c9878a46b2047c08f11ce31e2047c0030ab6000c2f985590192198c152819f0bc2176c2ea80eb02063e541958325169212bc0d992210d721f8c8f6808f04a223144608869117d03262ac8f95095e04b4192894b008e000c2ac8f95095e2d240a485f3064a0cac0d9824d019215947b08c2f05461f8c18b831b15c6060c1ec82e51c763a8c71086131d110c6e3f181490be60a642a1878b0635150e3e5868d1a6a141615985c681930a8c07a8047065606cc0d283251f2a17cc60e81e90b0203240bf80bb0b223cf4294854320f614142ab424d838209f4126854103ee41ec2c082631cfa23b2111c2230c4a0b6c1f8864d018236ec1bf8dbc8ab315640014031844600c23f1ce73044635aa3e5c9011aa51ba637482b3055e3852374cb911cfd14162e885d31b32194c54740c98b0230743a187a904c6) (ReplayFast.packedGroup 6 0x12a424386e7060a07540a9861d0b66467c5388ddc82a7054c3278f56860b000c01884ad0952121c30f86e7173a067c15280eb01ea17842ea8567058a193c1824289869e0ba211cc5291ebe29aa0f7c61f033e0a9408185e10baa177c20840318c7a00c207dcb31161643545a940e7953e29445bf82890979036e01080250a4e0ea422484bb0c5e10a2018c23903aa000c07d86e701b600c4073417f877e06fc00e877c81cf467c41f8b890e4e2e142748e99167100c624e803081b7191401840518c3a2f3443e8a7f00f625ba018c0030472075437380db00a200c45c440518006036c8c4823901f60c3c0288359084a039c2d68ed71d9a193c91c40e780061b9c07d823903aa079c0f780db233e01440bf842506b2039c257417f8a4614b428288090ef9039e30f800323120c3c2f984790472000c8c480fb061e0a8c5c286090c9e08bc76840db800608e40ea80fb0dce0c3c005862700a2039c06d91531971036e2128359152e3b3c76b815302fe105c06d40518c3e07bc0f385f3063615ec1ca85df0ba214b40d0850b00a21df21cac57b0729039e07d84af00061b9c11c81d50016189c1ac84250a4e000c005861f061e17cc0738479834211e4091837081cf08e4827848701f6000c005861f03de1b9c18785e10baa0a4415185671f12039c0a98609024a241c456460983de000c1b8812708b61822313c7db22a63f5a11cc239054a0a3c2ef85d50506176c2f0819f01d6000c07d86e70c4e20fc3229189233e19b41738b89097a454c577466d8006462408180f5061e11d4208856709061d6c5c2864f18a23b3a327c34d069e2bc2313c239054a177c2ea82830bb617840cf810301ea03ac07d8627233e000c8c486e7107e193c173872709d22e246568b848c9f000c41f919f23121b9c187841106b210945c285ad1ef63b34381859f1161189e00186e7001610442b38a970589159e2f9856700ee0ea4061456791de12ea11cc487054a177c2ea82830bb617840cf810301d6000c07d86e70c4e20fc3229189233e08e42088b8905ce2bbc25eca9f03a2265a173c567131108e607d8003033e0a942f085db0baa177c14784af0c4e19148cf9189107e048c141810301d61b9c18785f306b20f8c264849d0c9e0b9c09984bd090a0dc411c916901421df225ec4770e6d0b9e1738a9910f61b745364239890a0d0c1b884bd0471193e07d86270c8a12748c8464580061274005462781f6067c0758103054a17842ed85d50bbe048c31380032312121c14186e7061e20fc322841117122e1435f8f410acd19160cf812306b2109431fc09506e1189e001800b08221094001800b095e121c373830f06b20b142a5837108ee19d4304c36b0185152e3ed854b02a50b167c482c4882317cc18d857b0f3d0b162f38f7b0e26054c3058537165d054e652849715e503ee001830f020e3a540d081e703de17842ea82910c123e448c4862701f6200c1d2904f01ce054c25082c50daa12020a9c26909e638dc6f38dc302a622da1d2c803099a104425d83a51bd1189e22d89168c13041c0d082910bc23a540f38003001618fc304848709421b9c31346098342177c2ea85db0bc217cc15382c50c5e18243cf463f9846104407d46279fd63e247c645d9904620ec28685c7907a21fa2dbc22901390bf617e82f51115169e05883508ac73b5474f85631dc1159e59881d115051546286879c8a9702c43e041178c3e045a2a3c62112c510a613790dd04890ed68fb8429017609141da45399c8e1ba451442398b4e08e2282c5e9202512762ad8e9b0a4e421c2c5855088eb15e483181f28823009426683a909750fa630d861d15250efe0df84cf04da00a2196cb510cee2d8218ac3a91e3d0c167c486c116710c0e1d0865c83fb14b40fe42e1a1b609d213cc61d154109a65be8b6b09c62d6a01dc03b033d001e12f82670afa2e9a001c007000631dc7c14003800e09a48f9800704d208a401e8c0f000608bc13c81a10d921d4a13ccc77000d09a663c800684971d1c3aa87571b461d2a003cfe1000d05fe5828b2a81b72c8c1a58afe81370d341a78aec800f3e54003408f893a2d7c1988c6a80a718a431086270c3e001490a8052800f001c2ed81a10c42173c2ec8003064a0cac0c78121220d00be2b08136800f000c7ba8006802f00841af8050800f000c00b86631baa00bc36d81e9000e30740474007802e198c01781e9000e160c36d80030c0a0a346ea85f301661914047805180e20144600408f851a17cc887872a80a301dc05080af180a0f62021c55b0bf900be00b828d1baa198c182802f20bd00c68858b848047218c370887a802f000c0038017064a15fc3d6832b181e063c0118a7501660dac02892230086067c0d083150bbe1d4c053859304f207c41968bb322a63e2404780310e61023e7c488bb013616dc7c689428087000c0038017065602cc09080430546011c2bf87ad064a014491186010be6023c7a4847f088a10c40e18e9b0136454c3f140318062221204dc93f123e24d4886893a80870c94195857f0f5a0a940478f4e802f001c607802300060db41b580db033e06842f085df05220a3c00b87530e9207c4021856105c20dac1b683d9077e11dc09381a50f2a06cc18189770802092c04d40db8006008c1b680b304d2011c2bb87230546011c06d836b0be6)) (q (ReplayFast.packedGroup 6 0x314001830f013a00140a985f30219054e04e8031022e2cf2086c62506b204348ce913c822f17843b7409d80320d0408b803106660d0400c809c818b006429680c503e615f40fe82ab0062319c2ab40c5818a006429681178aba3d52062c01900620ccc296809d91be031404e854c818b237c04e887322b502762ea8601054a12bc04e40198062006403f80c509ba1e8402c833111be045c001800b06760c3c1b5863d2312054a062c031003201fc001830f018a016403a85490f4218bc2688767048e002c31e880f0ff21f443b487ab056e1e5a123c7a100ea02b4204862f210e0f9a062c63d0062006419888df067601fc001830f018a002c8c4836b02a7054c14540c58062006419888df004210241b58597095e1d7c56f407f80ee0ce402c401980060c3c018801900fe00143cc80c482ff0ebc3608be108be1132062c63d0189045e2bd84dd237a1a1c02c80e78a5a3be418140c580060c3c03f80050062006426e85f3022e15540059189018a0f3c5c58b7d082e3aaa062c031167a03fc2f085df219e0d0c02c407f803200c403f80c52142173c82440c5806201dc02c802717b2006403f80c500060e84005833311be0c3c2f99189167a456c2ed8283107e0b9c073817f04730d3c768407f8062000c03b80590742002c1cf8025080a166413f824700fe15742fd823880ff000c187918900fe1552123c4dd079a084607f817280ff176c2eb813b045e0a9200cc031003201fc0f5cc672091054e268914904aa102c798407f803201fc0188b9d167a03fc2f085df051e0a4483a835906861e0c7ac8075015a433c8a78598803301fc001830f00622cf418e915b0bbe0a3c00c847500164624108867902a607aa108c00300622cf42ef831d00fe0a3c00c8475001646241878003167a177c18e828f08ea002c8ad80ff000a17cc0bf81eb022a18940f78237024e09fc2c8875e83d7237c8af8ed082ff16840a986250c610066018915b00320276212867902fd00660f58487000600c48ad80ff063a2cf4187807f000a17cc00c81150c4a18c42c2809d03df00e48da409d824e027410885950ebd07ae243803122b608bc00180ff063a2cf4187807f000a17cc00c81150c4a18c42c281270b2a165c3af40198006237c00c41e78a5a11d203fc03100fe03fc276855d00ff00c48ad80ff00ee0164199840500fe05fc21382c300ca04c203fc0030062456c59e831d00ee016419988df002a17cc03f81e682a71694117837080ff101403b855b093a164c0a9838b0ebe1cbc03f85a309a20c420f3c487003310940ea830f02a608bc1b887db23121f041a78ddd0b6600620a9c5b7048d00660ea830f0a8208bc1b880190fb60abc4ab815282ff2b8c1178050822748d491c40db8c362c82061c2f71085014677d80511dde0ddc774405186fa0dcc77b404187520d0a018c63d006201448e485db15120144018919d01d607ac74a8003061e0d6406d91c90baa176c2f0919d03d617cc06181130082001a089c62f014e02ec8238c2b0246211a061c26700831a2c020863e80a300c48e485db00a2000c65a8b9d0b061d9c061828f02fe07ac74a919d01d60c3c06d811300160a2c0f3828f03d607bc2c187670bbe17840f5836b12c20d0c1e58ebe851712bc5a484f304d23b720f7c583240a0982089c03103d62e7402891c90bb632d42c187670186177c2f0831b1ace044c0f3c3d504cd044e1a1853f0a9208ca06dc7db23121f04208834f08ae1b3c25a845f0e36182c2da853080a300c40f58e9523924674001830f173a0144005811323120d64212915f1d9a16b478481211c5e3922028cb9d006215f43b380c303d63a548e485df0afa176c00186f909be0ea40f98767233a03ac14885e1061e0d641a1853f0812152411b86c502462d243748711061e3b7c2a59188806300c402880db095a157a06dc0510062000c1878b9d0be6079c6188e2d083e036c2bf80c30c42001400583990d4646245ed813a83cf000c0188e19107e014424e80e70ab60d640f340e78016462407341e78006002c8c480311c320c3c3278ed081f71c9c7f480fa81b738645ce831b188e07bc06181e70a5a0e52028c031058a000c0288097001600c470c883f2312039c70c883f154a1b9c39386cd09d2002c8c480db03aa0a268858b8881b720fc0cf82a501d60a0c14482e6812f2e7418d852703de079c1ca405180623864001830f173a036c3ed82a9095a3c9430a8f7303ce08bc1ac8051196e2e941c08cae80a301442f9854707e60a2c2c2405180060c3c04b87db00a21b9c1f184c914a622b45508f1b16c10b1625690b28553036c0018efd17090a2e0618449004a0c5206dc28b0062386400186e701b642cc2f4800b21f21c9c36684e92312193c62185e9033e0a94075828305d20b9a145c0311c32000c24384a5095a036c373800b21f2193c81f80fa81b700c4182828b2166149c5ce85f306b20b140f38429099610d40d080f50552036c0618f590142061c1da8521023e2b8a21ac61f0bc2175414885668853075400186e71f122f0421442c580060c148598031051617a4293861f0dce2e740cf82a501d603d42f085d50ace3e2439386cd058a10a424c834f08aa10d45b54429947e000c88d8b388823462424c87c0858b0d64373830f058a46243278ece860b149c0018031095a) (ReplayFast.packedGroup 6 0x16662a580910b122b6a2bcc9cb047a27222a5c33d0af2023c2cc82d50e02152c4f845a1a2b2263a2ccc091067a15e4047854b159d15e62bc833d0122198c1a58fd88af315e416a80050696279a2bcc33d012200142bc831d07e915e625287c90fc112363db848d0f69159e331833c811f023c84445558a4e1e4a241c4b109050cf6048833d1f1d152e24983f4859f0b3c1658fb0859f272416789a8867b024430382fd800a3ea2048c2fd0cc60244673833d1276024617e80910a96198c16b855505fa198c2a582d710b10bc642682f11369152e17e8091067a112433188da81230bf4331857905ae27742c48f9505fa198c2bc82d70122159c4fb85e708261e8a048c2fd0122152a2bcc33d122215e42c4c49b07e915e67ca833d1269024660e91ed206a0cac19281b3031e0c2405e809119be33a479545678c3a270a2a5c33d1f2a0bf42a5866313f6126c2b1d1771fad0bf619e82fd08e9152e16b850b093624d2296c9a105e2211219ecf95067a14b45b988ad0936001450082fb16122dcc2f3854b170610541658a531542187411e8f8517aa2d422a5c00514020b2c2768a52867b152c7ca8567067a158a2b3c0050683157c17d849b114d0cf62b383411f2a152c243852d0bce126c5bd833d069a40fc5bb8bff01863e2403c8c888acf3e542a584870a5a00142af849b132a159c0ef85b92019159e45382fb132a077c03d85051786186c640892916b9158e24d8b0286833e542a5849b000a13b41a0455f893627ea0abd0350d160cac0ab812c8a97152c5cb854b000a21642aac2f1138515462bc8c3a8a9714b47ca854b07ea154430e8a7e8aa32c0c2f383af05963e3411e845f146616d457c85310ff6128450883948a9700141fa89dc8a5b14b47ca8607022614b42a5900f0a9614b44568b2f01de169a2a5c52d000a2802296cf9521d6152c2a882fb0a5a22422a8cfd707ea2bcc14f85a687eb0d341fa860b0b6632922a6cfd703be10d22a5c0051f2a15264fd89e70dca27722a3c00513ce14344ee452d8a1a2262295cf3910b2270c89587128a4712a47ce8b5e8a17231c7eb4429869e10a227dc43708a913b62ad920289a3423483444bd8b7a3d5a24cd00f1c1111d623a911e88f31d8c16b878688eb0b5c16889b088db133435b41d38a56074a181c52d0605016e21e805a88af21cc2b0444f8bd2113a157c2af0c69115617887f68037006c34844518bde47ba226c8cd1565112617d82ed104111165bb86e5166510d64ca89850dca262a214c49921e910468448545097d06060c086a5186a33421a5c49906960c62204c75b1c091016007875f23810fce7c683d78c323e9467843399e1a0b5419c43d5887212844a643198bce0c64389860b0b6642d218cc6cb06310f363039160879730cc16c8ce2878f181c28140199eca00621c5c43b099a0e2a1c6c49b07190f0621d84cd0676178a1dac4db1fbd0ea650382ed15510e9e2fa82d7124d0e7e419886d05f620da0e9c29303a50e6622280290bc20dac242439588721284302910683df048c0f7438d89262d2a1c5c3c105c10dce24391d486d30bec176885a8687187447b4341a17227ea19ec41316050cee34182e08673126c894406980d2030218ed14705aa457218dc19501790c662288f7a862b0014188c91f091a249a182c4991a110bf600182e7800a3e3a162c57908d90b0e1668aea84971d743a6874b091a092a15bc44907190abe00285f30c710aa6250870a806b149c01a42a781ea040c014428f905a20ac41386e510490a2e41582f111e1091e39d877a800b2fdc00241eb83d6222c1788a6c82cb3ae43c5886a827f1374224839f0d52452409f8165220230fa11ccfdb0cce05c2108c41314c508062f4861683fb266c81f899683d70bdc175887a82bb003c0ae41e794ae0af2020c44900810576010835f2379054e7ed91af04e90436114812c81c731141eb40c594de0bc444640c3a102038a04ec2fd12fe0bf4061409789a6263c6468588812713445d4407f95060bac560405d972a15445334059854e1c242e991308063018c11840259bf20acc720400580060c3c002863d0062009418e80ff035a1a3c0938039012e002c8c48eae804b00c400280ff22b606b418c4019a2262dea002c0310006001402c8075001e007400c87a10c5e080400584dd09a246a431e880f0ff21f4440090ef0fbd00160188005003201fc012809306620172049c00300160c3c46f81eb23122e1411c8b38804b15e4296802503e6472419c860e80ff156c0024025802a00940138d670af2079c10083a7048a029c7fd4005803200146c480930062000c6b3800b061e18f48c4805d0662237c5a484af1dbd01763078b3c800b024c01880030032359c005830f0aba4624002807f06620dac34388df169212bc77c8b850ac63b3c1a78b30800b000c01880190126359c005855d23120c3c2f9809d0d1a0ccc00285550c960f3c77c8b8b00ba2d2425785631dae105c5ba405d802a0094010805d0456456a04ec55d0a520054010802711be02748d0834308920a2a04ec55d09ba00540128021073e0f1c1458371045a0172049c09d067a0cc401888df00fe0064001830f06d60da42128093001618f45a484af231216b476b4093802a0094010802703e607f4317857d048a029c05b8093042213ec0ae409d8062))) (q (q (ReplayFast.packedGroup 6 0x160c109905f0bb6173432586311c06133c296849722390e161b680bc86c70c0c2c1812b09b20554844835506ae151425f855b18021d3a181c55b042604ac82f82930b9a176c8e88605182e0aec8ba8303046231fc031874f07320dac1f585568607181c109905f052617342ed91d1000a0c0c1e6812b0c0a07540f6838506c61dac3a7839906d60fac22b4363869a377429985b50dea119c1b14385937e3f5a1b1c4130b3a0e142c383631fd90c0e1818f5302550c0e0958005012207540f2822f0606380c1e68fd686071284844812f025a116c11cc36b101504ae0958607098613742c1808d09fe08e48088beb0356046413385f7095e2e7c044817103ca375c09fd19b027e00a211cc607098604ac2c184d7080a001418e8149035a2e7c075808d09ba180c109850d04721c4c20c86ef0d2a283400281d5185a280c16a83028293135c27f808d0766087412784af0292192c5e98069176113fe1178a0c847302dc11c82ba89af04045cf81a3141a320c11586df0575130e0958fe1025600142ad82130986112c18e833d8a1a1c4c26b82130c061b2c3778005067a075411880650c2a166481b860889af001422584d723ee0aec283819722a2048c118831d0a1a1c4c37781d5067b13fc2da833c8987130c31ac00506721434389859920d64472261c0050672084c095810109b646a4261862784620ee610980630c2e46a408083b9024a417c15d8cbf10ea1d3c7bc908b1112469230cc5db18e2410a30bc4db0202141c15d44c3800a07540f281ed001a0d14299845f0e32143224dc0b710f20b0219ec31d0c161c4c2f485990bce130c19e849a8c2b15f432c840100690d0642986271e3904ae09586071f2a0d042c186190bee185430b82130b0618d230bc6071692185a30ac4af0426180c60b87fb000a00d430a8401046206cc6d681268c3304ac1a086190ff6180c1098c171f2a159c2c184d91802096c30b863584c20aec35c905e8c4f17d45464617800a075430b46199f2a0e3212dc583006a10047a1825b1025174680b8672892308ac71a91ec868304ac7ca8607012207541a08b4909223f5a1a0c09104563e542e8857d0122075400283408ba33e5400285d1012207541a0c3410c2f3f5c4278853152a26dc44f4341812207547f18341221517463018f95012207543fd80050cb2149c01a83c108020e442438fd7172e213c4ee91f518c90f9e3fd8581064a307491b8f77061202f48c68ce90ba2305c08e412b800a0f9c301821302560f5c2c184d502ba16dc20c83f3863a143438985e90c2e3a741f94617993239e220cc583006a165c2ca84188b6f0c7428687130bd202dc70182bb197e054c298c52d1ef514368128f388833106405e80d9810a03621ebc005063a02440ea85990a1a179a095c3e7000a0c7430384af0c1e160c29885a10426180c60b823100ca018c088812b0372098436f800507ae380c72385b70af114c61f3855b000a183c2c180170c0e12bc1098603006a14c411886158426180c60b800500ca018c2008111025514c600283e7063a14c200bc00f002d183e18e855f0b3214362868e78825704ac0c782ba8c13280c56482d51e6a2af22fbc075001e00840388077019a30e22f3c31d1fad0f9e00286030ab6084c11085830b7a12a402d85cf00ea01dc05580ad015e0f9c1898187057a155a2e7c4a900b6136410986031966173c2f386670bbd179e05d82811e5d178e18991af1105177e109905f025e1756031874e8b9f084c8219159052637ba2dec5830672380c2e783d70b7916ce31085b28b9f380c26c8c010672180c60b861f0b6614b42dec52b0b6f17a47c590248b6717c421d81bf1dca202c50c45a1800a14c67018da48443084c00285b309a612a411080ab015a045418985a0844302440f681e503aa001439d8221068a380c06185308b67380c2afc09103aa0ce47eb43a1811604141ab804c86073c9c534425b89b20c0c1aa83a104b60f7a058cf8d1fae0a7c058454d8c3a43645ef4491800a12442a3cb970a8d12464278877092226da298cf570a5b186c7e5440589ba01cc01080ad015e10148de41f3880230f2041c57b1e9607cc32e808312cd1016202835e893733744e34475824604945cf433d85e60cf453044458e4e42742824435886a152417c854c82d33f840b440fd8b9e1b42044c0fd011107fe67182d703fd0fde2bd84f920360fda1b4c0271fa50cf630e8d1a85cf1114586416982d206a630382fd1f1d05a600181a9059605a47ca855e82d306a416585f7138605a442c41a99f2a06a424d8a4e83530da419e8f9505ce26c45278a1d0c3a2eec11e8f8d08be291c2da81a90a610da619e89b110ce287451f861d01de0d4219ec3690a590b9e19e847505cd031606282f705d621f22d6cadb05ee229a182c34f060911d6001833d88ea0cf4842425784ae30b223ac9dd067b26f419e847505960bec7ca8589149d11d623a85ad1f2a38344fd839f0ace281c2af860b0e32190489345ad9f2a02440ea855f1fad169e31d91e08acf156c126433da0ba2162048c0910ace001419e82d91275159e19e91350123024419e8ae08a97082c25f433d867a198c0488e030ace152a2d1c34f063116662cc82d5155a10a4557459993ae10a44ec454b8122152c55a82d513b9152e19e86630b32152c16a855f07e9) (ReplayFast.packedGroup 6 0x135438b4047810a000c00b80851f06198c0f4811d01ea3e1c09c81d5008e001409b8f89018a01748a382d905ca3d5a09cc08b1c320212066c61f0aa9022e04280030116160c2be80cc826f188415b408b810a3e0c083866303d203ac00280171826047404590970731047607a8047051a17cc6a280e50fd608a409b408b8116033604280050cc607547c38f83020e0b9c8858b950b5a37b437282d91569022e6098085000a3e0c08380f50cc6011c08e8bcb051a17cc30f90fd07963e1c0ea80c51fad02160668f95019a3f84066801703fe079c04885830132180c3fd826704c2021404585b102ce04e471a41e7841a005c06681ff03ce07e42b88dad1b56121c147858303aa180c3fd832b0366049409b82210dfe3e4c15d8cc30b9a29dc10c8ba70272059a110c6030612088409c80bc84433f5c110885314be0bc2147c1d5051d079e14d80910b06055426c809906ae079a14dd08906d612842b881f91afe00a410b85b083ff083400b8607053607fc47c429b841a033400b829b0122160c04c810b0c061fec1338261010a170c09b830306460af40908802860717c430183090e7e337c09c8ba71c6a44ba085c05b02150af61918121198610fc15f410b89b2180c085429b841a005c066857103aa1fec15e84871fae0a6c68c81410442213c2b98e4f1d910a6e24387fb03f20754192860306120a6c1a042bd819a1fec106801707163e24279838d1e0e0c0c11091f4853702f42be813884470d3c48d422185ae1122106c017019a09341fb86030426480c15d8c1703da0c2410682210d9212fc2d88f5904463d8a110c60710dd083606680170bfa084c032920303aa180c3fd83630c2a3f841c683411fad079e2d882171051069e26a86030952016c085ccb3217a085c66640cd819a0f1a06cc60b0e36130438c86410e26181c226900922ce1e2414d831f224e2742066c0170426036411981ed019a30742d840cd802e084c06c85810b52164c0668021015608848dc40cd81b2160400b86030426232411981d5046e042c2d485930b5e10745c78065017a069c82f82bb1f92126c2e687b91c063f4406685e30952179a085c3390a1a1c4c3778c2d205d03663018213182e005c06c86c9057612fc7b1828122e6204c1a340d98c06084c60b8017021603640d68be70896079c04487ed21d2060c2bb868683cf042c06c844b063a084c19e40d98216084c301820d09aa03640f385b70c2a0fca0f3c20d0426005c254805b0b9e079c8dc422186260af2106c22107ad042e3018213182e005c303841106720ee42c184dd011a300408584af08a23414325410b89ba180c4f6908b0216378410643b98822005c31a86030426305c4f691a90202136c30b908b0c3218ec20983b90469104e2f88813145a1f12208c6030426305c00b824f0c0e0ab419c8411095e168474b821d046a399c03181bd022208146fa868107ca3ed2208c411042616f2208c2210c1d036621080d8880b07b418243f78416079411943d5997e3cca1d0c5db0b9a192a1a3c4bf0baa08d2185c6eb2112101c25083951b7e064415d8229025d0c1603183a0838707e404c412b9c7e02f200bc12b002e12941ea86630e1a351411487dd025e06dc52b401787aa000c1ea866303aa3e0c08380eb1f0e04ac00b830b10be0c143d8865903850c16185812b07aa217c33181d51f06041c0758f87002e2f2c19f909903870c140e186cf0c86117c2fa8c2d16a90c16303914716260f842928c2d0a0a1bd417b84b5060a0d1a19fc61f067e421a1f3cabd05b2246218ad14705b20c521eac12b1f2a005c1e3412b82560a3415281e91f06011c1ea86050dfe351410c85450006295c07291af09090f561858c1d02563e0c07a8107051a0a940f4804701d617cc00b86030fda000c4ad839987320efe2fa8acf05b2249a1d3c54120bd0e661e5860b0e261b2c0e1c97b15860b6448f412b802e0c2c60e858103860e6409583a7078d0e66250908908220dac149874f07aa202c6d941c3802e0c2c60e8581073204ac0e183a786560c943fd83090366366489d80bc838745e42148fd88257005c1858c1d02560cac19287fb061206cc7f080bd0122070c1c84399802e0c2c30383990a060cac19283090ba219cc2a0863287330e640488fe1078d0e6660e8581078e0cac19287fb061206cc05e81c31fc23dda0e1c1c3231a3cfc6744391865606cc476430b802e181c2b043038a560e9c7c6428f9fae152416b82fb051d07e600f800f03f1017602e8fd68257181c2268e4b0dca3f6200bc0171f2a005c09581798426129415d8f1909de30843f0401782560c0c00b832506160c2460e8581246e02f41178d9909e216ac29f901b02f20e163878491197d08be91b8fe10b02024447981ed037f08ac1f34017860604ac30382130c0a083c3fd82bb097e305c78c91d10bb617341498363045e160c00b81af04ce2834130808b077e2e9c1fb8398835f07b4409839906d6115c80d83eb037e06bc41c422f8ff60d8c78c8605045e01cc03a807100ee31fc0668bf503aa441c7f084870a8e3f5a117c7fb06c60d647f087fb06c6084c25f82930b9a176c8e88605182e083c002809103da08bc4098dad0732049c1b581b30fe646821b6c391070a12021b1c20f09424224375839507220db4266878e860700141b183cd0606)) (q (ReplayFast.packedGroup 6 0x305c11985fd10260194401916c828f02140a3880302e717c43018213182e204c1828f190fda00a4066879303a6126c30c4147836a002402c800d000a3df40b985e9028e3c641f487210dae05d20a3c2130c0605cc006800900b200147be85e9036a0fa41d7845f04d213cc60b8425068a051c5048533053e37c46e98f091ec906d60048059001a00147be821302e6021438e8345034e40fc5c441a788761334301857d006a165c0a9c1530575068e0ea910b0442280a0a7c10506aa1d3c56b40e389b2038c0f140fd8de61d6462991eb1a3206544b34085810a002400686030426305c2d98059000a3ff407e80eb07d2267c0d38a0881fb01643018213182e16cc0028ffd0bd20fa41d7845f1e32267c5048d0f03be0d14299408b812208e4844401fa07e007c0fe4085a376021404580f7020a00140b9855b0fda46e401381fb2405022e04280050be2180c10981730ab627b490185a7011618a4157801523a246e2042c00d0012053c07b80eb000a3ff41098173010a0fa407e81d50442282207ec005042603f4042c4cd0109053e0068009000a053c2d380051ffa17a438e83e90e421b5c38e82a90bd23c640bac23f0033121c1f48019116e2df44658aea829f00240068005029e133407e817389421f820a7c6030426305c0028c85010a03f67fe85e907d21c8436b826909e610944cf8a0903be398c78488b316f22d5c55391e516cd02c62f483af08be1d441a2808b9e32081a042c603087647642c285270976060c2b5401788760b82006cfe1002e003408084db0be22e7c0d185830c6203f41d08c71057d003600b80850202136c0f681e5001a0d7477183370e761b0c7268f530be2180c10985570c2e18642ba817302ea2fe42044085802e3d4c1098626802f3f8400b4037841632fa00bc085002d007e87c8036802f002400f8017133e016625590b2803f00140ea80592046022c1f4801f1ead022e08085a70e39016600285a72145005e00b848700b204043928009214e001481183e92396022c3818a0513f2449c4ed4017801201648538f53000a005c811826907d2472c371808b140a27e428489da811742c400fc3450115005e08085e90e4a1c7425583452046467c8588a051e121e8a004c017001202c4007801f03ee198c23c40b181623e540a740b1836a43ac0da8009002e00140a78317043a0ab4058800500e602bc05680ab03561ab421a41b58012005c0558c23072a308c39980050e5a201411e87f4829f002405580ad06263672076c14f044100de8588a028013002400180091f2a00da063c1b70a364114107812f018e0c8a06ccf1906d9011e05e85ab061209fc15d403781b2011c076803705ae437a0d3c1df044103b600b80d9034e0e7c10640d981b2011c87540d9808e08740d38009062e005c15680b1873e3f5c05889e70f0a1e044aa82db10b2270c18c81e103ae1a7430e8349075603b41a840b19fae0364058829f0a6e262a058c0d90162262a023c017036a011c1c641b5834e005c023839f036a0e7c06c8995131a08f4125c61d12dd08862f48444841b142c2b141ff892e279a0dac9fb13e2270c30e823c834f3f8400440d985f247e2004c009002e03640b3cd45023b001464a40d98c0e140c00481790012005c02383cd023a273c7eb87ef01b104760048017008e0f3416a8017139e03662d189e681230a4c2a54047808e3cec1498217097d011e7a98a410c0a023c0488c0b06150026004804702ce3e1c06c9147000a005c3058713023a241206cc009000a011c06c82d90621036600b8009000a3e1c16c881b02ce036208ec11d03b63f5c64c85c6823b32644b940d986863e32023ca410013002418e850d1e8e4472004c00922f2124c00491790bea005c08e8ffd008e17a40d380d90c15069e30184d9087616cc14a8c17057e08640a941398afe13642f884a9083e016c58390570a3206d43f28403184a38b2004c009002e04747fe80470bd2180c109855b182e042c2d984870a1a03662988712801300248bc85f5023a011c00b86070ac2124c0d3860b0e3219047fe86071c9604e43df8fd68013011c2e78339002e04747fe80470c06084c60b85b301b200248fc852d0af10026303897512f2002430d823c81b30ce400b8ffd0bd214b41d78f8d0c8217d406c41ef8c06079e84381830589047608e83c682730b5416c90cb11ad0476042804681b3306416a86a10b3d021608088030c06022c10983570e9e0b02023c017008e02147c38315012207542ec8fd6810b011c00b831d0b32273c1fa4047802e011c25484d3010a00143808107224a0902042c047002e021404880c589a612a42d3898f048210f440581c1197d021626981ad0202384c44a40479482011c19c8017010a17c400b86070122136c02c9179089a03141a6829d10e2254202cc4db0202156c109823503de0162062c6071c961624226408b9e32422a023c0170c0e0ce4023808b018a392c8bc85f501b10316109823109b607bc78c86c28117005c19c808583aa273c7eb40479ffa157a00bc0850006005c03a80470b0613aa023c085002e181c52b870d02ce022c70c866303aa3e0c07580050cb2092c16c848d1e3a1ef200bc0850006021400b8f830cc607a408e81670be6022c023800500ba04e40ea80c482cf00141df40c5862a3c7471483e680bb) (q (ReplayFast.packedGroup 6 0x467c8b28496801b001c006803501163e042439059000a3f841958855109e066c0478417193233ea047ce2505e1022e00480051fc20212044c08912a60bbc4e0408985f20bb44b64041800a180c2b3821309da156c0218c17017d00d6006804100123dd48cf820f0c0a001c1098f191bc60db4243803480ff06ac044405b8426417c2e685db23a2181460b8de31b3a02447ba81ab011228340d785b080b317a47ae40418012001c31e919f169200d624b8b38803310941ac84af0031003600680350426156c2d886c90576474403183471b8e317a01ac041069e00d2020c007001a41642578b490c06084c2ad85fd182e018c3f685530aee3ad201ac007001a416401a403994120bcc575400d896e00340038009069e2ce2018c813046500a60c18de107bd003625b8007000a002400680290062007c4fc82f315b100de0bf85b90b7631041b2403580122ce2006c035001a001c004803716fa001c2f48039075e117c23284870fc22d2201cc5b90b763e9c8384037842600142f48ac113ca2c9c20b90af131200dc25f87e1233e0e8424388cb112d00de59385e9163619f458f903f1662149c78c80fc806b00245c5403195820bcc4f2402995ce0bcc502401f882e327400f400d896e001c002800922be073400689bf00fe00a48aa82f321c100a638f801f8e06167a006c0070012457c1ac8425039a33247ab8009000e457c1ac8425039a33242f48721203e0034127821d055a084c00f8e87090e12bc0de84690576081470f82ff0d021a141f28f5b07e23ed407082dd0d82478c541402399aa3d5a006c009000e003400fc42506b21f848598019a2be2d240e68eea801b084c0048007001a007c25780191981007e2128359043a0ab404882bb097e129c1b7918f22be073470f8e871c7218447504019800e1574257400d800e0014004800d00c6048c01c8125003208cc66081fb012212ba00cc2bb02da064c8e88359000a00643028091097e129c60b8029234a457c811836b0082007a00cc2bb095e183460b8e6a801b08dc0048007000a08c40ea855d084a0d648af9023039a33247ab4007801a134c25480c7001a12a400380e900323334583820b0272079401b8231023e1dea00cc00d000e0064109855b07ee08dc0318031048d00660068007042632fc00c80310952008c4c74031811e03a425484d3023e146c29082bb032e107406184fc804700142d382308033001425484d30ef6090421e85a706ba018c2ad8234800f00340118009001a00641ed84a909a617c4002860302f2084c659844b1efa030c8cf8f19131e025c1a281810aae417c2ed8f5703aa097c13d80068033003400c80238952333404885ce8033002400683db000a408c25480191e3203344c740198952084c00c810501ee1fb430184d31b3a008c0328f19012e155c2ca83eb1c61008e0028213018a08c200ccc370b9e1dec21e84a909a60904109800506ba169c018400d8012003400c91bb006a041401187fb022e1604195824d02b648dc090811f072a09a427981770ce623cc0df8156802f133400b4023806a0064004800d004601643fd80f701d646ec30182130116096c0588123023e016c2ef40b1a1f20014042810a80b31fec07b81052376180c04587ed078210940e680ca804700d4004800d00b202c48dd8023042643e407580e70216048c1ea410b842600140d1823081cf0014066c345003d02c600680350032002407b81050c06084c04587ed1bc60f040584059806a003400480590bd215ec07b8105237617c4045814f0b66467c01180e701c609a439080cd07121b5c218839316d501660068035003200240458059016346ec21281cd021500d600c800d006a02c40a3811706560c9412686730612124480b4147822e16041928391246e23cc8c641178ff60014301821309da156c1b18c17046e02fe03181fb0fda009c8dc40b1806a00648dd8009043a0ab418b82df0d3619fc34e83e5001a02c405f84d9190a1014401824f043a0ab43018213182e16cc409802909e609a40dd82051bbe3ed472a40bf8ff646ec21281cd0c06084c1b18c17028202fc065c4f304d23b1205fc43b074a11b2058c009006a003405f91bb004643e426c8005133e02c450440bf8032003400491bb039a109430182130216305c6f184cd01f2050400b40358aa200d2042d1b3155500d600c808509b232142bd86030426378c01a84010366019409340858032003404291bb001210940e687fb23760874156831705be0fc432686030426149c1b183c104d218542798df1017e01940658d92810b00648dd800d084a00240e6808502170874156831705be1a6c33f82131bc60e5413484f31d2609c41cb82051db23a940dd836e810b03e402cc6030426149c6f183c08033051c109808b022e00642ad91b10215006602c8009001a051c07b81170b6602141f480051efa022c2f487210dae05cc00c805a822f00340048085028e041407b87ed0116045c02c80090bd200147be90f9075e117c10986031e32054c5c4903702e9054e26683c1016e054a08bc5e9036a01640028f7d011615f410981a707d21c9c7b58603006a187c07b810501d617c478c8a09019a0eb414182a103aa09842b681170a7e08ca0dac5f108ba1c5a0bacaf71602223c53e8afb09c613ea0a3c085028e160430182130ab6) (ReplayFast.packedGroup 6 0x40c5e58027026e0fa433185f300ba07540f5802fa2162cc41f084968047457c10080fb0a4a0f8200fc56122be008a00ec00f003a007c7c1866303e207a401b80e517961c346a2836b209a1c3a00fc00f02ce007c0ea801b003a00240078f87013a00bc8858603003600240f38b88805f003c00d8007006e0a342f98d4502ce3e0c5e580f50206198c2218229005e1faa01bc00f1f0e006c007800900423e0c33181f103d203d40838137168209a42f480bf116d0086007828d023a417a00fc663001d0076001800f8036001c004802100e6003c00e80710eba1dfc0fc81dd05a61f0c3d5801f036206dc39c815901d604447938c231a0e19ac34987f90a46138436b813509721fc200fc009000e006c010877f0eba0b4c3e181f90efe1d740ee8087183a0284007807d00e61eac17680af015a02ac038801f03560ed41b986ad0fbe457c01b401f983a1dfc3d582ed0c3a1d740ee801f0115021e40080af014220542b0842d082e3992026c43701450086003801b0a063e54003801b0a06006c0048a091fc2013400d80070012021c042832b03661fec0958021128607741444087810e022e0479145233e442c1108f570136022c8af409b915e03bc598408ba10e3a6c2c5839d055625ac6f1873f0575021e0479145233e007e00f81ef0161013600d80091412032c026809b010e002400d808b05da2aaa045c009000e006c0d5919f011607747ab822101d62e7c8af408b8bd2247447a82ed07c6022c2638353121e28345e78b9e810f06ac1da88750232021c06681010036001c004920d0ac218ec0e684251c2e37cc14f8e64819b3c548d5401f8942007a065c01b000e140a060c0ef102d026e00d80090136467c2f480850e4e1b341d7845f0182229457e88968183006c0048085000e250c0ee924d0441026e004801b233e006c004809b1ed217a411085051eae03ac2df8345116e0aa438e8269017f2aac22a8b6a8137006c003800903ba250a026c04d00360024504404d8036002400381f5228a0132019c7030d12094c2cf825900660dfc32a8209044d023e6cf909a80b303bc48e404d8ac2397a010c5811e7a421a00fc0ed1ead006e00d804d000617fc52b8f0080373db4003801b009a07e463f91bb07b60164047401b9eda0f6c0268007003e006c0e1862f04d9006e02680772376003c01080a1015e33040038f750136061c03e81f9003a1cb47f080bf0222150400d917b1bb2442c39a401f809a46ec1ed80071eea026c0608659003e1f643f480350ffd030605580af09ea003c010835f03f245c472b8e5d0ffa0d3c3ea409b8e821d2c3a68035069e3cd43ab86cf08be1d4439e857d038501361ed804c806f17a401b80e703b6092a026c5ff01363db40268f730cc6000c0ea8f87090e129c06680d90bd2032c31180c0819b290459440cb892e179417b889a809b17fc7b9804d01362f2c0138f83020603d40758a411f0e121c2538137019a032c59b8b3f08a61b2c37188b50e2a470a065c66303aa290406580031f0e105c2f48b9501b61e8a066c663000607545208ae9000e2b0c07080cc81fb122448f409b9eda026a074c1dd2215026e7ba809a818b1254070409ba376001c7c08487003e026c59489fb169602d60ee85e4813723c448a88d30c3a03a200fcf81090e007c04d80b5140e0ea40ee80c481d30bb424b40b59f02121c070409b9f02121c2f78b3713ce2c740ee809b05da2a1204dc4170bd219f48858b21166602d4579834d0135007e0038941000e007c48f40e797c216fc53940e1869e327420b86b5215a0e1a026c04d051a17fc08e82c0809b013402c91bb1eda023a066c8fb0bca23f2047c0070bfe3dd47b9808f019a038416989e90bca2782070cab901b3179456240cd922a1794490408f890e07d404780cd05a6036417a8c4d03fd03664a485e5128d03360668abf0bca2b2a066cc4d139e17a43f340c388723b94414409b8bd200dc6f58f56809b17fc7c084871f22013404d80c281970d3c2f285331ffe2d0a061c00301860424062c5e90181030e00189691bd63d5c885834d166610bc579409b80060166003917a809b001c02680591f0217fc7c88f75090e3db404d8b4b0bca2ca204dc003073e17a404d8deb01830d3c01b409b80060e7c2f481ff0a0a0f8c19382210b82132417f90d9114217a424b8899166e05347ae408f924e179448f4059800645ea026cf6d1f02049409081b3034a066c003800303ea17fc7c88f75090e330418b85ef00120ab41928309017a023c1cf80bf042e15042a2853b05560ae48b8854d1bb2016404d895b009a442c7ab834f164901362a6839f033617a47ab8f7f19f20d14270840f009a10341cd8462813713cc0618e5c80b3066c5d683591cae22c402c809a811f066c0fa881d05be0fc43268d17018207cc04740c186b2118c1728db10182350a061d1f50e2a016445380ef1651023e55280c501863d5c111805911e220ac461808f125d031646380c3892e233a05fc0bf0d5e350205fc21f044a351a058c99f171222dc504808f155500e632b835d047d00360048818800f001c00484b71031001e0068f950012001400683db007200347ca8006812f084c6f18603094a083c06c408f83be095a045c5e91eae1c9c14f84e90d9a0ba201ac43309164152003c009000e00340bc83db1672))))) (q (q (q (ReplayFast.packedGroup 6 0x3fd203fc3fd063501b6001800c80d701b403f8785000a1d8403582cd0f8d01fe036806b058e1f1a036c0070f3501ae00187af0f0a01ac03686ba80ef01fc067407580ea01dc05680af18290036080800c80730cc41b0400d986e10e425080f90552040c098803f00720cc47d68d25001a284a081c2a9094230dc7a98439020600fc069803903720cc40c8847c820712840964101820e036a07dca7b04c103d62fc8b5a81e7097432f40ef809600e2022c35906be011469140ed84ce00f46c340e785f640fa072c45d0259038602582ae80af001c02b8a4481b7001c7d440d9800e1a6204bc0d7012d021e04383c6819f001c0d440cd8b2a30f2065c0070fad031e0039156818712b46ac8520818306943c640bf9c0e163a058c5250401016e02d89ae8157001c51840a3800e481c19240a180fe450204ec2c314b9026e66b830f1d5a06a48c440978a2645a2048ccbd09e5023e25886a6811b12c427b408b97e62fc43184087800e05a4268407f800e05a2039c2c900e3001c52e405d800a416c1e2405b90ca03bc51e405785ae26a2029c2c905a227ba023c92505962342021c007059e27bc8788a4480831e9c3764037896213ca019d201006647fc8a28952806724e48ff89968063023c6cf8856805f005408d85c300fa02a406a8fa100a500a62fd8c4e8047001c187402182fa16aa00fc07100ee0f7200ec26902d20cb2006c00705f900260ef8bbf0dee13148cc40078012001c406400980120014006801f2076007200fc009000a003400e8009051a417c004801f00422f2c00686030332198c2a28541045208641ed81071f0e180c2f991d706262e64319856902c90086004828d20be047400440179276005c5c2401f9f06002200ec007127600cc00bc2d915c100360018009800e003400483db002d0026006800700423f84004401b9dda150c1bc837f1dcd00660678f768013001c00680171eda003400480071eea005e6778b84801300340038cef0066001c0068009004646ec02040098bfe00740038f81090e3e44004849904f2005c00c83b1096a006c0188b448037316c67c82111705006631084cf0c6d005e2ff8f811f22121c0038279165e2cec5008ca1115900360069059002e001c0144017800e007c00c801d001a160400b832b049a0c940c78309003606cc6cc804720f613c42c68dd10a7e0e1200fc00d20b2274a006c017001a128c00f800713a5007e7ca800d8032001c00b800d1ea600bc5008b2f16122a84176834a801b0064003860713a600640038607002e007c006402f802e006400e802f00b60172017c0070032005c0488f3b0c0e0036089827909323e34597800d0a6d007e3fd802e8033001c00b8f751709005e003801720b200644e9401b845e093200cc0170ace007200bc007003e12dc00b801b000e10945a48019095e00dc2fa860b0e261b2c59790f3161100de1ac8b45162e240c57a403195fe43cc5914017802e46ec0038fe113a5005e00391bb13a61fec8dd86030426305c0a08017006d00a67ca89d28037006c003801f9f2a0f6c4e9401b800e007400d801f0b0613740468029096e010c02b848f0292180c1098553182e14a4018401f89ba02342c181ab17d601fc1338b9f02e20794079813e8037001c00d801f13a5015e4f58b4e80873b045b8401f800e006c8dd804316de2d3459589fd1152007c21980ef00ae2a72021c00700832dcc4568b5114022b84597841719fd006e3fd801b006e180c1098c170282133c78c82e0806f001c5c28b73071a2d442fa80868037001c2ff8f911f020024243832b0932006a00ec00700823efc00e8041000e33ba00ec01d012e001c020801d006e3c3c4a7827922663e32020c01d07b600ca01bc4d30952031a00ec073006e001c00e8cee805f010c1ca401d808200bc00e40418082007401b80070116180c7f083ef03ce2f7411e8b508117235416c82d71399010600e8037000e01047df40878c161c4c36c8b51115a2a848f28b60803b00740038b82808718842f884cd018500be276855b0086084c01e85b0803b007401782d7000e280200ec01d000e2dc4017801d000e105c10e859b0ac207d47f289ff132e47fc17c8c590f4500be0178073800e2dca017c007127600bc01b805d800e3efa01bc01d0067001c5c2402f800e2804017801d1fca105c0038213129e09e46f18091041e12fc15d8363048a474414182ff170a26645508b2f03a2307c1a58b810b0e2eb4584402f803a001c5a8899905f22e1413c823c80472b744fe402195c23f1c500401f892a396200ec0071f0217fc4a78f91001218f47b68f75090e0ab413c801f029600745918b4516de0764496899108663dec1f18be1098a00ca00ec0090039007e7c085ff000e09e47b6894f1f2200247ba8487003a2c8c4fa88a301822d1200ec7e71705006e0cd827916e63d745c1400d915a0034500400f8bc20cea006c0ef165d00262f585ed13c5001e003801b0019001e007801d0fba003c7c3801d051a006c2f9800900423e0c5e580f50206041c3318027026e0fa40018007067e007c0ea81eb0bd2008a00fce2d171e0e9c8204007800e006c007801d0042002401b80031f0e3e0c08380f502062f2c013813707d2198c0ea81eb005e3e1c7c181070cc6075430185f30c3e15a400f403780063e1c7c1810701ea) (ReplayFast.packedGroup 6 0xd4243804b0b8a17bc2f8862b0b962d242408047006a01a42e284870be217bc5a485cb09020124875804b001e156c4994069972601a401a804b0c56043c2d58baf06ee14fc5d54069806a121c0978007001618b42f785f10c5617cc28980971692031c864815d076e0c941598068806b2e8401a800b0bde17c40378c9f08ee143c257408b8bde17c423b84ae80df012c02ac62b008f1d940874035806a011c029c5f106b2323a01ac035191e011e1ba8c92806b324c0258379006a107c64d403586f2326c1bc803507a2002c2f8809f0c5a17cc0238cc71e5a452c67a4047878617bc2f884af08d20ecc2588c9707da0cbc03786bd2002015201ac00b009618b42e285cb19e60ff420f83c30902024200ec00f0bde17c42f98087105e24cc0298bee80172e8401a85c50b96002c234847f1a1a0fec651801d094a3f9c08b8325065606cc0d280d7024202f413e8c0318ba2f8c63a8189232a3f04337401d991e002c68685ef0be217cc1988f45012a021c00b400b974200d4025801d008e33f40058ce10bde17c42578375083e0d64667400b800e17bc2f88d6f095e060c6679087083e3e54005915e808f00745d0803506f633846b78381199d00765d0803501160074023837b1821011e6b78381181900760458ba1006a012c2f785f1003a306c02384af06ea107c1ac8c0c811700d4025801d08d611bc64f80478bde17c4257840f0bde17c42f9841f1f2a02ac0b08ff4803b011c31685ef0be217cc2e5800700860cac00e84af04ea19ec09640479f2a17bc2f98042806b012c01a855b021d00d6025862b0b56043c01a853f1a1900d60258047001e18ac2d585ef0be6162c01a8087127100d62f785f1020a247401a893c808f17bc2f9804680c317bc2f882e308d22d22025c061043a044402585f119362e8462e909f0116191c33f837f06f2323c6498ca7218e14fc62582730405022e1bf8c8f0be20de46498331130209443ba40618bde012c030808b016a158467b40b58bde15845fd408b8bde022a030c5ef00c2022e2b08bb680c317bc02580610ac233dc05a808a814302844ce4061809617bc2b080608227003c4a041118096329c64d8ba10a8a0de464940d781ae1d0a045cc570bde18ac2f982670189012e0258ba080d309f45cd404b8bde012c04581110ac202540348c9e82232edc680804900d1022e04580af865603ca045c5ef0be2035c1838517085a12bc1fd8d0c80d30dec64940678be243ac4c9404987f618b431581110cb648c4234804905c6022a025c0af191e2e842f883590be6012c033824f001e0ecc1e880691791012e0258790815f02bc2f981f90b9217142f780070a061c1c30985610a9d02be2f785f10be602bc1958325031e035c0898007181e046c115827d20c20fec05e411b822617242e285ef046e04641fd845682333e543914113868a18b431583ff0226045c8de8612822f17bc2f885f3015d044e0898f950855044e2f785f10be6274c7fa8353015504461c08cd2816b260405a410b80663152082c5f3010d00762f7801c81e717bc2f980da81c317bc2f9895e818b021c01940b586fe334a056c4d502b901167a2804480b3169402c40778b8640d2038c495092d01ae2f88f5101c235e411f404f8b92155a020c06b009d005e4a1800f80e2000c00b82d1059a01040078aea808301c4020821d000e01ce36981ca801f01040038071042a02ec05380ad0bf6087418785f300e6005c627842d001e068415282a7045200bc19a867100ed003e03885db00e6001c02085fb189e02ec053842d0212085405b830f03323dd42a280f30c5e02d4062810522b6003c7c440b580e2010400b821d000e02d465a821b06b201da079c00700e201042fd85db189e09fc10e81c90be6489c552810504c2098c151830d01e60eea082c0bb000e010403885fb189e3dcc24381990a8a01cc08480a7085a0c3c00b82cd018a067c8ad80eb02461b9c0b283450d822b0a062c041002e0874114856500ef0dc4158855880e3005c16880711412040c0388073140e005c03882d11412279c66b84ad020a2802020c04100e608742b0810300e601dc00b82cd15d201dc00b82cd158601dc0148017059a2b6c03b8017059a03145704105818a27ea049c0a5167a024c6e0407780ee01c40018073140e01c40018cd7095a27ec0818071140203144f340b583e22f4203bc04100e608742b04041802e01041598e1080832f1403b8017000e0c3c0204077a46e08746ab86611ced01ce039800300ed027689282a880ef3db400b82d1058501ce00b807105a23db4504407185ae01ca00bc017000e01c400180cf013a128c2568109148e28fc245809a80e3087400389b1010e01ca00bc007002e01dc7b68a5a802f087403880b5043a005a05ac003010d01de10e800700ee000c0438073135e040c05a4077843a041400bc01700ee01c205ac0b513f504265438f90820b17ec7c88007149e001c0828a3e816b001c4d380c5135901ce03982c9000e3dd40818a53147e02d45234105818a294a081c4ab19ad04060d5887481db170c07640f9820224ac0038a4901f20b244f940f9820224ac00180f88203040431e8b6a820300144f98007217503e61668ad480b315b41ec40578bba11043b6405380b22362023c05700a6011a02bc00700ae238a057c9d3069e)) (q (ReplayFast.packedGroup 6 0xe3c0658011011240fc02a8f57093a031201cc01b09b2409c018c38f02aa0d14008808901963d5c01f8010803700e41c78f5300da0aa401a80eb020e18bc022861b00ee00c400d40779ea60e3c0068267246e054200dc0110bd20ec424f801b069a0ef4730903f00ee0e24050805524361a4200dc01b044202ba03bce610ab60312036c38f00da3d4c03b838f0109028e17d806880ef0e3c1a28011207e0154726863b000e0a5c3b84051871e036a01fc0a3009d00e621c803f008a1284642803500723e6201fc0770906128477b8f0300a20dec199835d007e365203bceff071e025403b838f00220d347778331094210e47cc4077894202fc1c7801100ee3bbc068c34d012901de7a98f0318de1174726835d007e36541bd8ef70252034471e84b31e0a101c0c8807681a306340a1406181f60182067c1df009d0326001804e817f10e46468de4816b123c37840ad812e105404140a383be014a033c48b102d011e022804680cb06140af406180ce019403087bb0159027e04184e3010d01fe25884fc80ef12c427c405f84ea03e202dc25501f101660c580f880af0e8c07c4045899a03e201ec4cb01f100ce31080f8805f001c04d40278542077c0084021850e0a1403f401b815e077c05a40178012003200ac01701b5004e007809e80133e547f08567007a000400180110b02005406b8359027a004c26f80210b5616bc00d8587095e162c29e844100aa1bf400440218002005406b80110b02009c02a85250042473405f916d0b0e08ec06885350d8e40d2010c3250b4a159c0138015000216041ac803d01ae04f400984df1ede3ddc8b48653019200bc010918c805f0724359818b0ba6111c02b4027802a00042c083590ace00f406b813d0026421c79e8514802b159c0178001000616040228027002a29dc3248c35234e16aa017c0010766159c01e8003002200bc1a780a300be016c17d80e900aa0414019403d8006160401e8076805f160409e8013005e0f4c2d585af0a7e0592017c581027a004c26785670006098c81a8369005e16ac2d783d900b2464a017c58104c6108c20d83250e860caa00dc5ab0b5e14fc5714001800e3e540ad80f90b020c942b3810b0b5616bc1408dd10a7e164400d8013207a00bc7ea86b10001006e6e8800301da043c067801b08b20392085c56702b63f840858324821f10e42508fac821703e43828fa11b7e109c33981451faa3ebc000c5c30001041604a84d9010100460088b84802f004400b40f5802203d207dc011230d0226008808880630044018408580220212079c01103d5038600881cc81af00448af40cf802209a2065c011233d031e00890f8817b00447be40b58022260a057c01113b502b6008882e8157004445940a38022279204fc0111285025e0088b8a812b0044588408b80222aaa043c01116b5020e0088b7c8103004459c407f8022286a037c011150501a600888b680cf0044487406580222312030c01111b1017e008891c80b7004444b405580222e22029c011133d013e0088a08809710ec07c403d8b8600f48284011800e0042024c71d01f1011e12480f8808715cc07c4035894219a200bc005002d002600480fa80670024438402180122f5a00ec009039d004e00486308023033c008816920e5004600181691401002e007917e80130044004800b0be218ac00985ab003a323c01f8577006633941bb8cf6803b004c0088487001618b41be81170656411408f806117d9004e00980350096004c1fd800b0022121c004862b065606ac7ca8119023e00742ad85a88027004424385c50bde17c42e580210026045c655832a8043002c06a80090b92171401082290652153a010ca79001617c41ac803f01aa0044004862b04ce0084033907d0066329a010c00b18ae020401940138bde17cc669803300263e542ad85028027004400585ef0be217cc03080c718ee2fa2008cc9f194e0044004800b0c5600cc2d5802101aa156c00940338012010a008c0110116194402940118022002c05781251a010046008800b01aa05f402380138016170c03e8a13002618ac13385ef0be6001c00780870a06032c47489390066028c02f40478016004400485c90b8a08b42ad855707f6046407940118016327c0238469024600445f14047801618b42f785f10ade12ba021c00b0b8a17bc2b0822d009d00260238f95019e002c2f985ef008e3e54281806500c617c47fa8117000e18b42e285cb009201540d680090246148428d83eb191e15dc53c848102e2010c03f848b04fe14e2004c04700aa06b47ca81170c5a1a3c004851d14f2323a004c00b00b6011c02a81ad0c5a05bc34785ef0be617c47ca8ff50092140c03289d3022e001c2e4840b0a1e0fac0ca8c8f017a0d641ad827f08ea020c3328a1b01c2295400489ae80b7011c91780558be217cc2f780471f2a001c02a877900b617bc2f991b680ab17c42f98055013e29645f14055808e014e7ca804b822e323a024c5f10c5602b45f3811508f5011e2f78047001617cc092832b01b5011e003800b0b8a17bc2f885f30b96011c0328c9f1692031c1928c0f07d611fa023c00f001617bc2f8862b0be6170c1fc808704ce24cc0854035801617c4919400b8016011c01a806906f60e041c1804b00a6107c66d400b808e00d4243800b00960154289812e808f) (ReplayFast.packedGroup 5 0x422c1a2801b003a022400f8011207e004c02a401f802e285400ec01b009e0074176808a803b004400d804f0bda032c000801d012a03841a68c891eae01e481f81d517fe015200ec0330ce6005a009c0cd003d003600880010036013c04a8053015a01a40ef807b069a3242000c007001a004c2ad857f0b52164c00b8c0f1e223664008855100aa14942c8800901ea00c400d800101123f94065801d009e077c7f08021054203ac7a680c1100611c481e81270086018c047802301c610dc1a2844e8027005c006801b000202247f2800900260154843838900ae008c04f804c8027005c000801b018a0044044910a801b004c2a8801b002e00040448011006202541a680cf001900c600b800100a5007e26c80090096015c0488057003d008e00b8009010d007e0258046803702cc00bc0150192008c00b8a9b00de007c14c80850196006a011c0151f2a008c0414027804e014a011c01105da18740388080803f3f8400a401d81961a5a00dc071002100660078023000e45fc09d40179f2a0052006c055018e02c2004c38f001a128400e801b1ea6005c1c784390012007c01880f700723ccc01a84250c5e0c941958c1318ee48dc0c7801910262b8c1b3873e8073005c018834501d60e3c001804f1ea6075400885330dee131c04284bc80630e3c001804f1ea6005c0ea801105520d1406580a31ead007e00184a1002e10e41b4801f01de0aa200fc01700060da40fc838f003600242b0880b038e07140e090a50bae1dca00ec38f1f2a003200dc017003600140bd81070139006e1c7801703aa004421c80890942442c02a861f0c0201aa00bce9500a2005c2078d07071e006c00b80e1081e136400e8583003e3d4c74a804f002205546428f3b01060d14036841700aa039c055401d9d2a014400d8017081e0e3c683803101c1006e74a8051002e103c6838f531d2a01841c78009007d005e1c7801b002e000c00e8f53020e03cc1548345008900760bd8d8d0849005e00d838f0022001c21c80171ea600e405e806502aa0d141e183cf207e061402a80750a4e3cec13786010039019601c80170036001c0aa83c300c900e600b8f53071e006c0088155068a0f0c1e780390012022481f908700a900e67ca8155068a1364642838f0022300479d80770061005e00d838f0072109400b8051142a01861c7801700220344044801101963d5c030821d0189018681f80550aa20182022c38f002240fc02a8c8505520114046908680733e54028401b80361364813838f02aa0d147a98c85002200e42c180991e7601de0368055010a40fa036c5830132090c2978265079209ba01fc155068a))) (q (q (ReplayFast.packedGroup 4 0x4c006800f0212000c00580170dd20acc01281251a92048405c819f034214442f08291113a004400a805920de060c73d83750a01004e000800d000a003c084800b002e004c0128001000a005c00781090026000c05c914d113a11ac48984951241004e47188e509122382006c00501fe456c00684871b550036002800f11d6005c005800f01fe003406e8b3d0bc2052c14c86e9056600940928d49003e058c0b58013006e0054740401f805603c46da400d801a376a00ec00500e5006e001830e802f00a40004015800a249c00284e31269004e02d805f0806453409340118f2a049a004c005001203540084009800a170c004915b01fe0174330809302d9002600280090023198401d807c801300047ba800101a602a405280050012346403f803d01850026000801101a6042400280070006147c0048b29001e026c24589208013001c001830f000a0022008c0d3014a048c0d08123000e00142e18003061e1a0c0058907001e20c2005c003000e0014005400d8566003c003800511d500260058276800300547ca80170012021c0458017001a00040418097082e02d40998135020201a2006c0070036005c00e8089001a004c02a804f0042007c1a2903f0021007e00b80cb0bda0f8c263804901d6009a006c01f003a003200fc0170096) (ReplayFast.packedGroup 3 0x46000819b000a003c1a180170212000c004812701d603fc009892116520a2c033400d801600346048011002a00440cd801e8023000400880050016000c084800d1bfa00846e68df9001e241447588f7124e247c15a8489086638540928d2b005a008c06f847280470bac27384e506420c04355826b0982477c020402180020044006800b1bf2001400781090006048404d80fd124d00460078005002e24d2006c00d000a002c0cd80110566318c00a801f890e002409740158002066c00b8005001e04240018009024e03ac07f801312422ca4145881680270014482819d1061004600788ea801b001400788eb0002)) (q (ReplayFast.packedGroup 2 0x121c230400582060002001c00700023dd400d80010006002c00b800502120034009802f001200640088121033e1b4c05380bb07763db42168d61002a3aa42b283590c4a32d200ac37506fe3b6c2a28ed2802300440058e428027003400880030016005c243801d014e02dc00981b91c85004e07f810d22b5) (q (ReplayFast.packedGroup 1 0x17ec00190b701b10016000863d1eda044c000863d000a003c004800b000e247a005c001001e18f401489348013000431e800f1275001e000841719ae) (ReplayFast.packedGroup 0 0x1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28892 : (runProg 6 (evenMask 217) (s28892,get4 s28892 0) p28892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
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
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h36 h46 h52 h54 h63 h64 h75 h76 h88 h93 h94 h100 h114 h115 h127 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s28892 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,(R (R (R Z5407 u63 63) u114 114) u127 127),Z938,Z938⟩,⟨(R u71 Z2016 71),(R Z6188 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u115 Z3058 115) 121),(R Z7222 u75 75),(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨Z270,Z4981,Z270,Z270⟩,⟨(R u71 Z1175 71),(R Z5544 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u75 75),Z6480,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3500,Z7602,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z479 76),(R Z5121 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1554,Z5736,Z1554,Z1554⟩,⟨Z2459,(R Z6694 u52 52),Z2459,Z2459⟩,⟨Z3824,Z7836,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5246 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1833 36),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2813 126),Z6860,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4907 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,Z5433,Z973,Z973⟩,⟨Z2071,(R Z6232 u75 75),Z2071,Z2071⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7268 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5035 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1313,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z1313,Z1313⟩,⟨(R u76 Z2272 76),(R (R Z6520 u24 24) u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3589,Z7662,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z585 76),Z5158,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5767 u63 63) u127 127),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R Z2506 u128 128),Z6740,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3873⟩,⟨⟨(R Z780 u12 12),(R Z5313 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1903,(R (R Z5986 u24 24) u88 88),Z1903,Z1903⟩,⟨Z2905,(R (R Z6890 u24 24) u88 88),Z2905,Z2905⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4933,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z5474,Z1049,Z1049⟩,⟨(R u121 Z2121 121),Z6316,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3335,Z7414,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),Z5064,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5615,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2342,(R Z6596 u52 52),Z2342,Z2342⟩,⟨Z3674,(R (R Z7722 u24 24) u88 88),Z3674,Z3674⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5191 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),Z5794,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2646 115),(R (R Z6795 u24 24) u88 88),(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z4128⟩,⟨⟨(R u65 Z840 65),(R Z5338 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6044,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R (R Z6988 u24 24) u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4462⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4956,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5511 u93 93),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2185,Z6414,Z2185,Z2185⟩,⟨Z3413,Z7541,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),Z5092,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2401,Z6642,Z2401,Z2401⟩,⟨Z3758,Z7793,Z3758,Z3758⟩⟩,⟨⟨Z679,(R (R Z5221 u63 63) u127 127),Z679,Z679⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5827 u63 63) u114 114) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),(R (R Z6830 u24 24) u88 88),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z883,Z5375,Z883,Z883⟩,⟨Z1976,Z6124,Z1976,Z1976⟩,⟨(R u121 Z2963 121),(R (R Z7107 u24 24) u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4688 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u51 51),(R (R Z5417 u63 63) u127 127),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2022 71),(R Z6199 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u28 Z3081 28),(R Z7232 u75 75),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z291,Z4987,Z291,Z291⟩,⟨(R u57 Z1248 57),(R (R Z5553 u93 93) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z6492,Z2243,Z2243⟩,⟨Z3509,Z7608,Z3509,Z3509⟩⟩,⟨⟨Z483,Z5141,Z483,Z483⟩,⟨Z1584,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1584,Z1584⟩,⟨(R (R Z2475 u46 46) u64 64),Z6700,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3830⟩,⟨⟨(R u7 Z723 7),Z5275,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R (R Z5871 u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R Z2850 u51 51) u63 63),Z6865,(R (R Z2850 u51 51) u63 63),(R (R Z2850 u51 51) u63 63)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4912,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z5441,Z999,Z999⟩,⟨(R Z2079 u100 100),(R (R Z6252 u24 24) u88 88),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z3198 126),(R Z7287 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5044 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1339 u94 94),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2281 76),(R (R (R Z6528 u24 24) u52 52) u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3614,(R (R Z7697 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z5168,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z5773 u63 63) u127 127),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z6752 u75 75),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3877⟩,⟨⟨(R u76 Z795 76),Z5318,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1914,Z6000,Z1914,Z1914⟩,⟨(R (R Z2926 u88 88) u128 128),Z6924,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4939,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u93 93),(R (R Z5487 u63 63) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2128 121),Z6350,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z7453,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),Z5073,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1396 28),Z5621,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2347,Z6611,Z2347,Z2347⟩,⟨Z3707,(R (R (R Z7730 u24 24) u52 52) u88 88),Z3707,Z3707⟩⟩,⟨⟨(R Z651 u93 93),Z5199,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1720,Z5800,Z1720,Z1720⟩,⟨(R u115 Z2658 115),Z6809,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4150⟩,⟨⟨(R u65 Z849 65),Z5343,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R (R Z6058 u24 24) u88 88),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7032 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4966 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5517 u93 93),Z1129,Z1129⟩,⟨Z2189,Z6424,Z2189,Z2189⟩,⟨Z3427,(R (R Z7567 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),Z5100,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1472,(R (R Z5651 u63 63) u127 127),Z1472,Z1472⟩,⟨(R Z2425 u63 63),Z6652,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3762,(R Z7801 u52 52),Z3762,Z3762⟩⟩,⟨⟨Z691,(R (R Z5229 u93 93) u114 114),Z691,Z691⟩,⟨(R u115 Z1803 115),(R (R Z5836 u63 63) u127 127),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R Z2744 u54 54),(R (R Z6834 u24 24) u88 88),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4248⟩,⟨⟨Z895,Z5383,Z895,Z895⟩,⟨(R u7 Z1986 7),Z6138,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7145,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4720 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z950 115),(R Z5422 u93 93),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u36 Z2041 36),(R Z6206 u75 75),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R (R (R Z7246 u24 24) u52 52) u75 75) u88 88),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z295,(R (R Z5011 u63 63) u127 127),Z295,Z295⟩,⟨(R u121 Z1271 121),(R (R Z5560 u93 93) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R (R Z6504 u24 24) u88 88),Z2248,Z2248⟩,⟨Z3534,Z7615,Z3534,Z3534⟩⟩,⟨⟨Z491,(R (R Z5147 u63 63) u127 127),Z491,Z491⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5752 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2487,(R Z6714 u75 75),Z2487,Z2487⟩,Z3858⟩,⟨⟨(R u71 Z740 71),(R Z5292 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1888,(R (R Z5910 u24 24) u88 88),Z1888,Z1888⟩,⟨(R u115 Z2857 115),Z6874,(R u115 Z2857 115),(R u115 Z2857 115)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4920 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5462,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2083,Z6276,Z2083,Z2083⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7299,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5053 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1347 28),(R Z5602 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2295,Z6576,Z2295,Z2295⟩,⟨Z3645,(R (R Z7705 u24 24) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5175,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u65 Z1689 65),Z5784,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6758 u75 75),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z4050⟩,⟨⟨Z800,(R (R Z5326 u63 63) u127 127),Z800,Z800⟩,⟨Z1923,Z6014,Z1923,Z1923⟩,⟨(R u57 Z2933 57),Z6951,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5497 u114 114),Z1082,Z1082⟩,⟨(R Z2157 u46 46),Z6370,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3372,(R (R Z7490 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),Z5079,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1403 28),Z5625,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2384 126),Z6620,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3713,(R Z7774 u52 52),Z3713,Z3713⟩⟩,⟨⟨Z655,Z5204,Z655,Z655⟩,⟨(R u36 Z1728 36),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u115 Z2662 115),Z6813,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z4162⟩,⟨⟨(R u65 Z856 65),Z5349,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,Z6076,Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z7059,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4971 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5532 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z6440,Z2210,Z2210⟩,⟨Z3456,(R (R Z7583 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R Z461 u12 12),(R Z5108 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 Z1510 62),Z5715,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2438,Z6672,Z2438,Z2438⟩,⟨Z3778,(R Z7813 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R Z702 u94 94),Z5236,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1819 36),(R Z5841 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2767,(R (R Z6838 u24 24) u88 88),Z2767,Z2767⟩,Z4264⟩,⟨⟨Z907,(R (R Z5389 u63 63) u127 127),Z907,Z907⟩,⟨(R u7 Z1993 7),(R Z6162 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7164,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4732 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u115 Z961 115),(R Z5427 u93 93),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z2058,(R Z6216 u75 75),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7263 u52 52) u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5020 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1288,(R Z5570 u93 93),Z1288,Z1288⟩,⟨(R u36 Z2256 36),(R (R Z6512 u24 24) u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3570,(R (R Z7637 u24 24) u88 88),Z3570,Z3570⟩⟩,⟨⟨(R Z517 u12 12),Z5153,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1607 28),Z5757,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2501 u128 128),Z6725,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3862⟩,⟨⟨(R Z754 u75 75),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1898,Z5974,Z1898,Z1898⟩,⟨(R Z2875 u127 127),Z6878,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4924,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5466,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u121 Z2112 121),Z6300,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,Z7372,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),Z5057,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,Z5610,Z1378,Z1378⟩,⟨(R Z2318 u46 46),Z6587,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3658,(R (R Z7713 u24 24) u88 88),Z3658,Z3658⟩⟩,⟨⟨Z621,(R Z5181 u114 114),Z621,Z621⟩,⟨(R u65 Z1698 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 Z2642 115),Z6766,(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z4116⟩,⟨⟨Z808,(R Z5333 u93 93),Z808,Z808⟩,⟨Z1931,(R Z6024 u52 52),Z1931,Z1931⟩,⟨(R u57 Z2942 57),Z6966,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4442⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4951 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5506,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2173,(R Z6395 u52 52),Z2173,Z2173⟩,⟨Z3384,(R (R Z7516 u24 24) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R Z386 u88 88),Z5086,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u28 Z1412 28),Z5636,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 Z2391 126),Z6632,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3735,Z7788,Z3735,Z3735⟩⟩,⟨⟨Z663,Z5209,Z663,Z663⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5815 u63 63) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u115 Z2697 115),Z6817,(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z4178⟩,⟨⟨Z875,Z5364,Z875,Z875⟩,⟨Z1972,(R Z6094 u52 52),Z1972,Z1972⟩,⟨(R u121 Z2959 121),(R (R Z7084 u24 24) u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4564⟩⟩,⟨⟨⟨Z247,(R Z4976 u93 93),Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5538 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2223,Z6460,Z2223,Z2223⟩,⟨Z3472,(R (R Z7587 u24 24) u88 88),Z3472,Z3472⟩⟩,⟨⟨Z472,Z5116,Z472,Z472⟩,⟨(R u62 Z1518 62),(R (R Z5724 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2451 u127 127),(R Z6684 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3801,Z7827,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z707 7),Z5240,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1825 36),Z5850,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2800 126),Z6856,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4300⟩,⟨⟨(R Z914 u114 114),Z5401,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u71 Z2007 71),(R Z6178 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),(R Z7193 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4670 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u51 51),(R (R Z5414 u63 63) u127 127),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u71 Z2018 71),(R (R (R Z6190 u24 24) u75 75) u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z7223 u75 75),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨Z288,Z4982,Z288,Z288⟩,⟨Z1235,(R Z5549 u93 93),Z1235,Z1235⟩,⟨(R Z2240 u75 75),Z6484,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3501,(R Z7603 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z480 76),Z5125,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1574,(R (R Z5737 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2461,(R Z6695 u52 52),Z2461,Z2461⟩,⟨Z3827,(R Z7844 u52 52),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z719 7),Z5266,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1836 36),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2818 126),(R Z6861 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z978 28),Z5434,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2072,Z6236,Z2072,Z2072⟩,⟨(R u62 Z3183 62),(R Z7273 u75 75),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5036 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1322,(R Z5582 u93 93),Z1322,Z1322⟩,⟨Z2274,(R (R Z6522 u24 24) u88 88),Z2274,Z2274⟩,⟨Z3596,Z7663,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z587 76),Z5162,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5768 u114 114),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,Z3874⟩,⟨⟨(R u76 Z785 76),Z5314,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1905,(R (R Z5988 u24 24) u88 88),Z1905,Z1905⟩,⟨Z2907,Z6892,Z2907,Z2907⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4935,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,(R Z5475 u114 114),Z1056,Z1056⟩,⟨(R u121 Z2123 121),Z6340,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,(R (R Z7435 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z336 7),Z5066,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5616 u63 63) u127 127),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2344,Z6600,Z2344,Z2344⟩,⟨Z3675,(R (R Z7723 u24 24) u88 88),Z3675,Z3675⟩⟩,⟨⟨Z647,(R (R Z5192 u63 63) u127 127),Z647,Z647⟩,⟨Z1706,(R (R Z5795 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u115 Z2647 115),Z6798,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z4130⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,Z6047,Z1951,Z1951⟩,⟨(R u57 Z2948 57),Z7006,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4464⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4957,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5512 u93 93),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2186,Z6415,Z2186,Z2186⟩,⟨Z3422,Z7558,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),Z5093,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5648,Z1461,Z1461⟩,⟨Z2402,Z6644,Z2402,Z2402⟩,⟨Z3759,Z7798,Z3759,Z3759⟩⟩,⟨⟨Z680,(R Z5222 u93 93),Z680,Z680⟩,⟨Z1765,Z5832,Z1765,Z1765⟩,⟨Z2735,(R (R Z6831 u24 24) u88 88),Z2735,Z2735⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z885,(R Z5376 u114 114),Z885,Z885⟩,⟨Z1977,(R (R Z6126 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u121 Z2964 121),(R (R Z7122 u24 24) u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4588 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z945,(R Z5418 u93 93),Z945,Z945⟩,⟨(R u71 Z2023 71),(R Z6200 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R (R Z7240 u24 24) u75 75) u88 88),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z292,Z4989,Z292,Z292⟩,⟨(R u57 Z1251 57),(R Z5557 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u36 Z2244 36),(R (R Z6498 u24 24) u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3519,Z7609,Z3519,Z3519⟩⟩,⟨⟨Z484,(R Z5142 u114 114),Z484,Z484⟩,⟨Z1585,Z5748,Z1585,Z1585⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6704 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R u7 Z725 7),(R (R Z5276 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1873,(R (R Z5872 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u115 Z2852 115),Z6866,(R u115 Z2852 115),(R u115 Z2852 115)⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4914,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,(R (R Z5442 u63 63) u127 127),Z1000,Z1000⟩,⟨Z2080,Z6264,Z2080,Z2080⟩,⟨(R u126 Z3204 126),(R (R Z7288 u52 52) u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5045 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2284 76),(R (R Z6530 u24 24) u88 88),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3618,(R (R Z7700 u24 24) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R Z5171 u63 63) u127 127),(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R u76 (R Z595 u75 75) 76) u92 92)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5776 u114 114),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z6755 u75 75),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3878⟩,⟨⟨(R u76 Z796 76),Z5320,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1919,Z6002,Z1919,Z1919⟩,⟨(R (R Z2928 u88 88) u128 128),Z6932,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4941,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u93 93),(R Z5488 u114 114),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2138,(R (R Z6358 u24 24) u88 88),Z2138,Z2138⟩,⟨Z3353,Z7456,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),Z5075,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1398 28),Z5622,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2377 126),Z6612,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3708,Z7769,Z3708,Z3708⟩⟩,⟨⟨Z652,Z5200,Z652,Z652⟩,⟨(R u36 Z1723 36),(R (R Z5801 u63 63) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u115 Z2659 115),Z6810,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z4152⟩,⟨⟨(R u65 Z851 65),Z5345,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1959,(R (R Z6060 u24 24) u88 88),Z1959,Z1959⟩,⟨(R u121 Z2952 121),(R Z7040 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4968 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5518 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z6428,Z2196,Z2196⟩,⟨Z3428,Z7572,Z3428,Z3428⟩⟩,⟨⟨Z440,(R (R Z5101 u63 63) u127 127),Z440,Z440⟩,⟨(R u62 Z1504 62),(R (R Z5652 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2428,Z6656,Z2428,Z2428⟩,⟨Z3763,Z7808,Z3763,Z3763⟩⟩,⟨⟨Z693,(R Z5231 u93 93),Z693,Z693⟩,⟨(R u115 Z1805 115),(R (R Z5837 u63 63) u127 127),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2748,(R (R Z6835 u24 24) u88 88),Z2748,Z2748⟩,(R Z4260 u93 93)⟩,⟨⟨Z901,(R Z5384 u114 114),Z901,Z901⟩,⟨(R u7 Z1987 7),Z6148,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7147,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u115 Z952 115),(R Z5423 u93 93),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u36 Z2042 36),(R Z6208 u75 75),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7258 u75 75),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z296,Z5012,Z296,Z296⟩,⟨(R u121 Z1276 121),(R Z5564 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2250 36),(R (R Z6506 u24 24) u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3563,Z7624,Z3563,Z3563⟩⟩,⟨⟨(R Z514 u12 12),Z5148,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5753,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2489,Z6718,Z2489,Z2489⟩,Z3859⟩,⟨⟨(R u71 Z745 71),Z5296,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,(R Z5962 u75 75),Z1893,Z1893⟩,⟨(R u115 Z2858 115),Z6875,(R u115 Z2858 115),(R u115 Z2858 115)⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4921,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5463 u63 63) u127 127),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u57 Z2086 57),Z6284,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R (R Z7321 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),Z5054,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1349 28),Z5606,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2310,Z6580,Z2310,Z2310⟩,⟨Z3647,(R (R Z7707 u24 24) u88 88),Z3647,Z3647⟩⟩,⟨⟨Z599,Z5176,Z599,Z599⟩,⟨(R u65 Z1692 65),(R (R Z5785 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6759 u75 75),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z4086⟩,⟨⟨(R u76 Z801 76),(R Z5327 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R (R Z6960 u24 24) u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4428⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R (R Z5498 u63 63) u114 114) u127 127),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z2159 u46 46),Z6382,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3373,Z7493,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),Z5081,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1405 28),(R Z5626 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2386 126),(R Z6622 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3715,Z7777,Z3715,Z3715⟩⟩,⟨⟨Z657,Z5206,Z657,Z657⟩,⟨Z1729,Z5812,Z1729,Z1729⟩,⟨(R u115 Z2663 115),Z6814,(R u115 Z2663 115),(R u115 Z2663 115)⟩,(R Z4166 u114 114)⟩,⟨⟨Z859,Z5350,Z859,Z859⟩,⟨Z1965,Z6086,Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z7065,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4972 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5533 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z6448,Z2212,Z2212⟩,⟨Z3458,(R (R Z7584 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5109 u93 93) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 Z1513 62),(R (R Z5716 u63 63) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2448 u127 127),Z6674,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3780,Z7823,Z3780,Z3780⟩⟩,⟨⟨(R Z703 u94 94),Z5237,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1820 36),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2769,Z6848,Z2769,Z2769⟩,Z4272⟩,⟨⟨Z911,(R (R Z5396 u63 63) u127 127),Z911,Z911⟩,⟨(R u7 Z1995 7),(R Z6164 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7165 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4904,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R Z5429 u93 93),Z964,Z964⟩,⟨Z2059,(R Z6218 u75 75),Z2059,Z2059⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7265 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z5022,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1299 28),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u36 Z2259 36),(R (R Z6514 u24 24) u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3581,(R (R Z7639 u24 24) u88 88),Z3581,Z3581⟩⟩,⟨⟨(R Z518 u12 12),Z5154,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1609,Z5759,Z1609,Z1609⟩,⟨(R Z2503 u128 128),Z6726,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3863⟩,⟨⟨Z758,Z5308,Z758,Z758⟩,⟨Z1899,Z5978,Z1899,Z1899⟩,⟨Z2878,(R Z6879 u52 52),Z2878,Z2878⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4926,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5467 u114 114),Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z6304,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,Z7373,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z332 71),(R Z5059 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5611 u114 114),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2320 u46 46),Z6588,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3663,(R (R Z7714 u24 24) u88 88),Z3663,Z3663⟩⟩,⟨⟨Z623,(R (R (R Z5182 u63 63) u114 114) u127 127),Z623,Z623⟩,⟨(R u65 Z1700 65),(R Z5790 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u115 Z2643 115),Z6767,(R u115 Z2643 115),(R u115 Z2643 115)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z811,(R (R Z5334 u93 93) u114 114),Z811,Z811⟩,⟨Z1937,Z6032,Z1937,Z1937⟩,⟨(R u57 Z2943 57),Z6974,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4952 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5507 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2175,Z6404,Z2175,Z2175⟩,⟨Z3385,(R (R Z7518 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z387,(R (R Z5087 u63 63) u127 127),Z387,Z387⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5637 u63 63) u127 127),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u126 Z2393 126),Z6634,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3738,(R Z7789 u52 52),Z3738,Z3738⟩⟩,⟨⟨Z666,Z5213,Z666,Z666⟩,⟨(R Z1760 u100 100),(R (R Z5816 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2699 115),(R (R Z6818 u24 24) u88 88),(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z4182⟩,⟨⟨Z877,Z5371,Z877,Z877⟩,⟨Z1973,Z6108,Z1973,Z1973⟩,⟨(R u121 Z2960 121),Z7098,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4576⟩⟩,⟨⟨⟨Z267,(R Z4977 u93 93),Z267,Z267⟩,⟨(R u71 Z1171 71),(R Z5539 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2236,Z6468,Z2236,Z2236⟩,⟨Z3489,Z7597,Z3489,Z3489⟩⟩,⟨⟨Z476,Z5117,Z476,Z476⟩,⟨(R u62 Z1519 62),Z5730,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2452 u127 127),Z6688,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3803,(R Z7828 u52 52),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z710 7),(R Z5241 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1827 36),(R (R Z5851 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2806 126),Z6857,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4302⟩,⟨⟨(R Z915 u114 114),(R (R Z5402 u63 63) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2010 71),(R Z6182 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7207 u75 75),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩,(R (R Z4646 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4672 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u51 51),Z5415,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u71 Z2019 71),(R (R (R Z6192 u24 24) u75 75) u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),(R Z7224 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z289,Z4984,Z289,Z289⟩,⟨(R u57 Z1239 57),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u75 75),(R Z6486 u52 52),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3503,Z7605,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5126 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1577 u63 63),(R Z5740 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2463,(R Z6696 u52 52),Z2463,Z2463⟩,⟨Z3828,(R Z7846 u52 52),Z3828,Z3828⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5267 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R (R Z5862 u63 63) u114 114) u127 127),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2821 u114 114),Z6862,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z984 28),Z5436,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2077 u100 100),Z6244,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z7275 u75 75),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z5040,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5583 u63 63) u93 93) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u76 Z2275 76),(R (R Z6524 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3608,Z7679,Z3608,Z3608⟩⟩,⟨⟨(R u76 Z590 76),Z5163,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z5770,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6743,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3875⟩,⟨⟨(R u76 Z790 76),Z5316,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1908,Z5993,Z1908,Z1908⟩,⟨Z2910,Z6918,Z2910,Z2910⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4937,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),Z5479,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2125 121),(R Z6342 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,(R (R Z7438 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z338 7),Z5071,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1393 u75 75),Z5618,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2345,Z6604,Z2345,Z2345⟩,⟨Z3677,(R (R Z7724 u24 24) u88 88),Z3677,Z3677⟩⟩,⟨⟨(R Z649 u93 93),Z5195,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,(R Z5796 u114 114),Z1712,Z1712⟩,⟨(R u115 Z2649 115),Z6806,(R u115 Z2649 115),(R u115 Z2649 115)⟩,(R Z4134 u93 93)⟩,⟨⟨(R u65 Z845 65),Z5341,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1952,Z6052,Z1952,Z1952⟩,⟨(R u121 Z2949 121),Z7011,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4964,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1127 u94 94),(R Z5514 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,⟨Z3424,(R Z7559 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z422 65),Z5095,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1469,(R (R Z5649 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2406,(R Z6646 u52 52),Z2406,Z2406⟩,⟨Z3760,Z7799,Z3760,Z3760⟩⟩,⟨⟨Z683,(R Z5225 u93 93),Z683,Z683⟩,⟨(R Z1791 u51 51),(R (R Z5834 u63 63) u127 127),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R Z2740 u54 54),(R (R Z6832 u24 24) u88 88),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4192⟩,⟨⟨Z891,Z5380,Z891,Z891⟩,⟨(R u7 Z1981 7),(R (R Z6128 u24 24) u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2965,(R (R Z7127 u24 24) u88 88),Z2965,Z2965⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u115 Z947 115),(R Z5420 u93 93),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z2024,(R Z6202 u75 75),Z2024,Z2024⟩,⟨Z3105,(R (R (R Z7242 u24 24) u75 75) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z293,(R (R Z4990 u63 63) u127 127),Z293,Z293⟩,⟨(R u121 Z1265 121),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,(R (R Z6500 u24 24) u88 88),Z2245,Z2245⟩,⟨Z3521,Z7613,Z3521,Z3521⟩⟩,⟨⟨Z485,Z5145,Z485,Z485⟩,⟨(R Z1600 u93 93),(R (R Z5749 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6708,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R u71 Z733 71),(R (R Z5284 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z5895,Z1879,Z1879⟩,⟨Z2854,(R Z6867 u52 52),Z2854,Z2854⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4915 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,Z5455,Z1006,Z1006⟩,⟨(R Z2081 u100 100),Z6268,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3205 126),Z7293,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z5598,Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R (R Z6532 u24 24) u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3620,(R (R Z7701 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u92 92),(R Z5172 u114 114),(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R u76 (R Z596 u75 75) 76) u92 92)⟩,⟨Z1659,(R Z5777 u114 114),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6756 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3879⟩,⟨⟨(R u76 Z797 76),(R Z5321 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1920,Z6008,Z1920,Z1920⟩,⟨(R (R Z2929 u88 88) u128 128),Z6937,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨Z87,Z4942,Z87,Z87⟩,⟨(R Z1075 u93 93),Z5492,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2145,(R (R Z6359 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3355,Z7457,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),Z5077,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1399 28),Z5623,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2380 126),Z6616,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3710,Z7771,Z3710,Z3710⟩⟩,⟨⟨Z653,Z5201,Z653,Z653⟩,⟨(R u36 Z1724 36),(R Z5804 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u115 Z2660 115),Z6811,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z4156⟩,⟨⟨(R u65 Z853 65),(R Z5346 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1960,Z6067,Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z7044 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4544⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4969 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5519 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6430,Z2198,Z2198⟩,⟨Z3441,(R (R Z7580 u24 24) u88 88),Z3441,Z3441⟩⟩,⟨⟨Z447,(R Z5102 u93 93),Z447,Z447⟩,⟨(R u62 Z1507 62),Z5710,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2432,Z6660,Z2432,Z2432⟩,⟨Z3775,Z7809,Z3775,Z3775⟩⟩,⟨⟨(R Z699 u94 94),(R Z5233 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u115 Z1808 115),(R Z5839 u114 114),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2761,(R (R Z6836 u24 24) u88 88),Z2761,Z2761⟩,Z4261⟩,⟨⟨Z902,Z5387,Z902,Z902⟩,⟨(R u7 Z1990 7),Z6150,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7149,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z956 115),(R Z5424 u93 93),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z2044,(R Z6212 u75 75),Z2044,Z2044⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7261 u75 75),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z297,Z5014,Z297,Z297⟩,⟨(R u121 Z1277 121),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2253 36),(R (R Z6508 u24 24) u88 88),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3564,Z7627,Z3564,Z3564⟩⟩,⟨⟨(R Z515 u12 12),Z5150,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5754,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2495,(R (R Z6720 u24 24) u88 88),Z2495,Z2495⟩,Z3860⟩,⟨⟨(R u71 Z746 71),(R (R Z5297 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1895,(R Z5964 u75 75),Z1895,Z1895⟩,⟨(R u115 Z2863 115),(R Z6876 u52 52),(R u115 Z2863 115),(R u115 Z2863 115)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4922,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1020 u92 92),Z5464,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2089 57),(R Z6286 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R (R Z7347 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5055 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1350 28),(R (R Z5607 u63 63) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2313,Z6584,Z2313,Z2313⟩,⟨Z3653,(R (R Z7708 u24 24) u88 88),Z3653,Z3653⟩⟩,⟨⟨Z609,(R (R Z5177 u63 63) u127 127),Z609,Z609⟩,⟨(R u65 Z1694 65),Z5786,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u54 54),(R Z6760 u75 75),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z4108⟩,⟨⟨(R u76 Z802 76),(R Z5330 u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1925,Z6020,Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z6962,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4432⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5504,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2161 u46 46),Z6386,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3375,Z7498,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z367 71),(R Z5082 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1407 28),(R (R Z5631 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2388 126),(R Z6623 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3716,Z7783,Z3716,Z3716⟩⟩,⟨⟨Z658,(R (R Z5207 u63 63) u127 127),Z658,Z658⟩,⟨Z1743,(R (R Z5813 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u115 Z2664 115),Z6815,(R u115 Z2664 115),(R u115 Z2664 115)⟩,(R Z4168 u114 114)⟩,⟨⟨Z864,(R (R Z5351 u63 63) u127 127),Z864,Z864⟩,⟨Z1968,Z6087,Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z7068,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4556⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4973 u93 93) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5534 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2217,(R (R Z6450 u24 24) u88 88),Z2217,Z2217⟩,⟨Z3469,(R (R Z7585 u24 24) u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z469 76),(R Z5113 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u62 Z1515 62),(R Z5719 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2449,Z6680,Z2449,Z2449⟩,⟨Z3782,Z7824,Z3782,Z3782⟩⟩,⟨⟨(R Z704 u94 94),Z5238,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1822 36),Z5848,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2770,Z6849,Z2770,Z2770⟩,Z4278⟩,⟨⟨(R Z912 u114 114),(R Z5397 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u7 Z1996 7),(R Z6172 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z7168 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4620 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4905,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R (R Z5430 u63 63) u93 93) u127 127),Z970,Z970⟩,⟨Z2064,(R Z6224 u75 75),Z2064,Z2064⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7266 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z5027,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1300 28),(R (R Z5574 u93 93) u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2269,(R (R Z6516 u24 24) u88 88),Z2269,Z2269⟩,⟨Z3582,Z7654,Z3582,Z3582⟩⟩,⟨⟨Z519,Z5155,Z519,Z519⟩,⟨(R u28 Z1612 28),(R (R Z5760 u63 63) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2504 u128 128),(R Z6731 u75 75),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3866⟩,⟨⟨Z774,Z5310,Z774,Z774⟩,⟨Z1900,Z5980,Z1900,Z1900⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6881 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4927,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z5471,Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R (R Z6306 u24 24) u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z7390 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z333 71),Z5060,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1389 u92 92),Z5613,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2323,Z6592,Z2323,Z2323⟩,⟨Z3665,(R (R Z7718 u24 24) u88 88),Z3665,Z3665⟩⟩,⟨⟨Z625,Z5188,Z625,Z625⟩,⟨(R u65 Z1701 65),Z5792,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u115 Z2644 115),(R (R Z6768 u24 24) u88 88),(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z4124⟩,⟨⟨(R u1 Z814 1),(R Z5336 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6036 u75 75),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2944 57),Z6977,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4456⟩⟩,⟨⟨⟨Z141,Z4953,Z141,Z141⟩,⟨Z1121,(R (R Z5508 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2180,(R (R Z6406 u24 24) u88 88),Z2180,Z2180⟩,⟨Z3386,(R (R Z7519 u24 24) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R Z5088 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5640 u114 114),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u126 Z2394 126),Z6636,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3754,Z7791,Z3754,Z3754⟩⟩,⟨⟨(R Z675 u46 46),(R Z5216 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5822 u63 63) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u115 Z2701 115),Z6821,(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z4184⟩,⟨⟨Z879,(R (R Z5372 u63 63) u127 127),Z879,Z879⟩,⟨Z1974,Z6112,Z1974,Z1974⟩,⟨(R u121 Z2961 121),Z7100,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4582⟩⟩,⟨⟨⟨Z268,(R (R (R Z4978 u63 63) u93 93) u127 127),Z268,Z268⟩,⟨(R u71 Z1172 71),(R Z5540 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u75 75),Z6472,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3495,Z7598,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z477 76),Z5118,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 Z1520 62),(R (R Z5731 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2453 u127 127),Z6690,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3805,(R Z7830 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z713 7),Z5243,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1829 36),(R (R Z5852 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2807 126),Z6858,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4306⟩,⟨⟨(R Z916 u114 114),(R Z5405 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u71 Z2012 71),(R Z6184 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3047 121),(R Z7218 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4648 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4686 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u51 51),(R (R Z5416 u63 63) u127 127),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u71 Z2021 71),(R Z6198 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R (R Z7225 u52 52) u75 75),Z3071,Z3071⟩⟩,⟨⟨Z290,(R Z4985 u114 114),Z290,Z290⟩,⟨(R u57 Z1242 57),(R Z5551 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z6488 u52 52),Z2242,Z2242⟩,⟨Z3505,Z7607,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z482 76),Z5138,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1579 u63 63),(R Z5741 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2472,Z6698,Z2472,Z2472⟩,⟨Z3829,(R Z7849 u52 52),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z722 7),Z5270,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5870 u63 63) u127 127),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2825,Z6864,Z2825,Z2825⟩,(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z993 u24 24) u52 52),(R Z5437 u114 114),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R Z2078 u100 100),Z6248,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3197 126),(R Z7278 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5041 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5584 u93 93),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u76 Z2278 76),(R (R (R Z6526 u24 24) u52 52) u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3610,(R Z7683 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R Z5164 u63 63) u127 127),(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R u76 (R Z593 u75 75) 76) u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5772,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z6748 u75 75),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3876⟩,⟨⟨(R u76 Z791 76),Z5317,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1909,Z5996,Z1909,Z1909⟩,⟨Z2916,Z6923,Z2916,Z2916⟩,(R (R Z4398 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4938 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R (R Z5480 u63 63) u127 127),Z1072,Z1072⟩,⟨(R u121 Z2126 121),Z6348,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R (R Z7440 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5072 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1395 28),(R Z5619 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2346,Z6610,Z2346,Z2346⟩,⟨Z3679,(R (R (R Z7728 u24 24) u52 52) u88 88),Z3679,Z3679⟩⟩,⟨⟨(R Z650 u93 93),Z5198,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u36 Z1715 36),Z5798,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u115 Z2655 115),(R (R Z6807 u24 24) u88 88),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z4148⟩,⟨⟨(R u65 Z847 65),Z5342,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,Z6056,Z1954,Z1954⟩,⟨(R u121 Z2950 121),Z7013,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4965 u63 63) u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5515 u93 93) u114 114),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2188,Z6418,Z2188,Z2188⟩,⟨Z3425,(R Z7562 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R Z5096 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,Z5650,Z1470,Z1470⟩,⟨Z2408,(R Z6648 u52 52),Z2408,Z2408⟩,⟨Z3761,Z7800,Z3761,Z3761⟩⟩,⟨⟨Z689,(R Z5228 u93 93),Z689,Z689⟩,⟨Z1802,Z5835,Z1802,Z1802⟩,⟨(R Z2741 u54 54),(R (R Z6833 u24 24) u88 88),(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R Z4200 u93 93)⟩,⟨⟨Z892,(R (R Z5381 u63 63) u127 127),Z892,Z892⟩,⟨(R u7 Z1984 7),Z6136,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7142,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,(R Z5421 u93 93),Z948,Z948⟩,⟨Z2030,(R Z6204 u75 75),Z2030,Z2030⟩,⟨(R Z3118 u128 128),(R (R (R Z7243 u24 24) u75 75) u88 88),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z294,Z5010,Z294,Z294⟩,⟨(R u121 Z1270 121),(R Z5559 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2247 36),(R (R Z6502 u24 24) u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3531,Z7614,Z3531,Z3531⟩⟩,⟨⟨Z486,Z5146,Z486,Z486⟩,⟨(R (R Z1601 u93 93) u127 127),Z5750,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2485,(R Z6712 u52 52),Z2485,Z2485⟩,Z3854⟩,⟨⟨(R u71 Z739 71),Z5290,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1885,Z5899,Z1885,Z1885⟩,⟨Z2855,Z6869,Z2855,Z2855⟩,Z4338⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4919,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1012,Z5460,Z1012,Z1012⟩,⟨(R Z2082 u100 100),Z6272,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z3207 126),Z7298,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z326 71),Z5052,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1346 28),Z5599,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2289 u100 100),Z6569,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3642,(R (R (R Z7703 u24 24) u52 52) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u92 92),Z5174,(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R u76 (R Z597 u75 75) 76) u92 92)⟩,⟨(R u1 Z1672 1),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z6757 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3881⟩,⟨⟨Z798,Z5325,Z798,Z798⟩,⟨Z1921,Z6010,Z1921,Z1921⟩,⟨(R (R Z2930 u88 88) u128 128),Z6938,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5493 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2151,(R (R Z6360 u24 24) u88 88),Z2151,Z2151⟩,⟨Z3357,Z7458,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),Z5078,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1401 28),(R (R Z5624 u63 63) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2382 126),Z6618,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3712,Z7772,Z3712,Z3712⟩⟩,⟨⟨Z654,(R Z5202 u114 114),Z654,Z654⟩,⟨(R u36 Z1726 36),(R Z5805 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u115 Z2661 115),Z6812,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z4158⟩,⟨⟨(R u65 Z854 65),Z5348,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1962,Z6068,Z1962,Z1962⟩,⟨(R u121 Z2954 121),Z7054,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4546⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4970 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6432,Z2207,Z2207⟩,⟨Z3443,(R (R Z7582 u24 24) u88 88),Z3443,Z3443⟩⟩,⟨⟨Z459,(R Z5104 u93 93),Z459,Z459⟩,⟨(R u62 Z1509 62),Z5714,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2434,Z6664,Z2434,Z2434⟩,⟨Z3776,(R Z7810 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1813 u100 100),(R Z5840 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2766,(R (R (R Z6837 u24 24) u52 52) u88 88),Z2766,Z2766⟩,Z4263⟩,⟨⟨Z904,Z5388,Z904,Z904⟩,⟨(R u7 Z1992 7),Z6154,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7153,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4730 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 Z958 115),(R (R Z5425 u93 93) u114 114),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u36 Z2047 36),(R Z6214 u75 75),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3124,(R Z7262 u75 75),Z3124,Z3124⟩⟩,⟨⟨Z298,Z5019,Z298,Z298⟩,⟨(R Z1282 u93 93),(R (R Z5566 u93 93) u114 114),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2254,(R (R Z6510 u24 24) u88 88),Z2254,Z2254⟩,⟨Z3566,(R Z7628 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R Z516 u12 12),(R Z5151 u114 114),(R Z516 u12 12),(R Z516 u12 12)⟩,⟨Z1606,(R Z5755 u114 114),Z1606,Z1606⟩,⟨Z2498,Z6723,Z2498,Z2498⟩,Z3861⟩,⟨⟨(R u71 Z751 71),(R Z5301 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1897,Z5968,Z1897,Z1897⟩,⟨(R u115 Z2864 115),Z6877,(R u115 Z2864 115),(R u115 Z2864 115)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4923 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5465,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u57 Z2095 57),Z6292,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,Z7367,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5056 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,Z5608,Z1358,Z1358⟩,⟨(R Z2316 u46 46),Z6585,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3656,(R (R Z7712 u24 24) u88 88),Z3656,Z3656⟩⟩,⟨⟨Z620,(R Z5180 u114 114),Z620,Z620⟩,⟨(R u65 Z1695 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6761 u75 75),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z4114⟩,⟨⟨(R u76 Z803 76),(R Z5331 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1928,(R Z6022 u52 52),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6963,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4436⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u54 54),(R (R Z5505 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2162 u46 46),(R Z6394 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3382,(R (R Z7514 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z369 71),Z5085,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1409 28),(R Z5632 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2390 126),Z6628,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3733,Z7787,Z3733,Z3733⟩⟩,⟨⟨Z660,(R Z5208 u93 93),Z660,Z660⟩,⟨Z1756,Z5814,Z1756,Z1756⟩,⟨(R u115 Z2665 115),(R Z6816 u52 52),(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z4176⟩,⟨⟨Z871,Z5363,Z871,Z871⟩,⟨Z1971,Z6092,Z1971,Z1971⟩,⟨(R u121 Z2958 121),Z7073,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4975 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5536 u93 93) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2220,(R (R Z6452 u24 24) u88 88),Z2220,Z2220⟩,⟨Z3471,(R (R (R Z7586 u24 24) u52 52) u88 88),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5114 u63 63) u93 93) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1516 62),Z5723,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2450 u127 127),(R Z6682 u52 52),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3783,(R Z7825 u52 52),Z3783,Z3783⟩⟩,⟨⟨Z705,Z5239,Z705,Z705⟩,⟨(R u36 Z1823 36),(R (R Z5849 u63 63) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2771,Z6851,Z2771,Z2771⟩,Z4286⟩,⟨⟨(R Z913 u114 114),Z5400,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u7 Z1997 7),(R Z6176 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7175 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4906,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z972 28),Z5432,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2070,(R (R Z6228 u52 52) u75 75),Z2070,Z2070⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7267 u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5028 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1302 28),(R (R Z5575 u93 93) u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2271,(R (R Z6518 u24 24) u88 88),Z2271,Z2271⟩,⟨Z3585,Z7656,Z3585,Z3585⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5156 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1618 28),Z5766,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2505 u128 128),Z6735,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3868⟩,⟨⟨(R Z779 u12 12),(R (R Z5312 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1902,Z5984,Z1902,Z1902⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6887,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,(R Z4378 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4931 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5472 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R (R Z6308 u24 24) u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3331,Z7392,Z3331,Z3331⟩⟩,⟨⟨Z334,Z5063,Z334,Z334⟩,⟨(R (R Z1390 u75 75) u92 92),Z5614,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2334,(R Z6594 u52 52),Z2334,Z2334⟩,⟨Z3671,(R (R (R Z7721 u24 24) u52 52) u88 88),Z3671,Z3671⟩⟩,⟨⟨Z629,(R (R Z5189 u63 63) u127 127),Z629,Z629⟩,⟨(R u65 Z1703 65),Z5793,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 Z2645 115),Z6774,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z4126⟩,⟨⟨(R u1 Z823 1),(R Z5337 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6040,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R (R Z6987 u24 24) u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4458⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4955,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5510 u93 93),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2183,(R (R Z6408 u24 24) u88 88),Z2183,Z2183⟩,⟨Z3388,(R (R (R Z7520 u24 24) u52 52) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),Z5089,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5641 u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2396,Z6640,Z2396,Z2396⟩,⟨Z3756,(R Z7792 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R Z678 u46 46),Z5220,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5826 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2710,Z6824,Z2710,Z2710⟩,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨Z882,Z5373,Z882,Z882⟩,⟨Z1975,Z6115,Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z7104,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4584⟩⟩,⟨⟨⟨Z269,Z4980,Z269,Z269⟩,⟨(R u71 Z1174 71),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u75 75),Z6476,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3498,Z7601,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z478 76),Z5120,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1553,(R Z5732 u114 114),Z1553,Z1553⟩,⟨Z2454,Z6692,Z2454,Z2454⟩,⟨Z3823,(R Z7835 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z714 7),Z5245,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1831 36),(R Z5858 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2812 126),Z6859,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4308⟩,⟨⟨Z917,(R Z5406 u114 114),Z917,Z917⟩,⟨(R u71 Z2013 71),(R Z6186 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),(R Z7219 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4660⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28892 ok28892)
