import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s22549 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819740897981153308) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 8486511197877514797142) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 7969687071156861091852) (lf 6107603027) (lf 6107603027)) (lf 69826975096895)) (node (node (lf 1269899) (lf 1008900881645305900) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 137998104920076) (lf 7449468967) (lf 7449468967)) (node (lf 1117015867454570708) (lf 8191327227616722354196) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195205)) (node (node (lf 99516071190675) (lf 524346) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439015923739) (lf 1130525563267301412) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808136231) (lf 972891874627551264) (lf 61029808136231) (lf 61029808136231)) (lf 3539327)) (node (node (lf 85232590957989897477251082) (lf 126452293746752) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736550504384708614) (lf 7969660047360073564168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856913489) (lf 8781650092559614853200) (lf 62129856913489) (lf 62129856913489)) (lf 1117024657037197323))) (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (node (lf 319497) (lf 1035951068054077536) (lf 319497) (lf 319497)) (node (lf 990910679573217428) (lf 936825693676109836) (lf 990910679573217428) (lf 990910679573217428)) (lf 3211529)) (node (node (lf 7527046280383705464964) (lf 1116991671687970868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 1130514567077117972) (lf 1482805) (lf 1482805)) (node (lf 14832738461) (lf 7674701301061115166742) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 7822230220957683957892) (lf 112157300195386) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823350956087) (lf 1130514568553513002) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870067985174806694) (lf 8560289140584953397286) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064886784054)) (node (node (lf 990878240020267148) (lf 14362034262) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99740291233317385855918090) (lf 7453232278088559411208) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023635) (lf 8855247886883911794712))) (node (node (node (lf 9463472261) (lf 954857684640153644) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 137999850315814) (lf 58827831877675) (lf 58827831877675)) (node (lf 135804250415303) (lf 8781623033578455236620) (lf 135804250415303) (lf 135804250415303)) (lf 3162391)) (node (node (lf 1140957193) (lf 1008905279691817012) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161687) (lf 137999044313114) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690018385) (lf 747682203089240090) (lf 53332690018385) (lf 53332690018385)) (lf 3359083)) (node (node (lf 1253401) (lf 15033172032) (lf 1253401) (lf 1253401)) (node (lf 4362477601) (lf 1130514569895690302) (lf 4362477601) (lf 4362477601)) (node (lf 61030076604459) (lf 1044939574134423600) (lf 61030076604459) (lf 61030076604459)) (lf 1105984)) (node (node (lf 12819095703) (lf 15436071014) (lf 12819095703) (lf 12819095703)) (node (lf 114912724033677) (lf 8781505937789120135176) (lf 114912724033677) (lf 114912724033677)) (lf 8523800679) (lf 1116976278525181976))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 1130511267736879112) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48934106603545) (lf 7305676346494193844244) (lf 48934106603545) (lf 48934106603545)) (lf 3260711)) (node (node (lf 1812127763) (lf 112162400469046) (lf 1812127763) (lf 1812127763)) (node (lf 532533) (lf 16844718112) (lf 532533) (lf 532533)) (node (lf 1859747) (lf 122052099309600) (lf 1859747) (lf 1859747)) (lf 3473785)) (node (node (lf 5972893705) (lf 117653784674368) (lf 5972893705) (lf 5972893705)) (node (lf 14161633475) (lf 1130525565817438282) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 7969885257028256448574) (lf 62129856929895) (lf 62129856929895)) (lf 963886877818667092)) (node (node (lf 3422904355) (lf 1008922871206723668) (lf 3422904355) (lf 3422904355)) (node (lf 7449862223) (lf 8191020978444014092300) (lf 7449862223) (lf 7449862223)) (lf 16712122600) (lf 83571340165144)))) (node (node (node (node (lf 286731) (lf 918820090991296540) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 117656200757334) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916691) (lf 882782497342226444) (lf 14295916691) (lf 14295916691)) (lf 14093884496544902398014)) (node (node (lf 42333143932933) (lf 94566456573996) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362477613) (lf 972854493178429452) (lf 4362477613) (lf 4362477613)) (node (lf 1117015867454554264) (lf 882787994900365334) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3260743)) (node (node (lf 117110136283283) (lf 123151745286202) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124085) (lf 1130507971215212582) (lf 4094124085) (lf 4094124085)) (node (lf 128108608643239) (lf 1044953867785797664) (lf 128108608643239) (lf 128108608643239)) (lf 1008889885857349643)) (node (node (lf 86871888846986) (lf 1117024657037197376) (lf 86871888846986) (lf 86871888846986)) (node (lf 117661100425350) (lf 7969669054559328321544) (lf 117661100425350) (lf 117661100425350)) (lf 13577312605488510992464) (lf 702645109048705048))) (node (node (node (lf 1597579) (lf 963856088204754972) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 1080987064327864416) (lf 3288637449) (lf 3288637449)) (node (lf 1761367) (lf 7674728317161321299980) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 647179) (lf 123157382692916) (lf 647179) (lf 647179)) (node (lf 12148162724) (lf 1130493676490096662) (lf 12148162724) (lf 12148162724)) (node (lf 69825498701915) (lf 7674728322658879438870) (lf 69825498701915) (lf 69825498701915)) (lf 3359067)) (node (node (lf 84023517546404981246148614) (lf 131948912263226) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 96114251527134608588390430) (lf 1130531061228175402) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8121032807) (lf 972870983906361386) (lf 8121032807) (lf 8121032807)) (lf 1116992772475125814)) (node (node (lf 2214846487) (lf 14362329174) (lf 2214846487) (lf 2214846487)) (node (lf 13691871370) (lf 8560036922513145774088) (lf 13691871370) (lf 13691871370)) (lf 2056371) (lf 819738703521300504))) (node (node (node (lf 10000375941) (lf 94566456180780) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 138002266234954) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211661586583) (lf 7674521155976508391444) (lf 118211661586583) (lf 118211661586583)) (lf 3326231)) (node (node (lf 2214731785) (lf 12214288438) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 137999044444186) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457315920) (lf 972862187813208090) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309935)) (node (node (lf 18143619768329) (lf 16643981376) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 1130531062570352702) (lf 5033746499) (lf 5033746499)) (node (lf 7584194667) (lf 972886377069330480) (lf 7584194667) (lf 7584194667)) (lf 123151745286151)) (node (node (lf 35736342732825) (lf 136355548954736) (lf 35736342732825) (lf 35736342732825)) (node (lf 8707854109071898132620) (lf 5682263784414951669772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986798647) (lf 123155503644696))) (node (node (node (lf 9739988966106397196292) (lf 11543593004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129753983303844) (lf 1130522262853320712) (lf 129753983303844) (lf 129753983303844)) (node (lf 66526963769429) (lf 936830091722620948) (lf 66526963769429) (lf 66526963769429)) (lf 3260715)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (node (lf 991285) (lf 138002265882656) (lf 991285) (lf 991285)) (node (lf 15906709669) (lf 936853181466918944) (lf 15906709669) (lf 15906709669)) (lf 3375485)) (node (node (lf 119307280490633) (lf 117656200593472) (lf 119307280490633) (lf 119307280490633)) (node (lf 1459208065340948484) (lf 1130525566220091472) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 61030076833871) (lf 8781623061066245931070) (lf 61030076833871) (lf 61030076833871)) (lf 1008923970718318603)) (node (node (lf 12013838499) (lf 8855473099850629562452) (lf 12013838499) (lf 12013838499)) (node (lf 12396716465226540220432) (lf 675616913140924428) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2056315) (lf 1116976278525526040)))) (node (node (node (node (lf 548899) (lf 954848888547180572) (lf 548899) (lf 548899)) (node (lf 126456052375686) (lf 1080987063388209242) (lf 126456052375686) (lf 126456052375686)) (node (lf 48933972254741) (lf 999876089398689804) (lf 48933972254741) (lf 48933972254741)) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 100067638165556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 1130485979774369812) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 50033349713947) (lf 765694403246637078) (lf 50033349713947) (lf 50033349713947)) (lf 3260747)) (node (node (lf 99516071190661) (lf 136347495432250) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575917) (lf 1130517866820010022) (lf 4362575917) (lf 4362575917)) (node (lf 131407143526567) (lf 8191102056431446442020) (lf 131407143526567) (lf 131407143526567)) (lf 10470121500)) (node (node (lf 18143888236565) (lf 126457528238156) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 972852292208558088) (lf 1663051) (lf 1663051)) (lf 1085498367919587536) (lf 94568200896536))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548781596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 1117019159881777254) (lf 7046733833) (lf 7046733833)) (node (lf 65427317907527) (lf 7969885229540465754124) (lf 65427317907527) (lf 65427317907527)) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 136351522422836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1130507970141470742) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424395685918) (lf 7969885235038023893014) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3318163)) (node (node (lf 100615985504407) (lf 126452293746746) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564830) (lf 138002265882672) (lf 1564830) (lf 1564830)) (node (lf 136905372803303) (lf 8781541985277836836906) (lf 136905372803303) (lf 136905372803303)) (lf 9060433978)) (node (node (lf 4228112411) (lf 16643981402) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921925) (lf 7305676339897124077576) (lf 44535388921925) (lf 44535388921925)) (lf 1126035161941164210) (lf 918817891968090136))) (node (node (node (lf 13221666949) (lf 94564040310828) (lf 13221666949) (lf 13221666949)) (node (lf 11544125578) (lf 1130485978969063432) (lf 11544125578) (lf 11544125578)) (node (lf 8191327264458147414166) (lf 738671705165398036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277083)) (node (node (lf 5436088337) (lf 1116992771199549494) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220161174) (lf 1130514567479771162) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890961617) (lf 7969930273233320935450) (lf 123709890961617) (lf 123709890961617)) (lf 3457393)) (node (node (lf 48929945346057) (lf 1117004865827602496) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644392003) (lf 1130534361507938372) (lf 6644392003) (lf 6644392003)) (node (lf 7584194605) (lf 999917870841004080) (lf 7584194605) (lf 7584194605)) (lf 136348770959424)) (node (node (lf 87045020344130017658339344) (lf 1008918473831350348) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5436465223) (lf 6272559594774731063308) (lf 5436465223) (lf 5436465223)) (lf 16712130743) (lf 9150503878454858579992))) (node (node (node (lf 83572078723204) (lf 8265060173910305767468) (lf 83572078723204) (lf 83572078723204)) (node (lf 3288719403) (lf 1130484879725854732) (lf 3288719403) (lf 3288719403)) (node (lf 123709622509781) (lf 8191237155624174780436) (lf 123709622509781) (lf 123709622509781)) (lf 3359035)) (node (node (lf 12013723795) (lf 963870382929657910) (lf 12013723795) (lf 12013723795)) (node (lf 8120705049) (lf 138004279394336) (lf 8120705049) (lf 8120705049)) (node (lf 129757943185572) (lf 936856480001851424) (lf 129757943185572) (lf 129757943185572)) (lf 3473789)) (node (node (lf 972861642219094152) (lf 136347495645248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14295867589) (lf 1130534363252768862) (lf 14295867589) (lf 14295867589)) (node (lf 110621361574202983892762670) (lf 8781623064364780814404) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 131950724382810)) (node (node (lf 15235080355) (lf 1117009263874359380) (lf 15235080355) (lf 15235080355)) (node (lf 123709085556881) (lf 7674521151578461880332) (lf 123709085556881) (lf 123709085556881)) (lf 1007675) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 85770363207708) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 131948912394330) (lf 2617548809) (lf 2617548809)) (node (lf 119311307530389) (lf 7453250294686092181516) (lf 119311307530389) (lf 119311307530389)) (lf 3482023)) (node (node (lf 112711552835717) (lf 963869282075672628) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 1130494775867523092) (lf 12148170915) (lf 12148170915)) (node (lf 15101305037) (lf 891795194289455126) (lf 15101305037) (lf 15101305037)) (lf 3211601)) (node (node (lf 117110136348821) (lf 16107044922) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 1130534359494672422) (lf 4094009373) (lf 4094009373)) (node (lf 135805189808295) (lf 999890383049981990) (lf 135805189808295) (lf 135805189808295)) (lf 1116987274916986924)) (node (node (lf 86322065875085) (lf 123159530176596) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979639883) (lf 8191093033839028895752) (lf 58829979639883) (lf 58829979639883)) (lf 679987) (lf 98966247473176))) (node (node (node (lf 4630585349) (lf 100067101294636) (lf 4630585349) (lf 4630585349)) (node (lf 860169) (lf 137997837049864) (lf 860169) (lf 860169)) (node (lf 119311441748167) (lf 8191291194421656813580) (lf 119311441748167) (lf 119311441748167)) (lf 3293455)) (node (node (lf 1302667) (lf 963869283418030132) (lf 1302667) (lf 1302667)) (node (lf 34638307680295) (lf 1130522263792844822) (lf 34638307680295) (lf 34638307680295)) (node (lf 15034212510) (lf 8191291199919214952470) (lf 15034212510) (lf 15034212510)) (lf 3514795)) (node (node (lf 6715326495144419672198) (lf 13690830912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592305) (lf 127551201411120) (lf 4362592305) (lf 4362592305)) (node (lf 61030211084331) (lf 8781623050071129653290) (lf 61030211084331) (lf 61030211084331)) (lf 9329000506)) (node (node (lf 6375858207) (lf 15033417824) (lf 6375858207) (lf 6375858207)) (node (lf 12249124497688531337228) (lf 1044909887320358920) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2023543) (lf 1008889885857677336))) (node (node (node (lf 188423) (lf 1116987273641459756) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1130494775062216712) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798001593970114710) (lf 882786895388737556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244321)) (node (node (lf 14026940553) (lf 1035927976698970166) (lf 14026940553) (lf 14026940553)) (node (lf 450613) (lf 1130534358689366042) (lf 450613) (lf 450613)) (node (lf 123709823844560) (lf 1071950177184858144) (lf 123709823844560) (lf 123709823844560)) (lf 3252619)) (node (node (lf 1677893641) (lf 1035944469373550656) (lf 1677893641) (lf 1677893641)) (node (lf 15235326147) (lf 1130531063107223622) (lf 15235326147) (lf 15235326147)) (node (lf 1941709) (lf 1071978764487606320) (lf 1941709) (lf 1941709)) (lf 1138794)) (node (node (lf 87046201075363972785569808) (lf 963886874530332756) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 6375989323) (lf 7305577262904345001996) (lf 6375989323) (lf 6375989323)) (lf 2039929) (lf 8486466127796380549144))) (node (node (node (lf 221195) (lf 9150539918246993887276) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1130493675819008012) (lf 3154468903) (lf 3154468903)) (node (lf 136903762043033) (lf 7674755343157132083220) (lf 136903762043033) (lf 136903762043033)) (lf 3309887)) (node (node (lf 7748434236364146507923) (lf 9150620988537844842550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 137999715532836) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892455) (lf 936857579513495584) (lf 1892455) (lf 1892455)) (lf 3408255)) (node (node (lf 50031738724379) (lf 1117015860944044096) (lf 50031738724379) (lf 50031738724379)) (node (lf 954875284410613892) (lf 630578716770140168) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1958118) (lf 8781623065464292442182) (lf 1958118) (lf 1958118)) (lf 1080990363735162982)) (node (node (lf 12148121765) (lf 1035945568885227606) (lf 12148121765) (lf 12148121765)) (node (lf 123159329734800) (lf 6125012663782550487052) (lf 123159329734800) (lf 123159329734800)) (lf 1941725) (lf 810733698726395932))))) (node (node (node (node (node (lf 286725) (lf 7527091322972686172188) (lf 286725) (lf 286725)) (node (lf 6912532515) (lf 8855446079352376918102) (lf 6912532515) (lf 6912532515)) (node (lf 6107619411) (lf 738667307118886924) (lf 6107619411) (lf 6107619411)) (lf 69826438225983)) (node (node (lf 1400971) (lf 9150593961442522431532) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 1130507969470382092) (lf 7449600047) (lf 7449600047)) (node (lf 1008925627905638552) (lf 8781623037976501747732) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162439)) (node (node (lf 117108257235091) (lf 116553870213178) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550665770) (lf 1130534359360454692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108203214782563847118798918) (lf 999913472794427424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 136348770959367)) (node (node (lf 85232590957989897410068490) (lf 131948912394304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736550504854511622) (lf 675614713043927048) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129856716849) (lf 8560289168072744091736) (lf 62129856716849) (lf 62129856716849)) (lf 136348771008632))) (node (node (node (lf 1597575) (lf 136349911810076) (lf 1597575) (lf 1597575)) (node (lf 860199) (lf 1080987063388291168) (lf 860199) (lf 860199)) (node (lf 972894631594852500) (lf 972854491231944716) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227913)) (node (node (lf 7527046286980976582794) (lf 98964502741044) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557187605) (lf 1130534358286712852) (lf 3557187605) (lf 3557187605)) (node (lf 1008927826794610844) (lf 7969849206241004863510) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3424597)) (node (node (lf 1237015) (lf 1117009263874179130) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 1130517867088445482) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 8781650069469870669862) (lf 1908841) (lf 1908841)) (lf 12214919222)) (node (node (lf 120956816359564) (lf 123159664394326) (lf 120956816359564) (lf 120956816359564)) (node (lf 99740291233317385788735498) (lf 7674593206973476683784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023603) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 94564040261676) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 138000118751274) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441649815) (lf 675621310113693716) (lf 119311441649815) (lf 119311441649815)) (lf 3227927)) (node (node (lf 2214731789) (lf 1116991671688314932) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 1130493676758532122) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690018337) (lf 882790193923620890) (lf 53332690018337) (lf 53332690018337)) (lf 3391851)) (node (node (lf 18143619768341) (lf 15435874368) (lf 18143619768341) (lf 18143619768341)) (node (lf 1597507) (lf 1130517868430622782) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 891820483057057840) (lf 58830516477995) (lf 58830516477995)) (lf 1138752)) (node (node (lf 14966579351) (lf 16107044970) (lf 14966579351) (lf 14966579351)) (node (lf 8707854109071898132676) (lf 8781541966586139164680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523800663) (lf 83571339952152))) (node (node (node (lf 1368199) (lf 11543461932) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1130512367248523272) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 8781415872393642328084) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 3422773267) (lf 116560447045686) (lf 3422773267) (lf 3422773267)) (node (lf 4362510361) (lf 138001460477984) (lf 4362510361) (lf 4362510361)) (node (lf 15504007363) (lf 130849266073632) (lf 15504007363) (lf 15504007363)) (lf 3506553)) (node (node (lf 84122774184073) (lf 1035945568885194816) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 1130531063375659082) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574827) (lf 7969930293024530235454) (lf 69826572574827) (lf 69826572574827)) (lf 1008922874092453972)) (node (node (lf 6644129827) (lf 1117009263874228308) (lf 6644129827) (lf 6644129827)) (node (lf 1712209) (lf 8559955859918876213260) (lf 1712209) (lf 1712209)) (lf 16712122584) (lf 9150593950447406153752)))) (node (node (node (node (lf 548875) (lf 85767947239452) (lf 548875) (lf 548875)) (node (lf 100066766635142) (lf 1080981566769725526) (lf 100066766635142) (lf 100066766635142)) (node (lf 14430134467) (lf 891789696731185164) (lf 14430134467) (lf 14430134467)) (lf 3187075)) (node (node (lf 42334217805837) (lf 9150666019036560490540) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 972854493581082636) (lf 7583703085) (lf 7583703085)) (node (lf 52232909905995) (lf 891795194289324054) (lf 52232909905995) (lf 52232909905995)) (lf 3293511)) (node (node (lf 86321931657349) (lf 126450682822714) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094124077) (lf 1130511269750145062) (lf 4094124077) (lf 4094124077)) (node (lf 131407277777095) (lf 1071975465952673824) (lf 131407277777095) (lf 131407277777095)) (lf 83571944275992)) (node (node (lf 85772310036618) (lf 131949851967552) (lf 85772310036618) (lf 85772310036618)) (node (lf 126457193447558) (lf 693629111553441800) (lf 126457193447558) (lf 126457193447558)) (lf 13577312605488510992432) (lf 85772107743256))) (node (node (node (lf 1335443) (lf 8265105201110486532124) (lf 1335443) (lf 1335443)) (node (lf 7046832165) (lf 1117019159479009382) (lf 7046832165) (lf 7046832165)) (node (lf 52232775721043) (lf 7969876222341210996748) (lf 52232775721043) (lf 52232775721043)) (lf 3244301)) (node (node (lf 385031) (lf 126455917625396) (lf 385031) (lf 385031)) (node (lf 12148162708) (lf 1130494776001740822) (lf 12148162708) (lf 12148162708)) (node (lf 69825498701911) (lf 8191237156723686408214) (lf 69825498701911) (lf 69825498701911)) (lf 3391835)) (node (node (lf 84023517546408279848181766) (lf 8456454202) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96114251522628260181950494) (lf 1130534359763107882) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8121098345) (lf 8560145027595900534826) (lf 8121098345) (lf 8121098345)) (lf 4295442439)) (node (node (lf 4228128799) (lf 15033172058) (lf 4228128799) (lf 4228128799)) (node (lf 112163810721930) (lf 8781397851398063046664) (lf 112163810721930) (lf 112163810721930)) (lf 1859795) (lf 10201022488))) (node (node (node (lf 11074117765) (lf 11543248940) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 138003608412254) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 122609976533143) (lf 6051225691885624573972) (lf 122609976533143) (lf 122609976533143)) (lf 3162395)) (node (node (lf 3288473609) (lf 918834384642457654) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 1130507970409906202) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457315872) (lf 7674737332057157451802) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375473)) (node (node (lf 2214797335) (lf 1032256) (lf 2214797335) (lf 2214797335)) (node (lf 5570617411) (lf 1130534361105285182) (lf 5570617411) (lf 5570617411)) (node (lf 7315742797) (lf 1071965570347876400) (lf 7315742797) (lf 7315742797)) (lf 123151745286155)) (node (node (lf 53328528777241) (lf 16107159664) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854107422429315212) (lf 666609712812425228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986667575) (lf 131951596797976))) (node (node (node (lf 684626317392527492) (lf 131952938975276) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129753983303820) (lf 1130525561388253192) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332287332377) (lf 972858889278455828) (lf 53332287332377) (lf 53332287332377)) (lf 3309867)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (node (lf 8120606745) (lf 138002668584992) (lf 8120606745) (lf 8120606745)) (node (lf 15637979301) (lf 972881979022753824) (lf 15637979301) (lf 15637979301)) (lf 3391869)) (node (node (lf 84122707067016) (lf 123151745499200) (lf 84122707067016) (lf 84122707067016)) (node (lf 117111747289283) (lf 1130534362313244752) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324303) (lf 8781541999571487998020) (lf 69826438324303) (lf 69826438324303)) (lf 1008923973604081750)) (node (node (lf 15235063971) (lf 9150621005030519259220) (lf 15235063971) (lf 15235063971)) (node (lf 101553901350691461298487312) (lf 7231799293808627335180) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1040507) (lf 83571340296216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767947288604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 126450951569498) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544308436063486623812) (lf 1071933684510359564) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3318163)) (node (node (lf 81000834017453136398098442) (lf 819754095341912116) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959857203) (lf 1130488178797658132) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002698) (lf 7305676347593705472022) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3342667)) (node (node (lf 117108257235077) (lf 8456241210) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575901) (lf 1130522264866586662) (lf 4362575901) (lf 4362575901)) (node (lf 127008828350631) (lf 765703199339659302) (lf 127008828350631) (lf 127008828350631)) (lf 1116978478823964700)) (node (node (lf 18143888236557) (lf 131955086458956) (lf 18143888236557) (lf 18143888236557)) (node (lf 50033081294923) (lf 6125057697579801018376) (lf 50033081294923) (lf 50033081294923)) (lf 132507124990184) (lf 774702705905336344))) (node (node (node (lf 872488965) (lf 98967589650476) (lf 872488965) (lf 872488965)) (node (lf 401417) (lf 1117024657037197418) (lf 401417) (lf 401417)) (node (lf 52232641372183) (lf 8781541968785162420236) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 1187979) (lf 12080627764) (lf 1187979) (lf 1187979)) (node (lf 4228309031) (lf 1130512368188047382) (lf 4228309031) (lf 4228309031)) (node (lf 123710025162911) (lf 8781541974282720559126) (lf 123710025162911) (lf 123710025162911)) (lf 3375457)) (node (node (lf 118208171548823) (lf 131948912394298) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819284126) (lf 138002668585008) (lf 12819284126) (lf 12819284126)) (node (lf 16712081641) (lf 8781587021274110623786) (lf 16712081641) (lf 16712081641)) (lf 9328869434)) (node (node (lf 6375596059) (lf 1032282) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 855758700152225800) (lf 44535388921869) (lf 44535388921869)) (lf 991349) (lf 954846689523925016))) (node (node (node (lf 13221798021) (lf 1008900880973955116) (lf 13221798021) (lf 13221798021)) (node (lf 94569476931722) (lf 1130488177992351752) (lf 94569476931722) (lf 94569476931722)) (node (lf 9076798002144061571222) (lf 747678904554356756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293467)) (node (node (lf 5436219409) (lf 12214337590) (lf 5436219409) (lf 5436219409)) (node (lf 1107986125593821334) (lf 1130522264061280282) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709958095064) (lf 8191327230915257237530) (lf 123709958095064) (lf 123709958095064)) (lf 3482023)) (node (node (lf 5972893719) (lf 963886874261880896) (lf 5972893719) (lf 5972893719)) (node (lf 13356277955) (lf 1130514570432561222) (lf 13356277955) (lf 13356277955)) (node (lf 7315497005) (lf 1044953867785797680) (lf 7315497005) (lf 7315497005)) (lf 13690830855)) (node (node (lf 87046200935750735069642768) (lf 1080976068272013388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6376005711) (lf 666609713886167052) (lf 6376005711) (lf 6376005711)) (lf 16577781975) (lf 9150539907251877609496))) (node (node (node (lf 83572548509830) (lf 918828889097732140) (lf 83572548509830) (lf 83572548509830)) (node (lf 3288719399) (lf 1130485979237498892) (lf 3288719399) (lf 3288719399)) (node (lf 119311441764505) (lf 7674737328758622568468) (lf 119311441764505) (lf 119311441764505)) (lf 3522875)) (node (node (lf 14161207443) (lf 100062672404534) (lf 14161207443) (lf 14161207443)) (node (lf 991257) (lf 138004682096672) (lf 991257) (lf 991257)) (node (lf 127558517031076) (lf 972885277557686304) (lf 127558517031076) (lf 127558517031076)) (lf 3506557)) (node (node (lf 118757524684936) (lf 8456454208) (lf 118757524684936) (lf 118757524684936)) (node (lf 117111747289221) (lf 1130534363923857512) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108085478) (lf 7969930297422576746566) (lf 16108085478) (lf 16108085478)) (lf 136348770959450)) (node (node (lf 1351717) (lf 116556689129556) (lf 1351717) (lf 1351717)) (node (lf 132505178579089) (lf 7969669056758351577100) (lf 132505178579089) (lf 132505178579089)) (lf 1711434936395595836) (lf 7822194192156302082076)))) (node (node (node (node (lf 1335429) (lf 10469720092) (lf 1335429) (lf 1335429)) (node (lf 401447) (lf 136347495776346) (lf 401447) (lf 401447)) (node (lf 117112149942421) (lf 8781415867995595816972) (lf 117112149942421) (lf 117112149942421)) (lf 3514795)) (node (node (lf 112711552966797) (lf 1008905279020466228) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1130496974890811412) (lf 12148170899) (lf 12148170899)) (node (lf 15101304989) (lf 936831191234248726) (lf 15101304989) (lf 15101304989)) (lf 3244369)) (node (node (lf 117110136283269) (lf 16643981370) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 138000118186026) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 1044926379994775590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 98965375156276)) (node (node (lf 86321998758028) (lf 14227947604) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829979607107) (lf 6272640657369000624136) (lf 58829979607107) (lf 58829979607107)) (lf 111830139851395718072385586) (lf 7896017195049270280216))) (node (node (node (lf 1409392645) (lf 819749698637578284) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 137998105485324) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 8781587004781436207116) (lf 119311441748119) (lf 119311441748119)) (lf 3326223)) (node (node (lf 1302663) (lf 963869284760207412) (lf 1302663) (lf 1302663)) (node (lf 34638307680279) (lf 1130525562327777302) (lf 34638307680279) (lf 34638307680279)) (node (lf 123160269340830) (lf 8781587010278994346006) (lf 123160269340830) (lf 123160269340830)) (lf 3408231)) (node (node (lf 7895918115861830975622) (lf 14227767360) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592289) (lf 138004279394352) (lf 4362592289) (lf 4362592289)) (node (lf 59930564976683) (lf 891817184522125360) (lf 59930564976683) (lf 59930564976683)) (lf 136348770959418)) (node (node (lf 10671579287) (lf 15435907174) (lf 10671579287) (lf 10671579287)) (node (lf 114912724082885) (lf 1071931485487235080) (lf 114912724082885) (lf 114912724082885)) (lf 8523817079) (lf 1035911484024553496))) (node (node (node (lf 319495) (lf 94566456229932) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 1130496974085505032) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777753) (lf 891794094777696276) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 1204243) (lf 100062672191542) (lf 1204243) (lf 1204243)) (node (lf 532535) (lf 137999715434528) (lf 532535) (lf 532535)) (node (lf 7181492323) (lf 107756703318048) (lf 7181492323) (lf 7181492323)) (lf 3375481)) (node (node (lf 2214797321) (lf 116555346772032) (lf 2214797321) (lf 2214797321)) (node (lf 13624729795) (lf 1130534361642156102) (lf 13624729795) (lf 13624729795)) (node (lf 1941677) (lf 1071984262045827120) (lf 1941677) (lf 1941677)) (lf 16107044871)) (node (node (lf 1335331) (lf 8265105231896812109908) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (lf 8121032793) (lf 9150548914451132366872))) (node (node (node (lf 352267) (lf 963864884297777196) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1130494775330652172) (lf 4228243499) (lf 4228243499)) (node (lf 123709622493337) (lf 7969930269934786052116) (lf 123709622493337) (lf 123709622493337)) (lf 3350935)) (node (node (lf 1220629) (lf 1116992771199942710) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 1130507971080994852) (lf 34638576115755) (lf 34638576115755)) (node (lf 61029942616135) (lf 972886377069330464) (lf 61029942616135) (lf 61029942616135)) (lf 3441023)) (node (node (lf 50031738740763) (lf 123153758814272) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630279) (lf 7010393326728413020168) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 8781650087062056714310) (lf 1974385) (lf 1974385)) (lf 126453166358630)) (node (node (lf 11611185285) (lf 117654858448982) (lf 11611185285) (lf 11611185285)) (node (lf 131956429430928) (lf 6272586616372495335436) (lf 131956429430928) (lf 131956429430928)) (lf 16779149532) (lf 98966515908636))))) (node (node (node (node (node (lf 548869) (lf 85766202408988) (lf 548869) (lf 548869)) (node (lf 6912663591) (lf 1035945570495938646) (lf 6912663591) (lf 6912663591)) (node (lf 14430150867) (lf 747674506507845644) (lf 14430150867) (lf 14430150867)) (lf 14093884496544902529118)) (node (node (lf 1663115) (lf 1080958476085968940) (lf 1663115) (lf 1663115)) (node (lf 4362477615) (lf 1130512367516958732) (lf 4362477615) (lf 4362477615)) (node (lf 1117012018962530456) (lf 7674539171474529533974) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3211591)) (node (node (lf 99516339626131) (lf 117653516058682) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 1130496976098770982) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798886) (lf 1071971067906097184) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 83572212367384)) (node (node (lf 87421711769747) (lf 136347495776320) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217821735768159698950) (lf 7010438362724686807048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722499121) (lf 8781650096957661364312) (lf 62129722499121) (lf 62129722499121)) (lf 6346382606463792283672))) (node (node (node (lf 1204363) (lf 10470015004) (lf 1204363) (lf 1204363)) (node (lf 7046750217) (lf 1117015860944126048) (lf 7046750217) (lf 7046750217)) (node (lf 990909030104334484) (lf 1071933684510490636) (lf 990909030104334484) (lf 990909030104334484)) (lf 3260681)) (node (node (lf 7527046286980775231620) (lf 116560312827956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557072917) (lf 1130488178931875862) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 7305793441184017317910) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 84022336846697872777953286) (lf 123151745499194) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 1130522265135022122) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66528037642343) (lf 855777391849898026) (lf 66528037642343) (lf 66528037642343)) (lf 1035927979182309430)) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (node (lf 13691871426) (lf 7969741112153366380552) (lf 13691871426) (lf 13691871426)) (lf 2056419) (lf 819738702179123224))) (node (node (node (lf 11074084997) (lf 94565114003500) (lf 11074084997) (lf 11074084997)) (node (lf 58827831861283) (lf 16845283376) (lf 58827831861283) (lf 58827831861283)) (node (lf 135804250415255) (lf 675621311187435540) (lf 135804250415255) (lf 135804250415255)) (lf 3277079)) (node (node (lf 3288473613) (lf 98964503085108) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 1130494776270176282) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332689952801) (lf 891797393312579610) (lf 53332689952801) (lf 53332689952801)) (lf 3441003)) (node (node (lf 13745439023113) (lf 868416) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 1130522266477199422) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609034) (lf 972885277557686320) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 112159514787904)) (node (node (lf 14966841503) (lf 16643981418) (lf 14966841503) (lf 14966841503)) (node (lf 8117504253868195217548) (lf 8191327221019652587528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523800631) (lf 116558433779736))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 1130514566271811592) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287348761) (lf 882786895388868628) (lf 53332287348761) (lf 53332287348761)) (lf 3195179)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (node (lf 8120705077) (lf 138001863180320) (lf 8120705077) (lf 8120705077)) (node (lf 15504007331) (lf 882809985133166624) (lf 15504007331) (lf 15504007331)) (lf 3187075)) (node (node (lf 119307280507029) (lf 117654858416192) (lf 119307280507029) (lf 119307280507029)) (node (lf 8338874188302428700867) (lf 1130534361910591562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574823) (lf 8191327250706466537534) (lf 69826572574823) (lf 69826572574823)) (lf 1117009265149542484)) (node (node (lf 11208532131) (lf 9150593983432754987092) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192781) (lf 8781316788803793485836) (lf 62128917192781) (lf 62128917192781)) (lf 136905708339416) (lf 1008889887871205400)))) (node (node (node (node (lf 286739) (lf 85769020981276) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 1035951066443415642) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430134419) (lf 936825693675978764) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 80999653353768227677749252) (lf 1116987274044571692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 1130525561656688652) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909905947) (lf 936831191234117654) (lf 52232909905947) (lf 52232909905947)) (lf 3342663)) (node (node (lf 99516339658901) (lf 7114063930) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124061) (lf 1130512369261789222) (lf 4094124061) (lf 4094124061)) (node (lf 131407277777063) (lf 747687701318516772) (lf 131407277777063) (lf 131407277777063)) (lf 1116976279532273688)) (node (node (lf 86871821664394) (lf 136347898544192) (lf 86871821664394) (lf 86871821664394)) (node (lf 1035945575395639430) (lf 7010456377123196321800) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192074449) (lf 702645113209454616))) (node (node (node (lf 1597587) (lf 1008892084881145884) (lf 1597587) (lf 1597587)) (node (lf 303113) (lf 126452293779558) (lf 303113) (lf 303113)) (node (lf 52232775721031) (lf 8781532961585907662860) (lf 52232775721031) (lf 52232775721031)) (lf 3260685)) (node (node (lf 385055) (lf 12080463924) (lf 385055) (lf 385055)) (node (lf 99517749035156) (lf 1130496975025029142) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825364451415) (lf 8781532967083465801750) (lf 69825364451415) (lf 69825364451415)) (lf 3277151)) (node (node (lf 84023517546408279781031942) (lf 123153758814266) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819284126) (lf 138001460478000) (lf 12819284126) (lf 12819284126)) (node (lf 16175145191) (lf 7674737340853250474026) (lf 16175145191) (lf 16175145191)) (lf 9328656442)) (node (node (lf 6375612447) (lf 868442) (lf 6375612447) (lf 6375612447)) (node (lf 13624688778) (lf 765686706665242632) (lf 13624688778) (lf 13624688778)) (lf 1859763) (lf 83569997725720))) (node (node (node (lf 13221601413) (lf 954857684640202796) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1130480481410842632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804116066455) (lf 6125012668180596998164) (lf 135804116066455) (lf 135804116066455)) (lf 3195163)) (node (node (lf 5435957257) (lf 100061598400566) (lf 5435957257) (lf 5435957257)) (node (lf 855784546461073558) (lf 1130511268944838682) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025212113) (lf 7969885237237047148570) (lf 123710025212113) (lf 123710025212113)) (lf 3408241)) (node (node (lf 48930482233367) (lf 954875276826345536) (lf 48930482233367) (lf 48930482233367)) (node (lf 6644359235) (lf 1130512371275055172) (lf 6644359235) (lf 6644359235)) (node (lf 7315742765) (lf 972891874627551280) (lf 7315742765) (lf 7315742765)) (lf 126453166161984)) (node (node (lf 53330676293661) (lf 16644030584) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854109071898083468) (lf 6051198665889813790732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712130791) (lf 136349643374616))) (node (node (node (lf 684626317392527492) (lf 136350985551916) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062944631225090188) (lf 1130531058946473992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426865689) (lf 1071938082557001748) (lf 66526426865689) (lf 66526426865689)) (lf 3457325)) (node (node (lf 14161191059) (lf 136351656640566) (lf 14161191059) (lf 14161191059)) (node (lf 532505) (lf 118755108257824) (lf 532505) (lf 532505)) (node (lf 15906414757) (lf 999903577189629984) (lf 15906414757) (lf 15906414757)) (lf 3416479)) (node (node (lf 972861642219094152) (lf 126450683035712) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13758931139) (lf 1130534362850115672) (lf 13758931139) (lf 13758931139)) (node (lf 110621361578709332567638062) (lf 8781587035567761784900) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1035945568885194763)) (node (node (lf 11476983971) (lf 1035944470984310868) (lf 11476983971) (lf 11476983971)) (node (lf 12396716473473078771728) (lf 7305586270103599759372) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1007723) (lf 1116976278928293912)))) (node (node (node (node (lf 1106053) (lf 85769021030428) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 1080990361923141722) (lf 3288653861) (lf 3288653861)) (node (lf 12544308436063486623764) (lf 765688905688498188) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3350935)) (node (node (lf 95118293082253) (lf 9150404814656219037748) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 137998641659924) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844703002650) (lf 8781415873493153955862) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457357)) (node (node (lf 117110136316053) (lf 13690830906) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 1130525563401519142) (lf 4094074925) (lf 4094074925)) (node (lf 135805726941351) (lf 909818389160394790) (lf 135805726941351) (lf 135805726941351)) (lf 94567328645164)) (node (node (lf 15944730714125) (lf 136353133035596) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829174317131) (lf 738665108900970504) (lf 58829174317131) (lf 58829174317131)) (lf 132507124990160) (lf 8855211858086892765208))) (node (node (node (lf 1409359877) (lf 819749694074175532) (lf 1409359877) (lf 1409359877)) (node (lf 860209) (lf 136347898544234) (lf 860209) (lf 860209)) (node (lf 103367511432038939215151126) (lf 8560199054298754662412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 1187975) (lf 954862085505450036) (lf 1187975) (lf 1187975)) (node (lf 4228309015) (lf 1130514567211335702) (lf 4228309015) (lf 4228309015)) (node (lf 15034212566) (lf 7674755344256643710998) (lf 15034212566) (lf 15034212566)) (lf 3408225)) (node (node (lf 118209782161559) (lf 8456585274) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592317) (lf 138003205521456) (lf 4362592317) (lf 4362592317)) (node (lf 136355549880550) (lf 8191327239711350259754) (lf 136355549880550) (lf 136355549880550)) (lf 7114014727)) (node (node (lf 4228112407) (lf 131956428636256) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 909801896485978120) (lf 42336231399437) (lf 42336231399437)) (lf 958549) (lf 963853888912883736))) (node (node (node (lf 7231862348606289805445) (lf 94565114052652) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476942986) (lf 137997836353544) (lf 11476942986) (lf 11476942986)) (node (lf 9076770979996205891734) (lf 81367081943060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178785)) (node (node (lf 9731940489) (lf 100061598449718) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 1130525562596212762) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709958095056) (lf 8560262112390119358490) (lf 123709958095056) (lf 123709958095056)) (lf 3359091)) (node (node (lf 18143619751945) (lf 116554273030208) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 1130517868967493702) (lf 13624713411) (lf 13624713411)) (node (lf 1974509) (lf 1071975465952673840) (lf 1974509) (lf 1974509)) (lf 13691347020)) (node (node (lf 87046201075363972919820304) (lf 1117004865827848268) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7449747535) (lf 7010429357724455305228) (lf 7449747535) (lf 7449747535)) (lf 16577781943) (lf 963853889181499416))) (node (node (node (lf 1138699) (lf 8855355984270085161004) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 1130488178260787212) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930391) (lf 7969885233938512265236) (lf 136904298930391) (lf 136904298930391)) (lf 3244351)) (node (node (lf 12013756563) (lf 100064014581814) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399019) (lf 1130494776941264932) (lf 34638710399019) (lf 34638710399019)) (node (lf 129757540286628) (lf 999906875724562464) (lf 129757540286628) (lf 129757540286628)) (lf 3359103)) (node (node (lf 118757524668552) (lf 1035951066443415616) (lf 118757524668552) (lf 118757524668552)) (node (lf 13758931077) (lf 5460866824533992112136) (lf 13758931077) (lf 13758931077)) (node (lf 16108085478) (lf 8191291226307494019142) (lf 16108085478) (lf 16108085478)) (lf 1117015862219309152)) (node (node (lf 11611185315) (lf 1080980467258097748) (lf 11611185315) (lf 11611185315)) (node (lf 132506252353681) (lf 8781325796003048243212) (lf 132506252353681) (lf 132506252353681)) (lf 2056429) (lf 774704904928591900)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (node (lf 3288653833) (lf 8456585306) (lf 3288653833) (lf 3288653833)) (node (lf 121510599237829) (lf 882782497342357516) (lf 121510599237829) (lf 121510599237829)) (lf 3383707)) (node (node (lf 6346382602072256233604) (lf 1035926877187342388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 137998641790996) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 972859988790083606) (lf 14832804045) (lf 14832804045)) (lf 3342673)) (node (node (lf 7822122132367603810436) (lf 1032250) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738356244535) (lf 1130507971483648042) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870068535266394278) (lf 1071947978161651750) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1080962874132037643)) (node (node (lf 120956816408724) (lf 131955623329876) (lf 120956816408724) (lf 120956816408724)) (node (lf 99739700883462732043010058) (lf 747672308155727880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056439) (lf 8264952076524132401176))) (node (node (node (lf 4630618117) (lf 94562295431212) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 16845283360) (lf 32438747504683) (lf 32438747504683)) (node (lf 122610110881991) (lf 8191327223218675843084) (lf 122610110881991) (lf 122610110881991)) (lf 3195157)) (node (node (lf 86871083401350) (lf 98963160776756) (lf 86871083401350) (lf 86871083401350)) (node (lf 34638307581975) (lf 1130531059885998102) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967029918) (lf 8781623039076013375510) (lf 14967029918) (lf 14967029918)) (lf 3424615)) (node (node (lf 7896026205551489900678) (lf 14362001472) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35738356162593) (lf 138004682096688) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076801099) (lf 972881979022753840) (lf 61030076801099) (lf 61030076801099)) (lf 9060728890)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (node (lf 114912724082829) (lf 7305766411889671651336) (lf 114912724082829) (lf 114912724082829)) (lf 8121147495) (lf 83569997774872))) (node (node (node (lf 581639) (lf 112161729380396) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 137997836484616) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348821) (lf 936830091722489876) (lf 53332287348821) (lf 53332287348821)) (lf 3211559)) (node (node (lf 1543675923) (lf 1116992771199598646) (lf 1543675923) (lf 1543675923)) (node (lf 450585) (lf 137999849668640) (lf 450585) (lf 450585)) (node (lf 1892579) (lf 108856349163552) (lf 1892579) (lf 1892579)) (lf 3408249)) (node (node (lf 48930482233353) (lf 1117009263874179136) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161600707) (lf 1130517869235929162) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 7305793463174249873470) (lf 15906480301) (lf 15906480301)) (lf 16644137080)) (node (node (lf 2885984291) (lf 8486466160781729382484) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 7674512144379207122956) (lf 6375989319) (lf 6375989319)) (lf 13872496543863466164312) (lf 963853891597418520))) (node (node (node (lf 614411) (lf 9150548925446248644652) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1130496974353940492) (lf 7449468971) (lf 7449468971)) (node (lf 136903762026649) (lf 8191291198819703324692) (lf 136903762026649) (lf 136903762026649)) (lf 3547567)) (node (node (lf 46732801187861) (lf 100064014712886) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115739) (lf 1130512369127571492) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616103) (lf 999907975236206624) (lf 61029942616103) (lf 61029942616103)) (lf 3473791)) (node (node (lf 85231410240267290920763402) (lf 126450951569472) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027664488512300269574) (lf 5682263782215928414216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856946257) (lf 8191327260602071187536) (lf 62129856946257) (lf 62129856946257)) (lf 136348770959466)) (node (node (lf 12148056197) (lf 1080981565830021206) (lf 12148056197) (lf 12148056197)) (node (lf 1728595) (lf 7231817308207136849932) (lf 1728595) (lf 1728595)) (lf 69826975227999) (lf 7896017197248293535772))))) (node (node (node (node (node (lf 155659) (lf 10469457948) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1117010363385987158) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 76969035431948) (lf 14295916739) (lf 14295916739)) (lf 14093884496544902529086)) (node (node (lf 1155085) (lf 1116987273641803820) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 1130514566540247052) (lf 7583703087) (lf 7583703087)) (node (lf 1117015867454570648) (lf 82466593570838) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3227975)) (node (node (lf 117108525670547) (lf 6040322106) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575931) (lf 137999849750566) (lf 4362575931) (lf 4362575931)) (node (lf 128108608643271) (lf 999917870841004064) (lf 128108608643271) (lf 128108608643271)) (lf 1008889885857349639)) (node (node (lf 711654513434574986) (lf 8456585280) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 127008023044291) (lf 7305586267904576503816) (lf 127008023044291) (lf 127008023044291)) (lf 62129454063665) (lf 702645108646051864))) (node (node (node (lf 1335435) (lf 9150539909450900865052) (lf 1335435) (lf 1335435)) (node (lf 401445) (lf 123153758896224) (lf 401445) (lf 401445)) (node (lf 990910679573102740) (lf 8560145011103226118156) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178765)) (node (node (lf 385035) (lf 117659824472116) (lf 385035) (lf 385035)) (node (lf 99517816152213) (lf 137998775877654) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 7453367393773962166294) (lf 53332690034775) (lf 53332690034775)) (lf 3359063)) (node (node (lf 84023517438318590189256710) (lf 7114276922) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96114251527134608856825886) (lf 1130525563669954602) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7584161895) (lf 891806189405732906) (lf 7584161895) (lf 7584161895)) (lf 100064618692662)) (node (node (lf 2214846491) (lf 136353804124246) (lf 2214846491) (lf 2214846491)) (node (lf 112163810721930) (lf 8191102041038283653128) (lf 112163810721930) (lf 112163810721930)) (lf 2056403) (lf 9150404799263056248856))) (node (node (node (lf 13221568645) (lf 1116987273641410604) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 138001460928574) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 122609976631495) (lf 7305586274501646270484) (lf 122609976631495) (lf 122609976631495)) (lf 3293463)) (node (node (lf 5435957261) (lf 100059853570102) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 1130496975293464602) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287299617) (lf 936833390257373210) (lf 53332287299617) (lf 53332287299617)) (lf 3285391)) (node (node (lf 1677910037) (lf 16107044928) (lf 1677910037) (lf 1677910037)) (node (lf 5033730115) (lf 1130525565012131902) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609002) (lf 936857579513495600) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 9328869440)) (node (node (lf 999903581552459926) (lf 1032298) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8707800064226900869260) (lf 5534689831825006821388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986798679) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 126455380754476) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1130517864806744072) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882073) (lf 891794094777827348) (lf 66526426882073) (lf 66526426882073)) (lf 3244331)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (node (lf 434201) (lf 138001997414432) (lf 434201) (lf 434201)) (node (lf 15638225061) (lf 891817184522125344) (lf 15638225061) (lf 15638225061)) (lf 3219847)) (node (node (lf 119307280507017) (lf 1117010363385823296) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 1130522267685158992) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 8560262132181328658494) (lf 69826438324327) (lf 69826438324327)) (lf 117656804606038)) (node (node (lf 11476967587) (lf 1035944469642133588) (lf 11476967587) (lf 11476967587)) (node (lf 12396644407632502292496) (lf 675616912067182604) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16712007896) (lf 1080947480969691160)))) (node (node (node (node (lf 548883) (lf 10469507100) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 123152416637018) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 963886882651390098) (lf 972854491231813644) (lf 963886882651390098) (lf 963886882651390098)) (lf 3219847)) (node (node (lf 81000833945388945089052676) (lf 819754092523339828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583834161) (lf 1130534357749841932) (lf 7583834161) (lf 7583834161)) (node (lf 52232909840411) (lf 972859988789952534) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 117108525703317) (lf 131948912050234) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362575925) (lf 1130514568285077542) (lf 4362575925) (lf 4362575925)) (node (lf 128108608413863) (lf 7674593222366639472676) (lf 128108608413863) (lf 128108608413863)) (lf 85771235622940)) (node (node (lf 1286173) (lf 13690945612) (lf 1286173) (lf 1286173)) (node (lf 126458200121478) (lf 7305604282303086018568) (lf 126458200121478) (lf 126458200121478)) (lf 132507057856721) (lf 774702702684110872))) (node (node (node (lf 1597603) (lf 1008892086894460956) (lf 1597603) (lf 1597603)) (node (lf 860197) (lf 9150666050922397696102) (lf 860197) (lf 860197)) (node (lf 48934106488855) (lf 7674737324360576057356) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 647215) (lf 131953475846196) (lf 647215) (lf 647215)) (node (lf 12148048020) (lf 137998776008726) (lf 12148048020) (lf 12148048020)) (node (lf 105784551419033653416149022) (lf 7674737329858134196246) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293535)) (node (node (lf 100615582834835) (lf 126450951569466) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564854) (lf 138001997414448) (lf 1564854) (lf 1564854)) (node (lf 16712016103) (lf 7969885246033140170794) (lf 16712016103) (lf 16712016103)) (lf 1138746)) (node (node (lf 2080595991) (lf 16107044954) (lf 2080595991) (lf 2080595991)) (node (lf 1679437) (lf 7010528434717234380808) (lf 1679437) (lf 1679437)) (lf 1728691) (lf 10201071640))) (node (node (node (lf 11074183301) (lf 963864884029161516) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 1130484879457419272) (lf 94569476931722) (lf 94569476931722)) (node (lf 9076798002144061571270) (lf 7231817312605183361044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244315)) (node (node (lf 3288604689) (lf 100062672142390) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974220161190) (lf 1130512368456482842) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025179345) (lf 8781541976481743814682) (lf 123710025179345) (lf 123710025179345)) (lf 3441009)) (node (node (lf 1677910025) (lf 1008918473160097856) (lf 1677910025) (lf 1677910025)) (node (lf 5570650179) (lf 1130525565414785092) (lf 5570650179) (lf 5570650179)) (node (lf 7584194637) (lf 1071971067906097200) (lf 7584194637) (lf 7584194637)) (lf 9329000512)) (node (node (lf 53330676293657) (lf 9150539935839179931724) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436465227) (lf 6124985642184786214924) (lf 5436465227) (lf 5436465227)) (lf 16712130775) (lf 10201579544))) (node (node (node (lf 79174032212100) (lf 11543756844) (lf 79174032212100) (lf 79174032212100)) (node (lf 129753983254668) (lf 1130534357481406472) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526963769369) (lf 7305793440084505690132) (lf 66526963769369) (lf 66526963769369)) (lf 3309873)) (node (node (lf 10403111059) (lf 12214845494) (lf 10403111059) (lf 10403111059)) (node (lf 991297) (lf 138003608223776) (lf 991297) (lf 991297)) (node (lf 129757943185604) (lf 891820483057057824) (lf 129757943185604) (lf 129757943185604)) (lf 3441021)) (node (node (lf 118757524684948) (lf 131948912263232) (lf 118757524684948) (lf 118757524684948)) (node (lf 14295802051) (lf 1130531064717836382) (lf 14295802051) (lf 14295802051)) (node (lf 110621361578709332299202606) (lf 8191327254005001420868) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1117010364661170262)) (node (node (lf 12013854883) (lf 1080980466318524500) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353741) (lf 7453160222693544607756) (lf 132506252353741) (lf 132506252353741)) (lf 1007707) (lf 774704902110019612)))) (node (node (node (node (lf 1138821) (lf 1116978477548437532) (lf 1138821) (lf 1138821)) (node (lf 319525) (lf 126452293746778) (lf 319525) (lf 319525)) (node (lf 119311307530437) (lf 7305676342096147333132) (lf 119311307530437) (lf 119311307530437)) (lf 3449251)) (node (node (lf 112711552868493) (lf 12080119860) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 1130493676355878932) (lf 12282405043) (lf 12282405043)) (node (lf 15101305045) (lf 882787994900496406) (lf 15101305045) (lf 15101305045)) (lf 3178833)) (node (node (lf 99516339626117) (lf 14227767354) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 1130531060959739942) (lf 4094074909) (lf 4094074909)) (node (lf 131407143297191) (lf 972868784883105830) (lf 131407143297191) (lf 131407143297191)) (lf 11543863340)) (node (node (lf 18143888187405) (lf 117661971955796) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979623499) (lf 7674584199774221926408) (lf 58829979623499) (lf 58829979623499)) (lf 132506990739664) (lf 9150359763266782461976))) (node (node (node (lf 2483101701) (lf 819749694476828716) (lf 2483101701) (lf 2483101701)) (node (lf 7046832137) (lf 1117024657439916144) (lf 7046832137) (lf 7046832137)) (node (lf 122610110882003) (lf 7969930265536739541004) (lf 122610110882003) (lf 122610110882003)) (lf 3260687)) (node (node (lf 1302673) (lf 963869282344288308) (lf 1302673) (lf 1302673)) (node (lf 3691307031) (lf 1130517865746268182) (lf 3691307031) (lf 3691307031)) (node (lf 123160269340830) (lf 7969930271034297679894) (lf 123160269340830) (lf 123160269340830)) (lf 3490145)) (node (node (lf 118209782210711) (lf 131949851967546) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356260897) (lf 138003608223792) (lf 35738356260897) (lf 35738356260897)) (node (lf 61030211084363) (lf 8560262121186212380714) (lf 61030211084363) (lf 61030211084363)) (lf 9060565050)) (node (node (lf 6375596055) (lf 136354475212896) (lf 6375596055) (lf 6375596055)) (node (lf 44535388872717) (lf 972852292208689160) (lf 44535388872717) (lf 44535388872717)) (lf 958517) (lf 83568924033048))) (node (node (node (lf 73735) (lf 1080958476085624876) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1130493675550572552) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061472918) (lf 855765297221861396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211553)) (node (node (lf 14026940557) (lf 1008906378532094006) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 1130531060154433562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958062288) (lf 93461709930528) (lf 123709958062288) (lf 123709958062288)) (lf 3473779)) (node (node (lf 2214797333) (lf 1008922871206674496) (lf 2214797333) (lf 2214797333)) (node (lf 14161584323) (lf 1130525565549002822) (lf 14161584323) (lf 14161584323)) (node (lf 16175177933) (lf 1044957166320730160) (lf 16175177933) (lf 16175177933)) (lf 1138778)) (node (node (lf 87046201075363972919787536) (lf 9150666036628746534988) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (lf 16577650871) (lf 8265105198911463276568))) (node (node (node (lf 106507) (lf 9150503889449974857772) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 137998104789004) (lf 7449485359) (lf 7449485359)) (node (lf 123709622509721) (lf 8781541973183208931348) (lf 123709622509721) (lf 123709622509721)) (lf 3277119)) (node (node (lf 14161240211) (lf 1008906379203444790) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 1130496975964553252) (lf 34638710399003) (lf 34638710399003)) (node (lf 129757942939812) (lf 1071964470836232224) (lf 129757942939812) (lf 129757942939812)) (lf 3383707)) (node (node (lf 1269787) (lf 123152416636992) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 5682227753418909384712) (lf 14295801989) (lf 14295801989)) (node (lf 1966319) (lf 8781587036667273412678) (lf 1966319) (lf 1966319)) (lf 126453166194790)) (node (node (lf 12148056227) (lf 1117009264277127252) (lf 12148056227) (lf 12148056227)) (node (lf 131956429430988) (lf 6051225687487578062860) (lf 131956429430988) (lf 131956429430988)) (lf 2056413) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (node (lf 7046832167) (lf 131949851967578) (lf 7046832167) (lf 7046832167)) (node (lf 990910679573217476) (lf 891789696731316236) (lf 990910679573217476) (lf 990910679573217476)) (lf 3178761)) (node (node (lf 7526974222789667537028) (lf 98963160563764) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 1130507970007253012) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 1071939182068629526) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 7822230218758660702340) (lf 112156226453562) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823350956091) (lf 1130512369530224682) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076843046387410583718) (lf 8191327237512327004198) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1116991672963498036)) (node (node (lf 120956816408716) (lf 136353669906516) (lf 120956816408716) (lf 120956816408716)) (node (lf 99740291179273090748661770) (lf 7305658325498614562824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023651) (lf 810731502924365848))) (node (node (node (lf 4630683653) (lf 11543199788) (lf 4630683653) (lf 4630683653)) (node (lf 58827026571307) (lf 137999716098084) (lf 58827026571307) (lf 58827026571307)) (node (lf 122610110881943) (lf 8560262104693537964044) (lf 122610110881943) (lf 122610110881943)) (lf 3227925)) (node (node (lf 1187857) (lf 98964502954036) (lf 1187857) (lf 1187857)) (node (lf 65425170161703) (lf 1130534358420930582) (lf 65425170161703) (lf 65425170161703)) (node (lf 1843297) (lf 738675003700281370) (lf 1843297) (lf 1843297)) (lf 3457383)) (node (node (lf 7896026205551422750854) (lf 737344) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575905) (lf 1130512370872401982) (lf 4362575905) (lf 4362575905)) (node (lf 61030076801067) (lf 999903577189630000) (lf 61030076801067) (lf 61030076801067)) (lf 9329164346)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 7453340364479616499720) (lf 112713566560397) (lf 112713566560397)) (lf 8121147479) (lf 1080947480969347096))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (node (lf 90673421238057828838834188) (lf 1130507969201946632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526426882133) (lf 765693303735009300) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 1812111379) (lf 100064014368822) (lf 1812111379) (lf 1812111379)) (node (lf 991287) (lf 138000118136864) (lf 991287) (lf 991287)) (node (lf 1859779) (lf 118753161773088) (lf 1859779) (lf 1859779)) (lf 3449251)) (node (node (lf 5972959257) (lf 116556688949312) (lf 5972959257) (lf 5972959257)) (node (lf 15235342531) (lf 1130522267282505802) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 7674737351848366751806) (lf 1957999) (lf 1957999)) (lf 1117004867103031372)) (node (node (lf 2886000675) (lf 9150548947436481200212) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 7969660049559096819724) (lf 7449731143) (lf 7449731143)) (lf 136905708339416) (lf 1008889885857890328))) (node (node (node (lf 1155211) (lf 94565114265644) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 76973666074636) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930329) (lf 8781587009179482718228) (lf 136904298930329) (lf 136904298930329)) (lf 3178821)) (node (node (lf 83417800140907063963435012) (lf 1116992771602710582) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576050203) (lf 1130514568150859812) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273252903) (lf 1071965570347876384) (lf 57731273252903) (lf 57731273252903)) (lf 3506559)) (node (node (lf 85232590831888008332066826) (lf 1117019159478976576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736546106338197510) (lf 666607513789169672) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856946225) (lf 8781623070961850581072) (lf 62129856946225) (lf 62129856946225)) (lf 9329164394)) (node (node (lf 810742502000967812) (lf 1117010363385856086) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5839167571) (lf 7674539165976971395084) (lf 5839167571) (lf 5839167571)) (lf 69826975227967) (lf 810733700873879580))))))
set_option maxRecDepth 524288 in
private def p22549 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c443f8dfd00c617dc03d827d1c5e0cbc19882b1059202dc0d281c5037a067c71d825b1c4a0f84062825b0c1e2a9c55283410c2138965778ad51c4a18460c987ee8c1f016413e807b016218d430886431c56049430780e115a938ae0a0814702962a547188e2a8c1f0164092812b001a0384219860f159e37045684e3b94ee29cc5468a75019e01640a583e11c7303847134e37808a367a71ac0451b59387e70f80b09c6701140374e2f83e221fc7178a809c63010c0354e2f84fa01ec570832f0662030c16481a5038a06f45578b37159224160a583e1032637fa43fc87f03e2217419881a5038a07040de832f05622412716ce1b016138ae02c8ac114aa0384065814f1c4f389c0584e298db2190a712c34115dd388e031806e9c37190c36c8634920b01fc70a81e50096018c1068e231c4a143c03785a70b3a116470d8059046629545298a6314b629ac1a083df0866052c482896102f2383a713c6371b7a0492712c06f046608d45364e239c2e2b845648b1b155e2cdc13e805901c2052c1f081250c86184431a80b1019238860378a5c9c3f18e4337c2910c27184c3374e1d8466294a70dc23314a1386670c8ad5036e2a9270cc1af03662aea70bc07900f62b1a56dc0d30196299a43fc87f06612a5e372864090ff17d403f8e1504d2018c0f880b7034a07140e081bd10fe01ec13e8a971c06386254bcaf915522b0c56d8b01019e0f8454b814b1bfd2a5e03f818f032202740248a969bff01646ff4def9bde187a43fc1bd038207140d28b1b158e2ab45938adf04ee01e4070805907c2033c05886350c22190c70b832e8ca31b1c328460f84fa01ec1ed854110fe0924332860f0c6602c40678ac1091e2bba70cc227045a297270ac1ed04a9381627c838483e338547088063160607c442e822d1c09384670a8e109c2f0ac40a581249c2b2cf470a823314dd38560f8804b10d1384e02f806a83e337f40f84e119632085c5814dfd8bea37c6135826f16a3020c5a84dab84de2d460f382548d230ebc6e083bf077a2d6c5a88b6b00ba0f441a2860b16e212e425e84bf085236aa325c6e50d05182e1e8805d036602c431886350c16184434b868707ce129c1be423f8dce18ca0f8c1f11bee2cac03d8af31be20cc405b80b9038a07040de8b71157e2b646f4814b1bda038411f80c3019203445478a6f16d6010405083af077a0f045b28b51091e0d1c0bf839d0ca21b1c348423f81c2016403d8dfd016208f411f893502fa249c32584a90c1619540e94dfd81c201646fe4e0f80f609c41a080cf1c15383670080bc9c1707440588e099bde1952703c19d02c601b2702ca6f1c0701040374189810206226f6cded032601fc5474e018b521674030806305a637926ffc0e1016237f631886330c6a182c30786110caa193432181d302fe129c0934dfb837a377a6fcc6450d8e198231ec6e70c7937de04182509beb0ef41d44df38df21b0e37686c29be306940d381a915b22afc3c8c0811be107c60f88de50f2137c6077818c9bdf1b943184ded831e06440c98aa3151e37ae024809c9bd30f741ec8de796b637045b24de581760cca3c8c1f11bce1e446f28a6e8f231e440374de7816e0cca6f2c22d04422c0c58c8d8b80c621be0f2820a90d3017c43141f183e229bc02f886883e307c42ce85e103e214bc110822d16322c0c368c06303ca083230ec58b0c33186436841f18c3a07c443648698f22218e037885d816e0cc23c8c5f50b4a011402384f483e30c6c2f481f108b6148c43785bb0c0e1ace6c585dc8c3b07c422d85f50bd2169418d84ef10da1e44435859107c60e9c431886f10d22d942dd83970c0e217437a83ef0c3a219435984a909911e462958b7283e307c43c84de3803a373601781fe8f231e444364da1808e367a430c0d500dd185e37a86fb0c3a185c36586bd0b16086c28247919b4207046f18b6d0bee169c1798791025e377c56c886110c620fc22f817910be37343f84de3826a0bcc3c84ddf810206326d0cddf059236826f0c0630a1e0e2c017820c9b432db42ed8b73157e169c2ce8da108aa2d6c21788609b43018c2fa85a50a1e368410681e509e9377e2d4859d05a507c62ce85e283df07bc0f885b08c37186c3714ddd826a0b4a6edc5bb1b9537660868dd7852e0aaa6eac5d10bc537466e884ca83d707ac0184dd38b9e11e42f14dd18d421bb435a4dcf880a11cc24f8dcd821e10826e5c5eb0c111a8e36f86a28a6314c46e4c5cd0bc11aa637b86a89b8f1aa437b86da8bbf14c42ef46a78dee1a9a6e2c019005a0de2127c08303ce093a6e1c05f00e13706042835b075936fe3448dbd8d8e19120f5c1e903d616c21c4c065071136ee04283ac9b7303b42074db789320f226dac59f0b56114a6d9c5cd0bc90fae1e783ea854f00b41ab835902420a9c2d84db181ce04726d7c499079936b602f806e9b570df41f38da98d06115e372869688a3115c2d084509b4f17dc26c4da594ca123c53543a7810a0d541d34da380ca36861a9838a9b3f017c6cec0d900dd0eee02f80d900d90e9e1dd83a69b37102c20685af055236660fe81f70061365e25085fa9b2b17bc1cb854b1b27124c2f986a91b231bdc374466d8be619b436986f09b1f12642fd4d8d8b5e16840dd81bd05a1362e36d8d898dee1bd26c3c407081200c22eec5b30bb9) (ReplayFast.packedGroup 6 0x3a1632d8645034a02e402b8149024a04ac06d84a70316063c0e94e518c6e38c636386769b4b069405c8057029204940e880db1b49387610e8b2c9c1302c470481d69c0306f43c88def843a2b4a6f2c3d907ba2ad46e08ab29b4b063c0c54af9837a2b8c0a480c9037e2d1c0d2805715f22a7c06e812708662cfc6e08b4100fa2d461ec80b095f306f457180c9037e2d1c0d280b900ae3a440748a83031601dc0c780b107b20f4c1ee8e7716812b4e59682bd155d15a613c81df00f618dc33080b1040e13e42b485791bd22dc2306ce290c9d08fe74d890c8027004c058823f0c1919ae358866a95272be45a88b1a944f289c56c4a9180c2070c21f813a944f0bfc5954a09875a2cc2346c67b0d19259672880b092b718cc058445781620fb422b863091fb032456e48fb81be03745628791155523de58d82ff165923ce0418e1491e3013c462c1e503fd188e02b80c1011a01a4311862a9187038409248c185fe091a45cc403094e1252449c07b048d186e30d80b08f3f01ac3cf815700ce1e442d4859d02d63a14168483180ae03240d481d1024a1fa6714865882ab377c074879102a91e7e0ab879100d616a42ce82d11d0a1e7c0aace8f15220554553479f8b5216740ab879100d60b4470082d31bf600ac1068e8505561e7c17487e90fd714bc2f04701837a0cc20abcac91c3a1c040ab8e8915251c065648157152601ac56087eb1062294c0b481631b4a2a9411a834115ae1c044b2483184662b223f5cac91c3a04d456485a90b3a169c0b48da505a2115430787ad8a2e15e23d2c6450d8e1a241c1477f8d0e0dfa393c5a90b3a0b3a385c66b0d6218ba380c06315a610a42178acf0a1e0e3a0abc15701f617dc38082e105d21c2c0ce8985102a11f407e895a8e1703ec2fb859d0b4e10842f189f101fa0674418470181f616a415588ac8c2b185434e415781f61c042ce815705ce0ba4152870b0fd22b0c2f08e7f14a6088456281e50a5e08320abc79f02ae2b02380c5a905551aae2f986dd0dda1baa33ec0b11bde01a2339c0190082068c0c5461b8d8e18da184c309154e0574528430982a2053452a4305816e02ec718406b80d63a6c74f42938c361a92035c293126a233c3558293119e16a415482ab00d622e4565406b8e6e1ce4074818b021a01ac3d642938fd61dfc39385a90526224c15482ab1d0a21bc45e42938efe17a41848293060a19cc33e870105d223ec46082e70f49230647e859d0bd2178c23c847f11e2182447b47eb8efe23cc74a8aca8eff23cc3bf832f15961d3c2d482dd0d561ef43f582aa917b369456448b99bca0ccc0de81c1154a0adc4378ac48fd70404086818a8d5716742f482df05ba0b643cf88bd1186178c23c847f1172230420184ad0c12125437c86ed0d551dfe3bf82df146901ae0748e850316377c7538117016e2b8c035814914bd1dfe3bf8a1d0b52167416e82d90bc61fac462847908fe0aac50484b5144e040408684a703162b52479c32f0b3a0bbc16d82ed11f623f447987a50bc611e423f88f1096a12b45a34ea98c7202c2753cacb0f222ac2350c6ed0d413a9608682aa9d470eb45a04ea184aa2c7274dce9d1d3624d2444c84511120c7c42a4e9f921a3a7674e831d0646261a74ec8fd063e236a74dc321119d18262e184ab0c113a665a083db16953a5e04082509d2b1e442d4859d05a2236a3c8c1bb0f213a460408e909d270204019803515062a7c748c0e90332062a747c149028a2a52374c6e90be5376e2c685768deb1bdc37a8dda90c72b1c2a08ad0909f213c3078e010436089c1198af514b20114431484f909e0cc26d2c21b15892bc66d28a52909f16742d381c1038a15e471e85170a1a1164578884e9d1b03847324af1846a0d04578484f90b6214442784ad046a2dba745c27104e62c12744c0431b85399e1ee83d91ccd3a1e1148af49d0b03a46fd4deb816e02e46f54a759d0a3a1c538819114e93a1e0cb819315253a1654a8ac1032a29da741c0cf14ed29e653c8aa5034e2a9a740c24904bb02c411f866484b3097412c8a7c9cff01146e14e7d87be0f6c1ea805f077a2a1c73dc04110c139e65908dc1163d39de1d483bd075e00cc0474e7583be14041034e738db2197a738caad1536296c737c145024939b610a821d14ad097612e825b15ed188e36c86229cd729946e08a629cd30f6c1ef8e67961e37045864e6580b202c470d812c9cc710a421984bd162919c637b867095b7032c0628adb1bea29321dec0851b820ea454283bd16a9398606780cb14a929e60d481af1581096612c8a789cbf2c3c2808b529b231b9c31446d58b3617cc6c886d49cbb182472dc5f31b221bd272ccb551c562da2377c6ef0be5381e7038e4e9caf1b9c3324e558ac6285a729c1a7032602c40478e518c621b943134e4f80fe010404e492f9262158c4974e0780c217dc7038e4d8bee010402181a09c970f6c1ef8b528c2b02c430a863a9c9318d40584e4781620dfc31a8e458db21a1a721c05b00ba2c32720c50106920e126fac07f1be938fe0a0806c9c7b16a42ce82d3065d38ee1a48433070938be280837e9c57112c25e4e2587b60f7c43fcb311b822cba308cdc116ad183e43f8dfd1bee07c4307861114f9241632181248c232c6c062807704ee2b7c1978331059206940e281bd155a2c9c4828ac68c1f)) (q (ReplayFast.packedGroup 6 0x69402b83e103b60afc03c80b10c6a1b643438249069e2b745848b0f160e180c194434f843a0cde10c8a9286530cf42478972857f02a415c41db8152076c15cc3291589092605c805707220eb4017834304aa2c147178e7883b70f842b481a500ae01e405886370d8e19dc31a86d90d0e18cc373868f0cca18c43728627050a070405c85a50b3a076c6e083a9075a14841d7834304920d541f18df505720cac15f8a85032639da195c079161629ec01c8193011d0afe02b8e2e8573015c15c424981720a140e083e1034a015c03c80b10c661b9c332868f0c6e1b1c33b81db075a0d0c6e086350db21a1c12482b995ba38bc573424995f20a142fb84d5017207041f081a500ae01e405886330dce199434786370d8e19dc0ed83a9075e18c437286970c4e092430182ff064e24c449681cd098a39dc2808b1084932d0c26283e683b701e41f081a50bd20d4415c8b0903b6291c5a0848f0a82249c1248a1d07420e8c17c83010bfa0d3a15cc5e90c060bfc193892b065624d419b848f091a14fc29c8b0f14920afc15c86d486a30d4457148fd8a82249a1a8cae905fe15042478926850b0a1447e434f8aa60d3c1a886d495f30a140e188fd9c022aaa47dc3db07be3a3a437ce51016120c612b8250850b08841424769829e230a142c28515b9193e74a831d064224aa311c8d512e60c8c4834285850a048c71e4285850a1da431142858ed2048c05481c7050a05240d28057158a2c2407088c30c9e20c43218a7b031e064436c8a990cea37ac4378b0504f623d617f83248ed30adc3b4486f84c621ba327c0a9158a01e414281490192069405c805703260744327865b05fe1b1c582862d04a2095c019808c8c9f038403c864f02f90a16091828505620cbc6f788f483b702e40ed81df1d41193e327864d0db21b9c3218657024e074c21484bf096923d614282b1065e1da615a8b08850b052406480a9034a015c3118ac500f2230c32286c70c6e1da40588285160d1da67338b15038a1da45844623829203240d280570c4601e446186450d8e18dc330821d0432069454981df04f202c41038e2509f218a62bc8b3c8c4702a4194c21d159108c610e8b308403015c03440a9834a02e40de81bf04020ca4054862316122c5456e8231160a3a5c12a8257005600bc0c583ad031e2c3c03e86290ed30cf458346298292084c47e81d11062196c47d86c7153218b4748808d14f5188e19481bf037a1e442fa88f30c461da431483d907c20f4c1ee8de91cf215e428b8ae7167e2d545a983bd1bea09ac597833d04b6212a3b4c5f70b3a169c03d807700fa2b7c53e8b211cf237046fa843308b2135459184c50ed118a647981bd034a015c3148b1d15be032457c88f501612be64798af584ea2c6a47ac32911e62b7c06481bd163a02a431886350dca1b6432a86431b4a0cf458d46298652053c2b480a9065206f40d280570c520004749812504f638b2314c5690c4602a419481bd034a02ec05c80570c52062c015802d01b60eb409286450d8e18dc34480b104f609f41068b41169613e428b8e3b167d15a603385688c53019c2b481bd152a063c31180a9065205dc3cf81a500ae02c431886350c6e23d437286d90d8e18a432a86430cee096c120812b15c22cb40e984ab06552a5613d8271165923d60548329037a1e440d280570b52167431886350c6e1b9436c86c70caa190c092812b01ba2a5474281d309560b4447a4a9594ee3a4454a46298182188c0548329037a069405d8057011a18ac31486d90dce190c319812b016210a4219827b04fa2cfc5a58517071d188e47980a9065206fc0de81a500ae2d1c5778b27019201ec13d8623016218c431a86e50db21954321833b1b49188e47981bf164e01ec1948aef029202e457a8b611b820eb45ab802d06aa0f440c58b4f16d2063c01c8df5151a188c12d8b3681530ca40df81bd01520ad45a34af587ae0f6c5ab87ad16e102a610080b9015208c4582825503ce21be57a8229160d08c610082131cce0ca456e8149037a2c2447e81a500ae01ec13d867c842700cc01a8a7b1d222a62054c329017223cc10980a907b20f841e983dd1bd239e42bc851716a62b9c1d683bd029200b40198b2f0316096c0c78622842723cc19481bd04261a0c34386890dca1b6436386270c6a19144378afb163a2be413e8b4b04623abc5a44e0585062caa57dc2b5065121be19481bd10de0ad457d486f856202ec4374afd856a2d02109c2b1065206f402b8afd056a02ec05c8b411b820eb459f802f068610cc702821295fb23cc19481770f3e06f457e8541056a2c7257ec2b1065202ec02b820b0422079427c8e3b15fa2d6c581850f04622dca57ec5171d5e2bf41188b5886530ca41588eac9d6713e41bf4de589f20832194c791037e2aec6f281bd1562080455588f3155a09ec55380c9034a015c03d80b10c6e1b1c33b8aaf067a08dc1948abd0c063abc55f4eb1898a0fb2757c50d0af13ab63c88201155623cc55681770f3e02ec05c886f04160844554802f04620eb455e8ab50a1a150455f42018f220804700c21d155d080603382010ad303247308ae0840338043c881bd0b52167410082d702ee1e7c0df81a500ae087410c8b2d166e2b8454985690d8e191432d8e851d2a3692755c3e11bd13a5647a831f11993a3e5748dc115cd) (q (ReplayFast.packedGroup 6 0x7c45a5467f8dca19fc1b444579d9e37d459944319632087459e40378e7a02147588eab036601e402b8431006e018c4798b170f4a115c0584431810a02a405f80c1019a380412a8021017900de758831b057e1cf40428eab036601e402b80b10c621b9431380371ca610c2019c033012110c63018eb11d5601e40d9831b057e015c05886390d621b2431a86d90d0e167439e8dc10b4a148424685e9162e290c5828501145a24c42b782fd05ee15241a6c0571daa0e0c1a68430806f021403c80a91656094412a8257005e079c1d58b03075e1a4401b8091151d0c9e19c83268e7b24b4758848f16ca3aac0d980790152015c57f8b2104fa1cf45a0833305623b4c05886350db2190c3b4473d96420bfc301873f0e7a3b0405e4ed381922ba257fc48f15fd24b62478b5d019a3ac45b28eab036601e4054805715fe2c8413e80b10c6a1b643218e85125a2d0419982b1059237944618ae8925b2d9417f860316ba17dc26a8ae9098a24b23b4c221161e0b243b48de49da30acc5874eb181523ac476880851b820ea41d68b57075e0d0c7698b691db302141d680231d1d3b4e1e880cd0aee15e42bd84f907d236a476a4ed19da23ac42bb858d166e08dc5b74ed19d622da47698b271da23b5e0d38aee9da315e427c8eb116c202a476c8b4706663b4476b8edb879e015c1a4837e9db315e427c83cf019a01e402b827b016218cc31a86e70db21934332868705823b5476bcb570f5a142c58a822516dd3b5602b837e9da73ac47504ed185622d841e780cd00f2015c34386890db21b1c31a8645016209e458a82c915de230c6f24ecf81960304540477f80ae1dfa766cb1b043a2c12765c0b10c621b9434b83e89d932c4410e8b329d8f2c34762c21d165d3b0e10e8b0e9d63123c0548eb10aee3adc2fec5770b1a17f273bc08304aa008473b4ec196622c842fa80d715d22a1e543826b1d7f096c1944e778bea020c1288255017a079c73b4ebd87a6033402b83ed094e0e0a75dc37d00d23ae6214814102753ade04283a9075a0fcc75ac023017917f62fe8b309d6317d42bb85791d5f14b42cb4ead84422c52750c0830493385412a824916293a5605483309d2716942ce8ddb066615e4164851e9d1f02141d4857707e602f2742c221161d39de06b826e9ccf020c729c255005e0eb2728c5a50b3a020c70a85770af2163428f4e4b96422bfe0418e1504aa2c3c0f3821915fd38ee3d68b2e9c5f2dc42198abe9c0b2a346fa8b6895072a3c6fa8b6a8c172d1c5a18a83091e182a700cb2714fa2c8c2478df5164102a62b480a89bdf2d6c573861507aa064c1de4ded85820e8a6f4c63b01612a1617f85e90a82123c24882c1126a092c126839f149617fc18c8a849bcb2aec2478ab49b4b369413d827d167e1eb45a54da591e62c7458f87ad0f492d8e73c83db16552c2e3d28b0a96b33abc3d6823916b12d2659f8b471b82123c5a04b179cf2123c5934b0b963a09f45a5445788ae0eb257dc3af07512be61d783e6958b05140934a9380ae0524093443188621b52542c1e303c2154c36a4a478f3e218e4318ad8874715041d14a0985fa0bdc36a47a584f6381222bc6350db21a1c1a1802f00ae0ad66f2837e83b7131422b40a983b602a40d2805704662b2415a8b2d038207143078ae1155e2cdc2bc87ad0292038427c8b2f07ba10cc3d28126856b076c4798233163602a456485f70bea0bfc15a8e25167a15dc75787ad0b2e2cbc1eb8b311bea201e570819f150218a60c98806856b076c4798233163609ec0548ac905fe291470b81a500ae17a405886330dce1934332868f056a2cbc6e08b3105821eb459e8541126a249c126824b073e17fc248800d03c607842a9817d07370c6436a42c184f60bfc007801103060e6c12642b58152076c4798e1704662c6c13d81a500ae02c431a86d90d0e02e415a8b3b05820dfc1a1834914110b0627c84fb0c510ad631b86c70cee18d436c8643015208cc56481db034a015c7578b3d15c20b0459b81c3155e052407082b502490b064798b1b04f60bfc301833b064d0aee16082bb0da9241636c89049187052446146159c962d6c1eb8b648c2318c4058460b9bea2d022fec23716c50d4611b8b4886530cf417f883c850b2a5413a8b1c83b702a40d280b900ae17dc57c82850382076c2bb857b06520d445628add16122c54733807901922c1c19e8e1f046e095c58b82510b1a2c1426a8b110a7f0bfc262890886a30d4457c821d166d0e8659d850b165d0d460ed8577043a08945708b3b019216341a883d316650d460548ac900f22b8419481a500ae18540ed85770af62cec2c68eb116650ca614281c1065209fc1398b2c86530a140e08b0904ea2c1a0edc2850382076c15fc2bf05020a0c58442bf963209fc5a541db8ad20a140e08af90172076c58c8af316962dc415f8b2b04aa079c10c8b02857f02a456c8079034a015c6f480b10c661b9c332864d016e02e417f81df048e095c6f6817d0302003c000848f16ca37041d48b5b075e394c5478df50c162daa0edc569050a070457c80a903b62c545a38ad5057e2c9c17f832907b60f7c1a7c61116c10ca615f8b2703be02a456a8079034a02e402b80b10c6618d437386d90cca1a1c126854116c237041d68b57068638ba15fc0b904aa09260f382191601076e2b482850382) (ReplayFast.packedGroup 6 0x10a404283ad06aa0d0c1d483af1b8208a413d81b100f2015c05886310c6a1b9436c86270d2e1a1c2188b4d00722cbc1f383bd04b60242008c1b1006602a402b8011097a12e421484bf03c60e4c5a98e2b087a2ad45af80e102a2049c32086e50caa2ba40eb833d16610e4e01982290022078c05484b905fe0f6c1e783930732248439b8739044a2dac1a5c3f101790b065978ae704970cf448642258bea15dc2bc83ef16aa142c2cb41e386f60f5c1e886150bfa2d72008c22904f606c401980790152015c05886330c6a1b9c36c864d0cca1a3c321801103c607745a98e2b156a12f40708429087a049c0a88b5e83c70044114827b00f206c402b80b10c6a1b643218033015212f421481e316b21cf4112803716a638ac55a41e3815212f4214805716b6078c21e80e1024e05445b64225806602a425c84bf097a10a4114827b00f206c402b80b10c6a1b6432186330dce199431886e50d2e0bfc252873d03be09341cb803703c608942b9857b07d608c41f789148463396455b4225843a08941d041e396b638ac55f4037836201e401b4011845209ec03c81b100ae02c431a86d90d0e18cc373868f0cca193417f8033094a02a42f4823103ba292425e842906fa19943268079001e00441a5817d049a091c18c85391b25077617f827b036201e42f48491058215041cf824d0e72092c49a83af0aa600340ee81e303c2095c2ff817d031e0c6404586d5147628fc02580a48ed315e42868596846308a413d80790362015c05886310dca1a5c01980a904622d942bb85fd097215ec5ae860b897e0fb2118c22904f601e40d88057016218d436c86870c661b9c332864d00660b041a64229836200cc03c8229010a0eb4017823104aa15b605483911cf20f7c1e88b2b1db22c8a118c085075a00bc12a82308863015c1be4231815212e425f8085075a0d0c1d483af0722015c73c834d0d061a1c37286d90d2e18d41f380b116463b643d2422980660924218822907be0f6c5b180831c2a08c4734422988620a0c0d8803300f202a402b80b10c6a1b643438643045223cc590856d163e38ac55684bd01c210a421e812702a22c922b6c349069b02a402b860a845310c4019834d0ada00cc0d8828300f2015c05886350db2190c114873d8152015c5868e2b155612f40708429087a049c0a88b128ae3015c5698b35155e05440954229815217dc76284bd097239dc114456d850606c474280790ada15c4583460b897a10a41be4571810609540f38e868adb0d2402b80b10c6a1b6434380a90ad90d3614180790362015c05886350db21a1c0548b21160a15c458f8e2b069a2ab22b8c0a900ae0d242b6c501070a10a425e44318066092459580831c2a10c21a6c4bd01c20af42148e64849306c403c8057069a23cc3d68b1f091a092434386d90c6a2bd4058434d81520e9c1a6848d06023b32246c45716a62c7c1e78e5116a9115e1bd83d707a22c847288b5c874f09d413f8b06869b02a40d8807900ae02c431a86d90d0e092476384bd085206c403c8e2b06022c1401b8aac860317d42bb85790a1639dc2cb4249815212f421480571c960d241be4229887a136201bc0e1057a3992019ceb1006e0c046e08b57049208a40198b471dae2dc413e83df00f202a402b80b10c6a1b643218221162a0ccc15882c915de230c55d4033845201e40d882ff006508a606080cd1c0900ce5b8827d1b822d5c1ef808500ae02c431886e50c4e2cdc114832716d237d40198a8c864f17d41f185830b2a24dc2b389328453015c05886350db21a1c1bf823704520d145b78b0109d62d3a124c03706022c9c0428248860300dc18080c915dd0c06758803716e22d841ed807902ee02a402b8301168e3a84593827d04422c5419982b105922bbc0ad8e191c723792180ceb1006e2dc41ed807900ae06c414180b10c661b9c32686650d1e0c044798b270a820bfc542824d001a05f2180c0371d590be629e86d4806f3ac439e803705f20c0419380c1019a183c3054327806e3ac439e82f906021cfc13e80851d5606cc03c8057016218c431a86390dca1b6435886270d2e1a1c364860f165a2d2419380330c150c9e3b485830ada021402b83270ac20d32193c08500ae0c9a1a6c3ed07d2129c1d7837d06860eaa195c561138d0c060d9807905fe0c0406080cd06562a0a180c3010657180c48e43279daa0e0c1a184a715f20eaa180ceab04f6015c05886370d8e19dc31a86d90d0e18c437286970c4e37045ad8b3d06021da41934301810a2a0c019c25b15f600ca17cc73d05f2032c066845685f300dc7588a2d0e7e09f42ce873d1b82169429080851d5606cc03c8057016218c431a86e50db2189c34b865f1d8e288c17c8aff1bea0e9c1d483ad075e0d0c3bf850106562b7217cceab00f206cc39f827d00ae02c431c86b10d9218d436c86870c621b9434b848d0bd22c5c2808ebd126215c410e854906020be4522834c962f08cc5834a238cbe1a1c04280a909521da457f8eb707520eb40118343017a1dfc1f885670aca288a57fc27d0152015c5888b4303be140419982b1040d28b6758873d006e0bfc2188603126a16746e085a50a4224c42b089370bea02a475b8594925b3ad41d6476980ae021425684a906fa0f9c1a183af075500de05480370ed223cc1988b1c8ed33b34733873c8e7f)))) (q (q (ReplayFast.packedGroup 6 0x18d437386d90c9a199432182c1165e21fc1808571163623dc0718b3685832cb40d8803316660dec728806980d22c6a019c3e300660f441ea83cf1bce10c41604033846600cc1f583090c1e38447638b07066e370459880110a8226b2184c3e30bea0fac2ca8033002201e405480570c160c244798b0b0c8206c405886350db2190c1de85830d2224a41d082ff074612f21dec3eb061223cc585807900ae004401983e30bea16543058641036202c431986e70cca19340bb863a8613182c1f185f507d616540198011015218a429c81b1035e0ef418445398c160e4c1f582bf00f2015c05886350db2190c30583e30bea165401980110a721a4410e873d162914e61f585390c15190639f8b3f163a160c6e086408c772cac513863a8d23160c3018a1e8c5316942ce8b5b0a421a42305c3e30bea0fac2ca80110c1618a22b8c0a9097a112c214843d0ae1182e0418e15160e08ec19b43eb80660f8c1198b2f0f5a0b021dece2b15610e4e10e8b0880670f8c00885a50b3a17d41bd83eb0b2a00cc3078e110a421a443058b070a023954509403387c617d41f58595002202a402b803311e618a41c981b106121cfc25e84b90b061a4421484bf07790e4e1f5803311e62c2c00883e30bea1654314807900ae02c431886330dca1b9c34b868f0d3a1cfc58e858307261dc41f48afb16811a761f5803311e62c2c03c8057016218cc37386650c9a18c4372869700220f8c2fa85950c5202a434e82ff0c751a765958583143e0fb430184bf09722c9a019c3e30bea0fac2ca837b002201e402b85a50b3a0afc2908033016206c439f8691165900ce1bd859d0b4a14841f185f50b2a02a431a86d90d0e00cc21484bd0d0214e4348c5830c151a061bd859d0b4a14845968b07167a2cdc3018501142d0fae1f1818304660fc20c1c5f507d501a603c8057152a02c431a86d90d0e18cc373864d0c621b9430f823b002202a447b87310306036c007800101c20df40348eb9155d19065a08541143118ee0088079030624a4006828b048d18a647b8b3d124e24ac2b189288c432cdc2198aae8c17287c50c8567142915ce59683a91679089615f82251c2114e610e8b1887e3088458343a985fe180c4954229816208a431943a58a7a14dc36a43a38852015c58f844b087a2ab459280e102a2049a1d0cb57164e2dc46e082ff11fa2d821cdc7e903ad0e4e1a483a2864f287450784ab13f50c260d881b3168d039600881770bee18545aa8df5033e37bc40d40e383be249c49581810306091c29d85430c020394071839a84531b9c347415d810602f2060c085075100ce02b837b06fa0e0c1a183491b76397c5b240118152004401980bf019203045718a7700fe3832019c0a9066200cc479815d00222cfc5968dc10f5a0a1474c83928067057401980a904523b1c7158e3c845308a42af815d00222cfc1d28dc11d3108a6008873f1d2a00cc00880a9097a12e4193815d097e10a403c806716122cfc596822915c6370471583011d160c240d38b4115622c741c9839901c2077c54986410c8a1b9436386550cd2074c0bc824c864f004401980a9097a12e40ae832716b21cfc1ea88f307c610a403c85f707420ccc15882c90ae6136421e8b1f156609f474643a1802205741938b590e7e0f546d28392864f0f8c01980a900220c9c39f83d507420e9615f8392874312e425e85f70b52167419984d9087e0b4a1c9c15d006602a425e8429002201e402b8b3f1c5610f45588b4501c206bc0a883518162386c093432787c60574160c5f50aee15e40bdc5970a46142c1c983a082bb00cc05484bd085212e4008807900ae05ec16083270e7e183c1ef8b2d04522b8c13b81a702ba02c431886350dca1b6430f868700d200141be432786f600cc05484b9097a00442ce85f50b4e15dc2bc850d0b2e133c22a8e9306a22cb2160c011006601e402b82c10e7e0f7c1a682250d0e1b6431a80b1034e2b8410e8adc858305ec1bd85a50b3a15dc2bc851f0b1a3b22114cb43099e2d120bdc033015212e425f84bd0852004403c805707a208a447985390e7e183c58e8b2d04fa160c1f6869b0d3a1b6433d86870c760e0c058817b064d08a61e88033015212e425f84bd0852004403c80570c161cfc112822902f602c416083a4845316741bd85a50a4208a41f8460b80ae14e22b9c177034e29e457182c9066514e61e885770af215ec1dec4f907790d361ef837b015212f42148057069a0d0c1a48dbb1cbe0e0a1a6c3df06990fc61ef892f077b0e0c6d483ec874b0f7c1bd86310c6a1b9436c86970d0e0f9c1be8383075e0d0c1d28e5e8727087458642c18c6a1b6434386310dca1a5c02b83491db60df42808429160e12d42c1860a845314041938b06844b09dc1408b06802315a400841e38a82233a0eec64d0cca1a3c0ee4011806602a42fa822904760bfc0088391010a37041d484b903c60e4c1f88b2f08620ef411282c1010e096c6f3856b04d62122218c5f507c60f541f58de687e3370476343698c421b9c34083688727078c01980a9002208a417f827b0bea0f7c1e88393051a3b641f5c7690aed0a3604280a909720ea417f823b0bea3b246fa83ef04d60fac48c883f051a24021f5c5f702ee201a1c9c08501520ea403c81770bee1a445418af3033e18a20f1c0330152004425c84bf097a) (ReplayFast.packedGroup 6 0xb065538ab7047629ca15fcb2315be2c1453e8aad0766064c15e880285732a345778b690477064c1d98808846317dc26a801115e229ac5338a55098a24920f1c8cf119a0e5c465417b85fe078a0abc2fd05ee17fc36a41558042006c037414592ca0242071c2fd05ee12442ff83a48197180417a82fb07e5019e5b885f709aa019c5b540a990c6055a033c2ff075224942628af2806b004452a80d114cd004674a8011015200d45658081031a00b47518011006a3a9c5658081015206340748a9f028a036c00f802b0ad21e7c03e8067161223cc58e82850a821cfc03480cb03522b8a065c05702aa02c2034c3d70f5a2cfa033ce1d006b0044054803500ce018c479828501c601a40d584570f222b02034cdc1010a004405483bd010a02a40bd80690195084e2c183e881970044054805715922a9470b8ad901960f7c05886350db21a1c6dd834306fa10a421984bd15a905ee00880a900ae1e445648e1715b2032c1ef80b10c6218d437286d90c3e1a1c6dd802d06860d5456680391d75038e0318e8f0305019e033803480d3063401683ac80cf00440548dbb005a377c15c403580221e7c0bd80e311e60e4c3c8833702f6038c4798393010202a40c680e901b600ac2b4879100221e7c1f887a5006a015c03380691bce2d4c55a8aa11642051403d821301623aac2b58b61097a23ec21e833d02da1f0a109c06302ab015c1a7406982f6038c4798393010202a40c680e901b600b401585690f2200443cf83f10f4a00d402b806700fa0c0403480b10c2a0f641ed839915462dc40a284bd087a2bcc0b6833d0f6d01a6008879f11e60c04031805700ce18d436c864302aa15040348e7082ab18d436c864300c6015c5518b5b028a049c11b842916e6143c1c640e387d61e4422b803501c63b0c43f40e382f60afc01a83eb00221e7c071823b02aa09241ed83990581055674b825700fa0204054818d01d2036c0c4818f0ad21e4402b80b10c6218d437286d90c4e190c0aa821d0426023453d82631d0d055602b8aaf153a08c458340e3810202a40c680e901b600b400f879107460d3201ac17b00221e7c1ca88f307261e442b4833707260204054818d01d21e443d2837b0c2a015c0718155006a2c820aac0810152063406d87910f4a00443cf805700fa0c0405886350db2190c25e842902aa049a071c393010202a40c680e901b61e441bd861500221e7c02b843100fa02c431a86d90c860c0407185411c5e2b1455140e380ae2a6c0718b2686030c0455f443180ae2c8455a8aa116c201ec0a2843306a10fc65988b1b0a822cf21cac3eb0f22115c1f580a90b5216743c882d706f6169c1f884bd072a12e21f8c17b057e0fac04087910ad202a40c680db01d20dec30a80570a7202c431a86d90c8610c40bd82bf07d61e4404080a9031a036c2b4837b0c2a08741f845398b4e16741bd84590b4a148403e8b65156a2d8472f84330ed90fc65988ad3155e188403e8e6482f7004405483f102f6018c0c187ad159e02040c4818d017a03a429c417b87e20fac04080a90312063400f80e9015217d42bc8577017a05ec29cc5f70a710fce24586d487e302a42fb83f1010206240c6801f01d20fcc0c180bd0a73035c0d14457836a06ac553443195562a647318ac487e70dec2d2859d0af215dc296851e87e3004456483eb0af2143411b8ad687d7004415c4285952a0a1458d43bd875a2b3c016818c869b015c55f8b2b16322d6c0da82bd03be0d3432286c70cc2081c27c838a87470204054818d01d2036c3c880110f3e015c03e83db0a822c1454d8aad028a0af409286450d8e18dc05880c915bd0e8633f8682872b115423b81550f461f3c19187aa87270044523434f841618d41588904869b015c55f8aa304622c6201acab5154201ec01a81450cf90cde0da8abf156a0c062a08aac84630af473740e388662b12034c2b1041500ce325861e802315a474a80690022038c118824900660bfc493892b0ad62bcc072c33d120d00ce034823100663a6439f8dc107be0392118c0e300d202a4118830100c61eb476c8337167e0f5c5a043378aee02a476c801105fe17f44938733072a02f41f9891e86030c041c98011051b1c9c184423181c601a40198011015216a42ce8b4303060bfc588828d16aa37045ae83d90462396415e82d711990a36034818300660f5c1ee8b5d051a2da2180c069006602a459983011c763b641eb8b3086032cb40718069002202a42d4859d06022cbc43f83d9166e38ac16b83098c9e188a180c06900660f5c1ee8b31051a2cda071c0690066004405485a90b3a038c755824905820f7c1ed8b63010638541a780e511f6370471582d716820cf431142c18b52167439f8b2b01063854579833d059e188a124ce251679038e03480a901c62c741608e7907220f641248b26858315b422b40e39cce0c042464069846601a4071860f07e1038e0198b331bb608e459d406980662ccc008807900ae2cb40d880e3167a0a0c05886330c6a1b9c36c864d0cca1a3c3218069165e21fc16088f31bda2c6a160cb2d036200440548b070ae22cdc2b98e77163501a659681b100f2015c0718b3d050602c431a86d90d0e004416088f300d10b0659e834d0d01038e59681b101c623cc0348e3a81c72cb40d88a45002201e405480570bd20e9c58380b10c66)) (q (ReplayFast.packedGroup 6 0x2e403685a90b3a07740e182d7006e094412a818104c605ec56e8a3d15c22bcc55382bd0672055a0bdc2570b52167416b830909220e9c0d880790bd20acc19e80cf1d3e0e640bd853d0a6e078c5208aab02ae016470f856305760bdc48941e39d3e016c70f8563042a237c15e8aa882f7091c58c4157861212442f481571d3d00de2d4859d05ae0e9c0f1803715ba2b7c5798aa7057a05ea01bc309092206c403c85e9067a033c74f83990602016405886370d8e19dc11885410a7a14dc5218b05057a00dc46388df0b862822118c1b116322cac15e88f483c70fc447b823e83bb08c41ca40e5920e2434247854116e1021e03683a7036201e400880e514ca2c3c5988b6515d2016c19e80cf03ba03545b08181010e12e4125865b0d8e18dc73e80b081ab0044532805f15d22d940d880790bee3aac30180b112e6244c31881790dca206432a8e4d033e074406a8e3e83bb2ba40088a6500be075403f81e281cb01b407281dd04620604124833915e628f456e85a90b3a17a41268e2b05ae2a9c1848e9f057a12440abc53d0a6e231c0ab88de849b2bcc51e8add0b4a16742f4852115ce14044b6890b1302038c4be4249874e06c403c8011067a033c1248b1914b239a425c824b0cb61b1c31b80b100b2390c7158aaa8493033c19e81b100f2016c12483db016218c43728655049a092c25c424d836201e4067805b07b602c431a86d90d0e004425e8429006e29447158e4114c5092e25f80d50082017c71f81d68493020c1288263048f0854581423180da08c40f3801114de29545788a6b067a180c4b942318bee067c118834f15dd08c62f4833d04620d3c5258a8d0477064c40988051032038c40a423196e22a3c2478193102507760088a5d00be39ec0c0c0830bea36ac12840e580da07740c080e503cf03541d240e580da07742fb85f504d6067c0f3824d01ca0e9c15c84b9097a12fc12e41e78bea09ac2f48b2b14862b7c53e833d0326204c3f7880510322054248854d06160bf42ff82f8830300445378a5b14aa150417f824a81cb01b4118828d069a03941d3818100ce2c520eec3a70b5216741f88b07163623dc1248b3d0e6a24d4493890d0c060c840ee8e9b166e1b9c16b865d1c5639d4597406d80da020c12a81e70042006c11d80b7056601bc12342b38042006c0088e20847717d4041825104aa079c13780210476078c123c0111cda296211dc01114ba078e06a80bc80db01b40f1801114ca02dc05d8ae91c0607520f1c06d016e02ec2d4859d0566070c16b81e304760bfc701801114b2297452a8a51067a0af446341e38b52167403680bb016e15e42bb82b303860b5c18484f9074e06c403c85f70bea09ac0cf81e30b1a0ca417f82bf048e093656e8ebf14f5091e02d81df048e081c10f82bd1579091e0ef805b0cc6197c35886d90c72199c12682470732096c74180b0857f16a42ce82d7160e2b8456982bf15010ca658d8b05043e2ca2159c0e51c060d32146c2b3066d08c658282b3058101b62d4859d00da2cc459082ff059e3b4419c88c683ab2c8459885f5150d01b611883a7036201e4008828d14b22c145838add00be036417f833d019e1cac48689070732123c0588b150c6212e437284bf0caa07540eb81910326050454c8a7b009201b2146c231074e016c15984b9097a12fc12e80d7051a0bfc19483a3074b01046d643a3802229541c9c33d12010ca6118805b05660a3417f8ae106762402146c4b9097e0e9c58d8adf067a033c1468901036201e42d4859d02f2075432d86c70c6e02c41cc848d1d3a38ac16b425d8852016c0d880790bee17d4135819f07460bfc0ef83a507260ca453b825b018a2114123839904b90ca61d482ff072617dc0cf833d019e0ca4486880504b609641cc8a75008a00dc539816307750ea60088a551d7e29321d2c2ff15c22a040c9833b10090e8e0d88079163629f456f8193018a0cf40ea88151026196c1cc861a871b18dc05842b380b60e9c0d88079069a0e3417f8395051a123c577833d019e24341cc80b10c6e1b1c33b82b2872b0d3c59b438d810e0f8c700828c869b17dc2fa826b033e0d3417f838d0726123c5778ebf15190e4e4838843067a096c53b438d95c22a0459b8193091e202a1a6cb1b14fa2b7c5938193067a123c40940e58022296c52e8a5515e20bfc0724337869e2c52118c34d160a0bfc583823100be17dc15c8add01aa010419e8907091e0cdc58a42b3856623d21a7c48f05190d36118805f074e17dc15c80d50082060419bc4b9097a136423b806c8303035402d81b100f20b0417f81df069a18cc373864d0cca091c12b8e4f066e063c0c0817d01c237921a6c34d16662bac5b480cf16a10d361e780b101a60344570433781aa381a160c5f709aa2c6c56f8b2716460cf424784c512d50ae62fb85a90b3a17d41e4819f057212e425e84d9087e0b5c0f142b98bea09ac2fb84d505820bfc15c848f1016247c49289071086022c0e68a76858317dc26a8b1b14fa2b7c5938b2307660cf4262894e84630e9c0d88079002229645338a5b14ba016c06983cf016218dc363867705fe06c400885f714aa08c419e84b9097a23d426c82bd087e294215fc1931001019e24783a900cd08ee05b80bb0022380c52d41e38bee17d41e4819f057e0bfc0f182c1057a2c4456e823b14f5) (q (ReplayFast.packedGroup 6 0xe92330c3ff0cc119a61ff845d095637441d2466788ba12ac15986658996198e1a686fe8cc3117415983a50d461bea32fc4970bf5197624b841e8c2b174430a465b8ac60e4a327c0e9030d19361ad825c8c9715542cb464581ae02821dfc04d077e190e1aa83788c8316b427a4337866e0b5a31fc1f9055918ee09a85d708b118e614b86288c6f175c168425f8cda097a31ac5ab09e213bc029835706f118ce20284208c630a5c156462b86e213d2314c5d7026a0b42311c5d7026a11cc229462189c200c230fc6a3074915ce270857286030c04374461b8aaa17ea30ac5330bc1184635585dc8c1700640ff42bb8a0a0ca415d460983a212440464607809a027a302cd910d09180601d8059018617f403485ff952e189a2fec197011917ce13a833d1d5201c419245e98936068a2efc03906fe00ce01982008b3706ec07781868b1f011c6d6457389be00c2048c0c7007a0edc0484571828201ca2b6c4a101410d7e1af835d0b6115ae1ac83788ad3101420f4547852e0aa22a2c3d3069d150e00b8dac8a7b071405e453b868a0df229cc05306f114de0e080610179074e0e9808f0923364432b430389220c0a1c5c08d01fe0e2c3154501876e023a24ac4c703a5124e2c785fa892319c4374448d886604b222bc2b11cc910fe1a2837e88631a5c1f3441581ae0f04050435986b20d5c2d8426784ce17ea209ce5b07450fce0228e1285ab04ec2eb82ce859b0b342d182d487e319a47188324836706cc6ff414580ee05121f5c5eb1cb90a9e02882a6877b01ec4604069835201a21d6c1a9152500460088af0875717b42a343a98bda15121d3c5ef092505f603c817c812301dc048417f80f205fa1c0c05d07010dfe02e837e811b01dc046439f80fa0e7a1bec05d06f90e1602e8384870701741c1420780b6081a096c0590259049e02c812682530164094412b80b204aa092c05902490e7603e839c811f01dc047409380ee024a1d2c5b508290e8e2f58604860717c418143998bde12521cac5b508250e4e2f58606871f1b7c35e42c18dda0b021c5c6d90c7d0d3e3728610869b1ae435b43378d721a92194c6d30d7d0c26369869486031bdc36042fd8d621b2217cc6c70d590bde363865a85af1bcc2f942c18dd617ca15fc6f10be50aee36b859a85730bfc0d8827b06490ad62f788b8856717ac30440a580fe0292050c07f0141082e031820a851b02141d5420f80c6083a106c06304190846031821084a7020c129425d80ca0e2a09cc061027104f6030813c827f018409f407380be01ca04fc07f013d027603f809c814701fc051413b80c204ea0c3c081030d062e040818a84b301941c7425581060952128c0111cd509362e685de84970d6c1c44249802229ba123c01114d508fe0088a6884770044533423180222992115c01114c5078e0088a6083bb004452e41d58022296a0c6c01114b1060e0088a568303004452a417b802229420abc011149d038e0088a4c81ab004452940cb8022297a058c01114d902a62ae826880e31ac433c406f843608845da406b895621ea033c67b0d2500de00885a90b3a17d401b81770f220b44035806714ca2d045988ab515fa017c19c88c700e223cc590824100de39ec135407180ce2cc410d8b0e80df20dc41a831f1075019e01b8071006e019c02f80a9016e01ba054c03700ce017c04085f7031206340748861034501c6040801114be297413a80711c2a086c52c407180fa1e440088a5d1cc2294452a8059036a0cf40388a4f01ba050c05481bf14d60f6405886310c6a1b9436c86550c86075c09281270562129c18440a980221e44528805900fa06240c781d10cb2196c36c86c70c8618dc09380b108520f6425e8a6a80e3004452d8a5d147217a42fa8e9101d229341358ddf04b6222442881bf10b620f429d8543019629aa034c0dd02860492033c043010217dc339404180b2016c5554037806e23cc0208ad101521eb456783d7069223cc70b8acb158206ac3d68acf00ba2b1c13d8ac9019e02c431a86d90d0e018c03381e50569019e5648ac30af208ac2868ad6808300dc4798e1700c600442fa806714be2d045968b1d00d21cfc2a0807101b201bc021804500823934134825914ea1fd2038c067168200dc4798b1d1c2e01a439f854115c62cb42fa85951686160c1a0898280d32cb457180cf034e23cc14287ad00d22cfc02e8349016218d436c86871d6615e2033c03711e6018c008806714ca2ba473d81d480cf00dc06a815700ce01c417f818101c5039609780f881c70364711407181b223cc0318b1b16562b7c19e8e0315be290c2fb85e9033e08ec53e4067806e0354479815701c60bfc0c0806700c601bc2fb80b7097a12e426c847700e1038e2fa85950bd22c6c5958a4315be2c8c19e85831316260c4b780e3121d019e160806705fe2cdc577833d01c9055e01b80d511e6018c0ab80d90aee16340bd82ff1b3a06062fb85f500860104726804714ea0f2c405880d072e20220bdcb1b165208ac7198af682af060c01b40d591e6004452d8a5d14aa0bfc1c9408787b20f6c5b84037806e22f2036c047077500de01b8b0904362cb201bc06d074e06c403c85a90b3a021c05c8037161e2cc45b28ae900b60cf406780d516c2070c16b8ab51d3e0af446388df05fe15ac2b18b211062387a01bc087016e) (ReplayFast.packedGroup 6 0x22042a5854d10e122064e88553110123f61b684f488d711ac3e648bf88d211b43e4488f85be0bbc447446b88d626da175c2eb05c722c43e682e3129122ee16c88fc8a0314044cc89b708be268a45bc8330622225a450c8a1117e129c45d48a1895612a445b4845908a2282486c52b115d242e23784630f8d24163e4846713450686040807f034117be2f785ed143523f617088dc8e43158c39048758a463722439c8730a9615342a4887491f7016471c4885910a15342a4888a910f221c2a5854d10ed221e443855313a923de2978db291eb14bc2f24589821e068a292c5650a4a1622467c209119b0e2428f48cb8bd617bc50e488594661544443487390e6274c2a98884918f0d5414646778dd217042b284ab0ced21ce2a7855110e523162de86109187012404e44e58baa13942d846118b661842460c55509ba14b427748bd8ba616c23cfc5d50f3d1b16362838f0a090e8e2a683a91be60e8a45cc401107b0ffc4ff43a38ace17041d146d5916620f44e642a385461b52451c3ef018121ee43d8dc90af1188627b84f106ea188244ac5d505a5173e23c85cf0bc91afe2e786be866f16d419b488987de1642430c861114521fe02580a490f714cc2c843a989b6159c1d4425f8116097a431c04b013d21862b3889c90a3137429684f0909312ac16b484585b62252421c5c506420e4a41fc59d0bf520f6172894a906b14bc26e8834907714bc6e448378b8215941d14831906227ba41ac5cd0a3520c62b289e68aff16142bf8c7e9037158c2b389bc902b158c2b389e8902712a425589d8901b087468f45018a02267c2318996874f10041d384691b8e190a405c40d0b6120262568a00900f039c169480581a63b2a401c49309dd20062b089ec8f5b1eb44e147f986ea1fd60fd84f48ccf016433347ef8bd60b0436e86428e7f03f40e68c550672315a280c46908ba269a0e9c313060e1fe2001c2750005033606181d2800b033400240c7818e1402306c0e10c1917f601d85fc8e6f06fc25c46df837e061a22bc03b0e7d06262a486de80d30164034406580f201f4568807b1cce2b1a010c18b005a06246dd81bd006d00460108255003e02ec6ef8e1700c2017c0bd80d501c2019411580231b7608c41eb873700c606341398011048e12f421481af006e398422b833286c706fc1b1476d8a121db23f4c1e5041d1f3e02288c487030d141c040a381ae028a37ac1c509711ab6027812082b31bd43568cc8828f05645c481471701108624b84208f6f171c2df85c314610cae3d6832b13811eb62b2856313751eae2ea84dd0a351e962958527137d0bae3d2889705d61eba3d2c2e505e21e623cfc5b106b2139401846b38b761acc1d1477f8a1609723b8c1ed04a50d8e07b8dde83df021403082cb058e07bc2d8836300611db62cf85a50b5615b60f7820c802b02d400a856d01391da624e842483a700ec0e94767899e12da268c4d10bf5182606186088e83103c2d846f5832e0644600445180c2019437a84508e7f065c061808e83a7065c0e9473d80ca018c2e9851e8023129405d806500c2017c011801f0b4e16740bd8dbb1bbe116421980110ecd1cde02f81dc8e6b05340d481d68e671a247228dbd1c92001c093473189ba13c2395c5ab0b3e1152393c53509ba13d2391c00b07091c862dd83a28e170af413f86668d4b06bc35246ff8dfe2dfc5ba819316f91bfe37f8b79032a2e2a37fc19703222dda37dc72305b61d0237bc55509dd0da601c83690401177e1a285de82a7054c5c1415982b605640a78c42825b081c6fc812c8deb02ec25c45e18ba21782379c55b03f2190632082a88d07156c27b466b80ca018c329c4dd0a3d0016312868906fa0014100462d808e370a211c01d004600a40178d8708450ef628786d082fb06ac19d8e0a811b07bc105400385fe096c001817d0002003434140038ca61944335862d077a000c046468384e21a0a378c063041a009c05e46ed8bae16c2375c49b09a9190e2dd85dc86130c6418443b989e213bc02986428613154c04582bf06120ee2373c5d7089d1b9614d810905590e9e25483a68dbf158426d83a88db3157404d826a8daf013405246d380fe020c2ad81f904d91b2623e85e28d4f150468e44358d4e10d214ac5b5052a0c8c18143b387662fc41d88bea87670ecc1da8ca885af0b5c26543c989320f22363cd8907250f262ab83c88d83125c23886328d7b31440c98bcc8793021403f83ef07911ac612083aa8c3f10041d241398d62009405c8139027e187c35e46bf8a66179230fcdd30c3d1af601280b9027204fc6e987288d7301fc13546b79cb60e4a181c5f106160c0a358c2df05de1c8230fc2db0ea10a4e14983a48c33186415f43958c3e1bba19bc33707291ab60ca8c0e8d5707b410643038a9a090418146a581c20d4234ec07d07b20d3a34ac6950982131c67a46959ade13146794693805a19f46c3811c8d231a445dc82211a351a4611a821b04662ea2347c6f50db51a1e1d983b117ad1a162c586190dc100ce019837c82a32f7c0a88bc68d07096c046870b11250e7e2a0839e85af0d3416b468181ba03845e4435180b20d42306c1af02fa1834093467f80a600c233ec4e30cf717542d8415582aa083233cc43d04b1199e0d48e2d02550cfe19f86668cef36241d146739b5a05ca338c3ff08ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1554428857b13b627bc14a457b8936129429188dd13de151c3d382ef04cd049e2bd8127121115ee254893e894b15e42c9441180a613ba14dcea5021a0a6c4df412790e2049a1dfc7a704c70bbc1df423d80a637341bc41e99bee213c12d81d4818f00f4063419d8b5a07a448741998af216420c2c02b0c15050e1aa8030824f16cc3f7830b10c9043e0938007069d042e017802b1bf6041e6dd803681430d841464015820e005424f80a10232109405dc5af0555028600a849f020e01fc2aa80a1111e018405d84250b5613d402584250d82109c2d085af0812361c23d81e501ff0b4c16781c1027502ee08782ea81430054175810f002a127c08384250812067424f81e70332377c2128427037610140b58486807f0e8c405892e802b041c46081e70aaa15ec0c78263002a126c05082a1131616942d484f5124e07dc05d82530476075403d803f020a066408680d509b21bac0c08035090a19e45488429045605ec1e8814b13a6183411e86a4807f078c0ab803f047e104448b899b0482217a01fc1e302ae00fc11d849b097e063c3758181006a067433c8791045605ec1e880dd02860fb407f863d0d31028600a826303ce028422d82eb093613640ba810b0175028600a81070aaa028427a85a5131502862aa81071182005436a849b04c6012c0ff80bb005e1384277852309aa1364252818505c611dc32080a11b760f0a320c0b709790616177818481770fbc32240158176098c083807f0aaa047c320804b12ea004400a85fa88a311446cd46ed841a2592373c489047d0efe16f88d287470a5c37640bb805e098c00e8555020e137c27a81ff09de230405d83bf13b61b9c17783a30f4d1b9e6ec829585de11aa05dc02f003a07fc0f383bf0de602ec42d832e817700bc00e8523077e07fc43080bb04ce0a5442c426784ce1c021d1cea50b52365a05dc02f0a46128441e825303ce37646eb8489033208fc24983c3072219341b083a30dce02ec44f8d651a6a0bfc669489f85e61f52406cbc5101a3542430c1e710c20bbc46880cb1b2d21860f3885b9bb2122411f8d96907b12e425281c3037e08340ce82cd021a1e9c17787018d660b7c44f46f39102148c379898710b6263448989810a9a0c2c46246f385de27321dfc6450889099e16f826685ab0b5416643a390b227644c283a312fd099e46a84a911ad098e08386f3023d06ce4b6883d13c5061635982e910c1047e4e882ef05c222c2083c04d03ce01fc2aa870110a214b44e0849b036602540fa8267023e00441b78031017a041c0c241b3882a165a08fc3bf009a01fc0c7809b012a07e4131826706f237140088231006e07546fd81dd06a601f429b853d023e03547308271045605ec123818102820f5c0d949c19382095c20a87010a5a192a4fec5a3052e236404683530a3d27064e089d292eb366446c897493a7212c177886c93831c042968555013602541fc49998baa22fc2d843f987f2165a464c31f11910a5614a895c921714a44e048dd93fe274a14ac8dd12220a544c2490592162412491c95d063e248a4bac1050555202e2eb880a91b30a6414d8030918f0dbc46c48bf853a22fa030c06300c11c0638084150aaa11162bc8594882b013420a443b888a10ec2d847018e0213ac0fa81e7041a1a4245fc29f006111be45f87c508de2662380c09b118e1c0246cc1190dc91c064ba88d90e0204641754701893e155438049758aaa013404d8379005e25d24e9c6d50a8e1ea23ebc8130fad25de17482ef112d11ae235899e92eb095413447018e0217ea0c2c18503391c0601b8701033923662aa88d904d1236e4bb856712e9236646c810f093e079c4e9819d02d627f40988dde8dcb1b94156829900612366026809b06f200bc12a489f91b6159c46c486190c2227a4ffc9ef0da927f6077816a93f7175c206829f0b6127be08682ae93db16bc16749e1891218ec24049db929224ec23489408fc30ce419d8cde8fbf225c17387ae8faf276c25689e08fab1f543ef84ad0fad1f763f084a70fb927a617088a1914222a24f3c9e706720d0467649e79a7e0cec67047a793ce0b6c17687a693cf237416e87c08f5323fc16f88df05e21ea247fc98d05b623fa468c321063e23424e8c9d1112d27664b884a912f1274e157888e8d231a4411c823504462e72075c0eb01da16c24e8c2e9129126fe6ef819a93771e944de85291391241e17482e112910e9e1708940817724244838903074e244a030c06101760cc41664459896604dc22c48bb8b7a2812447c88f108b22ec422488f85d2223a230c99f0f9a11844d349ad895a36524c5c49b0bf525ce2d185e28a3b175428e46e988020ffc4b046858ac61a14321439987321ba24b7c47f0bc525b6200840313bd1396272803086d70dac212496b82460b3221ac4350db525962eb8ddc929f155c1e646c78d8e1b2a496c085125919963328dca926f12a425589fc80d712a403547d5895212ac3ea4935840a1412499c4b908a5047e0ce819f0092047a487c90f09dd24c6446866110f924be2058d988f630bcc3d8492b8516162a494c40b0b610fae19d83ea87331aa41cc4927822e07f41564925862a0c3c42549218512162a370c6e106521412279c4dd09e5247e2aa8850922b155427b490f80a607fa465c01b005e0de233dc4dd0cf522062f688ca90e3) (ReplayFast.packedGroup 6 0x150a27dc579004e083c0428ba1010619ac5d584fb0eed19ae5cd85411755122e346848a8cb70bfc5de44fd978613f45cf46218ab21882322c55909dd18f62ad83770fe916a627081f50b5118ae1e086068c471f543ee87e48b93172449a45218a42023416185b08c2f10f4125460d81d600c22ffc299055117b62ad81f90e61162e2ad84f086070c0c018405780ae016402e8b868a4b10142eb813508a9147e2fc826a8a0b041c1aa80368a07101431144c18d82125c2388051083d12be0cb819117f112562d089ec89230794164820a891706ac0688de888af16d4160442b885606540c88c0888572ff40cb8cc283b307645e743f1871200746d643d9989e064c62c41d9989a064c62940c38186065c22b849103b10eae0a5815b02be2e221cec1c5097907b60f6850d04190e6e01080d4871f0f541ef8c2e864b06a419243298352052c192c39b02490bee06c807285eb01140ff855b09dd0aee0688494850f137429784f084f707b41054213842625ec3e181cb1031084e109882f03921f92109c1cf039a1e3209ec1c10279080e46c803102020aaa0f0c4e3070e147a08cc1191bad06e66c3841e83130ca437e409389b6158c2dd85ed0b660b7c17786170126196c39081b903c2162c36686cf0d860e3c0c483ab0a06141413d842d0406084c12083250cea39142ff421384f606e416082f5042507862dd856309b6185c32d87210372024c17782df0bda16cc14582870436141435d838f0d861b3c0c483ab0a4a0f6426081e1057610ac24584af0d5e01c419282f50581078617d81e104270fc4449409389b6158c2dd86850bba086c370406786920f5c02e807d035e37a44ad80671cae36441ce889302f2024a069c0d30425182e2878da28c130f7429d453d81b2017c29e45ff87ae0d241be448d836e12322fec4570bfe01a215ac17905690a4e14985dc8be715743fc45a98ab218aa2ccc0c30bf9066e2ad819a878f17444b741f196b607c46e08036805f00bc34943c580b61c2a1d6c0591c4d08060d585f2807301643994033878e17e41e2400580720802000c149000a36f41d6800f000200ca2c4c0790d4914560288dc5023911462aa8592884301441bc440b88f610821e5c47b09a50e8e3478642869b01fc04283ca860722fc4054301825e0b4a171c4df06de13ba14ac7e11a7a0d04675426d89ee13c426f837884a700ec0d58608847b14542d841a1838a0cc200ac5d50a3d000e00a85550006047c008c1f905520a64008419d841a0b320cdc4e103ea13c2093c40b06c904362eb892880471edc45d401184aa09b2001c5550006004401188c110a214b426e836f06ee043408c81a1055625d42d1866a821b223c17581ff0baa373c46740238022000c0118119055e0aac6eb82950b5e1fa402f8425016b13ac3484023802a000c00889770b120b8a008c003002a066c4608127002202d4011836d0c7a04343d340238aaa2144460805309ba14b46e283790c6a00a4011819d05563a9411e8e890f4e11ac11f879e833b16a44fe41278aaa2144460805309ba14b44478127033a07fc2ea820906da0b4c16788cd03d304dc198419b8006005408f8011016a0c040cd830304a6043424487a71bae07a431e430391fe376417687ec84a702d44438015023e00442f783010336000c1d184890f4e0d3414b85471bae18f407d8e890052137c11f803f04a60c0c17687d286070c442da86ef0d460e9448d859907fe0c7c1818a068747047c00185550c19066e0cd8dd908d50d36176870c860302d44ae8859131a16d42f5898512221534305830b0601038e0fe8974816b005408f8011016a0bbc07141e99d12137c1b6823f0699038e00a811f074600462aa898b0b52004449382ab05523a946e1810503ee038c0f48037114603040a18dae8747047c1d184508c7b01842a381f7052e249c133445185e60b7c3e18dd911bd0e8e00a8003023e0e8c240810d03463a2425a889f1aa208cc5e243a38aaa0054001811f0c1a12240d1819f020a3a24040823f08a2377c0df81bb1b6a0e8c131460d9d4a16a42fd460b92fe2164488856709b61ac22c8c2ef12c1099e0d1819f020a099a2bdc2970cf907a60f481dc893f14a44a143cd9276117c49e434d8aaa200c1e6429b83ba07a407142958aaa000c08c81a1069a0a5414d434d884a16ac14a842509ea10246cc429b86ee25d4463429586de101c2124267810200c2129c84710f2220c42c831f126108f67528488828702140a1410d821a068a093c555024d066e17782db11d9049e460823d10a1000e24d849f002a047c001845b024e066c2354127893e126c05ac2ef13b5000e08f800312920bb416d87cd1bb223b2001c11f052a07f4250849b093e17dc00a85550006148c31a83f90b2e164c25280b3016a02dc06c88c109ba15ec4fe8975053612e424083590cfa1ea428a889f1019000e08f829503ee094c0fe84a10936127c2fb80150aaa063c09388c10a5a15ec6e283f9090212d405b80bf10ba354c61f8d091a6e360c6ef8d67035a000c66a412785de0a542aa849b09421294273811f0bee252c13386431bb20184371834d0b22049c3594591852e15542af88db0b2a0f8c264889f09521d1c01f457b8aaa230429684dd0ba61cf41bc86350b6200a44fe419b821a0a6c0cd81bb02dd0a5608f849b093e)) (q (ReplayFast.packedGroup 6 0x76e00c80bf1c261a4c5ba41bd835a03c40798a71059616c40158513041906ee28985190b6106b6015820a834700ac106414f805609545e8827117a50526288823c825b2f440158254814f06b40ed407386c6148201cc03906f90036000800d003a1b0c5f180c901b20eec03980a702dd03265e981ed1796033c1ad8bdb00fa0d4c5eb802d17ba00cc1d883cf01922f7c26383e70ea61a5c1a78275034e2f546fd8bc8819319e4287867c814f112c1f84073887a1d9a006cbcb04ba0e24214843d08962f7c5e3800d179e145c2878be517c6032403980a717b901ce1ea8072819309dc5e940a781b2368471a84f280e706a402c8133098e160408783ec801b0e242258bc7088e10a412e84f900be000453881a317ba029c099807317c6141c2858be5050216240068bc917aa1acc04089990665029e0d18bdd07aa2f943bf8be300e7087c5e9400185f22f7403983cf17b60f4c5f0800117b2029c30b8bde814f03245e782f917ba01cc1e98be1038a2f540e18bc7057a2f2c0df86810266131c0a6833b064901ce17c8bdd02662f2c0398bd503822f1c0a581c517c213140de868101922f3c15b832506822f4a039c2f917ba04cc039822f16ea029c5e5800117b203245e7805b034a02dc13f838d05ee05245e381c317c2131419d81d7028204b4221848d071105260648bcf05f22f74099827f00022f640068429029d029e17c8bdd026600045ec80c9179e01f403c80a717b62f241ad81bb037a2f1c5ea800d08520e22099c0d1179501ce27c822f16ea2f2c0008bd905f22f740648bcf016e097412c864d003a0d4c2148bdb0066384c03e8687028204cc5e383c517aa06f40e28bc917c2123c4c7400181922f3c000822116e900060008bc70292059c039414985f22f740008bc71796070c5f084c517be135c096842d0f9204cc4d1412d89622f7a000c2f917ba0f440648bcf034a2f2c068800108662f840e281bf17aa2f24340827f057a01e41d68141029201cc5ba400185f22f745e583d101a200045ba80b70259123600e8e1285f308bc5ba8e37179a03243584239843a2f3a117c0c90d5d081e0678bca80e702dc039415b8a1e08320aac14b179504b6103812c829f02dc1f840c9834a02dc0a78bc70382070c5ea8be11796056c06481550422082c6c5801b179a384c0b38bdf0bbe08bc2618be517c60f84301858f0a1e2f5c17c8bd882ab056c064814f178e02dc098815482b702dc0a0815b16ea055670980450919053e11c815516ea053c06445718c921a341c14239816e082c00d82390282384c0ad8b748473082c00d80b71b5a03220aac15509f202dc367850d0a1e2f945ec8571016e163c5eb82b1179608e4370cbdd0dab38dc246c207179908e61ef834501a208e41bf8bd50d1206f40e28dbd0d0212345f046cf97c61b0e11a8bd282ab02dc0aa40c981922f2a304cdbf0255177e30481311b16177c1084609816e384c00d8045041a177e5e6850d045e2f8a258c15f17950be6216860909620be4344415b82b62f2a1dec433070503265ba80c90d8508e60d2828307be08e42198be1037e2f243408079075908e601c866700f6002c5e8838509f21aaa064c23917c62dd406483bd0da22f6427c850d17ca0f7c2ef84eb17ad08e611c8b74827f070409f46c3845a2f3235ec063058e16c41ac80f31b0e103a103c22717a504b671a8bcc801b06d402c82bd001239247328e73001a081a004c007001204b235dc5831009076e1e981da8347036471a81a28d6701140d1410f8d361a5c714810e8d63085c5e74275835609d41a746af84422f3a352c6df17911a4e11c876d17c519fe1ac867e8693034402e83cf00fa2f4c0f683491c9206ac0d681a9034e2f545f08bc70d262f22351cbdf02ce2a42349c59b0bd21bd21a4c3cf069239141bf827389f2089c5e686d10cf907b6138827304ee2f445e781ed17c91a3e0a086858682075a29ec3dd0a7a2f8233ec21b179d18de1138bcc8a7b0f5c1e88bdb17ba021429e446f875e0a32235c23316e9068e10b8bcc812b02540d1444188de11aa21cc2a91bae013c08e4161888210e42d8415382a62e440a78c8e82a705840a94453917e18da1dac1370bae114a1d8c3b118f20ed45ee43b1876e0ec45ed4675835210bc095465f87a2131c1f6465b81ba0eb21a8c0510241003e1a88039001e0df2190c3211191194618883130fe1150e23f84790969004e00982ef0e8513fe20288bc89fb15dc3d5446989fa1c52231c46308be11a43b544638ec2118c3b143a587fe117c1d2432d8ab20cb227ec70f0e9e1d1c3a2872d08a3090422844fb8aaa197a228c08500fe020c040808b18322fec1cb81790e710cb624e83710699091609d82d080271d74009802910ea0972121c55d1b2d05fe35e8c4a8273300c65f819518a102262688596802708e40094075832a3012009c0130a4617843ae40678e3e0b843a84013865a021403f8075010602042a184510e061ca43be875102721cec27f831d171a2ebc5bd8bbf17662e141218241048a03141eb8349035e0384033838d00260e5c328808902fd11462a1852308a2372427d874c88a3150c2918dc90af213ec228865a89f715e4013820f09f613f232dc5790ef21dec39287770ac60c845e044ff810602045d8865b171d13ee27f84fa865b02e419645438166) (q (ReplayFast.packedGroup 6 0x160c1f6430582c6039c182813a86fb065c0be437381da1ab21b5c41b1b710d46356835109e90d8e2e886c885cb0b944a3435f87ea1652172c9c905ca22ba0cac4a9094e26a206fc05f00861832062c3d50d7500ee01d80c504b6037c0ca838a869701ec1388e48843b10a448289b708ca1f32103c21d040d0d2603d8077182d0d1e48289a6851b0a7c072407d880a01f4239828d02060d4c20f433386422472191c4b307690bfe016801d02410be62bf8c690afa31b216bcdc506a1073e0e682d6833b21740ce413f87de165a089c78b101e073c40e40f181e204fa081c103022600c216ec55112410b2e1ee83bc803f034400f42c9829a19d2069c3d501a50af61e8853a8267174c09942b7893a0daa14dcdfd05350a36239852483c3174c0f040238bb2008a13fc4050981035e06b862a805f00a4017427b8b661fba011c5bb004509ce2eb845883db07b423041eb934226cc25589aa83af013c0f5414b8352052c0eb4261841a1b4427084f084bf1a34038425d8b6a0e52125c4350bb905e60bc8398847b0ce430e4239892e135211bc4750d7d08be24b83ca843f14bc2f0421d843a28bc2b38a32843b158c2b28a2a840f28c451b8561146908062e9845483df0c64045866d04c107b60f6846708da265a0f6c7c508be1f1a0edc07b1d0106fe2b682d2837b25cc154403f852e00fa004c3db001106ee1d98ca6835b06b43d182db0f5d06b617682dd11a5068e1af8388823b006c015811c82ef0f74219838482bf0c74191894a82ab0a5c2bd84e482a715cc0fc800e813f07e437240498092027a0a8c8d9020e16c20a7c5571b1d052646c82ac82870dcc3b4413389c60e1c28d412d852e2592094c4a71415043e4fc84ab141903d65088937143d03ce0df84b681df0ba43d040c98b4216bc16840638752136c362400580c60012046c3ab02a501f6239863280730c642a9825e801f156c27a400d8b5a167c167400b81a21512004c347073d00160f2867e80032f4c23586cf0daa2f740998bcb00fa2f1c0d4805917a607b40068be500022f64285877f0c9a00740648bdb1b862f8434e84c50caa1a3a000cbcb00fa2f1c0a5807d178e0014000800b085210cc5f0800900f22f2436f85e9096d00265e5807d178e1b545ee813317a607b41e881a900b23924722800f001239fc5e782151799003e5e981ed00fa2f1c02c8bcb03521b545ee813307a20d3c32a800b08662f8421480010d1e12fc25d400b979601f45e386d517ba04cc5e981ed07a206a40078bd303da01f45e386d517ba0f445e581a90266002c01c401f87a206a40a6842f011a002c007400d97a607b436a8bdd02662f2c03e8bc7035201641ea8583001a2f6400f8bdf029a197c217810e803f2f6436a8bdd003e19f2046c14d01dd003636a8bdd07aa2f4c0f68133179601f45e381a900b2052c1a0800d17c213140468655069e01ec003821b17a20c945e782b104f501f603e86e0811b081c342407d97960014000807d034e377c5e4407d97a603cc0f68bcb02660f8c03e8bd9068203d40a08167001a075c5f084d70caa0f4c046824b17b61d2434e408d979629c41a0814103ae19540f68135089a11243a5834f00b602345e740f5979604cc1f18005000204ec221844b17be2f8426b815f07a61c243838e0881e72f2c00284c5098e1a8c5f0407d80fa059c73f863680fb19f45e5834900fa2f6a077c1a9085e00e203ec08500be00145388227179a079402280311b860d846c581ef02dd007e5e5834917b6007c7228bd300fa2f5c139807080fb017c00280470286079431b407187a210fa00fc01f17a619645e58167178e06a40a083d100ba04cc002827706821a3c72481d1098a01e40c786a517c1007e5e5834917b60f446e1800917a60074722869b08de034a004c3d10c5a370c5eb801b068a083427c837e800b0004012801f005a00145ec8009179201c41ee83d707a22f845ed8bdd051a0d2c39b407181de01c45e380f300e22f1c0948bcf056e01c45e3814f01b601f407a412980122f2407b802d0032007c012802b14e2082c10689990a121b3a079c1a9179501f6016807d1b762f6a004c071178e04a45e782b717a604a45e7800517b200245ea812d0a7a03ca096cbd300122f541038071178e06bc03c800517b2053c06d8e65085210cc1ce8be08013081c0948bcf029200240964149800a2f6400f802500020f4405e8bdd01b203ca094c177000a2f64038801f004a00ac00080ef04160ac414f80f9081a04a41ee80bd0c822f82094c071178e06bc03c814f01b603d60aa83ac801301c45e3807900b20bfc1008bca800b00141588071178e00ac10582b7179d001600c800517ba00246cf8b7480132f4c016825d043a2f3c287823717c50016016838900e22f1c0048be1087a2f7c07a8b75000a2f4a07ac00d029a2f2a002c02d071200245f0843d00e204a46de81510c4a001411c4009826600b412e84f9071210342148071178e053c06d8a71036e0f4c732807900122f245e780f5037500161038005046e2f5c3058be2825301c45e380db085210f40a8812881e708745ba40ef803e009400080bf017901c60388bcf04362f4a038c0ef179201e407980f1029e29c40d682b1059604bc16485b117aa06c40de8bd900ba068c0a48be511e60f7c5e881db1d5201c415c833b1795) (ReplayFast.packedGroup 6 0x6dc67380ad19f902be01d80390066016402281e703ca082c73f8dad0da21eac275809502820ac405f81a9015631dc6378c6707aa0edc01e814504ae096c3b88c60815706a403b80dd0bfa0eb41ea83ce807700e401980451b5a39fc0f2820b056203640f38d47185e35cc67c816918e6180412b825b0ee234b201cc0451b5a1b4473f81e504161eac0f380bf01b20ac42ea8509012a13ac0198039007613e40a080c701562bac05740c7984230a46068c3b00020d140d483df068203740348079064a19245ff84bf0d1a0e140bb842901e630e2057c0451b5a1b4402f8e7f0166079410587ab03ce02fc06c82b10baa142404a84eb006600e401d814100ee02ac62e8d0501ba0f7c1d681b707ba340c056c2c3021a1902055c0771cfe05040f2804504160ac46d680d9017e06a40558d4f18d20f7c32d40ab80ee39fc0a081e5008a082c1588dad01b202fc05b81e701560f7c056825704b61dc469940ab83520164333834f075a10a4219865501ba02ac63e403b80b205040b48d4d16ce35fc6808c3701d60f7c1a081a900ee0d3c03c86670caa334421981d1073a35f201cc3d10066016404a80451b5a1b4473f81e504161eac27c8141056202fc0f381f3007602bc063807105961a243458e451b7a0bdc30982fd0d36037c0b48c41181e2a2454583410b06034c0d481d105220d2c01c40df8a4613e40a082b1000214bc46080dd00d2049460981b50b060ef41d189c8818f02bc0f281e7008a082c73f8dad017e1b4427c8095006600ec3d58141056202dc6158c2d181205a42c1852f1182031c3c082e91bae1c72057c1e503ce01141058e7f1b5a02fc36884f9012a00cc01d83d101661eac28485d502820ac405b8077014202bc0b480c715ca316406e83ad036a06dc6728cf50a4210dc32040c787a201640d48667069e0eb421484330caa03740558c70815f0f44091805902820ac402f83bb19e606a4333834f086619546b780ab897612fc1a0814a807700ec0b48d5519be308c6a281a900ee0c0a01dc141056200ec0008c07183a02bc034403b87a201dc0508cdb18ca06a432d4033812a01146d686d11cfe079410587ab09f203640f3803b015600cc6438be9193632740b48c4509d6065c64b80c70c0a01c2019c0451b5a1b440f2820b0f56025401d80ab09f203640f384eb006632ec061cbf5195a02861db803d068a0e84038403380be01146d686d11cfe02cc0f2820b0f56025401d803302d213a429784eb0156017428485d50282036405f81e707be037c55b8c8d17e2312403b8197068205f465082c30a4204346c38481097e36bc06180a10375037e01d86d103ca082c3d5809509d6230429780ab0b06037c1d482e481bf01144344033815601740228dad0da214240f2820b0baa036405f80b31cfe079c55c8bf3197a32dc647807707be160c0b780df0682094c161812b06b200cc0dd893884a70ea465181ff0356095c70f40ab80ba01146d686d103ca082c73f814101b202fc05b81e70922058c0b38135052a13ac46084bd0156099413b825f186e094c62042779906094c63d42659a02094c685425f80ee01740cb825f1b0a35a46bf83d302f9097e02e83df04a605f46b142538b06251a055cd5519be308c6a68d3d18d60f5403b837c807739fc01d8c9902ce352201dce7f03ca082c0a081e70156095c3e7877105423764129816302ce166c63a8c311a5e00ec666425397da096c64940ab812a01146d680d9017e39fc0f380ab196232cc6458bed195e05a42c18c470b320d04337862e815739fc0a081e70922058c0b3829518ea30c46b08cfb032e094a04ac09507da1dc413280aa82b3116c2d8810d083504ae0f2820b0da2175473f849105860d840b740958da2079410587ab012a097c3b8812b1cfe0a0c21a816702b1097e02281e51b5a1b4410580950f9e048c0c3c85d075105666aa82711a7102be12f8648815b35fc6828c3b02d2180463f40ab83ce0e6204ac6d103ca082c3d588f304ae02bc05680ab008a36b473f814103ca082c15880b703ce147c0958277050610d40b18167025e320c04a8d0b1aaa34e40c381591c1d09de21e827d04ee335c60a8d290c0205a462f443d887a09c469c8c1b19b205a43008c62887b35546128ce302d218046364435850610f2095c6d103ca082c27c8e7f028204ac1418435087b32541388c9e886b116c0228dad0da214240f2820b0baa036405b80b31cfe017c24882c7026a0a142d8852f083712f46c383f189ae1402141c28304fa09dc64884911a4904ae05780ad056210bc2b8812a87db0fb46a5827d1a4d0fb613882771a610b2e0db84330c120b2a1eec1a9036a33a203cc07911f50d8604285b106c2037a1ebc3cb079e007c6b883b718810f3e6b583b718650f2e67b83b7182506be6c6864e81a30f5402c8079035e038406283ad01a233721e2c0b906610ca61a08328877b0f5413b85830add0e066bb83811ad90eee2eb84550e56169c2d7810c876b35cc2c18d4887670a24147888a86070d141d5410d821a0c0a1c6c38d19c50ec657981f1003e2daa1d5c05d07be391a1d4c5d5052e0b421cfc40312a90e760c786de873323cc13542f589ba0bd21cac3610af506ee1d981bb17de0edc65a414d83520534092438d803e352a1c5c38b085e0cf46a3438b994210bc6af437f87aa)))) (q (q (ReplayFast.packedGroup 6 0x7143144159826a176400285231182247c02980030aaa0de431a81e1070e001c10089e1034218e416b816a800b230448f805300260dc41b680cd000a122422081590a0a08fc42e83f282b313742ea80130a460562002c5230006192c00988c1123e1374029836d019a18a409a83711b420f0414d867b007e00141b9816c800b13742ea80130a4627ec0b080050ca504de2ea83790c6a12240f08133070e04dc22741598cf627ec002815905a505762bc815c830f0c5c07e825c82ff0cec265417d89560734332417782de05cc0218d9e82c702dc25b415f815e037a0a3cdb9028e188a017c01d005d04ee14b813b01ce0aaa0a8c11b02a100562ea88cd002a101c1a9865c82bb155c44441378a2e080409b84b882b316ac22480148247048c21241558626073a074c0e90315054e2a981ee82a30424018414d853e0c020a5c0cd0b6102b6056880f062e225a0a4c925116d04fe2ab813e828b07ac25484ad1345026e04d84a1033d04e609c88d30272057c480413986660c7419088ee82571f7c17082ed0f31049608a863080fb04546eb406180c201f2091c06103ad040e0308102813f018404f410d80c20522079c06102a5038e030815081c301840aa40df80c2266206ec0610ae5036e030820281b3018413340d380c2038a01fc061007d034603088d8819b018445f40c780c21882017c061005d0316030815c818701846cc40bd80c202f2018c061006102be0308d86815b0c3c0e940ab8ca2203c18c884a814f0a5c0d140a185c21fea04ac21d068d02462ab8dae811f082428e407987fe097203bc6a9056901ce11682211a21018603086fa80e3086c5ca406989c20794278403b807605fa02fc82d105612b4417403d854a228201dc139032e06445fb40398c1e041a019c4791b65002e3078036800f017c02281e51b5a082c73f80b30da2001c6f0800b06a600c41c4812f10ba114a005c2f51bae058c0c3400783ca082c3688007001601140c38dac801707941058007001639fa003c0070da214340f2820b0bc2047a00fc1350d79002e0b18dd6800f0794022820b1b5a1b4427c8e7f0282036405f80b70166079c02f87ab0a120254275803308b600f41dd800700ba002c00f80c30072325c6448beb0b0601dc05384bd195500e603880a11c8a2fa45f3869b098e0dfa00fc3d10562007c21782cb0706391434d803b07ce00e41e5403b88b612fc25d8c1101421a5201cc37f07ce336c1db8c068017175427c8141056202fc0058c8d19e230346828aeb085e0d1403b83df05960eac2c48d0307ba01cc663400b8166116c1dd85d509f2050415880bf016e00e400584bb1b4e00ec21782c90c921a341c083df0e46199a01dc4f919762fc46548077060606ac0d38ca100e63212005c45b09ae002c21689a280730ac425f84c30976002e65c8d81187210bc1ef80770ccd001e02f804503ca082c6d680b30066116c36887ab007a0eec06c80b7000e33e400584bf098612ec6ba400b808a36b406c80071aee017c36880b303ca082c3d58033007a116c1dd80b700160f8425e8d74801701146d686d11cfe079410587ab006600f406c8007195e33e40d481e7185e01dc02c809502820ac405f8667069e0eb403c865501b6332c39a8dfb0715001e0228dad0da2079410587ab006600f40f380950562036405f800b17da302c6198c1f00b206a4263838f06fe1a6c34b8e29069e001c0a6400b808a36b43688e7f03ca082c3d58033007a13ac04a80d9001632941db8c8b196600e403b84c70076160c062875b0ea6155c2ca403d88b601140f2820b1cfe36b436884eb01b202dc059805f02c604bc09a80310a5e12f421183f08077050464c8d4302c60edc0668c668073002c0f2820b0da21eac275852f118213a401d81ab0072160c64c84911a7500ee01980451b5a1b4402f80b303ca082c3d585090baa036405b8c8b15ce0b1c0ac4039801600cc02281e703ca082c6d686d10f5613ac06c84c7035600e465284911ab900e61db89931b5e26d2005c0770066116c02281e5041639fc6d686d10baa1eac28484eb012a050415880bf00b2048c0058cff19ba2b9c67783d50b060edc01e83e91d96034434c81b5198a3644673808f0a42063c0d7816e8017016403b803308b601140f381e5041639fc6d686d10baa1eac28484eb012a050415880d9017e06a426380ab00720f5c1c68d6b076231dc01e80eb06820ca439a80e10cae19546678d910016023c1ce8d7a8073079c0228dad017e079410582b11cfe050404a86d10f5613ac0558033098e06a4091805900ee0f541d6834f01b6189c32a869705761cd40c7803906fe319a01cc1e504161b443d584eb00721dc412b80910682350a01cc03308b601140f381e5041636b4368805f01661eac275803903fe1ab428f81b8807301146d686d103ca061c1054033812a01146d68e7f01b202fc0f3803300b200e401d806902d230c46a48cfb1af201dc0d48341076a0f5470f825704b61dc46974069807600e4019804503ce07941058e7f1b5a1b443d584eb012a050415880d9017e14bc46080ad181630cc60f800103520e3c2c180dd00d20eb43c0864706920bbc309877104ae0a42056c03b007200cc04a80451b5a1b4402f8e7f0166079410587ab0a12050415880bf00ee02bc62d8cff15ce03741ea83ad036a) (ReplayFast.packedGroup 6 0x5aa037c06f177615045d641799a261a9c68a4161865605820b9c66b174104a60288053055d03d609480f482db16b41b241619036272a07aca03145212b407a4129926e04a407a415f85520aac0278db082b30a5c0fb8165041a0b4a086c7ad138d03be2de85bf12c5034e196811501dd034636981f9021a044408080d306da0342086c1f90aba0ab408685ad11f904360fc86d3055a04342d685f281d7136c2b385c8818f079c13740c38dd203aa030c0610186031a077c0ef0555034606882a8828f1c9c27b41438a9a152442b413386260c443f940938a92024a063c061018d02461f7809082470d5c1b5406189be0182078c2c501e1018e2b38062822f0a5c21c40f3819e09d2049c5290125034e36980f2813f034c04f411389ba13fa087c10f109a0c2c481410f86220c1c42040fd909a0c6440840bb822a02ec20540ef8b5e0adc14c815102860342075c39f12a50396203815081c7100c256817881c305d4073817281bf0a040ef854103b5035e07e88ac80eb076425780751981033608784a91011029e6d0829a813f0aa4157811701a1023e0b6826880d303440a882aa80c30db4322401f8b5a06fa00cc0af083d00563f3854d0f290016002808f000a007c04f8019002a004c03085f500d20a5c33d84070812030c0714069800a027c00f8019002a01842ad855909ba17542d980e3121a378c2768185019a0ff429589cb10d626bc4d289c313260c544d6406189ba175400985230e620b8c2778113119a082406b80e10bda029a00ac07d08f601842ad84dd092e148c071801509da23c421340618a460b8c0344019892e004c20284710d8209fc047865d09ba0dbc06f80191d12051a00cc0130a460064030409f800a023c04f80050a560bcc3e540e1849e075429589c312320904435409f813e0a5c00280130a46151c0fb81fd01c217d433d80db06ba13f2070c52b000a007c04f80e10a46137427783671bb217b4440899d10d620844d783190802269422f83370a9a270a070c54708ee04d40b0812c803f001400f808e8023156c00840a78a560bcc077408f8bb21e9429489bc803f148c00f80050bda023a00fc0e1013e148c2ec801f0a8e24142438e7f047e001405340e389ba1754009852309e213cc2fa837706de233c0af40e1803e13742ec80130a46027c14b80e109fe17d4171815881c3137400984890882151c73f823f007d0336009852309de17d42fc8122803f0014291801f0bea033407080a78baa01a46f180a709f9038600f80cd0bea1374009803f013d035e26e837702bd03362a3809f800a023e174890c80d30e2427e401f8a461cc426e84ef00a6175400285d900d2023c00f8dd903fe378c0c5408f8026148c04785770265023e02980cd06f218a437a850280d3148c39884dd09de014c2ea85d900260dc41b680cd00d214044668481041203ac01840698026148c39884dd09de014c1b680cd026a01a40c2840d1bb2040407240698026148c26e84ef0e62014c1b680cd026a1754018806905a500662bb808e800b00142aa85d90026148c06b849705c60064070819b015e038c1758151013d038e081840a81c3148c2aa801301ae0b8c0ac800501c2035c24b85d909b211ec175401980320ddc06ec0e301b9062e03488cc81c300141f785d90006028c1f185550a46035c17184970026038448585eb03160d9c277891501c616ac270818502a210920c5c5b30321038e29182e3002613bc2d585a50b3e048a070c3f50aaa148c17180130baa230448f84dd00a6368405e80e1119a082405781ff02be0a6c07140e1880a11c419140d781c21764001852301ae05762aa84a481af1554291819b1182095432580d704d50386291818b09be1bdc1b3855502ba00142ec800301c2242c2f585b303320f8c0c8c52910ce2644184881e83171764001800501c205740098523031616b42cf84e1041a064432583f50a6e0b3a0c8c55501f1057600285d900060384291815c81c3004c29185d51182247c0298191005a0db41ab835306aa378c36b865301c2001c0c9c29b006d064626e8523027e062a0c7c94d0aa621320b8cc3d19a6064c68340e581ca037a075c12f05a6001c11f80eb02e1062e2aa86f70a7213c20b6c86304d5001600282ef093d0586003817282b3151c6eb81090185051e2ed823e81f316b407c40dd8026148c27b84f106ee037209bc41d0bf5044e73f862d09ed03e62cf826105a503de027817481cb008407c40058bb2000c2aa80130a461754460891f09ba014c00280f7003e121c48280e505c623341048007047e057a072c0050bb2155400188c1123e03dc00f8905090e014c00985230c6a37146e1823f01c20baa00fc05309ba17540098523003e0b8c46680cd0412057c01880af02060084072401f80a613742ea80130a46232c1bc84810a020d4c3298007047e0a9c00f817081ef00142ec88c1123e014c26e85d50006004c291837106da120428088cd019a08240038031047e12d4075867b0d7a03dc09b81471a0e32046698191022504de460891f00a60db400985d50a46137400288cd041200c42ec83710a021204003823f01d61af40b840058bb2230448f805309ba15540098523000a056409b82e3080a037c282885d07f1056629185d51182247c0298555002604d40ac82e3080a11cc28180cd1266)) (q (ReplayFast.packedGroup 6 0x14d42e884830ab6031c2a1803d0391000600085d500aa00340958479023d003600085d5001a015647a811e801b0034000821f0901007e2bb8834801b04ac1b1811e800304ac0a2855b015e00042eb81350dda007c14f8351023e04d423c816e8003047c2e885e30256174405a8145015e156c000801f09ea07ec0a682ff017d0006056812b08b60514057800107ee059402a800d10c6058c42e8881014209bc0e5828104ee09fc03c80cd0e7e12ac459400d828a04ac05a820d0262156c27a8331001901562cd812b02ca059c0a280af0002156c251854301f2203c13a805500bd03e62ad8a750bf502d600085d1028a04ac057855b05ae02d42f284eb056502d60a2812b015e000416b80b502d606742c740b58256059c2a1820d016a01ca000cdd500021782050c0a1101d033603c81cd02aa340c2c28ce080f3251449d8943127a225c2a484db00f1015617087fd094e1ffa000c12b0ba203e40a280af0ab601542f984f5029a0bfc00080bf82d6001c1278e34800304ac2e88145015e01542f9814d01f2059c22d85430502166c0988103058a0bfc1a183af0282033412c816d1bea0fec05f8001101e279c0ab882480031bfc1b48000819b220405680cd025e030a066c575019904be4f489e68207174410680d786620b3a066c26f019a09f441280d7030e22ca066c137020603344f3897d113a089c4ac4103839604bc0814137901e055c4f3412f825e035e2a480d705f104be0da8187114d040e2b28813036e06142c28d5880ab03e426f801f09ce04bc0b3816500aa00c207cc36d06ea0532057c55b015e0d8c29a814705c600c4081828d025e008407c816f026e13ba127c85d0599055e254824e829b00c4106814c807b055c123803d0305051e2ad81fb06ee051a159c0c702e909d612385fa847b156c27081f509e902be2d5863d015d03d62ba84b5048e092407a84a7019a158419342278a92061a10dc27505ce0b843da41a9878e047a0a4c82702a6273a0a2c11f028a18541374145843e22040a48145039606a417088b3106622ac2a88527047906a6440894b1096250c2a885270aca186449541858992198c41b414586c604aa0a1c14310aa15444c1410d821a05146ac821b1a4501ce0a2818500e606a20e5c5b50b6e22920dbc22703961f5c0db414b8ba20ddc20b836f02950aa63e982ed12b90a9610d8d5680ef25e44b3881712ba2444338869f00ee25c2151ca3513e2281c4c2828314490a863e882ed12a10a6642c8883111a21f4141887885230bb44bc898d12ce02642328848851721641768796840f15d410340e78baa039a103c2071ab505660ac85e28507198419d866884c311741304281874e22a213fc8a705c224f213ec8b505c2257a13bc8a505c224ea130c261066a0cfa13ac79b05da2262137c8af05c2251a134c6d101fd099e13382ed05c21e72133c89b05ce1ee208ec11d045b083440380fe844f17042e189dc842f0bec222418580e62e62038c217030a01c45c94217844e085c1168b9c80f3171c03c42658d8e0b720bfc6b50df205fa03cc3ff054601e211ec5c10aca0afc11e86b682ff12ac0bf82b284c3170c25585eb07d621220dac5eb0ced062e0da818b0f09039e44a80e701fd096e10489648407001415984ab063625ac101424584b60cc208bc297004a02e41e2824481db175414b811702be03b444a82d10a1a143c284860f0a41097e2dd85bf05de25a212dc0b7026219ca129c61f074a1642064c3310191093e255882883830bbc3d8413d85de0bcc3c4408b81160e5c61a413b838204ea07cc4dd01f104ee09d813c80c71704031420f841e25da125c2ef05d21c6a00fc5ab0b4a007a0ccc4810331090600185348467186c29a42218d5609a210ec209112a125410cc1310661024e17982ef0f7a1eec04987be841f151c131420b85de0bcc3e14197939e022c43c4015802a15240cb41c98ab20722101c5bf049508060128029081d07861d98989076607820f7c101022200c20f5c951130a0e5c4b841e585b623e20f0c28b10b1076610787e90bfd075e0eb88770a9e222a0e4c1c909e9000621583d90001075e2a9855113ad07461b7815083930d643a04091812202760df809c81df18442de85bf01de0bc43ec41bf8af20d7a099c1c910b2072409940998f8206fc40b4055813201520e7c1d1039d046e08d83f283a7116c2b4809482370fd42cb4019823600620e8c30b062224420e7c847060e21620e5c1cb102a20c20b6c5af02d9072e4fa880113e506de2f58412819b03340db413386261fda07ec13301f9072618c8311102d06fe0e581c912f106f66958d4104b6309a0ddc8b904b906e623187650eea11743b740cd819a285c2538a04836f033451041b586320c2c3c341af8b8a081403141738a6a1a42037c06f02e506ae14b81128323064411682211a1d01d637f822100e906465cb8217174504a631f81f9032100ee37f803b043201d2034c129010a0d54034416189ba19ec2fa84ee821b058408641a9842e2e9a0cfc025022d05e63ac87550e5e1c5c38884510ead01be10d822100dd05ce0b9823302f106660cc821b04422eda0cccba50466345a0cbc7e70aa21e4a0cac1f9037906462d6858a801f16b400740e3861a038a0c5c30d0f1d0616119822d044234320a2c14503d606544dc40f181e2) (q (ReplayFast.packedGroup 6 0xa5c00580010cf6080400280010da6001c6ec80d302f1002e00080b9000a0f140038dd9052e02cc37882cf0ba202e405986f1002e36b400581b90331002e369807f01020454069807508d20bbc3894005800e00140008dd30015001600080050c2a002a002c0010052002c1c4801f00090056160817e800b000405980171b5a020c002855b0d71002e1258066800f0004014812b003601fc00b80270172001c00583c5052e175408b811309ba19ec064843b002a006424d80d8803700040958007052e175408b8113033d00662208294802b1c1417987508017087c003c297000202e405980250de20f1416a4005816602e43788017004e07fc038400180020a5c00585d7002a006c2d385f70556151c01187eb03ee00ac00c8005118214b4001813f0a290016000800b003617dc2d385d7052e0aac00a80230a8e07dc0158019009e1fac02f800703ba078400280b101da027c1c3827301ae000414b800b0bae006c2a385a70b4a0aac02780150046001c2fb81f7005600643f5805f03ba078400280b101da041404f838704e6377c06a84eb024e2b6c115805d1bee0754138807b05621434198824901960f7c19c81b110de0ae200cc1d108e20062015c0010016005400d85a70bae0a5c1558547009e008c3f5800700561104373402b8002002c00a801b0b4e175c14b82ab0a8e013c01181f70fd6017c00385f70bea046408481d103a6037405588c10302084c0ee81e10682050c13d40238c7204b410481a103de0e1c31d401b802a002c00084dd007e151a00ac00100160a5c2eb85470da2006a003ce13000e2174167400b8002008c005805f118214b400a85050c96105405340158046000414b800b118219ec09182aa801700ac000805f004617540058dd9002a1fac2a3803d000e07740f08005005e02c201ec5d5052e2254167830510ba230c14d402f8a8e045428680070c1e07741d481e102ca02d411f4015804617540008297001619ec01781a3002a13f2017c2970439005600080230baa00ac00587eb03de0e542a384e903e6148c14b867b022a04446ec805f01560054122802f04be02d414a8143017d00be4408885139a208c4d3899f1362246c2da80e2802b37640558881022a03ec22d8165090203242688deb1b6e21cc03981e100a9002e01180010056017c744821f0016005405881dd000a078200ac0230baa000414b800b034613f2005c02f0002008c14b802b01ce082410f8e890a1a00542d385f7047e002c0f68069083d00560008297004600ac0738523005e082410f867b07fa039444081ed1d1203ec02f80610276023400a803c80c322040f680fb00be0a540a1803d807a097c0398293021d00f60e7803c805f000401182970056039c104821f1d12017c22d8485023205440e88419005e058444081dd0a46078412f80768047000414b80231bb2151c6eb810504d2174400180610002008c6ec80930415018600080231bb2151c14b8dd7020a09a42e880030002008c6ec8547052e375c08282690ba204640f68001004637642a382971bae041413485d100be04640f084850a6a01e202ac1d7026617bc0dd882710f205240cb8a7e807b17bc0dd82a88047000402f8061005603ec035803d000a008c05a80550bba1b74350825280ab03f4177818f04f6257a01ec06b0002017c01e806103e601542f789490142267a035c00100be00f4030887f005607dc02a8297022a08b42ce807d0382082c03584fb012501ae08a820b000a025424384b50bd604f405580e901de05c42a9806b05de214a03ec1f7052e0454116859d00be01f427d853503c202b203ec133022a026203bc2f3002a062c30840618ab200ac000803d03fa07dc02a805f01f201dc03e810103de01841b685350122000401e81f70056015407c807704be001407d85010bba1b7436d86a11b12083412982ef12ae257c4a980c3040501f600280fb052e057c0f684851cfe082c32186dd0d420bbc04687b3074a1ed203bc00100aa00ac01e81f703fa03e42ac80fb00be01f408081ef00c20db429a81b3012217bc09982990a0201dc15180f50a9a097203ec0fb052e04740af84851cfe1674066814f00f903e62ac8297022a127441f822c813317bc1458095090e0a842a9809905da1f3204cc7c101322bb414840f593d627dc4f289df104e248c2e0817c819b0aa404687e30fda1f6c14187c0817f184413d85f1122502d617783cc814316d44ca8823014221b2057c5ef12ba209c4e78879032e0a2453f8152815b26ec10340a18512054a03ec53503da078403cc9bb1aa501ce12f861080bf07e42a34055800200ac2e88055052e04740ac854680ab174414b807d1bae08b40fb8546807b151c000402b9bae000600081a90255000608f80011ba604aa000c11f043e047c00085e0801b077c13c81da80030004120812b028a174400685e30c2a00ac2a18575021900ae11e820c801b04ac0a2855b09d6031c6ea855b0442150c03940018002185408f400180020a740a2819b001a00ac175825b0a6900ae2eb829d033607d42ad852f0442006e16981e9059d0036000829d005600342ea820901fe0b4c10c82ce801b00040a2819b0a6a17442f181450002066c29a823d09c2006c00688cb06c6052c1338dc301ea086a006c1450002066c14e81f509c200ac00d85a90242) (ReplayFast.packedGroup 6 0xa800105b6003416f89488003000c01182ef0002234a001c021000223bc00a80030a66239c2e7801f0956000429885330bce08442a1800704460012003cd21046a3462002c2a51a41000e00580030a66001c296802b0a46001400089c50a9626c41cb81af11d9001600380030a6614b40158523000a27544a880230ace03ac0c48842800f000c299800111fd000e0108001000e11ec002847f08ee1554007859f09e213bc00b8263036617bc1b381f308b6000c08f80110266221c0528008801f15540098005000e11ec1dc800f006e1554044400f8aaa004c2778005000e11ec00b8379077213c431a847708fe003c08f8011000602940c985b1054e03c2009c01309c2137c005800708fe241c003847f0eba036c4584013800e11fc009855509ee07f408f40138b4a15544c5800708fe13740028053041e013426f847b08421384007816b0b36083401d8822800f004c003801d09a6125c00780050032245421081748033004c00780f6802f104427840138bce002c2aa801309de0d9c00384d3092e001424d84d707c6003c2f780170022267c411899510da16d4184401785ae05d2009c00f0b3e137c27085e501c200c4005875c801f001c00285550026003c00b84f1122a16942d6859f008e08bc2b540178aaa003c022859707ea36b2007c5550a5a003c0df8e34801f005c2c68d9f001e010c2d682ad0a66047a00bc0070026135c0b482af0a66083c00d40138aaa004c29682168027001c0028555023613c448a84df008e01b411c837880130cdc0574007801a004c0028009016e001c08f4013802612f2006c5330aaa20ec25240098aaa0024299800d049a133c2cb400d801214cc0ae40098016004c0048555001a005c00c85970386133c0bb4017800a148c29680168033190405e4017804a00aa009c0090aaa004c1fa8eaf037d004e25980bc801300bc11b80090da6047a004c005018200bc11b8003002e02cc6d680090aaa004c2bc82490059004e03f8029002e009c296891f1182006400981ff06f206ac131402f817212f2016c5930b2a13342494025805e008a004c55f0aaa164c0028595099a03041af80090a5a14cc11940098aaa164c29985950b4a00dc001800f038a0a6c05180c5011d00161f7800900060fbc002891f004900161f784990aaa17ec002802d0b2d004e00987190e261df43af808b0ee500be443800111fe0b6c102898503d6018a016c3ef0aae13ac296894f00960272012c5570889008e00088ec804300040d640198a5a23040c98da10c9500262aa853310f500162d2855b000a13bc6f883c103ce192c0ee823b0162161c0124005800a00240fa8254801300142ad80c7030623cc0c6821503b90016054855b04d600bc2ad8009012e095c00285f709d624b41e140059bea38dc01b839b03aa07740c082311bb6069c06782490c1e15041ed8005031900262ad85f709d60d34017802100ca0ebc05b81a5003200b40838dbb038a14dc1e18e371bb6078c0ea81dd030205ec1238231049200e41128009019e016475582288033156c2fb84eb069a07d40178257003200cc01181a5016e16942d38df51c6e0d9401b823103aa07740c0837b02b6071429b8ddb010e033c0f8804101be0632011c4eb016e17dc1a6802100ca0f0c1c8835b006a00f4011853703ce0e6c0ea81dd0196091c11d8181067a14fa011c02100ca13ac01e8023038d00f605b84b50dea070c21482851c6a09440f180cb00ae08ec0c083d109160af201ac0b70bee0ebc25f84d51c6a070c0d0825103ba032c02b823b030200d41e880f3086100ce2ad826a805f026c121810b04aa1b62008c1f904da04a40288682800f000c00880490c0e001a015c97f0002079200ac0150056000417082d911a500ae44b800105b6224200ac001005623bc000802b007e239c0d6802511a6098c476802f107200542a885230a4e23a447b803308fa007c47185b504c100be00088e7004a156c06881f9018e0fdc470828703b200f200ac001005600fc47388d3004a0a3c0d6826311da220441c83110aa200bc47488f70a5e116c23c8b39002a007a017c0010aca1704017403f800200ac4698025035a098c476847f12de23bc2f385b90b9a148c47481950aca20e4017c32104c900ae16d8001035a098c4a48025005e2504015884b0ab603440fc893907ee0a1c0ec80c7007b0f940c8402b8002098c4a481ad007a11e400f85cb005620ec4a1402b8056252a01ec00104c625244a585c511ee250c015c5650a4e252c000802b0d96362409c8392805f00041318949035a220423f883b1296179c2f189430a46168c2b28ea5032a212c055802b0aa21b3422b80bb127500ae2a8892a804b251c00082db11d5008e000832e803f000449e82db11c9006e0008844803307ec0fa8030801f155400784f51b421652007ce370b29003600083be8017000413140078c7e07e4007400580b60032000c001010a02e40028331006d00160008007000a002c1e286388017000400282970032002c100867a801700140008017016636b40038dd900160f1c36980b90de215e400d83c908d20bbc042808300de1df200dc0b901661bc400b8dad02e500660028001000e002c1e386d3078a3764092811501a611ec24b8469084e13ac177801300fe020c3c1873b0e320c7c0de400b800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22549 : (runProg 6 (evenMask 217) (s22549,get4 s22549 0) p22549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h87 h88 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R (R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94) u128 128)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s22549 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4952 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5797,Z917,Z917⟩,⟨(R u57 Z2089 57),Z6928,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3230⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5294 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6060 u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2289 u100 100),Z7167,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3633⟩,⟨⟨Z469,(R (R (R (R Z5509 u36 36) u93 93) u96 96) u100 100),Z469,Z469⟩,⟨Z1464,Z6392,Z1464,Z1464⟩,⟨Z2632,(R Z7479 u80 80),Z2632,Z2632⟩,Z3886⟩,⟨⟨Z623,(R (R Z5646 u96 96) u127 127),Z623,Z623⟩,⟨(R Z1789 u36 36),Z6744,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2884,Z7847,Z2884,Z2884⟩,Z4723⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4999 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z5846 u127 127),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z2185 u122 122),(R Z6987 u88 88),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3352⟩,⟨⟨Z296,(R Z5350 u96 96),Z296,Z296⟩,⟨Z1288,Z6148,Z1288,Z1288⟩,⟨(R u126 Z2394 126),Z7260,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3708⟩,⟨⟨Z491,(R (R Z5538 u93 93) u117 117),Z491,Z491⟩,⟨Z1560,Z6472,Z1560,Z1560⟩,⟨Z2665,Z7630,Z2665,Z2665⟩,(R Z4320 u96 96)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5672 u36 36) u100 100) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1895,Z6812,Z1895,Z1895⟩,(R u121 Z2956 121),Z4796⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5225 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5902,Z1032,Z1032⟩,⟨Z2223,Z7033,Z2223,Z2223⟩,Z3422⟩,⟨⟨(R u7 Z335 7),(R Z5399 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1360,(R Z6236 u80 80),Z1360,Z1360⟩,⟨Z2459,(R Z7294 u80 80),Z2459,Z2459⟩,Z3801⟩,⟨⟨Z546,(R (R (R Z5591 u36 36) u96 96) u100 100),Z546,Z546⟩,⟨(R u28 Z1623 28),Z6580,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2735,(R Z7703 u88 88),Z2735,Z2735⟩,(R (R (R Z4422 u36 36) u96 96) u100 100)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1963,Z6855,Z1963,Z1963⟩,(R u57 Z3029 57),(R Z4836 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5249 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1102,Z6000,Z1102,Z1102⟩,⟨Z2246,Z7111,Z2246,Z2246⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R (R Z5443 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z6308 u80 80) u88 88),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z7441 u80 80) u88 88),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3862⟩,⟨⟨(R u28 Z566 28),(R (R Z5617 u96 96) u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1703 65),Z6664,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,Z7778,Z2826,Z2826⟩,Z4556⟩,⟨⟨(R u1 Z828 1),(R Z5761 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1997 7),Z6898,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z4882 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4968 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R (R Z5813 u117 117) u127 127),Z958,Z958⟩,⟨(R u121 Z2119 121),(R Z6938 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3234 u64 64)⟩,⟨⟨Z265,(R (R Z5309 u117 117) u127 127),Z265,Z265⟩,⟨(R u20 Z1193 20),Z6085,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2294 u100 100),(R Z7194 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3647⟩,⟨⟨Z476,(R (R Z5514 u93 93) u96 96),Z476,Z476⟩,⟨(R u62 Z1507 62),Z6416,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2643,(R Z7484 u80 80),Z2643,Z2643⟩,Z4023⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5650 u96 96),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6760,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R Z2899 u64 64),(R Z4738 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5021 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),(R Z5851 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2189,Z7011,Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u7 Z310 7),(R (R Z5356 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6180,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2404,Z7267,Z2404,Z2404⟩,Z3733⟩,⟨⟨Z517,(R (R Z5563 u93 93) u109 109),Z517,Z517⟩,⟨Z1578,Z6488,Z1578,Z1578⟩,⟨(R u20 Z2675 20),(R Z7639 u88 88),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4364⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5679 u36 36) u100 100) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6816,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,(R u121 Z2960 121),(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5234 u93 93) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z5930,Z1046,Z1046⟩,⟨Z2230,Z7048,Z2230,Z2230⟩,Z3430⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R Z6252 u88 88),Z1384,Z1384⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7303 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3824⟩,⟨⟨Z551,(R (R (R Z5596 u36 36) u96 96) u100 100),Z551,Z551⟩,⟨(R u1 Z1672 1),Z6596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2774 62),(R Z7714 u88 88),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4441 u96 96)⟩,⟨⟨Z770,(R (R Z5705 u36 36) u100 100),Z770,Z770⟩,⟨Z1974,Z6885,Z1974,Z1974⟩,(R u57 Z3033 57),(R (R Z4842 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5254 u36 36) u100 100) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6016,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2254,(R Z7123 u88 88),Z2254,Z2254⟩,Z3522⟩,⟨⟨(R u65 Z418 65),(R (R Z5449 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z6328 u80 80),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u114 Z2599 114),(R Z7456 u80 80),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3873⟩,⟨⟨Z587,(R (R Z5624 u96 96) u127 127),Z587,Z587⟩,⟨(R (R Z1735 u36 36) u50 50),Z6680,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2837,Z7793,Z2837,Z2837⟩,Z4595⟩,⟨⟨(R u65 Z845 65),Z5780,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2053 u36 36),(R Z6906 u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3124,(R Z4899 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4981 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5820 u109 109),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2151,(R Z6943 u80 80),Z2151,Z2151⟩,Z3322⟩,⟨⟨Z270,(R (R Z5315 u36 36) u100 100),Z270,Z270⟩,⟨Z1206,Z6104,Z1206,Z1206⟩,⟨Z2313,(R Z7227 u88 88),Z2313,Z2313⟩,Z3666⟩,⟨⟨Z480,(R (R Z5519 u93 93) u96 96),Z480,Z480⟩,⟨(R u62 Z1515 62),Z6432,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2652,Z7498,Z2652,Z2652⟩,(R (R Z4076 u36 36) u100 100)⟩,⟨⟨Z653,(R (R Z5658 u36 36) u100 100),Z653,Z653⟩,⟨Z1871,(R Z6789 u80 80),Z1871,Z1871⟩,(R Z2925 u128 128),(R (R Z4772 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5052 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z986 20),(R Z5868 u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2206,Z7018,Z2206,Z2206⟩,Z3382⟩,⟨⟨(R u7 Z317 7),(R (R Z5361 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z6200,Z1341,Z1341⟩,⟨Z2426,Z7274,Z2426,Z2426⟩,Z3756⟩,⟨⟨Z525,(R (R Z5580 u93 93) u127 127),Z525,Z525⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R Z6512 u88 88),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2697,Z7672,Z2697,Z2697⟩,(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5685 u36 36) u100 100) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1925,Z6822,Z1925,Z1925⟩,(R (R u121 Z2964 121) u122 122),(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5239 u96 96) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5964,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2237,(R Z7068 u80 80),Z2237,Z2237⟩,Z3446⟩,⟨⟨(R u7 Z343 7),(R Z5429 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1390 u92 92),Z6272,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2491,Z7388,Z2491,Z2491⟩,Z3829⟩,⟨⟨Z555,(R Z5606 u96 96),Z555,Z555⟩,⟨(R u1 Z1678 1),Z6628,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2787 62),(R Z7727 u88 88),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4464 u96 96)⟩,⟨⟨Z779,(R Z5734 u117 117),Z779,Z779⟩,⟨(R u7 Z1984 7),Z6889,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121),Z4857⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5261,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1132 7),Z6032,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2269,Z7149,Z2269,Z2269⟩,Z3589⟩,⟨⟨(R u65 Z427 65),(R Z5477 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1413 28),(R Z6344 u80 80),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7463 u80 80),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3877⟩,⟨⟨(R Z596 u92 92),(R (R Z5630 u96 96) u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u114 Z1755 114),Z6708,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2851,Z7814,Z2851,Z2851⟩,(R Z4640 u109 109)⟩,⟨⟨(R u65 Z853 65),(R Z5784 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2071,Z6912,Z2071,Z2071⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4925 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4990 u96 96) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),(R (R Z5832 u109 109) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2166,Z6976,Z2166,Z2166⟩,Z3335⟩,⟨⟨Z292,(R Z5343 u96 96),Z292,Z292⟩,⟨(R u121 Z1270 121),Z6120,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2388 126),(R Z7241 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3690⟩,⟨⟨Z485,(R (R (R Z5529 u36 36) u93 93) u100 100),Z485,Z485⟩,⟨(R u62 Z1520 62),Z6448,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2659,(R Z7585 u88 88),Z2659,Z2659⟩,Z4248⟩,⟨⟨Z683,(R (R Z5665 u36 36) u100 100),Z683,Z683⟩,⟨Z1885,Z6803,Z1885,Z1885⟩,(R u57 Z2947 57),(R (R Z4787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5210 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5874,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2217,Z7028,Z2217,Z2217⟩,Z3388⟩,⟨⟨(R u71 Z324 71),(R Z5386 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1352,Z6220,Z1352,Z1352⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z7284,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3763⟩,⟨⟨Z540,(R (R (R Z5587 u36 36) u96 96) u100 100),Z540,Z540⟩,⟨(R u28 Z1611 28),(R Z6525 u88 88),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2723,Z7684,Z2723,Z2723⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5692 u36 36) u100 100) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1950 u46 46),(R Z6837 u88 88),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3018,(R Z4831 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5245 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5980,Z1077,Z1077⟩,⟨Z2241,(R Z7074 u80 80),Z2241,Z2241⟩,Z3471⟩,⟨⟨(R u71 Z367 71),(R Z5438 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z6292,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7433 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3854⟩,⟨⟨(R u28 Z560 28),(R Z5612 u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1695 65),Z6648,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7731 u88 88),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,(R (R (R Z4500 u36 36) u100 100) u117 117)⟩,⟨⟨Z784,(R Z5753 u109 109),Z784,Z784⟩,⟨(R u7 Z1992 7),Z6894,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071,Z4871⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5275,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z6048,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2278,Z7158,Z2278,Z2278⟩,Z3611⟩,⟨⟨Z436,Z5501,Z436,Z436⟩,⟨Z1455,(R Z6360 u88 88),Z1455,Z1455⟩,⟨Z2613,(R Z7469 u80 80),Z2613,Z2613⟩,Z3882⟩,⟨⟨Z609,(R Z5636 u96 96),Z609,Z609⟩,⟨(R Z1760 u100 100),(R Z6716 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z7829,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4700⟩,⟨⟨(R u114 Z908 114),(R Z5791 u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6919,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R u126 Z3207 126),(R Z4938 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4955,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z921 20),Z5799,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u57 Z2095 57),(R Z6932 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3231⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5296,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z6068,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2290 u100 100),Z7169,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3642⟩,⟨⟨Z470,(R (R Z5511 u93 93) u96 96),Z470,Z470⟩,⟨Z1469,Z6400,Z1469,Z1469⟩,⟨Z2634,(R Z7480 u80 80),Z2634,Z2634⟩,Z3966⟩,⟨⟨Z625,(R (R Z5647 u96 96) u117 117),Z625,Z625⟩,⟨(R Z1790 u36 36),(R Z6749 u80 80),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2888,Z7849,Z2888,Z2888⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5000 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z5847 u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z2186 u122 122),(R Z6988 u88 88),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3353⟩,⟨⟨Z297,(R (R Z5351 u96 96) u127 127),Z297,Z297⟩,⟨(R u28 Z1291 28),Z6168,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2396 u109 109),Z7261,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3710⟩,⟨⟨Z493,(R Z5549 u93 93),Z493,Z493⟩,⟨Z1566,Z6476,Z1566,Z1566⟩,⟨Z2666,Z7631,Z2666,Z2666⟩,(R (R Z4322 u36 36) u100 100)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5673 u36 36) u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1897,Z6813,Z1897,Z1897⟩,(R u121 Z2957 121),(R (R Z4801 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5227 u93 93) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,Z5906,Z1038,Z1038⟩,⟨Z2224,(R Z7038 u80 80),Z2224,Z2224⟩,Z3425⟩,⟨⟨(R u7 Z336 7),(R Z5413 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,Z6240,Z1378,Z1378⟩,⟨Z2461,(R Z7299 u80 80),Z2461,Z2461⟩,Z3803⟩,⟨⟨Z547,(R (R (R Z5593 u36 36) u96 96) u100 100),Z547,Z547⟩,⟨Z1659,Z6584,Z1659,Z1659⟩,⟨Z2738,(R Z7705 u88 88),Z2738,Z2738⟩,(R (R (R Z4424 u36 36) u96 96) u100 100)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1971,Z6868,Z1971,Z1971⟩,(R u57 Z3030 57),(R (R Z4837 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5250 u36 36) u100 100) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z6004,Z1108,Z1108⟩,⟨Z2248,Z7117,Z2248,Z2248⟩,Z3505⟩,⟨⟨(R u1 Z404 1),(R (R Z5444 u36 36) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1406 28),(R Z6316 u80 80),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u121 Z2547 121),(R (R Z7443 u80 80) u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3863⟩,⟨⟨Z574,(R Z5620 u96 96),Z574,Z574⟩,⟨(R u65 Z1704 65),Z6668,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2827,Z7787,Z2827,Z2827⟩,Z4564⟩,⟨⟨(R u1 Z830 1),(R Z5766 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2030,Z6899,Z2030,Z2030⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4971 u93 93) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5815 u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2123 121),(R Z6939 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318⟩,⟨⟨Z267,Z5310,Z267,Z267⟩,⟨(R u20 Z1195 20),Z6087,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2306,(R Z7195 u80 80),Z2306,Z2306⟩,Z3649⟩,⟨⟨Z477,(R (R Z5516 u93 93) u96 96),Z477,Z477⟩,⟨(R u62 Z1509 62),Z6420,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2645,(R Z7485 u80 80),Z2645,Z2645⟩,(R Z4034 u117 117)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5651 u96 96) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6764 u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R Z2900 u64 64),(R (R Z4739 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5022,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z983 20),(R Z5864 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2190,Z7012,Z2190,Z2190⟩,Z3375⟩,⟨⟨(R u7 Z312 7),(R (R Z5358 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6184,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2407,Z7269,Z2407,Z2407⟩,Z3735⟩,⟨⟨Z518,(R (R (R Z5565 u93 93) u109 109) u127 127),Z518,Z518⟩,⟨Z1579,Z6492,Z1579,Z1579⟩,⟨(R u20 Z2684 20),Z7658,(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R (R Z4369 u93 93) u96 96)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6817,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u121 Z2961 121),(R (R (R Z4814 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5235 u36 36) u96 96) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,Z5942,Z1047,Z1047⟩,⟨Z2233,Z7054,Z2233,Z2233⟩,Z3441⟩,⟨⟨(R u7 Z340 7),(R Z5420 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1387,Z6260,Z1387,Z1387⟩,⟨(R (R Z2477 u46 46) u64 64),Z7378,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3826⟩,⟨⟨(R u28 Z552 28),(R (R (R (R Z5597 u36 36) u96 96) u100 100) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1674 1),Z6600,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2780 62),(R Z7717 u88 88),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4443 u96 96)⟩,⟨⟨Z771,(R (R (R Z5706 u36 36) u100 100) u127 127),Z771,Z771⟩,⟨Z1975,(R Z6886 u80 80),Z1975,Z1975⟩,(R u57 Z3034 57),(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5255 u36 36) u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6020,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2255,(R Z7124 u88 88),Z2255,Z2255⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R (R Z5451 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1410 28),(R Z6332 u80 80),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u114 Z2602 114),(R Z7457 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3874⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z5625 u96 96) u109 109),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1743,Z6688,Z1743,Z1743⟩,⟨Z2839,Z7802,Z2839,Z2839⟩,Z4596⟩,⟨⟨(R u65 Z847 65),Z5781,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2054,Z6909,Z2054,Z2054⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4900 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4983 u96 96) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u87 87),(R (R Z5828 u109 109) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2157 u46 46),(R Z6945 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3326⟩,⟨⟨Z271,(R Z5323 u117 117),Z271,Z271⟩,⟨(R u57 Z1242 57),Z6108,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2316 u46 46),Z7231,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3670⟩,⟨⟨Z481,(R (R (R Z5520 u93 93) u96 96) u127 127),Z481,Z481⟩,⟨(R u62 Z1516 62),Z6436,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2655,(R Z7567 u88 88),Z2655,Z2655⟩,Z4116⟩,⟨⟨Z654,(R (R Z5660 u36 36) u100 100),Z654,Z654⟩,⟨Z1873,Z6793,Z1873,Z1873⟩,(R (R Z2926 u88 88) u128 128),(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5196 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z5869 u117 117),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z2207,Z7021,Z2207,Z2207⟩,Z3384⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1346 28),Z6208,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2434,Z7277,Z2434,Z2434⟩,Z3758⟩,⟨⟨Z526,(R (R Z5581 u93 93) u117 117),Z526,Z526⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z6516 u88 88),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u114 Z2703 114),Z7681,(R u114 Z2703 114),(R u114 Z2703 114)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,(R Z6830 u88 88),Z1928,Z1928⟩,(R u62 (R u57 Z2966 57) 62),(R Z4828 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5240 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5968,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2238,(R Z7069 u80 80),Z2238,Z2238⟩,Z3447⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5431 u36 36) u96 96) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u92 92),Z6280,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7392,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3830⟩,⟨⟨(R u28 Z556 28),(R Z5608 u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1689 65),Z6632,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2792 62),(R Z7728 u88 88),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4469 u36 36) u100 100)⟩,⟨⟨Z780,(R Z5747 u117 117),Z780,Z780⟩,⟨(R u7 Z1986 7),(R Z6890 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3058 121),Z4866⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5264 u117 117),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1135 7),Z6036,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2272,Z7153,Z2272,Z2272⟩,Z3596⟩,⟨⟨(R u65 Z428 65),(R (R Z5484 u109 109) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z6348 u80 80),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7464 u80 80),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3878⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R (R Z5631 u96 96) u109 109) u127 127),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1756,Z6712,Z1756,Z1756⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7823,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4644 u109 109)⟩,⟨⟨Z864,(R (R Z5785 u117 117) u127 127),Z864,Z864⟩,⟨Z2072,Z6913,Z2072,Z2072⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 (R u20 Z975 20) 28),(R (R Z5833 u109 109) u117 117),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2171,Z6981,Z2171,Z2171⟩,Z3337⟩,⟨⟨Z293,(R Z5345 u96 96),Z293,Z293⟩,⟨(R u121 Z1271 121),Z6124,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2390 126),(R Z7243 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3691⟩,⟨⟨Z486,(R (R (R Z5530 u36 36) u93 93) u100 100),Z486,Z486⟩,⟨Z1553,(R Z6452 u88 88),Z1553,Z1553⟩,⟨Z2660,(R Z7586 u88 88),Z2660,Z2660⟩,(R Z4264 u96 96)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5668 u36 36) u100 100) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1888,Z6806,Z1888,Z1888⟩,(R u57 Z2948 57),Z4790⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5221 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5878,Z1023,Z1023⟩,⟨Z2219,Z7030,Z2219,Z2219⟩,Z3390⟩,⟨⟨(R u71 Z327 71),(R Z5389 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1353,Z6224,Z1353,Z1353⟩,⟨(R (R Z2452 u103 103) u127 127),Z7286,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3786⟩,⟨⟨Z541,(R (R (R Z5588 u36 36) u96 96) u100 100),Z541,Z541⟩,⟨(R u28 Z1612 28),(R Z6528 u88 88),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2729,(R Z7698 u88 88),Z2729,Z2729⟩,(R Z4416 u93 93)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1951,(R Z6838 u88 88),Z1951,Z1951⟩,(R u57 Z3019 57),(R Z4833 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5246 u96 96) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5984,Z1079,Z1079⟩,⟨Z2242,(R Z7075 u80 80),Z2242,Z2242⟩,Z3472⟩,⟨⟨Z387,(R (R Z5439 u96 96) u117 117),Z387,Z387⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z6296 u80 80),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R u57 Z2518 57),(R (R Z7436 u80 80) u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3858⟩,⟨⟨(R u28 Z563 28),(R (R Z5613 u96 96) u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1698 65),Z6652,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7732 u88 88),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R (R Z4501 u36 36) u100 100)⟩,⟨⟨Z811,Z5754,Z811,Z811⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u28 Z3091 28),Z4874⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5277 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z6052,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2281,Z7163,Z2281,Z2281⟩,Z3613⟩,⟨⟨Z440,(R Z5504 u117 117),Z440,Z440⟩,⟨Z1458,Z6368,Z1458,Z1458⟩,⟨Z2619,(R Z7470 u80 80),Z2619,Z2619⟩,Z3883⟩,⟨⟨Z615,(R (R Z5637 u96 96) u127 127),Z615,Z615⟩,⟨Z1765,Z6722,Z1765,Z1765⟩,⟨Z2878,Z7831,Z2878,Z2878⟩,(R Z4708 u127 127)⟩,⟨⟨(R u114 Z909 114),(R (R Z5792 u109 109) u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6920,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z4940 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4966 u93 93) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z926 20),(R Z5810 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u121 Z2112 121),(R Z6933 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5307 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1187 20),Z6076,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2292 u100 100),Z7183,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3644⟩,⟨⟨Z472,(R (R Z5512 u93 93) u96 96),Z472,Z472⟩,⟨Z1470,Z6404,Z1470,Z1470⟩,⟨Z2635,(R Z7482 u80 80),Z2635,Z2635⟩,(R Z4000 u96 96)⟩,⟨⟨Z626,(R (R Z5648 u96 96) u117 117),Z626,Z626⟩,⟨Z1791,Z6755,Z1791,Z1791⟩,⟨Z2894,Z7850,Z2894,Z2894⟩,Z4734⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z980 20),(R Z5848 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2187 u122 122),(R Z6991 u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3355⟩,⟨⟨Z298,(R (R Z5353 u36 36) u100 100),Z298,Z298⟩,⟨(R u28 Z1302 28),Z6172,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2401,Z7265,Z2401,Z2401⟩,Z3713⟩,⟨⟨Z514,(R (R Z5559 u93 93) u109 109),Z514,Z514⟩,⟨Z1574,Z6480,Z1574,Z1574⟩,⟨Z2671,(R Z7634 u88 88),Z2671,Z2671⟩,Z4352⟩,⟨⟨Z705,(R (R Z5677 u36 36) u100 100),Z705,Z705⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z6814,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,(R u121 Z2958 121),(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5231 u93 93) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R Z5910 u88 88),Z1041,Z1041⟩,⟨Z2225,(R Z7042 u88 88),Z2225,Z2225⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R (R Z5414 u117 117) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,Z6244,Z1379,Z1379⟩,⟨Z2463,(R Z7300 u80 80),Z2463,Z2463⟩,Z3805⟩,⟨⟨Z548,(R (R (R (R Z5594 u36 36) u96 96) u100 100) u117 117),Z548,Z548⟩,⟨(R u1 Z1663 1),Z6588,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2740,(R Z7708 u88 88),Z2740,Z2740⟩,(R Z4428 u96 96)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1972,Z6878,Z1972,Z1972⟩,(R u57 Z3031 57),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5251 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,Z6008,Z1109,Z1109⟩,⟨Z2249,(R Z7120 u88 88),Z2249,Z2249⟩,Z3519⟩,⟨⟨(R u1 Z405 1),(R (R Z5445 u36 36) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1407 28),(R Z6320 u80 80),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u121 Z2548 121),(R Z7453 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3866⟩,⟨⟨Z576,(R (R Z5621 u96 96) u117 117),Z576,Z576⟩,⟨Z1706,Z6672,Z1706,Z1706⟩,⟨Z2830,Z7791,Z2830,Z2830⟩,Z4584⟩,⟨⟨(R u65 Z840 65),Z5772,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2044,Z6900,Z2044,Z2044⟩,(R (R Z3121 u92 92) u122 122),(R Z4888 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4975 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5818 u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),(R Z6941 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319⟩,⟨⟨Z268,(R Z5312 u127 127),Z268,Z268⟩,⟨Z1197,Z6092,Z1197,Z1197⟩,⟨Z2308,(R Z7197 u80 80),Z2308,Z2308⟩,Z3651⟩,⟨⟨Z478,(R (R (R Z5517 u93 93) u96 96) u117 117),Z478,Z478⟩,⟨(R u62 Z1510 62),Z6424,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2646,(R Z7490 u88 88),Z2646,Z2646⟩,Z4042⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5652 u96 96) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1815 u100 100),Z6770,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2910,(R Z4750 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5029 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 (R u20 Z984 20) 28),(R (R Z5865 u117 117) u127 127),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2194,Z7015,Z2194,Z2194⟩,Z3376⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6188,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2413,Z7271,Z2413,Z2413⟩,Z3754⟩,⟨⟨Z519,(R (R Z5571 u93 93) u127 127),Z519,Z519⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),(R Z6500 u88 88),(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨(R u114 Z2693 114),Z7668,(R u114 Z2693 114),(R u114 Z2693 114)⟩,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z6818 u88 88),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,(R u121 Z2962 121),(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5237 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z5956,Z1049,Z1049⟩,⟨Z2235,Z7055,Z2235,Z2235⟩,Z3443⟩,⟨⟨(R u7 Z341 7),(R (R Z5423 u93 93) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u92 92),Z6264,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2482,Z7379,Z2482,Z2482⟩,Z3827⟩,⟨⟨Z553,(R Z5598 u96 96),Z553,Z553⟩,⟨(R u1 Z1675 1),Z6604,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2781 62),(R Z7723 u88 88),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4452 u96 96)⟩,⟨⟨Z774,(R (R (R Z5707 u36 36) u100 100) u127 127),Z774,Z774⟩,⟨Z1976,Z6887,Z1976,Z1976⟩,(R u121 Z3046 121),(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5256 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1127 u94 94),Z6024,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2258,(R Z7127 u88 88),Z2258,Z2258⟩,Z3531⟩,⟨⟨(R u65 Z422 65),(R (R Z5452 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u20 Z1411 20) 28),(R Z6333 u80 80),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R u114 Z2605 114),(R Z7458 u80 80),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3875⟩,⟨⟨(R Z594 u80 80),(R (R Z5627 u96 96) u109 109),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u114 Z1744 114),Z6700,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2849,Z7811,Z2849,Z2849⟩,Z4603⟩,⟨⟨(R u65 Z849 65),(R Z5782 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2055 u36 36),Z6910,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4903 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4987 u96 96) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z971 20),(R Z5829 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2159 u46 46),(R Z6971 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3328⟩,⟨⟨Z287,Z5325,Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z6112 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u46 46),Z7237,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3675⟩,⟨⟨Z482,(R (R (R Z5521 u36 36) u93 93) u100 100),Z482,Z482⟩,⟨(R u62 Z1518 62),Z6440,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2657,(R Z7582 u88 88),Z2657,Z2657⟩,(R Z4204 u96 96)⟩,⟨⟨Z657,(R (R Z5661 u36 36) u100 100),Z657,Z657⟩,⟨Z1874,(R Z6795 u88 88),Z1874,Z1874⟩,(R (R Z2928 u88 88) u128 128),Z4781⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5208 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 (R u20 Z988 20) 28),(R (R Z5871 u117 117) u127 127),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z2212,Z7025,Z2212,Z2212⟩,Z3385⟩,⟨⟨(R u71 Z319 71),(R Z5381 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1347 28),Z6212,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z7278,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3759⟩,⟨⟨Z529,(R (R (R Z5583 u93 93) u117 117) u127 127),Z529,Z529⟩,⟨(R u28 Z1607 28),(R Z6520 u88 88),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7682,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R Z5690 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,(R Z6833 u88 88),Z1931,Z1931⟩,(R u62 (R u57 Z2971 57) 62),(R Z4829 u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z5243 u96 96) u117 117),Z87,Z87⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5972 u80 80),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2239,(R (R Z7071 u80 80) u88 88),Z2239,Z2239⟩,Z3469⟩,⟨⟨(R u71 Z361 71),(R (R Z5435 u96 96) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u92 92),Z6284,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7393,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3833⟩,⟨⟨Z557,(R (R Z5609 u96 96) u109 109),Z557,Z557⟩,⟨(R u65 Z1692 65),Z6636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7729 u88 88),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R (R Z4472 u36 36) u100 100)⟩,⟨⟨Z782,(R Z5748 u117 117),Z782,Z782⟩,⟨(R u7 Z1987 7),Z6892,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3059 121),(R Z4868 u109 109)⟩⟩,⟨⟨⟨Z194,Z5265,Z194,Z194⟩,⟨(R u7 Z1137 7),Z6040,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2274,Z7154,Z2274,Z2274⟩,Z3609⟩,⟨⟨(R u65 Z430 65),(R (R Z5487 u109 109) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1449,Z6352,Z1449,Z1449⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7465 u80 80),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3880⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z5633 u96 96),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u114 Z1757 114),Z6713,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7824,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4668⟩,⟨⟨(R u114 Z897 114),(R Z5787 u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z2076,Z6916,Z2076,Z2076⟩,(R u126 Z3197 126),(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4995 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z976 20),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2173,(R Z6984 u88 88),Z2173,Z2173⟩,Z3341⟩,⟨⟨Z294,(R Z5347 u96 96),Z294,Z294⟩,⟨(R u121 Z1276 121),(R Z6128 u88 88),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),(R Z7244 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696⟩,⟨⟨Z488,(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),Z488,Z488⟩,⟨Z1554,Z6460,Z1554,Z1554⟩,⟨Z2661,(R Z7587 u88 88),Z2661,Z2661⟩,Z4303⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5669 u36 36) u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1893,(R Z6807 u88 88),Z1893,Z1893⟩,(R u121 Z2954 121),Z4792⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5222 u93 93) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R Z5894 u80 80),Z1025,Z1025⟩,⟨Z2220,Z7031,Z2220,Z2220⟩,Z3413⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z5393 u109 109) u117 117),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1358,Z6228,Z1358,Z1358⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z7289,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3787⟩,⟨⟨Z544,(R (R (R Z5589 u36 36) u96 96) u100 100),Z544,Z544⟩,⟨Z1614,(R Z6532 u88 88),Z1614,Z1614⟩,⟨Z2731,(R Z7701 u88 88),Z2731,Z2731⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R Z5699 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1954,Z6849,Z1954,Z1954⟩,(R u57 Z3020 57),(R (R Z4834 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5247 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5988 u88 88),Z1088,Z1088⟩,⟨Z2243,(R Z7077 u80 80),Z2243,Z2243⟩,Z3500⟩,⟨⟨(R u1 Z389 1),(R Z5441 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z6300 u80 80),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z7437 u80 80) u88 88),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3859⟩,⟨⟨Z564,(R Z5615 u96 96),Z564,Z564⟩,⟨(R u65 Z1700 65),Z6656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2818 126),Z7769,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4508 u36 36) u100 100)⟩,⟨⟨(R u1 Z817 1),Z5756,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z6896,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3092 u64 64),(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5283,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z6056,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2284,Z7164,Z2284,Z2284⟩,Z3620⟩,⟨⟨Z459,(R (R Z5505 u117 117) u127 127),Z459,Z459⟩,⟨Z1459,Z6376,Z1459,Z1459⟩,⟨Z2620,(R Z7471 u80 80),Z2620,Z2620⟩,Z3884⟩,⟨⟨Z620,(R (R Z5643 u96 96) u117 117),Z620,Z620⟩,⟨(R Z1787 u36 36),Z6732,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2881,Z7843,Z2881,Z2881⟩,(R Z4716 u117 117)⟩,⟨⟨(R u114 Z910 114),(R Z5793 u109 109),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z2083,Z6924,Z2083,Z2083⟩,Z3228,Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R Z5812 u117 117),Z943,Z943⟩,⟨(R u121 Z2117 121),(R (R Z6935 u80 80) u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3233 u64 64)⟩,⟨⟨Z247,(R Z5308 u117 117),Z247,Z247⟩,⟨(R u20 Z1189 20),Z6080,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z2293 u100 100),(R (R Z7191 u80 80) u88 88),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3645⟩,⟨⟨Z473,(R (R (R Z5513 u93 93) u96 96) u109 109),Z473,Z473⟩,⟨(R u62 Z1504 62),(R Z6408 u88 88),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2642,(R Z7483 u80 80),Z2642,Z2642⟩,Z4021⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5649 u96 96) u117 117) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1805,Z6757,Z1805,Z1805⟩,Z2897,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5019,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R (R Z5849 u117 117) u127 127),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R Z2188 u122 122),Z7007,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3372⟩,⟨⟨(R u7 Z309 7),(R (R Z5354 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1322,(R Z6176 u80 80),Z1322,Z1322⟩,⟨Z2402,Z7266,Z2402,Z2402⟩,Z3716⟩,⟨⟨Z515,(R (R (R Z5562 u93 93) u109 109) u117 117),Z515,Z515⟩,⟨Z1577,Z6484,Z1577,Z1577⟩,⟨(R u20 Z2673 20),(R Z7636 u88 88),(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R Z4354 u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R Z5678 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6815,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R u121 Z2959 121),Z4811⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5233 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5918,Z1044,Z1044⟩,⟨Z2226,Z7046,Z2226,Z2226⟩,Z3428⟩,⟨⟨(R u7 Z338 7),(R (R Z5418 u93 93) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,Z6248,Z1381,Z1381⟩,⟨Z2472,(R Z7302 u80 80),Z2472,Z2472⟩,Z3823⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5595 u36 36) u96 96) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u1 Z1666 1),Z6592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2741,(R Z7713 u88 88),Z2741,Z2741⟩,(R (R Z4440 u96 96) u109 109)⟩,⟨⟨(R Z754 u80 80),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1973,Z6884,Z1973,Z1973⟩,(R u57 Z3032 57),(R (R Z4840 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5253 u36 36) u100 100),Z141,Z141⟩,⟨Z1121,Z6012,Z1121,Z1121⟩,⟨Z2252,(R Z7121 u88 88),Z2252,Z2252⟩,Z3521⟩,⟨⟨(R u65 Z415 65),(R (R Z5447 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z6324 u80 80),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u114 Z2590 114),(R Z7454 u80 80),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3868⟩,⟨⟨Z581,(R Z5623 u96 96),Z581,Z581⟩,⟨Z1712,Z6676,Z1712,Z1712⟩,⟨Z2836,Z7792,Z2836,Z2836⟩,(R Z4590 u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z5779 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2052 u36 36),(R Z6902 u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z4898 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4979 u36 36) u96 96) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z5819 u109 109) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2131 u109 109),(R Z6942 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3320⟩,⟨⟨Z269,(R Z5314 u96 96),Z269,Z269⟩,⟨(R u20 Z1200 20),Z6100,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2310,(R Z7198 u80 80),Z2310,Z2310⟩,Z3663⟩,⟨⟨Z479,(R (R Z5518 u93 93) u96 96),Z479,Z479⟩,⟨(R u62 Z1513 62),Z6428,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2649,Z7496,Z2649,Z2649⟩,(R Z4072 u96 96)⟩,⟨⟨Z652,(R (R (R Z5655 u36 36) u100 100) u109 109),Z652,Z652⟩,⟨(R (R Z1816 u100 100) u103 103),Z6772,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,Z2916,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5041 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5866,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2198,Z7017,Z2198,Z2198⟩,Z3378⟩,⟨⟨(R u7 Z316 7),(R (R Z5360 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z6192 u88 88),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2423,Z7273,Z2423,Z2423⟩,Z3755⟩,⟨⟨Z522,(R (R Z5577 u93 93) u117 117),Z522,Z522⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R Z6508 u88 88),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R u114 Z2694 114),Z7669,(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5684 u36 36) u100 100) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1924,Z6820,Z1924,Z1924⟩,(R u121 Z2963 121),(R (R (R Z4826 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5238 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5960,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2236,Z7060,Z2236,Z2236⟩,Z3445⟩,⟨⟨(R u7 Z342 7),(R (R Z5427 u93 93) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1389 u92 92),Z6268,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2485,Z7382,Z2485,Z2485⟩,Z3828⟩,⟨⟨(R u28 Z554 28),(R Z5601 u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1677 1),Z6620,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2786 62),(R Z7726 u88 88),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4456 u96 96) u117 117)⟩,⟨⟨Z777,Z5715,Z777,Z777⟩,⟨(R u7 Z1981 7),Z6888,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3047 121),(R (R (R Z4848 u36 36) u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5257 u36 36) u100 100) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6028,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2261,Z7145,Z2261,Z2261⟩,Z3550⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z6340 u80 80),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7461 u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3876⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z5629 u96 96) u109 109),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u114 Z1746 114),Z6704,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2850,Z7812,Z2850,Z2850⟩,Z4616⟩,⟨⟨(R u65 Z851 65),(R Z5783 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2070,Z6911,Z2070,Z2070⟩,(R u62 (R u57 Z3130 57) 62),(R Z4924 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4989 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z5831 u109 109) u127 127),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z2164,Z6975,Z2164,Z2164⟩,Z3333⟩,⟨⟨Z289,(R (R (R Z5340 u36 36) u96 96) u100 100),Z289,Z289⟩,⟨(R u121 Z1265 121),Z6116,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2386 126),(R Z7240 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3689⟩,⟨⟨Z483,(R (R (R Z5522 u36 36) u93 93) u100 100),Z483,Z483⟩,⟨(R u62 Z1519 62),Z6444,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2658,(R Z7584 u88 88),Z2658,Z2658⟩,(R (R Z4208 u36 36) u100 100)⟩,⟨⟨Z663,(R (R Z5663 u36 36) u100 100),Z663,Z663⟩,⟨Z1879,Z6801,Z1879,Z1879⟩,(R (R Z2930 u88 88) u128 128),Z4782⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5209 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z989 20),(R Z5872 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2216,Z7027,Z2216,Z2216⟩,Z3386⟩,⟨⟨(R u71 Z320 71),(R Z5382 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1349 28),Z6216,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2449 u103 103) u109 109),Z7283,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,Z3762⟩,⟨⟨Z538,(R (R Z5585 u93 93) u127 127),Z538,Z538⟩,⟨Z1609,(R Z6524 u88 88),Z1609,Z1609⟩,⟨Z2722,Z7683,Z2722,Z2722⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u7 Z723 7),(R (R Z5691 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1937,(R Z6835 u88 88),Z1937,Z1937⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4830 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5244 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5976,Z1076,Z1076⟩,⟨Z2240,(R Z7073 u80 80),Z2240,Z2240⟩,Z3470⟩,⟨⟨(R u71 Z364 71),(R Z5436 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,Z6288,Z1393,Z1393⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z7423 u80 80) u88 88),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3839⟩,⟨⟨(R u28 Z558 28),(R Z5610 u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1694 65),Z6644,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2812 126),(R Z7730 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R (R Z4484 u36 36) u100 100) u109 109)⟩,⟨⟨Z783,Z5750,Z783,Z783⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3060 121),Z4869⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5266,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6044 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2275,Z7157,Z2275,Z2275⟩,Z3610⟩,⟨⟨(R u65 Z431 65),(R Z5490 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,Z6356,Z1450,Z1450⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z7467 u80 80),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3881⟩,⟨⟨Z599,(R (R Z5634 u96 96) u117 117),Z599,Z599⟩,⟨(R u114 Z1758 114),Z6715,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z7826,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4696 u117 117)⟩,⟨⟨(R u114 Z899 114),(R Z5788 u127 127),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6918,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u126 Z3198 126),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4997 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z977 20),(R (R Z5836 u109 109) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2183 u122 122),(R Z6985 u88 88),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3351⟩,⟨⟨Z295,(R (R Z5348 u96 96) u117 117),Z295,Z295⟩,⟨(R u121 Z1277 121),Z6136,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),(R Z7247 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707⟩,⟨⟨Z490,(R (R Z5534 u93 93) u109 109),Z490,Z490⟩,⟨Z1557,Z6468,Z1557,Z1557⟩,⟨Z2663,Z7627,Z2663,Z2663⟩,Z4308⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5670 u36 36) u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1894,Z6811,Z1894,Z1894⟩,(R u121 Z2955 121),(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,Z5898,Z1027,Z1027⟩,⟨Z2222,Z7032,Z2222,Z2222⟩,Z3415⟩,⟨⟨Z334,(R (R Z5396 u109 109) u127 127),Z334,Z334⟩,⟨Z1359,Z6232,Z1359,Z1359⟩,⟨Z2454,(R Z7293 u80 80),Z2454,Z2454⟩,Z3789⟩,⟨⟨Z545,(R (R (R (R Z5590 u36 36) u96 96) u100 100) u109 109),Z545,Z545⟩,⟨(R u28 Z1618 28),Z6576,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2732,(R Z7702 u88 88),Z2732,Z2732⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z5700 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,Z6850,Z1957,Z1957⟩,(R u57 Z3021 57),(R Z4835 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5248 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1101,Z5996,Z1101,Z1101⟩,⟨Z2245,(R Z7107 u88 88),Z2245,Z2245⟩,Z3501⟩,⟨⟨(R u1 Z392 1),(R (R Z5442 u96 96) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z6304 u80 80),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z7440 u80 80) u88 88),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3861⟩,⟨⟨(R u28 Z565 28),(R (R Z5616 u96 96) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1701 65),Z6660,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z7777,Z2825,Z2825⟩,Z4548⟩,⟨⟨(R u1 Z823 1),Z5759,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),Z6897,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3118 u122 122) u128 128),(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5288 u109 109) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6057 u88 88),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2287,Z7166,Z2287,Z2287⟩,Z3632⟩,⟨⟨Z461,(R Z5508 u127 127),Z461,Z461⟩,⟨Z1461,Z6380,Z1461,Z1461⟩,⟨Z2623,(R Z7473 u80 80),Z2623,Z2623⟩,Z3885⟩,⟨⟨Z621,(R Z5645 u96 96),Z621,Z621⟩,⟨(R Z1788 u36 36),(R Z6733 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2882,Z7845,Z2882,Z2882⟩,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R Z911 u84 84),(R Z5794 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u57 Z2086 57),Z6927,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3229,(R Z4944 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22549 ok22549)
