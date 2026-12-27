import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s14344 : Store4 := (node (node (node (node (node (lf 155653) (lf 4228309015) (lf 1974385) (lf 12482723894)) (node (lf 3288473609) (lf 8486466157489704943750) (lf 2007277) (lf 125358553464886)) (node (lf 837756402579759250) (lf 14698569923) (lf 3391851) (lf 1130500273559961622)) (node (lf 102816082649251) (lf 57731273252903) (lf 125354526933016) (lf 5534689829625983565832))) (node (node (lf 872488965) (lf 1564735) (lf 974947) (lf 1786068)) (node (lf 99516071190675) (lf 129206375243971) (lf 3178765) (lf 14631469260)) (node (lf 14966579355) (lf 14564384981) (lf 3473785) (lf 138000118136864)) (node (lf 1062946280693907596) (lf 66528037642341) (lf 8412679151501408124952) (lf 999913477626265638))) (node (node (lf 1630343) (lf 13624729795) (lf 2040053) (lf 136354877866086)) (node (lf 84023517438318590189256710) (lf 1695823) (lf 3227943) (lf 136354073313400)) (node (lf 12013887651) (lf 1126020317460381850) (lf 1116976279532273688) (lf 1130517866820010022)) (node (lf 12819226795) (lf 9224444023324234498218) (lf 1786012) (lf 12819226795))) (node (node (lf 112711552966797) (lf 15369543813) (lf 8121147481) (lf 1035944474608189492)) (node (lf 84122707067016) (lf 16040845519) (lf 3244351) (lf 1080990369036763238)) (node (lf 10846928735012479320070) (lf 15369789603) (lf 1035930177937129530) (lf 1130517868430622782)) (node (lf 1466419) (lf 7584211051) (lf 14631469212) (lf 1466419)))) (node (node (node (lf 548883) (lf 8120623157) (lf 1657386792661942320) (lf 15301640246)) (node (lf 11879456909) (lf 14564237449) (lf 25636552766) (lf 125358956118070)) (node (lf 86322065875085) (lf 1098997070630109332) (lf 3285391) (lf 1130517865746268182)) (node (lf 1053944579064430763) (lf 128108608413863) (lf 136349643374616) (lf 8559964864919107715080))) (node (node (lf 11074084997) (lf 12819325087) (lf 2007219) (lf 16107864176)) (node (lf 86321931657349) (lf 1053955576194228418) (lf 3244303) (lf 136353670594680)) (node (lf 999903581552459926) (lf 14564384921) (lf 3359103) (lf 138002265882656)) (node (lf 3288719399) (lf 16175145191) (lf 1035947771264024600) (lf 1044957172629045318))) (node (node (lf 1188959098322862084) (lf 1613893) (lf 2023543) (lf 1117012565899018284)) (node (lf 963853893275631750) (lf 5302214727) (lf 3375405) (lf 1117018066141511780)) (node (lf 55528894341157) (lf 122610177982622) (lf 1671303) (lf 1130507971483648042)) (node (lf 16040583343) (lf 15906726117) (lf 16644276344) (lf 16040583343))) (node (node (lf 1302673) (lf 125908377182341) (lf 9445854497302812360920) (lf 981902378591240244)) (node (lf 1269787) (lf 132505178595533) (lf 3227975) (lf 1117024663613931632)) (node (lf 95668720124038) (lf 1876069) (lf 131956026171504) (lf 1130517868967493702)) (node (lf 12550840499) (lf 132507192090855) (lf 136354072854648) (lf 12550840499)))) (node (node (node (lf 1597573) (lf 34638576050203) (lf 132507191877809) (lf 16643981366)) (node (lf 1812127763) (lf 1044953874766020804) (lf 2105585) (lf 1117018059967332406)) (node (lf 86321998758028) (lf 122610110881991) (lf 3482023) (lf 1130493676758532122)) (node (lf 26941055131685) (lf 8781695141208057757862) (lf 8412526029114077249560) (lf 675621310113693716))) (node (node (lf 11074183301) (lf 2097342) (lf 2023603) (lf 15436824678)) (node (lf 99516339626117) (lf 114912724082885) (lf 3277079) (lf 131956026736752)) (node (lf 2885984291) (lf 136903762026649) (lf 3473791) (lf 1103475378200330276)) (node (lf 4228243495) (lf 16712081641) (lf 8634103130781108699160) (lf 1044957173837004888))) (node (node (lf 352267) (lf 117111747289283) (lf 974935) (lf 1026919677798301748)) (node (lf 1677910037) (lf 14027448519) (lf 3211569) (lf 1117021364676395114)) (node (lf 99517413499013) (lf 729169) (lf 16644104312) (lf 1130522265135022122)) (node (lf 11879702701) (lf 16175177933) (lf 14228357174) (lf 11879702701))) (node (node (lf 1433735) (lf 12027736550504854511622) (lf 1153058410180968664) (lf 8634112153373526245428)) (node (lf 10404224882845061103626) (lf 132505178579089) (lf 3318163) (lf 1130507969470382092)) (node (lf 58827831877675) (lf 128108474179749) (lf 1026906487148806168) (lf 138003609108554)) (node (lf 12550824083) (lf 132507192058031) (lf 13691682868) (lf 12550824083)))) (node (node (node (lf 1335443) (lf 1126004372998078634) (lf 8892402629997261095088) (lf 15302492260)) (node (lf 14161207443) (lf 1486230763019452426) (lf 3482023) (lf 1035947773545726010)) (node (lf 2214846487) (lf 1777753) (lf 3375481) (lf 1130507970409906202)) (node (lf 97318390292621) (lf 1908841) (lf 1026932875427872792) (lf 999890386807996438))) (node (node (lf 188423) (lf 5033746499) (lf 1859795) (lf 128658162139236)) (node (lf 7822230218758660702340) (lf 936861435992506508) (lf 3178785) (lf 1026938377012543574)) (node (lf 15235063971) (lf 120410684874907) (lf 810731504870522904) (lf 1130496976098770982)) (node (lf 11879702695) (lf 1630363545429098538) (lf 1278006) (lf 11879702695))) (node (node (lf 112710479126669) (lf 15369609413) (lf 16712130775) (lf 116561924227124)) (node (lf 48929945346057) (lf 14966972619) (lf 3391803) (lf 1080983771698561110)) (node (lf 810742502000967812) (lf 7181492323) (lf 1116991672695062580) (lf 1130517867491098672)) (node (lf 16174686381) (lf 15906480301) (lf 125358017052772) (lf 16174686381))) (node (node (lf 1695919) (lf 15503777987) (lf 2105595) (lf 14228750390)) (node (lf 120407060603027) (lf 14295916739) (lf 3457381) (lf 1130488178931875862)) (node (lf 129204361732267) (lf 9003074085041038983332) (lf 102264782405656) (lf 1130534362313244752)) (node (lf 134152566751380) (lf 1080995317913796782) (lf 126455917625396) (lf 134152566751380))))) (node (node (node (node (lf 286725) (lf 3691307031) (lf 62129856716849) (lf 1671222)) (node (lf 5435957257) (lf 14027382981) (lf 140754267570412) (lf 128657088397366)) (node (lf 981871590655615122) (lf 14698569875) (lf 3441003) (lf 1130507970141470742)) (node (lf 129205167022243) (lf 61029808136231) (lf 126454038577176) (lf 666607513789169672))) (node (node (lf 2483101701) (lf 4228341815) (lf 1666396739890462770) (lf 15302557796)) (node (lf 99516339626131) (lf 129207314784459) (lf 3293453) (lf 125358554316900)) (node (lf 12819095703) (lf 136903762043093) (lf 3187075) (lf 138000520839200)) (node (lf 1062944631225090188) (lf 132506789404901) (lf 8486466127796380549144) (lf 1044957170481561638))) (node (node (lf 1122313) (lf 14161633475) (lf 2007269) (lf 136355548954736)) (node (lf 84023517546408279781031942) (lf 5436465227) (lf 3309863) (lf 1035953272848695396)) (node (lf 15235113123) (lf 122610245099727) (lf 1278087) (lf 138003608813606)) (node (lf 16040452267) (lf 9224444023324234301610) (lf 15302099044) (lf 16040452267))) (node (node (lf 774704907479523460) (lf 125908377247941) (lf 8121032793) (lf 1053958873117704244)) (node (lf 118757524684948) (lf 1712209) (lf 3547567) (lf 1117019166055792742)) (node (lf 10847144907794593103878) (lf 15772475619) (lf 1035945571099918422) (lf 138003609010238)) (node (lf 3691421747) (lf 7584211047) (lf 125358553923684) (lf 3691421747)))) (node (node (node (lf 548899) (lf 8120623129) (lf 1657386792259289136) (lf 15435874358)) (node (lf 11879456905) (lf 15638143185) (lf 25636487230) (lf 128657491050550)) (node (lf 86321998758028) (lf 1098995421161226388) (lf 3375473) (lf 138003608682518)) (node (lf 1053944578930204834) (lf 131407143297191) (lf 774702702415675416) (lf 1044909887320227848))) (node (node (lf 10000375941) (lf 105015844126878) (lf 2056439) (lf 16644735096)) (node (lf 99516339658901) (lf 1053962173398221003) (lf 3293455) (lf 119861130395734)) (node (lf 1297054836638023696) (lf 136903762043033) (lf 3383707) (lf 138002668584992)) (node (lf 3154468903) (lf 16712016103) (lf 1053962169773539352) (lf 1071978770393317446))) (node (node (lf 1188963496839159814) (lf 13758931139) (lf 991351) (lf 112162266071092)) (node (lf 963857191877664902) (lf 7449731147) (lf 3440941) (lf 1053968770869837926)) (node (lf 99517413499043) (lf 122610177917086) (lf 1736839) (lf 1130512369530224682)) (node (lf 1450033) (lf 15906726093) (lf 112161730035756) (lf 1450033))) (node (node (lf 1433745) (lf 1630279) (lf 1153058410315284712) (lf 1026940573888315444)) (node (lf 10404224882845061103626) (lf 16174948559) (lf 3260743) (lf 1130522262853320712)) (node (lf 1035923583015338118) (lf 1603338648727339076) (lf 136354072682616) (lf 138003609075782)) (node (lf 12148170915) (lf 132507192090831) (lf 1117021360918298730) (lf 12148170915)))) (node (node (node (lf 1204359) (lf 1414164371814629418) (lf 132507057856689) (lf 14228602938)) (node (lf 10403094675) (lf 972891882010476680) (lf 3187075) (lf 116561924276282)) (node (lf 10537304204) (lf 122609976533143) (lf 3391859) (lf 1130494776270176282)) (node (lf 26941055131661) (lf 9076843046387410583718) (lf 1026904284635512856) (lf 122055857274902))) (node (node (lf 13221666949) (lf 17181425840) (lf 2056419) (lf 15705260138)) (node (lf 117108525670533) (lf 114912724082829) (lf 3293463) (lf 136354073247864)) (node (lf 2886000675) (lf 16711884953) (lf 3539327) (lf 1130514568150859812)) (node (lf 7449468967) (lf 1117024664621465828) (lf 9150611964845915668504) (lf 1071978771601277016))) (node (node (lf 9887652990688889487364) (lf 125907840311491) (lf 974903) (lf 1035926877187260468)) (node (lf 18143619768329) (lf 14966989007) (lf 3424565) (lf 1117024663211278448)) (node (lf 125906229502117) (lf 1859683) (lf 1116987274648551468) (lf 138003608846378)) (node (lf 132503030849709) (lf 16175177901) (lf 14631010358) (lf 132503030849709))) (node (node (lf 1695879) (lf 98531217821735768159698950) (lf 2056427) (lf 8855473082258443518004)) (node (lf 102815008792731) (lf 1728595) (lf 3375461) (lf 1130512367516958732)) (node (lf 90067113590792198824411146) (lf 9003074085041039229124) (lf 1053928084913078296) (lf 1130534361910591562)) (node (lf 1482805) (lf 131407411994831) (lf 14228553780) (lf 1482805)))) (node (node (node (lf 1597587) (lf 1126004372998078618) (lf 9445818464107209818288) (lf 15436709990)) (node (lf 14161240211) (lf 12175328513094792527882) (lf 3383707) (lf 1053962172055240762)) (node (lf 4228112411) (lf 8120901719) (lf 3408249) (lf 138003608715290)) (node (lf 95119232770189) (lf 62129454243941) (lf 1035940074682630168) (lf 999913476552523798))) (node (node (lf 1122439) (lf 13624713411) (lf 1859763) (lf 131956697071716)) (node (lf 1237015) (lf 1062963875027697804) (lf 3211553) (lf 1053959974776815702)) (node (lf 11476983971) (lf 1126021967331868874) (lf 119856969080856) (lf 1130507971215212582)) (node (lf 12819243183) (lf 1630361895557480490) (lf 1671324) (lf 12819243183))) (node (node (lf 112711552868493) (lf 13758931077) (lf 16577781975) (lf 119860459110452)) (node (lf 2214797333) (lf 16040714443) (lf 3440955) (lf 1117012568717590614)) (node (lf 1026919682631049378) (lf 15504023779) (lf 14228185142) (lf 138003608895536)) (node (lf 132503030833297) (lf 8855504637150434525356) (lf 126457528680550) (lf 132503030833297))) (node (node (lf 927837191354318982) (lf 15503843527) (lf 2056429) (lf 14631403574)) (node (lf 120409073885339) (lf 14295916691) (lf 3539301) (lf 137998775877654)) (node (lf 102815948431523) (lf 1892455) (lf 13691453464) (lf 1130534362850115672)) (node (lf 1098977826827436180) (lf 1080995317913600174) (lf 128654940913716) (lf 1098977826827436180))))) (node (node (node (node (lf 548869) (lf 34638307581975) (lf 1657386792662138960) (lf 1736758)) (node (lf 5436219409) (lf 15638077639) (lf 25636552814) (lf 136353669906486)) (node (lf 981886983818403986) (lf 8043744303020015894674) (lf 3457387) (lf 1130512368188047382)) (node (lf 837765199746654370) (lf 108203214782563847118798886) (lf 128653061865496) (lf 675614713043927048))) (node (node (lf 9463472261) (lf 11732412989545260630046) (lf 2007267) (lf 15436775526)) (node (lf 117108525670547) (lf 129207314800843) (lf 3162383) (lf 128657089200234)) (node (lf 14966579351) (lf 119311441764505) (lf 3219847) (lf 138001460477984)) (node (lf 1062946280693858444) (lf 136904835916005) (lf 8634040080386325397528) (lf 1071978768245833766))) (node (node (lf 9739988966106397196292) (lf 15235375299) (lf 2007253) (lf 1117009267364134956)) (node (lf 711652314142883974) (lf 5436465223) (lf 3195179) (lf 1053967671358210148)) (node (lf 8338730055520019054755) (lf 122610245099679) (lf 12080701492) (lf 1130534359494672422)) (node (lf 12819226791) (lf 9224435015574619766954) (lf 15436316774) (lf 12819226791))) (node (node (lf 918828891648401540) (lf 117111747289221) (lf 1693419988264484952) (lf 1080980470881976372)) (node (lf 118757524684936) (lf 1513271052884099088) (lf 3162439) (lf 1080992568060018794)) (node (lf 10847144912192639614982) (lf 15772442819) (lf 126458468032614) (lf 1130534361105285182)) (node (lf 3959857203) (lf 7449960551) (lf 126458065551462) (lf 3959857203)))) (node (node (node (lf 1204357) (lf 8120606745) (lf 132507192074449) (lf 15704342582)) (node (lf 14027202705) (lf 14564335753) (lf 17249018097) (lf 131956025983030)) (node (lf 10537353364) (lf 1098997070629994644) (lf 3408241) (lf 1130534358420930582)) (node (lf 1053944579064422562) (lf 9076870068535266394310) (lf 981879286967664664) (lf 999890385868472328))) (node (node (lf 11074117765) (lf 1556656) (lf 2023651) (lf 125358687682646)) (node (lf 117108525703317) (lf 1053962173263995074) (lf 3162391) (lf 126458468597862)) (node (lf 1335331) (lf 16711885013) (lf 3408255) (lf 16846143520)) (node (lf 4228243499) (lf 16175145189) (lf 1080983767537811480) (lf 1044957173300133968))) (node (node (lf 684626317392527492) (lf 14295802051) (lf 8121147495) (lf 116560312582196)) (node (lf 963857191810515078) (lf 7449731143) (lf 3522861) (lf 1080990368634110054)) (node (lf 125905692565667) (lf 122609909481630) (lf 15436144742) (lf 1130514568553513002)) (node (lf 1369121227842879504) (lf 15906726061) (lf 119858848301108) (lf 1369121227842879504))) (node (node (lf 1695889) (lf 12027664488512300269574) (lf 1153058410315284696) (lf 1117012566435889204)) (node (lf 1270031589404983306) (lf 16174948557) (lf 3195211) (lf 1130485979237498892)) (node (lf 126455515504774) (lf 1603338648727339044) (lf 1117021359509012586) (lf 1130534361642156102)) (node (lf 12148170899) (lf 132507192090799) (lf 14228488236) (lf 12148170899)))) (node (node (node (lf 1335431) (lf 1414164371814629402) (lf 9445818464107210014928) (lf 14631256122)) (node (lf 10403111059) (lf 1044949476048404616) (lf 3252619) (lf 1026937275756085306)) (node (lf 1302559) (lf 9076770979996205891734) (lf 3424627) (lf 1130496975293464602)) (node (lf 1351106279510458404) (lf 9076870068535266164902) (lf 963882480644571160) (lf 1044917583901622294))) (node (node (lf 13221798021) (lf 2097328) (lf 2056403) (lf 16644784248)) (node (lf 117110136348821) (lf 112713566560397) (lf 3195163) (lf 1117019165116268646)) (node (lf 11476967587) (lf 1117012018962530456) (lf 85772108619800) (lf 138003608797220)) (node (lf 7449600047) (lf 61030076604459) (lf 8634112137980363456536) (lf 1071984269562069096))) (node (node (lf 9887652990688889487364) (lf 125908377182403) (lf 7986667575) (lf 1080962874132054068)) (node (lf 2214797335) (lf 16040730831) (lf 3473717) (lf 1026940576170016854)) (node (lf 125905692565637) (lf 6913040483) (lf 98965106638900) (lf 1130534359763107882)) (node (lf 16174686383) (lf 15906676941) (lf 128653330300982) (lf 16174686383))) (node (node (lf 1433759) (lf 13893165251) (lf 2056411) (lf 8855491096656953032756)) (node (lf 120407194837147) (lf 14430150867) (lf 3391845) (lf 1130517865075179532)) (node (lf 90068884532267569981440010) (lf 9003074085041039229092) (lf 98966247473176) (lf 138003609157712)) (node (lf 1387137825643986964) (lf 131407411994799) (lf 14631206964) (lf 1387137825643986964)))) (node (node (node (lf 1597603) (lf 1126004372998013082) (lf 9445818464106941382832) (lf 16644669560)) (node (lf 1220629) (lf 120410416455883) (lf 3178761) (lf 1080983769819512890)) (node (lf 10671579287) (lf 5973401625) (lf 3424633) (lf 1130534358689366042)) (node (lf 97318390243469) (lf 66527500755045) (lf 1053954473192144920) (lf 999917874599100438))) (node (node (lf 1237127) (lf 14161584323) (lf 1728691) (lf 136354743648356)) (node (lf 47832447000599) (lf 1062962225558880396) (lf 3244321) (lf 125358957035620)) (node (lf 12013854883) (lf 1126021967331868826) (lf 1035911486239457304) (lf 1130512369261789222)) (node (lf 16040468655) (lf 131407411962027) (lf 1736860) (lf 16040468655))) (node (node (lf 112710479093893) (lf 15369674949) (lf 136356019618006) (lf 119860995981364)) (node (lf 1677893641) (lf 14966972615) (lf 3473723) (lf 1117018066544164964)) (node (lf 1026915284114751620) (lf 15772459235) (lf 126452897726518) (lf 1130512370872401982)) (node (lf 16174686353) (lf 1957999) (lf 128656551936106) (lf 16174686353))) (node (node (lf 1140957193) (lf 15503909063) (lf 2105589) (lf 136353133035574)) (node (lf 120409073901723) (lf 14698602707) (lf 3424615) (lf 1130494776001740822)) (node (lf 129204227498147) (lf 61029942616135) (lf 14228324376) (lf 138004280361064)) (node (lf 134152566636692) (lf 1080995317645164718) (lf 131953475846196) (lf 134152566636692))))) (node (node (node (node (lf 286739) (lf 3691421721) (lf 1657386792662138928) (lf 1785910)) (node (lf 9731940489) (lf 15638143173) (lf 210014640652350) (lf 119861129429046)) (node (lf 981886983952621714) (lf 1098997070630109380) (lf 3539307) (lf 1130514567211335702)) (node (lf 1053937981860438178) (lf 131407277777063) (lf 131951596797976) (lf 999881589775319048))) (node (node (lf 10000343173) (lf 12819325103) (lf 2007251) (lf 15705210986)) (node (lf 117110136283283) (lf 129207314768067) (lf 3211535) (lf 131955624083568)) (node (lf 14966841503) (lf 16711885015) (lf 3416479) (lf 138001997414432)) (node (lf 3288719403) (lf 15638257893) (lf 1026940572009267224) (lf 999913479773749318))) (node (node (lf 9739988966106397196292) (lf 8338874188302428700867) (lf 2007221) (lf 1035947772606201900)) (node (lf 7895918115861830975622) (lf 7449747535) (lf 3244331) (lf 1080989269122482276)) (node (lf 1351717) (lf 122610177982670) (lf 1105974) (lf 1130500274902138922)) (node (lf 16040452263) (lf 16175177963) (lf 16107405424) (lf 16040452263))) (node (node (lf 81605370723245044590002182) (lf 125907840311429) (lf 141303956185305) (lf 1117009267901005876)) (node (lf 118757524668552) (lf 14027448525) (lf 3211591) (lf 1117021365079048298)) (node (lf 88859811120685952352403462) (lf 15772442787) (lf 128657491288170) (lf 1130514570432561222)) (node (lf 3959873587) (lf 7449960527) (lf 131955623690352) (lf 3959873587)))) (node (node (node (lf 1335429) (lf 1531963) (lf 132507192074417) (lf 16107044918)) (node (lf 1204243) (lf 15638077577) (lf 2105593) (lf 136354072559670)) (node (lf 10537353356) (lf 1761367) (lf 3457393) (lf 137999044313114)) (node (lf 1417261) (lf 9076870068535266394278) (lf 981883685014241304) (lf 999913475612999688))) (node (node (lf 13221601413) (lf 17181425840) (lf 2023635) (lf 15302606948)) (node (lf 117110136316053) (lf 1053962173398212802) (lf 3227927) (lf 128657491853418)) (node (lf 2617548835) (lf 14564368537) (lf 3441023) (lf 138004682096672)) (node (lf 7449468971) (lf 16712016101) (lf 1117012564556840984) (lf 1071978771064406096))) (node (node (lf 221195) (lf 15369543875) (lf 974951) (lf 119858847465524)) (node (lf 1253401) (lf 14027448523) (lf 3178801) (lf 1080992567657365610)) (node (lf 125906229436579) (lf 1004422578034032798) (lf 16107233392) (lf 1130517867088445482)) (node (lf 1369155862660497424) (lf 16175177957) (lf 1053941279321047092) (lf 1369155862660497424))) (node (node (lf 1302663) (lf 12027736546106338197510) (lf 1121531563521933528) (lf 9150611980239078457396)) (node (lf 1270046982769172490) (lf 14027432081) (lf 3178833) (lf 137998104789004)) (node (lf 1400875) (lf 1603336999258325028) (lf 10470227992) (lf 1130517869235929162)) (node (lf 12550824099) (lf 132507192058063) (lf 12080037940) (lf 12550824099)))) (node (node (node (lf 1597575) (lf 105015911276699) (lf 9445818464107210014896) (lf 1736908)) (node (lf 12013723795) (lf 1663051) (lf 3318163) (lf 1117009268303659066)) (node (lf 2214846491) (lf 9076798001593970114710) (lf 3252619) (lf 1130500273828397082)) (node (lf 97318390292645) (lf 9076870067985174806694) (lf 119860458881048) (lf 999889287296352278))) (node (node (lf 73735) (lf 1597507) (lf 2056371) (lf 126459138850916)) (node (lf 117110136283269) (lf 1062963875027697860) (lf 3244315) (lf 1117021364139524202)) (node (lf 12013838499) (lf 122610245001371) (lf 10201653272) (lf 1130534359360454692)) (node (lf 11879702699) (lf 1630363545429098570) (lf 12080873524) (lf 11879702699))) (node (node (lf 95118293082253) (lf 14295867589) (lf 16712130791) (lf 954865387663999028)) (node (lf 1677910025) (lf 13893198023) (lf 3359035) (lf 1053962173934288982)) (node (lf 125906229436549) (lf 7181475939) (lf 119858848129076) (lf 1130512369932877872)) (node (lf 11879686289) (lf 15906676909) (lf 14228750492) (lf 11879686289))) (node (node (lf 1695903) (lf 14430036163) (lf 2056379) (lf 9150639001836842729524)) (node (lf 102814874558611) (lf 14698586323) (lf 3424613) (lf 138003608600588)) (node (lf 102816082665643) (lf 9003074083391570215076) (lf 10200989720) (lf 1130531063778312272)) (node (lf 134152566751396) (lf 1080995317913796814) (lf 125356405981236) (lf 134152566751396)))) (node (node (node (lf 873787397950718084) (lf 1126002723126591642) (lf 9445818463007429755056) (lf 14363033686)) (node (lf 86321931657363) (lf 120410282221763) (lf 3293449) (lf 8855491099955487916090)) (node (lf 12819095707) (lf 8120901657) (lf 3449251) (lf 137999849668640)) (node (lf 792728653582860428) (lf 66528037642343) (lf 981902376712192024) (lf 999907980068044838))) (node (node (lf 1368199) (lf 15235326147) (lf 9224480056518695862450) (lf 131956831289446)) (node (lf 84022336846697872777953286) (lf 1062963875027648652) (lf 3162407) (lf 128657491918954)) (node (lf 15235080355) (lf 1126021967331803290) (lf 1080947482513244184) (lf 1130514568285077542)) (node (lf 11745452199) (lf 9224444023324234498250) (lf 14362574934) (lf 11745452199))) (node (node (lf 112711552835717) (lf 14295801989) (lf 2039929) (lf 1026937275353432116)) (node (lf 2214797321) (lf 16040714439) (lf 3522875) (lf 1053968771272491110)) (node (lf 1026919682631049348) (lf 15369789635) (lf 136348502523958) (lf 1130514569895690302)) (node (lf 1080961229026328720) (lf 62129856929895) (lf 136353133330552) (lf 1080961229026328720))) (node (node (lf 2214731785) (lf 127008023044291) (lf 2105581) (lf 14631469110)) (node (lf 120409073868947) (lf 14430134467) (lf 3359083) (lf 1130496975025029142)) (node (lf 129205167038635) (lf 61029942616103) (lf 117657945423896) (lf 138004683014254)) (node (lf 4228309031) (lf 1076488969238724782) (lf 136351522422836) (lf 4228309031))))))
set_option maxRecDepth 524288 in
private def p14344 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6aa1c5c473071512561088493801203c2112c037092506ae03b803708ea11cc3b884cf055e1dac11b826e8353133c3b840bf892a1db4164877280a71d8c0928702800f0894003807700ea11cc0d583ff06f6014c415803708ee1c6c396804f00fe12cc05f875b035204b409984be817f01dc239807507f60ffc23a8433085602fc20883930eea133c16187708967045403384a90a2e130403a847308ee058c40b84b2897f06343a944ab8102020c39184110e55108e267875c800f001c0918053044a06c43b1422580a61d0a0d5c007024606ac0d9c225036606d439d42258e8a06c43b241ab80a61dfc0d580070246014c415847508e61d0c3b1871b044a1d4c108842309470b2c1668497901e1dc2211c2250ea604cc415871b009e045403b803708ea11cc03384a70952149428b84c509d205d41da8771099e0abc3b5823710250896415871b009e045403b8075006e11d42398477031a007409a82af0e6a1dc401182cb00ce080e2528523093a01220d5c05300fe1cb2003c053000e1c2a0b1c49702c502fe03b807508e6202a029c007024a1bf40d5882b0df2013c093870303621bec03f811500ee01d401b847508e602fc0b1837b04060ffc380870d07061c1426787070596019c25284a70a46149425084c500a61bfc10883b502e9080e23c81cf839608ca0d5c07508e611dc0968133031a1bfa05fc12708f208cc09280070df601fc41586f9009e1bf409387030362045401b84c309e212ac03384c10a2e131c251807700ea11d4219842b08e6014c37f8133042205d41f3870d07fe0fec207841107261c2426782c30e0d014e41581250df2013c37d807f00ea11cc23b81890332063c01086ec800f045403a803700a602fc0d581b1040a073c003807d04061fc437784c10332145c39084e10449001e10281b1022a035c003420384421f820e7c82b0e1d06a60d4807700ea11cc1ff83fb06f610040b184bf039d06ae02981978e5a049c39241658a4e144c21140bf8e3e014e02981270e86080c069807f1056045441b80bf02ca1c5c388819703561c5205fc0d3017d011601b8044835706ac003405381a620ac0298713017e1c62389c11500a61c4c069807f0362001a389c0531056034c38980bf812202fa112c2110449014e101805281d7024402784b701d512b64158719012202ec09480d300fe045401b8475008e127429184ad093d12de23a84b70a2e12bc24fc0c104030c3c1a3405384021cea022c02300890086010805282cb034c03f882b022a01dc03a803708e604bc003849f036613c438e84c302c920de069807f0352001a0b2c16506f60ffa39bc755032e1cda415c11f1055203603b807508e60b24165876b0efe0e2e1c583fe89770ed43b8412b897604aa3ffc1b50ea90e1e03b807508e60e1c1ff47f180ea11cc23b87f102c220643904007806e127c27884c302c2001c00187fe896720643a9449f806e127c259880c906b06f41ff4197826a065a0ccc47308ee06640c4480b881e0fea26cc13502b112f60de8414832f11cc23b8197031505ce10880ea80a301440b941bf88e611dc0df41198a4e136205fc03700fe046409580bf101612f20dfc13b037e0632419c1b902d10416006802502260412418c41107f5147628f851c905f088411847f790561fdc08f882d824e1c6a415c479046120a62288488904f1d7c16587648fc311e4117421583ce088c10a45298a5614a43f04825839608d2411c2e106952076043881c809b021c026480988ea11cc3a684cf0e95030e069812a807300e403388090185135e29584d6904301dc115449b89e6126c294848890230b74408481f805e019240ec02500c5201e012802702211ff616787fc892b0b2c16687668927019c25284a90926125424e84e9100e012240dc06704de12a428b84e8903304b40c648178266058a40ac23904dd1ff623a84730ff9204623a881090270e0c137481186260d3a407c4cf0ed51f9e04780910fce1c52406c045000202fa268c52509a1202e28b84ae901312bc28b84a8900f00141374633876a18ca402c04f00a21c52401c03b0099200623c82348fcf047c3f347ff817e0114256852309391ff615982aa8ff71fdc093877e8ff314b4280c5270a011fde23b84790fe608d23fac4770fe706ec11544978986019c24b84aa82bf07040c4415b82b6003c0af47f1826605823f7c76d099e1dca287c531080e126624c850e8fdb112c24387eb8f7611923f4c2e3056d1f9e23b8475020d04fe2228257060d04f609e813f087d1f96220832d075611a23f1c059057d1f862258488827304e400f47df815611040f481f8864b111417a8325015a0c223eec459064e1f6e247846d888211b228ac51508451f6623b821b043a07bc0c344d38a3e134a0eac1dd03aa01ea3ebc059021d1f56219842509051f4e0df81868fa30f5413182b68f9f121420285290a56142a3e6c443060d04de09b8135043d1f2e10d821f026a1f260e08186811700ec045804c899f0b5c12082ae83ef111c0fb44bf897e148c267421f88ee087a3e3c1e903ed1f16039801e827304dc09c843e8f8711641a347c185c201ea238c48f08e111be22b846e869311042384347869201dc1a347bf82ae053c00f4435886a109c24147bd8a3613d629384f48f7714643dcc52b0a511ede17c82fb003d) (q (ReplayFast.packedGroup 6 0x19c2538525096a0b94187838b00e6001c166438b809e046c01b8067094e149425a807901d2008c25842e58952145c27484a70a4a12d408d82c5009e00dc13680ed801203b2029c11b058a013c01b805300ce06c43a1405385b601e41628473094e12a42928517096a13a4029819706f60fe4207877d07021d0a166c0cd0236013c04780ec80a7046c0278009047203c41088052846f02442564225846e08e4112876e84e70014024427188ee045c1158724844b11d423982ae840b0b4c16e876884031c840cc86ee836b1bd40cc874e82c310cc215847302c106be23a8473055e08ec00b82ab08f606e40b983e700f505d60e3838a825b11d4096416b88ea001c0b5834f061e00dc3b681750622024406080d90ef505d63b688110e19045601b8473022905ae16e82e10ed905860de83fb07fe103c1c9412f85a60b843bc412d800e0d2a075c239006e11d4100826c81a711d416e834a807306d4027811b006e019c254851709d2001c23a874d0e72034c3a5881105ba00e437f40d3800e00dc23a8239070609cc101830f0e9e0b4c1a74039869e0244102830f00710116254851709821294291849d0eaa06fc3a282210366001c01b847308ee1cdc0db812f008a06340b080cf002a006410280c50e19014e135874d01d6034a010c4751045002e010804f02360844005402180fa020c029400b8efe06bc2398475099e1dac166803700ce129429184a100161d6c112812d0eea1ff401086f6825b11e423d847308ee0b8c201841b07ca1a7a005c47308ea133c3bf876b059a06bc01b8067094a148c24e84a90a2e13a42608271007e129c29284c509de001c0dc81730eea002c0cb837b02d604b41f28174801706bc005817507c20b92138c77f035e1dac1668007006e10cc21584770e860e5c099838302ce15841378271040a0014187870b008e033c0654199836e06620c9c0070fe900860c9802082e711d4239817287cf022415f4173859e02340b982ae870f1fec3b242f187060892101c2c3006e20520d4c47307fe0dec1618083009e00dc0d68067094e12a42928517096a13a42608495032e1dac1c588170e85065e01b826e804700dc2398477037e06343a181350362008c39a40c7861e033c0634173802e01ea095c2f100f504561ff837b02c5034e01b847308ee1d343b781bf0386020c06940eb85aa10cc2158473037e070c1fd83ff081a0e4a069c18d0e7e04d40d887330047019c0118202800f001c3fb40c388e60fec1c5875708221da2029c6f70ffa1dd2025c74708221d3a003c04b00fe030c025807f00fa1bbc041872b0ffa1ca400381bf0e42014c39783b508ea11cc23b872504221a6a061c221032d014e025807f00ee01d423984ab07f5012e3fb804b1056001c0df8805022a01dc03a803708ea11cc23b8053024e049424980d302e6133c061812b096a14942538067093e209c108869b01d60f9c397412b81da03bc04882110e05030e03a8077000e012c0938493105606fc4028115006e0e1c061806681a701d403b800700a60e2c0b94053809620ac00381bf100a045403b807500a606a424981230ff606bc39086ff0fce034c07684b50a4a04aa0d4c053000e012c0d4882b037e201408a803708ea11cc03384a70a4a12d427684b302461fec076800901221c1437f84cf05361c1a259c4a70a4a13b425a8805022a11d423980ef01da00243a982110eba1d94267829b0ebd127e38682cb0e0d03ae01b80ea82e70494093804b1056001c0df8805022a00dc393870502e6024406984b68927124c0d681af0eba0e2c3b24493837e1d243a5838b093d030e25285230972001c0df80c30e4105ce382874b0eba02440b9438790120b2c3aa4129893e04a20d4c47508e61dac40681a8817711d423987ee80a7012c003807700ea0e2c3b5404b8fee014c2498387009620ac00381bf100a045401b84bf00ce12cc05d44bf80a620ac00381bf100a045401b84a5094e148c292849d096a03b400080910df6037c02344b3824e04a63a481af0ec902ee09484b30ff5014e24980bb0246014a259c1af0ea512c640284b101e2024438544b184221d4a256c03701a60302249c82b000e06fc4028387022a00dc025849f00ce129429184b9095a012c3fb882b000e06fc4028387022a00dc24f8067094e149425a8211092620ac00381bf100a0e1c08a80370096127c03384a90a2e13a403a806f02db09bc1bd816c85370ed414d40c3800e06fc08a80c2895b001c0df8721022a1d4c061c12501861bfa24fc1ad0ffd0e1e0258007037e20ac08a8037059a1c743aa87fb0efe1d9409282110e5e1c34075c0d301d5012e1358801000e01dc03a804308ea11cc1fd83870822012c16482c50ede06ae157823b0529012e025807708e601d41ff837b1056001c0df803708ea06ac24f826f046e08e41578728893f201408a84e90a2e12a403381ad0e4106ae01b8077022a001c0df882b100a01d423983ff06f6012c23a81ab09d213ac28b8509095212c403381ad0e2a1d4c09283470dfe0c3c0698091018106ae01b847504e209bc1878239068e06aa025c82b009620b438c404b832e01dc239807507fe0dec08a803708ea012c093805301a60244256826f09d61424258849e895b0014256404b80ee01d423983ff06f600dc06f804b093a148c272826f0472) (ReplayFast.packedGroup 6 0xc005c001010201fc391800100fa01fc100400988ea10cc215847308ee1d643b08779036a084434d8775076a0f943b78699099e0b640058396800b002416a80050fc10026000808300fa020423a84770eb21d8400181b480030004400400384221852000c0070396000401f81bf0372000c1608009006e030c01083870596008c00540218042011a01bc009058206e413582c9001605cc00280be801706bc3b7400985820b1416382c3017605d40d78766800700040dc8007008a00040dc800708ee08ac0048003000206e40df803f0396013c00380370016030c24980670952145c25780490ec2008e046807a8017081400580470ec20b443ae400b85aa0b7c3b44009800206e400384770456000c00081b9037e013c0038037001200e40948067094e1494276800b004500e60e5803708e60fec1ff800500960dec3b08225035a206a011c7490ec20e1c0b980230ebd000e00081b9000e011400081b9000e11dc1158003000206e40278007006e00e424980670952145c257804300921d8c069875c809306fc003847508e611dc023834f02d606bc02482110d360ed4069876680930c3c01b874b06260c4437f875101220364060404788ea11cc23b876b0ea61dfc2678052808705d4096876a8073000c00081bf009e001c01b80430252019c253852509da002c3a48387004606bc3af400b8952145c27484a70a4a13b425a8001037e013c003803708ea002c1a7830f035e09b424a80388017013c3bf87530016008c3b8404384d600040dc81bf08e60fec207812d0ec60b8c021847508e61d4c0d481ab0ee1000e00081b9000e11dc1158002804708e414d4003808e000c08d802305ba1d72001c04700061d7416e8762800700040df80030252013c01b8067008e0b8c23a847908f611cc23b81970092084434d83b507c20f9434e8699082a0e243b582d90ecd01263a982dd0e95011e00081b9000e0024022c11b04e1002600081bf000604a4027803700ce129c29284ed00121d8c16c875f04720a62004c001037e000c094804f006e019c254851709d2129c29284b5037200fc022821101e200240b64045837e1d4c16c80398952145c27481bf01d61d32001c2e10006008e08d876280070b8400081bf009e00dc011800300cd008e1708001037e013c01b84a5094e148c292849d096a1d8c024875280071d8c0d687528003001c23b87f3000e11d4239800100061d840468039058200144138023084500e600080030ec202340278007006e11d43b1872505a6045c002834f0366008c18780670eba12a440885170e0612bc11b4023870e1cec23a8433085611cc23b826b07060e5c2b286df0d3201ec1f081b70dc21d240e981710c8d001623981bd1061000e000800708ea000c160834b08ea11cc00284a30efd00161608473037a0fec20887748007000c000812d08ea10cc215847308ee01e416982dd05c20b6409782050e821dbc1cb83830dbe0ed41f080390dc207640c440038e86046c02780370002000c01181b300ce11d42398477008e09ac2678045000a014e10884bb0d35001602080070eea1d4c0468004808b046c027803700ce129c29284ed096a011405d84950531011e0038475086610ac2398477072e1dac02383830aca1b7c34c821107c21d4c0b186e0808f129c29284b50236013c022821101dd008e003847302c206f41fd80410822008c3a0874f036204cc08a40038002000c0d980470ed60b443ba4047886610ac13583970e86046c027803700ce12a428b84c100f211d423984770efe0e0c34c821104461d4c40c8166800701e408d8001009e00dc16d82d505be1dbc3a08769047206c403384a90a2e13a4137847306f60e041fc840f0eed0006001800100430b04096400180021cec001800708ea0d2c02782dd05c20b643ae83870ebe0e0c11c82030532139c29284ec8003000c0038001058a0b1c161802101750006001800708ea00041a54005836e01ea000c11b0006013c01b82dd05c20b640d980670952145c27480010e7a03ac39f4001809e046c01b8067094e149427684a50a46127421582e108660b741cb82d900e600043b380ed05310006027811b006e019c254851709d2129c29284b5094a148c24e800708ea11dc002821101e21a640478009000202441c1826d008e031c3864005809e046c01b806705e20112001c053000a000c3b1400588ea11cc161849680070014029800303661dac027811b006e019c02a8198809308440788001009106662398475099e129c29284ed009e06620b1c1b70045000e23981bd07fe0dec3a1811b009e06c401b8067094a148c24e80490006058a011c47308ee06240ed807a800b1d8c1608053009e00dc08d80050366019c011876a83330a643b84197894e149425a811b009e011424a8196804711cc23a84cf094e14942768055032e046c1608079009e008a0cbc4a70a4a13b4160804f053202ea011c0230ee20a6c3a94055894a148c24e80ec800b046c1608079009e11cc23b82db05be1d9c39e81b100ce129425385230a4a128425a84ed0532001424a874b03320624379818f00a903b601b827280a71d8c135805302c206cc162804f006e046c033826b02c212a428b84e9094e149425a811b0efe0b14076819707061d0a076c04f01d9014e3b182c5009e00dc08d80530366))) (q (ReplayFast.packedGroup 6 0x19c064823b099b029400f44b7892a1fb21e2c6750cee12dc33841db83b60f12264c2090b71131e104860e86270c4c1ba44c58db216b41bc868c8987082430644c1855e0b3c15f420384ca080a25fc01b002202e2039c5af040e1a3a00bc01700e50816221820480e701cc15744bb84121a2a207c44b081d12e612c838a896f0f8c1cf87ec880f0e8420344b3891e12da1d2c3a506b612ca1a0c3a5068112de23b8441090512d622783e309090cce19986ce8967115c1c6433387c61b2a148c333052112c61f083e50d9912561f0849486670a5419988028503110414044af83ae069214cc441053112b603084ab81f6043a254c491045d129e23a80fb018e109c102441b87c2106a252c4750905128e1f087ec8943099c0aa807e870307641c0444d84b201fa0edc44b073e076a0e9c1d30899127e104849d841a15da24bc2090ba912561f2867288e30f8c1c1416d87a205b219bc121066d07ee24881fa801f11c4007806489270aac15482f704760152007c00f0022061c03c82a8891303ec061447b81f6031c21e821e88e301ac0368187003a0aa2224c2e1038601ea20dc3a107050e4607d839087f30c8403343f780ce10bc065439583d203321c8c2f7018d0e0e22587eb09090e06248841a86ff087c115413b82761f4a19bc2d9066e0d2a1b2c3cb06ca0a84027406387ee01e41fc402f805e018a1bec42f01910dee21c805486830d6c0414041808200f421c842d062d0c9e2488468862b0e5421683908527112c24241b38546013a06ec3d900c20afa037c03d007601ba01fc03f065a152a06dc0bd0f3900fe01f82e3008200ec2a5829304ae1522068c041007a0bd418a403f807e1f6c01f80ef08ae11241cc83b10a9e1534038c3e30f9d01be037807101b603543c04071807a01bc01d878501a21e0a037c0df01ba035c3c8403f80e21234238806f00e60c9c1a6803f08f601040d9837b09120d041bf437b80de01cc1a6803d00760dea038c47100de01cc193834d08f600f401d807103660dee2ae83790ac500fe01f803d00761e3406b879880e301cc0388041007e0dec1fe837f0f461e7c1be87a486ff0e043d4837f0f550e061c083830f691226020803f0f5a1e9c1c087a088f700f401d828b0f36035c3c7447180e601c4037847108f60dec1d8832705160ccc1fe853f069a0f8c3d7447b88e20ccc1d5853c88e30ccc23841b380e601c4020803f08ae01241c98395091a06ca238c07300e201bc24783bf085e11641a68231045614ec10d853484e70f5c0a9827303ed11be1ad839288d7019c05c441d827a036220cc41908fe1072234c47709051136226846488470cb409f436b86ae0daa208c47f0465103e3fc84848807043c086802b00c90f9e15182bc87170d6c1c543c587be0d641db41a187b201840d043c3849e098400f43c188ae0efe2478048876b123c198846c87170e9c0414389866611b21c3c48f04610de605e879301be1e1a1bbc22b04610b1616280af087a0cbc0644375889611921b9c43b03ed0d8e1ab836c869f04a426e4341882208d2195c45906561f6a19fc47d08f205060a08143087d0cf623e847903de10fc0a1821e8677113c24343138a521462187c2fd04350c361ab836e8617101c24c8520861300c405c41cd838201ea0d3c3cb01a5014601a801e804f069c0e6802700a10c1e08e8095011d0bc61dc822102de0112172c08900c90b7e3dd848885a317f42ff83a10bed0b36247882e85970d541b642c981560132163c24d003d0b16057804c85870f8424342c18872020a14dc2f7027d0a662478482850312342414273887601fa138c45908d909be12b805484db0bdc02a426b875a020a11fc061022508f60f4804c8473097403e4117822e132211bc26300fd08962238482843b0a8c05f421b81f6031a10cc25d0f9908461b0801e840b1244241420381660152100c36106be007a0fec2f7017d03ae05a80ea83f7076411a41f9816a012a0edc46503a7147428141bf86c6013a0dcc34305fa02fa0dac3d9057906ce1b183fa8363056c0ae81eb009900de1b38036835f077c0d6c491046106ae1e580c483530d740414199845201ea0bac12702e9065e19082f5027d064e1f5807a82eb07243e0417383ca084a09bc13702b105b6176841e82d70f2c2414169847e08f421f416788ee1f2a0b1c51f0a29058628f84fc8267147c27b412f89c6137a096c4e3099904a628885048237144427c41178a5613fa08ac03f1065041622b87e481e3110423740ef888211c2076c44306e903ae22381fa81b300fc0b440d388e60f02066c4770435032e22084688193111418440c788ea0cf2062c4730789030e23a833e818311d41a040bf88ea0cea05dc03d0189024601e80ca811f00f4066408d807a0322041c44306e50206221837880ff110c1bb407d888a0c32033c445060d0156222830a80a711cc1e1404f88e60efa026c44703f1012e22381fc80931104235404788ee0872022c4770431010e22387c680030004375403987aa120a01bc365003d009e26884c48047009401d804c80430104140400b86960d3417e8340801300a4045400785da0ada001c12100050016013847508ee0412001c08d05a601ea000c7f71002064c00580070002020403e8083000a002423a847300061bc41c387fd0c661d7a001c47708ea) (q (ReplayFast.packedGroup 6 0xa7415b414587aa13f4244411583a6041616c834c8027096400940e385ea0112037c015028a060403d4017821a0c1c071401387aa018c1218237057a017400b845d035a004c05c806f0a75005e1ea8237057a0414121845d035a045401d803d002e0adc07280e105160424041843b093d08de00e801106be13aa0d6c3d5057a041402e8115068104d6104858a820b10e421e830500fe03dc0b3406384ba018a081c20b0b1d018e03182f7072203ec03380c1055a0b64190834c80e302d4026406380c601c418c806708720ebc082847f010501c6031807107320cb4082807d80ce11fc160407180c60a4c19683af0f61018e038806280830d2c020406380fa018c05a85f480fb015421e804d00c601f432d40898112077a03ec38507aa01f40818083010210ec1af813482070e140d6807d05f2019c12180b501660f5414582b7057e040c084845d046e0cf40ac42f987aa10e421e82f9046e04d60b38109057901f61ea806300fa015418c8439087a0be417d8243046e020c0b382bd07320a2c02e82b7002e026c3df8135008a08841e284b70cd90e9618380e087170f841c1438580c60f3c1d6808308720d841af8055014a02cc05a8557003d0d4617a80cc86830bd400f80f7093d0bd60f781f1003d0af626082bc80c7018c17b839101f6030416c82ad069a0bd41fc43238abe081c2a042f584c608ec1544293868e0a4c1c2406384ba018a149c26904aa0d1c17a87c3007e0c8c06480a5003e0456221847703de0d8421f406380c601c41a34105865a0ebc1fb407185ea0fe2031c25d052611dc27680710d621abc1f0811508a2121429884990d660a6423f882508120d44196810500c61eca08ac6b3070a1aaa038c11509da07cc1ea81ad0fa20af4171805d00e20e2c1f083a5007e0d021d2c56b07561a3c0418453074901ce19280728783081c2d7438b80ba06b41ea85690dd20d061d5838b046e042409b40718dca1b9c2b3838506820eac36b86df010611440384293852608342cb8381815a0cbc03e4293822a13b41ea87d1057a0b8c02e84bb07820f841c0850b0f720a4a1c0c381080a0e64041835b0aca0eaa1e0c2090d1901c61cc8070875710e41b0835f099a01521d4c08309f202021d2c3990f9d0e2e03e805508ce0b021c2c2f50646019a1c0c3e3073e101208ac11505b20cdc1a582ad80ea049c3ec411583e60452155c00f022a0aac24781ad0d410aae08a85170d81090e1ea84b8835b110c1ea8468822b0e4426781ad052e045412182ab05b60e9415642b187c2114c24242ad897a1ab2121c44308ee0f5413181030906020c23382b100ce01f415f81090485045608a81ad07220ab41c085110d650e060cb810307aa098c041839907c20a5c1c08209097a0e2c37143818d1e1a1c157c31b07050ab634682090dd1040e21c8102835b06b4313429187560f02078c3ab01e1003e23d800f07aa13f2121c439087a090c0b382ad07aa01fa0d6c291072217741488391035a0bdc21185ea835b06b4148c6af09860a4421186e6852310bc37383b50d16091610385aa8207098c02a83d5002e10ec1b08245093e0abc0498077059e145408141158a12045435781d385220e4408a838503a6173c2ea82070ae5074e19884e6835b0e4424b411585220454246832d09c9061e17b8422822b0e1428481150522074c15682ab059e01b4121823b00aa02b400884cf052e06b411081870752200c14a41d3870a04542f441878a3e1b8a08ac3850a120ab411d82430022007415582db059e061c00b84cf05220a5c1c085cd09a2015418c80ad0a4a074c2fc83a90832045418a45258a261942284c4b30521011e24f8431072e142409d81c5008d148e02e8265057d1456101801f04760afc0848054893f087c3e480cc830f0e1414884b3055a08ec121818700aa02b424f4505841a164a20fc2090d11061e259838105560b3c16d8515055a007403c8187048a006c03b84cf052e040c10f84310a12107a269c2090c1513261048608883f107c2ec44b3888a129e1e88326870b129c1488445064e0f441c885de86df134c09981f5070a0dba253c291072216dc14883910991107e2ed85cb02920e7428284aa87470f3c1ad83a301050e16124809d00a90586281816107090a46313829107a212cc20f4291883e129c26782ab05220ab228fc3e509561fe419d441f883e13b622183cf064d0e061e782ab055a0b3c16d838109d9107e253841f0d82129c28bc2090cfd107e28b83d109220a5c333865f06ae12f4207841f0cc1145e25386c109de17ca28ac3d30701103e20783b683a712ac1ce81d2897b12ac3fc84bc8a27082c2c84291802208ec167806d07620a42288c2090cf5142606c8396897b0f942278484883f0f7427b43ff883e0ffa253c4a707a60f4425e85bc8a0b140c09982ca897b003c23d44a7894e16f2108c08101da099c108441f897a107a27fc835083d13f607d80c7087210f40b3807f056a043a27cc43b02cd13de17683a908290efe099836d07320efa278c2090d0113be104867889db007400884ec89570d641f283b6801f003c25544ed848a08ec275c15900fd13a61ad83a301d9139e24684e587620d22271c45b0719138612082d705510ffe16d83fe8137090c04d87c5055d0ac615882cf00ce0be417b82ae89bf115c1cb44d18f6e) (ReplayFast.packedGroup 6 0x1a240048015001e00ac135806f041219aa038c32500cd005e197801680df01c4015c009002a003c35e86a301f604540828167019a127c10f87d70056109c2178439045204ec03784a7053a1b1c244838b073e0b8416e8399071a1b0a039c609041217da033c0670a0a1942033c2090a25011e278865e80570c6c35c4009801e0054004802b0cde011c21e86dd002a003c004869101b6041419282070b65011e00a8009001e036c13586dc805707a40b24015802a00ac261801500121b9c00a80090ada011c05e81f103de10f407d8105043603041a181110166007c14f86b6808f005406d84c3005702f40f485fb002b00ac00a827e8057085c015801500e602f40f485ef064a040a015c015040602f200ac21700e602f40f0843d01f60c3c0608343002a044404e802b064a04d40a481f509aa046c186824907f100ae21e830f068603ec060811101660c9414b835703d207c40f7843100ce103c25e841b07ba00ac1058539050100ae0f485550ca6011c32a4015817a01cc06480fb03d207c401580fb087a0304104855b002a19e2064c0bd03d217ca033c31901a2032403380b3058d085e10b80bd087a041413fc13700e5085e05e81e9087a04142fa420383d21972039c2170526080c06d800900e5085e05e81e900120a4c3364047892210a419381f103de10ec21880b3003e09fc023838d042e104c11942938406036c05e81e903e207bc21d81e1087a00241c880fb01820d0c088809d01660a4c19282ab0aa60a02155c29706ae05241b781f50a0613541db811b07ba0d8c18683990492019c188832309c6007c14f84bd0d690a4e2ac828186421342101c009017a07a406d843d020a19b40f881ef0d6615ac3478203003e094402a80ad0781044602a8111056a124a003c3d104ae001a135c11504d5091607d80cc83c7094402a416580e2036a09ac20d0269058e1058574817b058c12280bd02ca045409b4165822a17d205ec163048a02f413581370be902f60b18245017a04dc32e40bd82c6091407d821f01ee0414213816f0cb2193433184a706ae02f4332416381b600241228163022a01cc336411581f6059c24f821f027604520b1c0db0012091413586490dce1b6c33681490d1e11441ab844503c6058c15886b3094e1ba20b1c52d0a5e058c0b2426b85ee0412122c07101b60b240bac6050287082c2be411581f6087c0a1801d019a08a418782fd0686030403787d7055104261e884f681b7002431540bd87c20ac43fc83b8811b11943de836280c70174089401581f60a7c03182f480131f7400780090572005433586bd05021a2410385a6802b0b64004c00901b6005435f868b0502091200ac00f0012036c1a38115050204241408477002a071c33d82070b2d00563038281002a0524103858c802b0a04046835703e6005429782930b5a02f40ad8796802b078c00a816385e60dba08ac0db0c41042634382070b3d036e00481f3091e110400780fb020a11a41798439087a0bdc0668167043e127c1108229027604241ed80db0fae1aec341806f08a220a40f1829d0a5e058c244835505c20b7426f86ca821303ec082843d019a08a423b8115038e1224169834c81b703ec10f813b02de03341148221093e059c220848f08d20f6c3eb806f053a122417082dd055a137c258401583c611540b14009801e11dc0048015068e036c0e3865a81b71104247865d08d20f6c024808d01b50056004800f08ee03ec0828439087a0bdc066821f093e005408481c70cb1042609d816f04520884220848f08d203ec1ed87d7039a0a74244817505ba137c33184950559002624781e90fbe0aac04681f7009a03ec0848147016a0d1c11a82310396002411086bf04d61a8216cc2b9091e041421782f706060e2407d802a8573123c00781e90fbe0aac04681f701f60d1c11a80090d12169c1bc86d4811b0c1c046801903e2127a140c3b5085e0a0206dc6690c9e163c196831d01b50a4e158829284d711dc0e384c506ae0f84245826b0a5a102427a850105c60c341db8249052e0ae2169c06d08050ab60a287f909150a4e3438451090a0f843454281815a0cc406441c787a20a020a2c3570771041607d821b01820ab4082406381520174088404984ae0e02015c10d021e00ac05c4013838e1072008c06d0699003e16980fb05f6004c14982fb05a6018c007801301f6051422184770092116419582fd068610fc06081f10021012624780fb055a0d3416c80c1085e0ebc02442fb85a603ec15540998132023217cc2970fd10bc60f482c885a7018c31042c1852e092415b42ab83d2059c02140118552004405c810c85270ebc1ea8259075109ae286850b0a021ee4242848b08420bc211bc259056d004e03180130cb2004c03186a90026018c27741d385b20aa2007c0fb001e030a079c35b01e506b61e7826a82b3071c06c41378412181a079c27d09c501061e784e88027004c0a283d504b201fc09b805d00620442009c0fb00260f54008805d04ce0af2009c013008203cc12c83d500fe13640ac81ef008903ce12c80f281ef082430240f3802606b4020c0f701e603ec1b0835f0f8a01041a041ad844e03cc07d83d500fe056400a801d057a016403d80fb07aa018c17382b7066e0aac32e414588760d8424f4013802603ec0a282ad07aa0d3412c818185a6)))) (q (q (ReplayFast.packedGroup 6 0xc1c248800500f20dda002c07509220e640ea807b000a0d341f884e1017e10bc21c817f071d01d623a839908b609f417e800500f20fbc175827b058e1072002c4910732075403d83f102fe0c52000c21b001201ac248845f07320f44084816d086a0fbc0ea802b04a2023c03a83350002200c002880680eb10ac13e80750462049c18b406d83ee012c058811480d701ac034806d04560ac2047c4910592038407382310652023a01fc115007e013210dc34104360b142dc8343841615ba10dc3410bae12441e8821b0bc10aae22d82aa868316e419ec2090b6d0b660a782d8804b0c940568113004a043219cc33902c708240b14339893a17ba19bc44b090d0cae1058580864f094c08042bb80b60aea018c02d0062044a191c26302010c762fc839f0bf9077e03481de85f7160c1cf858683a718a41cf86248103003413480810732074c2218083087210cc21682fa8623029402a430f87320b84100808281db0c7c2be408187320204076826904010c361ff8414830306041a6430986121a8a185c067073a17e4106858286130e7430d430781ea100a062c2fd01890c1618f8580802301a400843018636187a091c0b702450bfe1a6812101810bee09c805484f70fbc13d83148247029c00f40e78156012c0fd812301cd0386055804b03f6048c07042f580c2043a179c3f307ea01ea0dcc1b901b90ba601a81b0807700ec22440cb8076032a0d7c03b035d04e601d8138827700ec09d411f8076047a0c5c03b03150ac601d82b0832700ec0c94051807601420e2c03b0389038e01d80e2840300ec10041d180760742050c03b0141028e01d80a2819300ec0644115807604520bdc03b02f50b8601d83c2800700ec00141d58076075216fc03b0f7d01ee01d807a803f00ec00f42d980761eda16bc1cb080d04b61ec829881bf037c1b1411b87b201840d140df825a13ea005c2e1001500de21f803b006d00fe01d80b1023500ee01f803a81af1e2406f879481ab035c06a878a842f054c1eb81348077085c2a882d70076150a16bc547041614da075c0b505ae03aa137c7f3046108de1e88250807b0f5411b403b807a00ec13742d7887a0152169c06107b20692137c0ab01c109160f48244833302d40cc8054836b0f7c202412b85ee09ba009c43b086210dc21e8393002606d2012c3070049032e174812a80fb0ebc12e832d00fa032a10cc42f065a0862163c48108fa1052096c12d032906be1818301003d025e04b804e81a70f341b3817d01a5048e01481b080eb01d40348123035d0ae61258166805f0aec01782b6854b0a8c0c64285865e0a6a0dfc3e90211025e1fa81be810b0a14042408f812e023a0e6c451090903fe14f80fe82cb00640b241a9879206a20b2c00d02c9026e19c809a827300c409c411f823e07320e1c0ad065e08e20dcc1cb05c6102a032c49100c904ee0dc82a500f603161a2813a809f031402781c307f9009601280e082d30f240b442b5847610e413f42b183aa12a2156c3e1028906ce1dc834f0425062e18183010f7d06161e581b2803b00740c2818b03860d920c9c3ed032509961328054855709f4237416189560d640b0428387ae01fa128c491044908f60b88280813f027c11f423b854606aa081c3d9020506361e581be82d30d7403f414182820632047c123011d01460b48050846703f41ca42118476031205dc3c701760fb420b40858506020a013c085004d06d6218843b071905ee1ea821082030f5404140ff80360c040608101017d038e07f817b01c503fe00f80ff06a105de128829f03690576021823d0062057207bc441088a18ac22280f7088a111c2f9404582ee01120e2c1d10465060e104865e82ff0714117415d82fe060c0ae413d8442084a06cc13d01b10aa61eb80ec85270a8c24440cd82420332032c4450949009601280648503088c0f3821281b3071406c4191826218f4321839b0c8104c6098863b073e18da098c39d074218fa092c1c907f50406090810081230494048402782620644013402185ae0904010427f85460302135c45b04fa0e5a050c115003e0284026422988e60f2c14c421f89a617e210dc4750449085e2a282170412151a10bc03f0aa1080e12e81ac83b30f4c24881d9082d07d61eb837b00fd07c603081b483df0f6425041d787960f9a0dec3d7037907460eb81d100f5078627f8414810f06940d181d10319015e02b84ae80b3016415d4065810e01920e9c35f04aa020a085c3a5021506e605f80c10372048403d41bd86c2053407640b98226043c0498308806700cc05c41b785fe091a051c157014506560b88194819b049c0664189836e062205dc1b7037a034a04ac11d012a02ea083c11f020d066621e804c82cf0a7c15b4165860603e40b281d30181059605f80c7055203e43e2413b81ea031a051c7bf022a028c026413586e603b208dc0a3003d04560f581ed003d0446225837504420b7a082c0f90181040e03082ba81b702ac02540d181ea0302064c227033102f6103858880e305bc038409d81f60302038c297077501be1ab83b6808f183410585848057181410485f2802b128c0078221039d003e1f0830b06e9002600780150c7201bc01581e9001200540078071005607a40048015001e011a037c02b03d210f40048015001e041420f866a80570054007802b04d6) (q (ReplayFast.packedGroup 6 0x3e0078017002a124400e802d01ad007600b800f00820da40378174802b005c0078369002a00741d08001009603f200ec369002e005422f800f0082111c06b80ab01b60bc401682c90062012c089814708f210f4218843b003a067423081ab045a088403c80d9024a09ac24d809c809702ac06d802d059200c4089847f0876059c0cd82110185007600a80d7002e003c1b480ab01b600c4089819d022208b200ac017001e01041b4806f01da005c1b4800f00de112c07e83a108ca005428d8521008e13d424c801d028e0db41a980a9002e003c02081430cfd00760fb804b01620074085824b00d9030e1e68151029602ac17882c902ce044c0f6808d021a06740b68107045900c605580310361030617787e280df02ac06d804f047e06c200bc339001e00ac0568325002d00561ba801507c2146c290847f093201ba054c3750a421264189818504420f7416b822c813b0b2c1b186ca811b09e408a4033812600ca03ac4bf00660af2031c2870516037202fc3d109221f52027c0a900c50096151809c801711cc1518185052603ec012800a80530f2c151818500520bcc0274029854603d40614027824e08ac0e081c9034d003e00783a1004e06e400780010b76009c1ce80cd092206fc3184027801e0e84047800f073a16ec0008491037e087a007c027001e00a416283430ba500a6007802904121732014c00f0ba5009e2f0800f8052083c2dd85bd0966060401382c50536011c07e8319001d009e2dd85bd050a0ce2007c3750a42126428d8501089602341f0800f055a009c2024029818216ec01480750b7a0b140c0829b0372011c0d6831900bd01d619e80298b7603fc22580c90ba20b1401481810536011c0fb831900e903262dd8339050a1812060c5bb019a0d0202dc49107b20a8c0798427084a02fc060818502420fb40c980cb057501161ec805b03d20b9c17780c90466011202dc2b900b5060615183cb05ee065c12b81fd04fe04840c040d781ae15ea0dcc0fd058a18a2066c475046d01f610c807c814b113c06640558872029402a4163850602940fa40e78c0608242f8406582c2010e02181f7087607b40f582e100fe11fc0328162806f11cc01b402d8156012c11a8113005a039a0dac35706b218da0d6c601041615e2024c14f009106ae180862a8093080402441a5873206a4000419f803e05b60d7816c814706d417c81da80df1014171806e80b30a8c02c80a282df05bc07482b4805f0f44176802e8333094c00f41658da2059434b417f89620cca0b6c2a7048d04561208275009d00760f48115003a10ec0b6811482f703fc00f416d854206aa0b5c47f103a0a3414482be8283067c0d283cd0281059e036814b02a200fa06bc20b0c05035606a80d682cb05c4322407980f220820b1c23504621fcc0dd81de816709a4059826c80d7098c035406f89ea14041b582c100dd01c6038836a82a7054c0b140af874e02ba0b1c3d503ee10ec0f681eb00fe094c133801e82c3054c13981f7049e098408a405f8446128a026c05f009905661ea825302cd048e091813b8332095404040a581660294100412383f202d41748198821706e41694071828e09240384029887a00a2079c47502d503ae0bd80e386be0c9a066c3e502c1028e17e813a8103028c0364071823601c40f84075828e023202fc43d03c600a60f5812304ca0452000c00100520e7c305800100be090c301405f80520e84304800180ea000422f805f01020b14066408987c20732040c08100ea000422f805e8103022406680130101033601483a100ea0caa044c075000204c203ac0cd011201d40e1816281130334044825d048603ac2dd406980d20c1a066c0890486185a057c2ab02b203ca044c029073e087c000820b05f6022419780af0471022600081d280530004307808902ca038c000845f0052017e10482d08053117c0c880138156111c1cc82c90096004c02f827d005200b40854089800203340b280e300020e6405582c90096085c0f581ed02ae0c3c23f8231046a044c0dd808882cb020407182c500e903ae05a80eb00aa055c16c40fd8c1e082c2c340e7833a0b92071c0010c1e082c000858680bf111c1cc801304f2045202dc3d9057e0adc02f805b053a032407140818002175c04085e704860e842f140818bce0e7c2f2407580ea16ec0008243010103860e58410811f023c066c2090bf9023e263865481030c74263839f043d01d603a80810002117c16840818742132203ac00108be0b4400084c6808b011403d402f84ae0afa012c0fd004a030c21e80cc804b03f4060400183f600bc0008025079e080c12e808100d710e41888200804b009430b4065887607ac0f6804985c206b2000c02f001201d40008399092201ac032804900820c2a03bc5810416182203ac001061200960178009004900be1cc8001005e12442dd806587a20bb41868006805f175c248800107320f44176816d03c210540ee82db005d0096000849107320f44176816d03c201dc1374001843600040128041816a0664026825f049a0452012c21b000201040124049870202b440f8112804b009419c4041843600041e882ed04ae1f8c291800700920e64401829500ca133a000c00100820e8c127821b04861a8433c816505be082432c4005879e0812000c4630002086c004806b0d42) (ReplayFast.packedGroup 6 0xc64225801108ca14643dc8321065e06a41d3857f06ba0abc25a83dd0b3606142d44029801e0c64225801108ca14643dc8321065e16642d080890b6206042d34011865e0e840088580804f00540678017008218aa012c32d0005007e0078076803b003c0334019800615dc00c801d065a03ba00ec003002a19f43478073002d00662bb845f041a005400780770276193c02c864a802f0ce405140158b72082c2e4401184ba0692005c09501220264063400980360064050400585fe0d1a001c617000a090c310800500060a941ee8009001e0042001c009001e002c0018011802a1a02005c00900161244007800504861b1c1f086c48017002400780050c4211d40468681002a0f7415286c507c2042436340058016000e30285bd0006063c3108009002e11d400282090021005e1ea8043010209640c5815906be0a7c0428246802316f4001818f00d6199432b82230096079c00885fa8017005c004800f0d02002c00a40178012003c34082090c4211d411b85f2801716f40058620802b16f43108003031e01ac34a822300120cdc031852d0d8a046411e400b87ba05fc0368016801318ac30b800b001100460b88010801708a4313862108ea071c314800302e20a44310847505320f543028625036a079c1ef82cd0365002600586210b7a000c0c7801d001201ac30940098b7a188423a82990006063c03486930cb2002407d824503d2089c1e4815d06fd002e31084750b7a000c0c7800b0886005400e848f053200e41e480090d250076001818f0b7a1aa40358696802b188423a800b000a005435486d3003a1b440258610803b000c0b8800b002a079400e8010802b07943108475000a110c001848f053200e41e486a70d4a05c400882230cf1002e31085bd0006063c00586a30d9201ac34a81e50b7a1884001818f0d4601ac34a82290d8a05c423a81c70d8e0044111868080230f8410981b3025e108429982c28017188423a85bd0006063c00582990d5201ac00880150d2e000c3688171003e141c09782810d09007e001818f006100761118684802b002c2de862108ea0a64354806d002a005e0c2843908761094216802d006d00561ee85bd0c4211d414c86a90006063c035869700c61842008c5bd0c4211d400582990006063c354806b0d2e05240f9849100be10d400a8399002e1b440c2801107da103401d401783ca05241b1817101be13cc0e584d7027a08ba00ac6210b7a11d414c86a9092210d42528003031e01ac34b8015002e1b440af81710039005e02f8491002d005631085bd08ea0a643548491086a017c00a8017802e02ec06280cb007500562de862108ea0a6424886a9094a000c0c7806b0d2e1b440b88015082e062400ec15b0e6100562de86210006063c354806b0d2e1b441ee81cf0139002e315861700060524310818f0b7a01ac1e583d10c260794313835702e2005411081730366002c26d401587a20f2c070800302920d5c04e81950996002e1df845702fd000e30b85ed0b7a005403782a30016040c00e82d50006109c23e8425043a034401381c480070a8c081800b003a0b5403081d700da11d4012823b02fa000c01a824b003d000e1ec805b0546025c081806105a6015c08780030051009621d842d06ce0ef4028811a803b01840eb806d054611d41ec818501a6014c21c843b084a10b40bc827f004a01440a040158b7a185c2f68015003a1b0400786bc80df17b400e806f001e1a1422986d100ea1a5c1118071073201e40748215025e14cc24382c307ba076436940758bda185c25685bc80e316f430b85ed00e2007400780750d0901c61ab84db09ba04cc094807106c501e62de861705ea17b2037c5bd0c2e17b400a801d0d921a04000844b00de0c14232851b023201d4256869480eb085407482f480df00742de86170bda0054364806f0305012e02583dd00c500762f68617003a188200fc1af020a007a036c0f9060609fa035c00b0011018e2298223090e14b408c828102de0852027c2df00c900960818003017d005600a807b06e207c40a6815502a6009411f82f50126026c027806308d5013e00a82f500f60dc40f880dd051e0b3c1eb80630182013c0e8811d01c9013e17a81a1023e08b200ac153004a0f5c035823f05ea024c00a804f0105005611f82f5012601841eb801500ea01b407d807880f7038c03d823f01260bd2012c06106ba054c0128323055201fc05c402586ba07bc11f82f50126009408d816902fa0662012c371004a027a02ac3ad00a901ce05a812a8027170c3168013063602ac31e40138c7618b40558619002602240e684b50c720f7431b818d054618ba009c63d0c5a1144297851d08ca04c4039801300ed02ae30c8623030e18ba054c2010201013605a804c8147184405e85fe813f05540a6801e813b05c40ca8117028902362218038810f02340cf40838402113202ac25d00aa020a03fc0e3013e01ea03cc3d700f101ee0de801f02aa03aa03cc169010d01b61eb8361029a01fa035c26302c5017623285210932028a02cc0b300d60c8a025c35d030900ee1e5805880670e6c287833a8063059436982ad0da100b612d805d03ad009615081f0803b11d40964011843a061411d827f0022048401d4017830a09fc10e83eb07da03d4008807a802b018411f8033021d002e01284390015))) (q (ReplayFast.packedGroup 4 0x33400b4007807a001c1d9400584ae0a140cb800b004600140108294800b0bdc0cb82e7056600140fe400b8536004400b80f705ee095c1368475032e02d405b80a708ba002c1ec8045044a05dc00e817a8017095c13680b7016a0a1414d802f0016022c0b582348017095c13680b7014e02a40cb829b050a002c0c880d50021008617b802103fa0b7400240138072004c1968620807318d400785c10c5e04dc2fa813b0c4100ce00b8010801b0eb41e78009005204d2004c00d0011009e013801080630cb40094017802e00960128012802f033c00b4013891e0d241d88031091e100401c834904e20ebc1c38221046a072c00983e3006500e6247846d085e03c401c813f0c4900e6078861a806f15bc2bd804d000500d6001807d0b120ce40018161024615ba018c5c7006a183c01880ad0c5100c60188586806b00d4321860f000600b42fe82070b0e0cc41be83b4806b00b40474031805a081c2fe402d8c5201042e3402982ae012200ec139067e068a008c011065a0cbc2c44011865e004407e801d001e0cbc2b883cf040610cc1288338803b0cbc00e80410ae9007619781f3003a0f3c02a4011865e0c64225801108ca14643dc8029005a00c404484b50b3a090c2da403184ba0c8419783190b2a16941ea824300ba168a016c02904ba) (q (ReplayFast.packedGroup 3 0x117c003806502ae053c005824f034a0abc1f1800d000704ec001400d8b8a090c2dd400b807e028400a8034801300440034001800e003c005800d0002001c032814f015e055c00982c500120284170820104ee06dc14b86050c4e005c3124013800200d4023820b063e182c1f28382801b001c032814f015e0034067820b063e182c00c8399075a11c4016400d86ba0f240038065029e055c01b8009001a028417080870025005e28f81ff01490046007800b803e0b1431140078056039c002c03100260a140028243003e009c14d4005800a0a6c1458007053e004412b826d0016005c053804e802f00cc14d400b8766) (ReplayFast.packedGroup 1 0x2500060014000861c800718ac000c007001201940a7815708be002c00d8029005a00240038001001a000c2df400d8012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14344 : (runProg 6 (evenMask 217) (s14344,get4 s14344 0) p14344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h47 h48 h54 h63 h64 h69 h80 h84 h91 h94 h96 h100 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2360 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have good : Claims4 f s14344 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u28 Z1347 28),Z2878,(R (R (R Z5088 u20 20) u84 84) u91 91)⟩,⟨(R u7 Z340 7),Z1817,(R u126 Z3204 126),(R (R Z5467 u42 42) u91 91)⟩,⟨(R Z646 u69 69),(R u121 Z2126 121),Z3803,Z6192⟩,⟨Z1060,Z2623,(R (R Z4762 u20 20) u84 84),Z6731⟩⟩,⟨⟨(R u1 Z36 1),Z1553,(R u57 Z2939 57),(R (R (R (R Z5149 u20 20) u42 42) u45 45) u84 84)⟩,⟨Z469,Z1903,Z3372,(R (R (R Z5709 u38 38) u42 42) u45 45)⟩,⟨(R u71 Z746 71),(R u100 Z2270 100),Z3862,(R Z6304 u80 80)⟩,⟨(R Z1126 u94 94),Z2677,Z4870,(R Z7624 u47 47)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1698 65),(R u126 (R u121 Z2992 121) 126),(R (R Z5185 u20 20) u84 84)⟩,⟨Z515,Z1977,Z3501,(R (R Z5766 u42 42) u45 45)⟩,⟨(R u65 Z854 65),(R Z2346 u110 110),Z4042,Z6432⟩,⟨(R u71 Z1169 71),Z2767,(R (R (R (R Z4913 u14 14) u20 20) u45 45) u84 84),(R u71 Z1169 71)⟩⟩,⟨⟨Z293,(R u100 Z1754 100),(R u28 Z3081 28),(R Z5377 u42 42)⟩,⟨(R (R Z593 u80 80) u92 92),(R u71 Z2023 71),Z3609,(R Z5829 u45 45)⟩,⟨(R Z938 u20 20),(R u121 Z2542 121),Z4402,Z6584⟩,⟨Z1235,(R u63 Z2827 63),(R (R (R Z5013 u14 14) u42 42) u45 45),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u28 Z1398 28),(R (R Z2902 u54 54) u64 64),(R (R (R Z5096 u20 20) u84 84) u91 91)⟩,⟨(R u71 Z363 71),(R u100 Z1859 100),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z5482 u45 45) u91 91)⟩,⟨Z683,(R Z2185 u110 110),Z3823,Z6216⟩,⟨(R Z1073 u69 69),Z2649,(R (R Z4766 u20 20) u84 84),Z6762⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1582 96),(R u121 Z2953 121),(R (R (R Z5154 u20 20) u42 42) u84 84)⟩,⟨Z477,(R Z1920 u69 69),Z3385,(R (R Z5715 u38 38) u42 42)⟩,⟨(R Z754 u80 80),(R u100 Z2277 100),Z3880,(R Z6328 u80 80)⟩,⟨(R u7 Z1135 7),(R u100 Z2698 100),(R Z4878 u45 45),(R Z7830 u47 47)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1712,Z3018,(R Z5290 u45 45)⟩,⟨(R Z543 u91 91),(R u7 Z1990 7),Z3527,(R Z5777 u42 42)⟩,⟨Z882,(R (R Z2450 u112 112) u127 127),(R (R (R Z4146 u20 20) u38 38) u84 84),Z6460⟩,⟨(R u71 Z1175 71),(R u126 Z2803 126),(R (R (R Z4919 u14 14) u20 20) u84 84),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1758,Z3118,(R Z5382 u45 45)⟩,⟨Z599,Z2059,Z3645,(R Z5835 u45 45)⟩,⟨(R (R Z964 u84 84) u91 91),Z2560,(R Z4638 u45 45),Z6636⟩,⟨(R u121 Z1268 121),Z2852,(R (R Z5034 u14 14) u45 45),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1461,Z2914,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩,⟨(R u1 Z398 1),(R u100 Z1865 100),(R u126 (R u96 Z3305 96) 126),(R Z5497 u91 91)⟩,⟨(R (R Z703 u94 94) u110 110),Z2220,Z3830,Z6240⟩,⟨Z1077,Z2662,Z4793,(R Z7038 u80 80)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u121 Z2957 121),(R (R (R Z5167 u20 20) u45 45) u84 84)⟩,⟨Z483,Z1951,Z3427,(R (R Z5729 u38 38) u45 45)⟩,⟨(R u1 Z817 1),Z2284,Z3884,Z6354⟩,⟨(R u7 Z1146 7),(R u100 Z2709 100),Z4890,(R Z7849 u47 47)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1743,(R u63 (R u57 Z3030 57) 63),(R Z5321 u91 91)⟩,⟨(R u28 Z549 28),(R u71 Z2010 71),Z3546,(R Z5784 u42 42)⟩,⟨Z907,(R u48 (R u46 Z2465 46) 48),(R (R Z4182 u20 20) u84 84),Z6480⟩,⟨(R u96 Z1210 96),(R u126 Z2812 126),(R (R (R Z4956 u14 14) u42 42) u91 91),(R u96 Z1210 96)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1790 u36 36),(R Z3123 u92 92),Z5408⟩,⟨(R Z625 u45 45),Z2072,Z3756,Z6068⟩,⟨Z1032,Z2602,(R Z4745 u14 14),(R Z6664 u47 47)⟩,⟨(R u121 Z1280 121),Z2858,(R (R (R Z5077 u20 20) u38 38) u84 84),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1495 u94 94),Z2927,(R (R (R Z5142 u20 20) u38 38) u84 84)⟩,⟨(R u65 Z428 65),(R (R Z1893 u38 38) u45 45),Z3335,(R Z5561 u45 45)⟩,⟨(R u7 Z710 7),Z2242,Z3858,Z6260⟩,⟨Z1105,Z2666,(R Z4853 u38 38),(R Z7224 u47 47)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u1 Z1672 1),(R u121 Z2961 121),(R (R Z5179 u20 20) u84 84)⟩,⟨Z490,(R Z1972 u110 110),Z3469,(R Z5755 u42 42)⟩,⟨(R u65 Z847 65),Z2339,Z3986,Z6404⟩,⟨(R u71 Z1161 71),(R (R Z2741 u54 54) u61 61),(R (R (R (R Z4906 u14 14) u20 20) u84 84) u91 91),(R u71 Z1161 71)⟩⟩,⟨⟨Z288,(R u100 Z1750 100),(R u121 Z3047 121),(R (R Z5363 u38 38) u42 42)⟩,⟨Z555,(R u71 Z2018 71),Z3591,(R Z5793 u45 45)⟩,⟨(R Z911 u84 84),(R u57 Z2518 57),Z4306,Z6516⟩,⟨(R u96 Z1223 96),(R u126 Z2818 126),(R (R Z5006 u14 14) u38 38),(R u96 Z1223 96)⟩⟩,⟨⟨(R u71 Z332 71),(R u100 Z1794 100),(R u126 Z3195 126),(R (R (R Z5454 u38 38) u42 42) u91 91)⟩,⟨Z632,(R u121 Z2117 121),Z3780,Z6172⟩,⟨Z1053,Z2612,(R (R Z4754 u20 20) u84 84),Z6688⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z2873 u127 127),(R (R Z5083 u20 20) u84 84),(R (R Z1337 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u28 Z1349 28),Z2888,(R (R (R (R Z5091 u20 20) u38 38) u84 84) u91 91)⟩,⟨(R u7 Z341 7),(R u100 Z1845 100),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z5469 u42 42) u91 91)⟩,⟨(R Z647 u69 69),(R u121 Z2128 121),Z3805,Z6200⟩,⟨Z1067,Z2632,(R (R Z4763 u20 20) u84 84),(R Z6733 u80 80)⟩⟩,⟨⟨(R u1 Z38 1),(R u63 Z1566 63),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5151 u20 20) u42 42) u84 84)⟩,⟨Z472,Z1905,Z3378,(R (R Z5711 u38 38) u42 42)⟩,⟨(R u71 Z748 71),Z2271,Z3866,(R Z6308 u80 80)⟩,⟨(R Z1127 u94 94),Z2693,Z4871,(R Z7630 u47 47)⟩⟩,⟨⟨Z141,(R u65 Z1703 65),(R u126 (R u121 Z2996 121) 126),(R (R Z5190 u20 20) u84 84)⟩,⟨Z519,(R u7 Z1981 7),Z3505,(R Z5774 u42 42)⟩,⟨(R u65 Z856 65),Z2438,(R (R (R Z4050 u14 14) u20 20) u84 84),(R Z6440 u47 47)⟩,⟨(R u71 Z1171 71),Z2769,(R (R (R Z4915 u14 14) u20 20) u84 84),(R u71 Z1171 71)⟩⟩,⟨⟨(R Z294 u69 69),Z1755,(R u28 Z3091 28),(R Z5378 u42 42)⟩,⟨(R (R Z595 u80 80) u92 92),Z2030,Z3620,(R Z5830 u45 45)⟩,⟨(R Z940 u20 20),(R u121 Z2544 121),Z4602,(R Z6592 u47 47)⟩,⟨(R u57 Z1239 57),(R u63 Z2830 63),(R (R Z5015 u14 14) u42 42),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u28 Z1404 28),(R (R Z2904 u54 54) u64 64),(R (R (R Z5097 u20 20) u84 84) u91 91)⟩,⟨(R u71 Z366 71),(R u100 Z1861 100),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z5484 u45 45) u91 91)⟩,⟨(R (R Z699 u80 80) u94 94),(R Z2187 u110 110),Z3826,(R Z6224 u47 47)⟩,⟨(R Z1074 u69 69),Z2658,(R Z4769 u91 91),(R Z6791 u80 80)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1605 u91 91) u127 127),(R u121 Z2954 121),(R (R (R Z5155 u20 20) u42 42) u84 84)⟩,⟨Z478,(R Z1921 u69 69),Z3388,(R (R Z5717 u38 38) u45 45)⟩,⟨(R (R Z779 u14 14) u32 32),Z2278,Z3881,(R Z6332 u80 80)⟩,⟨(R u7 Z1141 7),(R u100 Z2700 100),(R Z4879 u45 45),(R Z7831 u47 47)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R u100 Z1739 100),(R u63 (R u57 Z3019 57) 63),(R (R Z5316 u38 38) u91 91)⟩,⟨(R Z544 u91 91),(R u7 Z1993 7),Z3530,(R Z5779 u42 42)⟩,⟨Z895,(R (R Z2451 u112 112) u127 127),(R (R (R Z4150 u20 20) u42 42) u84 84),Z6468⟩,⟨Z1182,(R u126 Z2806 126),(R (R Z4926 u14 14) u38 38),Z1182⟩⟩,⟨⟨(R u71 Z321 71),Z1765,(R Z3119 u92 92),(R Z5391 u45 45)⟩,⟨(R Z620 u14 14),(R u100 Z2062 100),Z3647,Z6016⟩,⟨(R Z966 u84 84),(R (R Z2581 u54 54) u58 58),(R Z4642 u45 45),(R Z6644 u47 47)⟩,⟨(R u121 Z1270 121),Z2854,(R Z5052 u14 14),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1469 u30 30) u61 61),Z2917,(R (R (R Z5105 u20 20) u42 42) u84 84)⟩,⟨(R u65 Z418 65),(R u100 Z1866 100),Z3318,(R (R Z5532 u38 38) u42 42)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z2233,Z3835,Z6244⟩,⟨Z1079,Z2663,(R Z4807 u91 91),(R (R Z7199 u47 47) u80 80)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u121 Z2958 121),(R (R (R Z5168 u20 20) u45 45) u84 84)⟩,⟨Z484,Z1954,Z3428,(R (R Z5730 u38 38) u45 45)⟩,⟨(R u1 Z823 1),(R u100 Z2288 100),Z3886,Z6380⟩,⟨(R u7 Z1148 7),(R Z2714 u84 84),Z4892,(R Z7850 u47 47)⟩⟩,⟨⟨(R Z268 u14 14),Z1744,(R u63 (R u57 Z3031 57) 63),(R Z5322 u91 91)⟩,⟨Z551,(R u71 Z2012 71),Z3566,(R Z5786 u42 42)⟩,⟨Z908,Z2507,Z4246,(R Z6484 u47 47)⟩,⟨Z1212,(R u126 Z2813 126),(R (R (R Z4958 u14 14) u45 45) u91 91),Z1212⟩⟩,⟨⟨(R u71 Z329 71),Z1791,(R u126 (R u121 Z3155 121) 126),Z5409⟩,⟨Z628,Z2083,Z3775,Z6076⟩,⟨Z1044,Z2607,(R Z4747 u14 14),Z6672⟩,⟨Z1288,Z2863,(R (R (R Z5078 u20 20) u42 42) u84 84),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1496 u94 94),Z2928,(R (R (R Z5143 u20 20) u38 38) u84 84)⟩,⟨(R u65 Z431 65),(R Z1897 u45 45),Z3341,(R Z5562 u45 45)⟩,⟨(R u7 Z719 7),(R u48 Z2248 48),Z3859,(R Z6284 u47 47)⟩,⟨Z1108,Z2667,(R Z4854 u38 38),(R Z7284 u47 47)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u65 Z1692 65),(R u121 Z2962 121),(R (R Z5180 u20 20) u84 84)⟩,⟨Z493,(R Z1974 u110 110),Z3470,(R Z5757 u42 42)⟩,⟨(R u65 Z849 65),(R Z2342 u110 110),(R Z4018 u45 45),Z6416⟩,⟨(R u71 Z1163 71),(R (R Z2744 u54 54) u61 61),(R (R (R (R Z4910 u14 14) u20 20) u38 38) u84 84),(R u71 Z1163 71)⟩⟩,⟨⟨Z289,(R u100 Z1751 100),(R u121 Z3058 121),(R (R Z5365 u38 38) u45 45)⟩,⟨(R u28 Z558 28),(R u71 Z2019 71),Z3593,(R Z5794 u45 45)⟩,⟨(R Z912 u84 84),(R u121 Z2535 121),(R (R Z4330 u42 42) u91 91),(R Z6524 u47 47)⟩,⟨Z1224,Z2821,(R (R Z5007 u14 14) u38 38),Z1224⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u100 Z1797 100),(R u126 Z3197 126),(R (R (R Z5456 u38 38) u45 45) u91 91)⟩,⟨Z635,(R u121 Z2119 121),Z3783,(R Z6176 u80 80)⟩,⟨Z1054,Z2613,(R (R (R Z4757 u20 20) u38 38) u84 84),Z6700⟩,⟨(R Z1339 u94 94),(R Z2875 u127 127),(R (R Z5084 u20 20) u84 84),(R Z1339 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1358,(R (R Z2899 u54 54) u64 64),(R (R (R (R Z5092 u20 20) u42 42) u84 84) u91 91)⟩,⟨(R u7 Z344 7),(R u100 Z1850 100),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z5471 u42 42) u91 91)⟩,⟨(R Z650 u69 69),Z2131,Z3806,Z6208⟩,⟨(R Z1070 u69 69),Z2635,(R (R Z4764 u20 20) u84 84),(R Z6749 u80 80)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1574 u32 32),(R u121 Z2951 121),(R (R (R Z5152 u20 20) u42 42) u84 84)⟩,⟨Z473,Z1911,Z3382,(R (R Z5713 u38 38) u42 42)⟩,⟨(R u71 Z749 71),Z2272,Z3868,(R Z6316 u80 80)⟩,⟨(R Z1128 u94 94),Z2694,Z4872,(R Z7631 u47 47)⟩⟩,⟨⟨(R Z162 u20 20),(R u65 Z1704 65),(R u126 (R u121 Z2997 121) 126),(R Z5275 u42 42)⟩,⟨(R Z540 u91 91),(R u7 Z1984 7),Z3519,(R Z5775 u42 42)⟩,⟨Z859,Z2440,(R (R Z4126 u20 20) u84 84),Z6448⟩,⟨(R u71 Z1172 71),Z2770,(R (R (R Z4916 u14 14) u20 20) u84 84),(R u71 Z1172 71)⟩⟩,⟨⟨(R Z296 u69 69),Z1756,(R (R Z3092 u58 58) u64 64),(R Z5379 u42 42)⟩,⟨(R (R Z597 u80 80) u92 92),(R (R Z2053 u36 36) u38 38),Z3642,(R Z5832 u45 45)⟩,⟨(R Z941 u20 20),(R u121 Z2550 121),(R Z4630 u45 45),Z6600⟩,⟨(R u57 Z1242 57),(R u63 Z2836 63),(R (R Z5016 u14 14) u42 42),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u28 Z1410 28),Z2910,(R (R (R Z5098 u20 20) u84 84) u91 91)⟩,⟨(R u71 Z370 71),(R u100 Z1862 100),(R u126 Z3301 126),(R (R Z5485 u45 45) u91 91)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z2188 u110 110),Z3827,Z6232⟩,⟨(R Z1075 u69 69),Z2660,(R Z4776 u45 45),(R Z6815 u47 47)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u121 Z2955 121),(R (R Z5159 u20 20) u84 84)⟩,⟨Z479,(R Z1922 u69 69),Z3422,(R (R Z5727 u38 38) u45 45)⟩,⟨Z811,(R u100 Z2282 100),Z3882,(R (R Z6340 u47 47) u80 80)⟩,⟨(R u7 Z1143 7),(R u100 Z2704 100),(R Z4880 u45 45),(R Z7846 u47 47)⟩⟩,⟨⟨(R Z188 u84 84),(R u100 Z1740 100),(R u57 Z3020 57),(R (R Z5317 u42 42) u91 91)⟩,⟨(R Z545 u91 91),(R u7 Z1996 7),Z3534,(R Z5780 u42 42)⟩,⟨Z897,(R (R Z2452 u112 112) u127 127),(R (R Z4170 u20 20) u84 84),Z6472⟩,⟨(R (R Z1203 u20 20) u32 32),(R u126 Z2807 126),(R (R Z4944 u14 14) u45 45),(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1787 u36 36),(R Z3120 u92 92),(R Z5395 u45 45)⟩,⟨(R (R Z621 u14 14) u45 45),(R u100 Z2068 100),Z3663,Z6036⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z2582 u54 54) u58 58),Z4714,Z6652⟩,⟨(R u121 Z1271 121),Z2855,(R (R (R Z5063 u20 20) u42 42) u84 84),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1470 u30 30) u61 61),Z2925,(R (R (R Z5107 u20 20) u45 45) u84 84)⟩,⟨(R u65 Z424 65),(R u100 Z1867 100),Z3322,(R Z5545 u42 42)⟩,⟨Z705,Z2239,Z3837,Z6248⟩,⟨(R (R Z1098 u30 30) u54 54),Z2664,(R Z4850 u38 38),(R Z7200 u80 80)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u121 Z2959 121),(R (R (R Z5170 u20 20) u45 45) u84 84)⟩,⟨Z485,Z1957,Z3443,(R Z5745 u38 38)⟩,⟨(R u65 Z843 65),(R Z2291 u112 112),(R Z3974 u14 14),(R Z6392 u47 47)⟩,⟨(R u7 Z1149 7),Z2735,Z4894,(R Z7852 u47 47)⟩⟩,⟨⟨(R Z270 u38 38),Z1746,(R u57 Z3034 57),(R Z5324 u91 91)⟩,⟨(R u28 Z552 28),(R u71 Z2013 71),Z3568,(R Z5790 u45 45)⟩,⟨Z909,(R u57 Z2509 57),(R Z4254 u91 91),Z6492⟩,⟨(R u96 Z1217 96),(R u126 Z2815 126),(R (R Z4962 u14 14) u91 91),(R u96 Z1217 96)⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1792 100),(R u126 (R u121 Z3156 121) 126),Z5412⟩,⟨Z629,(R u121 Z2112 121),Z3776,Z6084⟩,⟨Z1049,Z2608,(R (R Z4752 u20 20) u84 84),(R Z6680 u47 47)⟩,⟨(R (R Z1313 u30 30) u58 58),Z2864,(R (R (R Z5080 u20 20) u45 45) u84 84),(R (R Z1313 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1497 u94 94),Z2929,(R (R (R Z5146 u20 20) u38 38) u84 84)⟩,⟨Z440,Z1899,Z3351,(R Z5563 u45 45)⟩,⟨(R u71 Z742 71),(R u48 Z2249 48),Z3860,Z6292⟩,⟨Z1114,Z2668,(R Z4855 u38 38),(R Z7287 u47 47)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u65 Z1694 65),(R u121 Z2963 121),(R (R Z5181 u20 20) u84 84)⟩,⟨Z503,(R Z1975 u110 110),Z3471,(R (R Z5762 u42 42) u45 45)⟩,⟨(R u65 Z851 65),(R Z2344 u110 110),Z4030,Z6424⟩,⟨(R u71 Z1165 71),Z2758,(R (R (R (R Z4911 u14 14) u20 20) u42 42) u84 84),(R u71 Z1165 71)⟩⟩,⟨⟨Z291,(R u100 Z1752 100),(R (R Z3069 u91 91) u127 127),(R (R Z5374 u42 42) u45 45)⟩,⟨(R u28 Z560 28),(R u71 Z2021 71),Z3594,(R Z5826 u45 45)⟩,⟨(R Z913 u84 84),(R u121 Z2538 121),(R Z4350 u91 91),Z6576⟩,⟨(R u96 Z1228 96),Z2825,(R (R Z5008 u14 14) u38 38),(R u96 Z1228 96)⟩⟩,⟨⟨(R u7 Z335 7),(R u100 Z1799 100),(R u126 Z3200 126),(R (R Z5462 u38 38) u91 91)⟩,⟨Z641,(R u121 Z2121 121),Z3787,Z6184⟩,⟨Z1056,Z2619,(R (R (R Z4758 u20 20) u42 42) u84 84),(R Z6704 u47 47)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z2876 u127 127),(R (R Z5085 u20 20) u84 84),(R (R Z1340 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u28 Z1397 28),(R (R Z2900 u54 54) u64 64),(R (R (R (R Z5094 u20 20) u45 45) u84 84) u91 91)⟩,⟨(R u71 Z361 71),(R u100 Z1858 100),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5473 u45 45) u91 91)⟩,⟨(R Z651 u69 69),(R Z2183 u110 110),Z3809,Z6212⟩,⟨(R Z1072 u69 69),Z2646,(R (R Z4765 u20 20) u84 84),(R Z6761 u47 47)⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1581 96),(R u121 Z2952 121),(R (R (R Z5153 u20 20) u42 42) u84 84)⟩,⟨Z476,Z1914,Z3384,(R (R Z5714 u38 38) u42 42)⟩,⟨(R u71 Z751 71),(R u100 Z2276 100),Z3875,(R Z6324 u80 80)⟩,⟨(R u7 Z1132 7),(R u100 Z2695 100),(R Z4877 u45 45),(R Z7824 u47 47)⟩⟩,⟨⟨(R Z163 u36 36),Z1706,(R u126 (R u121 Z2998 121) 126),(R Z5287 u45 45)⟩,⟨Z541,(R u7 Z1987 7),Z3521,(R Z5776 u42 42)⟩,⟨Z864,(R (R Z2448 u112 112) u127 127),(R (R (R Z4130 u20 20) u84 84) u91 91),Z6452⟩,⟨(R u71 Z1174 71),(R u126 Z2800 126),(R (R (R Z4918 u14 14) u20 20) u84 84),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z317 7),Z1757,Z3114,(R Z5380 u42 42)⟩,⟨(R (R Z598 u80 80) u92 92),(R u100 Z2057 100),Z3644,(R Z5833 u45 45)⟩,⟨Z943,(R u121 Z2551 121),(R Z4634 u45 45),Z6632⟩,⟨(R u57 Z1248 57),(R u63 Z2839 63),(R (R Z5018 u14 14) u42 42),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1447,Z2911,(R (R (R Z5099 u20 20) u84 84) u91 91)⟩,⟨Z387,(R u100 Z1863 100),(R u126 (R u96 Z3303 96) 126),(R (R Z5486 u45 45) u91 91)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z2189,Z3829,(R Z6236 u80 80)⟩,⟨Z1076,Z2661,(R Z4791 u45 45),(R Z6875 u47 47)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u121 Z2956 121),(R (R (R Z5166 u20 20) u45 45) u84 84)⟩,⟨Z482,(R Z1923 u69 69),Z3425,(R (R Z5728 u38 38) u45 45)⟩,⟨(R u1 Z814 1),(R u100 Z2283 100),Z3883,(R Z6348 u80 80)⟩,⟨(R u7 Z1145 7),(R u100 Z2706 100),(R Z4881 u45 45),(R Z7847 u47 47)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u100 Z1741 100),(R u63 (R u57 Z3029 57) 63),(R (R Z5319 u45 45) u91 91)⟩,⟨Z546,(R u71 Z2007 71),Z3545,(R Z5783 u42 42)⟩,⟨Z899,(R Z2453 u127 127),(R (R Z4178 u20 20) u84 84),Z6476⟩,⟨(R (R Z1207 u20 20) u32 32),(R u126 Z2809 126),(R Z4948 u14 14),(R (R Z1207 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1788 u36 36),(R Z3121 u92 92),Z5406⟩,⟨(R (R Z623 u14 14) u45 45),(R u100 Z2069 100),Z3689,(R Z6044 u80 80)⟩,⟨Z1023,(R (R Z2585 u54 54) u58 58),(R (R (R Z4733 u14 14) u20 20) u84 84),Z6656⟩,⟨(R u121 Z1279 121),Z2857,(R (R (R Z5073 u20 20) u84 84) u91 91),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1485,Z2926,(R (R (R (R Z5138 u20 20) u38 38) u42 42) u84 84)⟩,⟨(R u65 Z427 65),Z1871,Z3326,(R Z5549 u42 42)⟩,⟨(R u7 Z707 7),Z2241,Z3854,Z6252⟩,⟨Z1103,Z2665,(R (R Z4851 u38 38) u45 45),(R Z7212 u47 47)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1659,(R u121 Z2960 121),(R (R Z5178 u20 20) u84 84)⟩,⟨Z486,(R Z1971 u110 110),Z3445,(R Z5748 u38 38)⟩,⟨(R u65 Z845 65),Z2336,(R (R Z3978 u20 20) u84 84),Z6400⟩,⟨(R u71 Z1158 71),(R (R Z2740 u54 54) u61 61),(R (R (R Z4905 u14 14) u20 20) u84 84),(R u71 Z1158 71)⟩⟩,⟨⟨Z287,(R u100 Z1749 100),(R u121 Z3046 121),(R Z5330 u42 42)⟩,⟨(R u28 Z554 28),(R u71 Z2016 71),Z3589,(R Z5792 u45 45)⟩,⟨Z910,(R u57 Z2512 57),(R Z4282 u45 45),Z6508⟩,⟨(R u96 Z1222 96),(R u126 Z2816 126),(R (R (R Z5002 u14 14) u38 38) u42 42),(R u96 Z1222 96)⟩⟩,⟨⟨(R u71 Z331 71),(R u100 Z1793 100),(R u126 (R u121 Z3157 121) 126),Z5413⟩,⟨Z631,(R u121 Z2115 121),Z3778,(R Z6092 u47 47)⟩,⟨Z1051,Z2611,(R (R (R Z4753 u20 20) u84 84) u91 91),Z6684⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z2872 u127 127),(R (R Z5082 u20 20) u84 84),(R (R Z1336 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1498 u94 94),Z2930,(R (R (R Z5148 u20 20) u42 42) u84 84)⟩,⟨Z467,Z1902,Z3357,Z5581⟩,⟨(R u71 Z745 71),(R u48 Z2261 48),Z3861,(R Z6300 u80 80)⟩,⟨(R Z1123 u94 94),Z2671,(R Z4868 u45 45),(R Z7615 u47 47)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1695 65),(R u121 Z2964 121),(R (R Z5184 u20 20) u84 84)⟩,⟨Z514,(R Z1976 u110 110),Z3498,(R (R Z5764 u42 42) u45 45)⟩,⟨(R u65 Z853 65),(R Z2345 u110 110),Z4038,Z6428⟩,⟨(R u71 Z1167 71),Z2766,(R (R (R Z4912 u14 14) u20 20) u84 84),(R u71 Z1167 71)⟩⟩,⟨⟨Z292,(R u100 Z1753 100),Z3071,(R Z5376 u42 42)⟩,⟨(R u28 Z563 28),(R u71 Z2022 71),Z3596,(R Z5828 u45 45)⟩,⟨(R Z916 u84 84),(R u121 Z2541 121),(R Z4362 u91 91),Z6580⟩,⟨(R Z1231 u84 84),Z2826,(R (R Z5010 u14 14) u38 38),(R Z1231 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),Z1805,(R u126 Z3201 126),(R (R (R Z5465 u42 42) u45 45) u91 91)⟩,⟨Z644,(R u121 Z2123 121),Z3801,Z6188⟩,⟨Z1058,Z2620,(R (R Z4759 u20 20) u84 84),(R Z6708 u47 47)⟩,⟨(R u28 Z1346 28),(R Z2877 u127 127),(R (R Z5086 u20 20) u84 84),(R u28 Z1346 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14344 ok14344)
