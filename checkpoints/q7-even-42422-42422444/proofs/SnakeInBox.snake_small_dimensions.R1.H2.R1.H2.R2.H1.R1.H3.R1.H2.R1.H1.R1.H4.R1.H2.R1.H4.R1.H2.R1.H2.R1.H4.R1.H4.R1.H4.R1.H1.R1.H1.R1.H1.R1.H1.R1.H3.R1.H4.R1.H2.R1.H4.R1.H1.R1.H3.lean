import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s33753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618266676) (lf 8191246172719034187814) (lf 90117)) (node (lf 55528894275619) (lf 864791188308672564) (lf 55528894275619) (lf 55528894275619)) (node (lf 6107586627) (lf 1130496975293464602) (lf 6107586627) (lf 6107586627)) (node (lf 136905775456473) (lf 7231844329804901122060) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1188989884648439812) (lf 126452897726550) (lf 8781695121958818873412) (lf 1188989884648439812)) (node (lf 103915728511117) (lf 9150539923744552026166) (lf 103915728511117) (lf 103915728511117)) (node (lf 761947) (lf 1103489672254357546) (lf 761947) (lf 761947)) (node (lf 3244315) (lf 7969714097152671875092) (lf 3244315) (lf 3244315))) (node (node (lf 14295408787) (lf 8486367050803601473564) (lf 14295408787) (lf 14295408787)) (node (lf 1107986675685277862) (lf 1117009263874195540) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1099004218327990436) (lf 8781280757807751200776) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 828753600967917590) (lf 3195211) (lf 3195211))) (node (node (lf 51129237069837) (lf 704584) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377182403) (lf 1103490769752735756) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833871) (lf 7453277314084833198088) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441023) (lf 7231871362397781671968) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335429) (lf 100059450884107) (lf 8560172049193664806954) (lf 1335429)) (node (lf 30239724199971) (lf 954868679756480564) (lf 30239724199971) (lf 30239724199971)) (node (lf 119311307415701) (lf 1130493677161185312) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 8781397853597086302220) (lf 1810621) (lf 1810621))) (node (node (lf 10537246853) (lf 100066027552796) (lf 10537246853) (lf 10537246853)) (node (lf 7449468967) (lf 1035933474257109050) (lf 7449468967) (lf 7449468967)) (node (lf 6376087583) (lf 134703463465030) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 7231916391796985692180) (lf 3211559) (lf 3211559))) (node (node (lf 12282224791) (lf 100067101294636) (lf 12282224791) (lf 12282224791)) (node (lf 12953559197) (lf 138003608412254) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777063) (lf 6051207670890045292552) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 1044936278686892054) (lf 3490139) (lf 3490139))) (node (node (lf 6936696433977169445004) (lf 16643981398) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356253318) (lf 1103472078591655956) (lf 13356253318) (lf 13356253318)) (node (lf 811091) (lf 8781532959386884407304) (lf 811091) (lf 811091)) (node (lf 1026906483658555403) (lf 8560172043696106668064) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 2483101701) (lf 116557561364538) (lf 7453376415266868084784) (lf 2483101701)) (node (lf 58827831877675) (lf 1026940568519524404) (lf 58827831877675) (lf 58827831877675)) (node (lf 48934106603593) (lf 1103473179177041956) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326211) (lf 7969876222341210996748) (lf 3326211) (lf 3326211))) (node (node (lf 1433735) (lf 9150359765465805717532) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 128649974693946) (lf 11879702701) (lf 11879702701)) (node (lf 1859683) (lf 1130525565549002822) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7453376399873705295892) (lf 3309873) (lf 3309873))) (node (node (lf 12416360585) (lf 704564) (lf 12416360585) (lf 12416360585)) (node (lf 106115288670369) (lf 134702523547656) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 7969687068957837836296) (lf 1908841) (lf 1908841)) (node (lf 3457387) (lf 828750302701420570) (lf 3457387) (lf 3457387))) (node (node (lf 778271) (lf 819749694074175532) (lf 778271) (lf 778271)) (node (lf 12101532535098123517960) (lf 1130534358286712852) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795)) (node (lf 1138746) (lf 7969786163542802956324) (lf 1138746) (lf 1138746)))) (node (node (node (lf 13221666949) (lf 954868679756480523) (lf 1071965575314260038) (lf 13221666949)) (node (lf 59926672416811) (lf 8043645207327418089526) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232909840411) (lf 1130496976098770982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 8412535038512355262492) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461588500) (lf 8486457142587358347328) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1876069) (lf 1103512766159634536) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7305604289999667413014) (lf 3522881) (lf 3522881))) (node (node (lf 85231410240267290920763402) (lf 14227767354) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 6494001586253917896712) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 1044936278955327514) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 864785691287486508) (lf 1335331) (lf 1335331)) (node (lf 1810629) (lf 1130512368188047382) (lf 1810629) (lf 1810629)) (node (lf 8121147447) (lf 7231799293808627335180) (lf 8121147447) (lf 8121147447)) (node (lf 15435874315) (lf 7231916401692590342182) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 155655) (lf 9328607284) (lf 8781559997477323096102) (lf 155655)) (node (lf 10773132750418740527108) (lf 1026920777309929524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698569923) (lf 1103489671180615706) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521933496) (lf 6272631652368769122316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 221195) (lf 136347495612427) (lf 8560262136579375169606) (lf 221195)) (node (lf 846773498580123788) (lf 1116992771199778870) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 761885) (lf 1103500667370799146) (lf 761885) (lf 761885)) (node (lf 3375389) (lf 6494001592850987663380) (lf 3375389) (lf 3375389))) (node (node (lf 14295408773) (lf 1116978477548503068) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 9150566961834990714964) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 61029942616103) (lf 6124985639985762959368) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 828755799991205910) (lf 3375445) (lf 3375445))) (node (node (lf 10478164980977407000588) (lf 15704342600) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377182341) (lf 1103503963892465676) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943847) (lf 882806691161735176) (lf 16040943847) (lf 16040943847)) (node (lf 9060401163) (lf 7305676353091263610912) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1335431) (lf 954863185621057590) (lf 8781623050071129653290) (lf 1335431)) (node (lf 10847144907794593103878) (lf 1035933474257109044) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9003002017000365523092) (lf 1130500274231050272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 909407) (lf 7969759128750899150860) (lf 909407) (lf 909407))) (node (node (lf 253969) (lf 116558702215196) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 5771952186) (lf 16040468655) (lf 16040468655)) (node (lf 6376087639) (lf 134705745166440) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 8560081965106489327636) (lf 3326247) (lf 3326247))) (node (node (lf 10134659209) (lf 116559775957036) (lf 10134659209) (lf 10134659209)) (node (lf 4362559519) (lf 1130484879457419272) (lf 4362559519) (lf 4362559519)) (node (lf 131407143526567) (lf 828744803935240200) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 7969876227838769135638) (lf 3408225) (lf 3408225))) (node (node (lf 8117414155484147122316) (lf 126459138850916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964805) (lf 1130496974890811412) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 8560181037701221892104) (lf 2023669) (lf 2023669)) (node (lf 1116978478555529244) (lf 8560181050895361425440) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 4630618117) (lf 9328836666) (lf 8191327243009885143088) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 864791188308705334) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526426882121) (lf 1103478676735262756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 8191246158425383026700) (lf 3227913) (lf 3227913))) (node (node (lf 2214731789) (lf 85766739230748) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1053962166686400570) (lf 1466419) (lf 1466419)) (node (lf 7181492323) (lf 1130534361642156102) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 8781541973183208931348) (lf 3473717) (lf 3473717))) (node (node (lf 14563942537) (lf 15704342580) (lf 14563942537) (lf 14563942537)) (node (lf 106115221553312) (lf 1103490769484300296) (lf 106115221553312) (lf 106115221553312)) (node (lf 66527500738633) (lf 6493974564656153624584) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 6272631660065350516762) (lf 3285391) (lf 3285391))) (node (node (lf 10671579287) (lf 819749695953223724) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500754599946) (lf 1130491477466808342) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157)) (node (lf 1138760) (lf 1044936279626416164) (lf 1138760) (lf 1138760)))) (node (node (node (lf 73735) (lf 119852807815179) (lf 999917876880851032) (lf 73735)) (node (lf 59926672416805) (lf 9150449851752004452406) (lf 59926672416805) (lf 59926672416805)) (node (lf 12765570287955624935450) (lf 1103489671985922086) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195157) (lf 6125012668180596998164) (lf 3195157) (lf 3195157))) (node (node (lf 10403111059) (lf 85766739279900) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 1116998268757917760) (lf 30239992635415) (lf 30239992635415)) (node (lf 57731139018789) (lf 5682227753418909384712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 7231844335302459260950) (lf 3260741) (lf 3260741))) (node (node (lf 87421711769747) (lf 15435874362) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 1103466580496564236) (lf 14161633475) (lf 14161633475)) (node (lf 13355929156955920744490) (lf 7453232278088559411208) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3187075) (lf 7969885237237047148570) (lf 3187075) (lf 3187075))) (node (node (lf 3422871587) (lf 8412580083304722071596) (lf 3422871587) (lf 3422871587)) (node (lf 120959836651660) (lf 1103503964563554326) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986798679) (lf 8781325796003048243212) (lf 7986798679) (lf 7986798679)) (node (lf 16644104312) (lf 891813892429758502) (lf 16644104312) (lf 16644104312))))) (node (node (node (node (lf 548875) (lf 116553870114827) (lf 8560289140584953397286) (lf 548875)) (node (lf 125905692565637) (lf 105557411708980) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933972254741) (lf 1103500666297057306) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056427) (lf 8560027917512914272268) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 1117012563415990362) (lf 8560289168072744091736) (lf 1269899)) (node (lf 3288719403) (lf 9150566945342316298294) (lf 3288719403) (lf 3288719403)) (node (lf 14832853149) (lf 1130534359763107882) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 7453232284685629177876) (lf 3522845) (lf 3522845))) (node (node (lf 47832446984211) (lf 981870486714236956) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711688377) (lf 1117012562409111638) (lf 16711688377) (lf 16711688377)) (node (lf 56631493189671) (lf 7305577260705321746440) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 7305703369191469744150) (lf 3539285) (lf 3539285))) (node (node (lf 103914654638235) (lf 125358553464916) (lf 103914654638235) (lf 103914654638235)) (node (lf 56629748359235) (lf 1103512759985618956) (lf 56629748359235) (lf 56629748359235)) (node (lf 1958121) (lf 999900281473581064) (lf 1958121) (lf 1958121)) (node (lf 85770967089180) (lf 8560081971703559094304) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1597579) (lf 981884783653765174) (lf 999900284157935664) (lf 1597579)) (node (lf 127005875298467) (lf 136347495497780) (lf 127005875298467) (lf 127005875298467)) (node (lf 48934106488855) (lf 1103490771094913056) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 7969786150348663422988) (lf 3195139) (lf 3195139))) (node (node (lf 647179) (lf 126454307012636) (lf 647179) (lf 647179)) (node (lf 1071953480082866342) (lf 136347495497786) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1826974) (lf 1103492972534120516) (lf 1826974) (lf 1826974)) (node (lf 3260715) (lf 909828289731313684) (lf 3260715) (lf 3260715))) (node (node (lf 12416458903) (lf 126455380754476) (lf 12416458903) (lf 12416458903)) (node (lf 483383) (lf 720650715021967368) (lf 483383) (lf 483383)) (node (lf 131407143297191) (lf 7969669054559328321544) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 8191246163922941165590) (lf 3391845) (lf 3391845))) (node (node (lf 2214846487) (lf 136355146301546) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 1103489670777962516) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 8191327221019652587528) (lf 2007219) (lf 2007219)) (node (lf 1105972) (lf 828753601907441700) (lf 1105972) (lf 1105972)))) (node (node (node (lf 9463472261) (lf 125353654517818) (lf 972885284000301124) (lf 9463472261)) (node (lf 783720904639398026) (lf 981884780365168694) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8120901705) (lf 1130512369127571492) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 8560262104693537964044) (lf 3178765) (lf 3178765))) (node (node (lf 3288604689) (lf 1026906483658752028) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 1117021358502264890) (lf 3557187603) (lf 3557187603)) (node (lf 15369789635) (lf 1130531063375659082) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 8560262109091584475156) (lf 3473723) (lf 3473723))) (node (node (lf 972865490509791368) (lf 12214403126) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5033730115) (lf 972852294155173896) (lf 5033730115) (lf 5033730115)) (node (lf 16712016103) (lf 7453205256490795139080) (lf 16712016103) (lf 16712016103)) (node (lf 3359091) (lf 828753601236353050) (lf 3359091) (lf 3359091))) (node (node (lf 1318945) (lf 864785690750566444) (lf 1318945) (lf 1318945)) (node (lf 15772246211) (lf 1130496975025029142) (lf 15772246211) (lf 15772246211)) (node (lf 958517) (lf 8191020978444014092300) (lf 958517) (lf 958517)) (node (lf 704523) (lf 8560181053094384680996) (lf 704523) (lf 704523)))) (node (node (node (lf 1122439) (lf 116557292945492) (lf 1071978769453793374) (lf 1122439)) (node (lf 97318390292645) (lf 1026920777310076982) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610245001371) (lf 1130525563401519142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7231817312605183361044) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 1035913683047759900) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 9150639008433912496192) (lf 101717107957927) (lf 101717107957927)) (node (lf 107598678058756990325784612) (lf 6493884492663606050824) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227975) (lf 6125057705276382412822) (lf 3227975) (lf 3227975))) (node (node (lf 8043492070650799079562) (lf 116561118134336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530236715075) (lf 1103472078054785036) (lf 55530236715075) (lf 55530236715075)) (node (lf 1126030764498763946) (lf 8781397851398063046664) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3416479) (lf 6125057710773940551712) (lf 3416479) (lf 3416479))) (node (node (lf 15235063971) (lf 954857684640268332) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1103512760656707606) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 6493947545257412608012) (lf 16712130743) (lf 16712130743)) (node (lf 94561892663303) (lf 1044936279760633894) (lf 94561892663303) (lf 94561892663303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297012) (lf 972878685991010346) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 125351036928052) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726248130400518164) (lf 1103509462390210586) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056413) (lf 7305658327697637818380) (lf 2056413) (lf 2056413))) (node (node (lf 80999653353768227677749252) (lf 1117019160485757030) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 954868679756480570) (lf 3154468903) (lf 3154468903)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 828755799856988180) (lf 3277089) (lf 3277089))) (node (node (lf 10256777044239291965446) (lf 8634058096983858167836) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3959775259) (lf 137997837049864) (lf 3959775259) (lf 3959775259)) (node (lf 108203214782563847118798886) (lf 8559955857719852957704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342681) (lf 891813891356016662) (lf 3342681) (lf 3342681))) (node (node (lf 88521223348365) (lf 14630469718) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 1103466581033435156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15973810352) (lf 7453367386077380771848) (lf 15973810352) (lf 15973810352)) (node (lf 85765799510027) (lf 999900283084193824) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 7158066364012550996100) (lf 105557411708939) (lf 7453367408067613327408) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1117009263874179124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151126) (lf 1130525562998865952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 972878683977744396) (lf 3260675) (lf 3260675))) (node (node (lf 81605370723245044590002182) (lf 774704902646890524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 1035944469373550650) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1585318752055656480) (lf 1103512763743715396) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3522861) (lf 7453367392674450538516) (lf 3522861) (lf 3522861))) (node (node (lf 14564139159) (lf 475188) (lf 14564139159) (lf 14564139159)) (node (lf 175926222913568) (lf 1130493675550572552) (lf 175926222913568) (lf 175926222913568)) (node (lf 8781695141208057757862) (lf 5903651732698609958920) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 8560262110191096102934) (lf 3457383) (lf 3457383))) (node (node (lf 253979) (lf 94563771777068) (lf 253979) (lf 253979)) (node (lf 57729259970569) (lf 1103503964429336596) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023603) (lf 5534689831825006821388) (lf 2023603) (lf 2023603)) (node (lf 12214255627) (lf 7305676355290286866468) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 10000375941) (lf 128649974464523) (lf 909835988728627270) (lf 10000375941)) (node (lf 1053937981793255562) (lf 1116992771199549494) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1794139) (lf 1130525563267301412) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 6124994653782087483412) (lf 3293453) (lf 3293453))) (node (node (lf 1812127763) (lf 819740898920677404) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 1116998268757803072) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504007331) (lf 1103509466550960216) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 5903651740395191353366) (lf 3277119) (lf 3277119))) (node (node (lf 972878685320413320) (lf 126456051843126) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 6644392003) (lf 1103509461182251016) (lf 6644392003) (lf 6644392003)) (node (lf 61030211084363) (lf 8781370829800298774536) (lf 61030211084363) (lf 61030211084363)) (node (lf 3252619) (lf 6494019610548032061466) (lf 3252619) (lf 3252619))) (node (node (lf 106113677910173) (lf 981879282807029804) (lf 106113677910173) (lf 106113677910173)) (node (lf 1663173) (lf 138001058545686) (lf 1663173) (lf 1663173)) (node (lf 2023543) (lf 5903633720499123699724) (lf 2023543) (lf 2023543)) (node (lf 15301927012) (lf 828755801064947750) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1122313) (lf 1117009264881107028) (lf 8560199085085080240196) (lf 1122313)) (node (lf 95119232770189) (lf 8043735279319965663286) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224371956933029609626) (lf 1130534359494672422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 828750302298767380) (lf 3293463) (lf 3293463))) (node (node (lf 46732801187861) (lf 7822284264148849655836) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 119852807929928) (lf 135802102669463) (lf 135802102669463)) (node (lf 125909316706469) (lf 7453115184498247565320) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408201) (lf 7231862349700968775702) (lf 3408201) (lf 3408201))) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 134702523580428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742765) (lf 7969759126551875895304) (lf 7315742765) (lf 7315742765)) (node (lf 3539325) (lf 7305649331493499338784) (lf 3539325) (lf 3539325))) (node (node (lf 12013887651) (lf 9150539918246993887276) (lf 12013887651) (lf 12013887651)) (node (lf 5839167571) (lf 1103472078994309146) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 6125039685380314759180) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 1053936879865249836) (lf 7969876236634862157862) (lf 1053936879865249836) (lf 1053936879865249836)))))) (node (node (node (node (node (lf 155653) (lf 100059182432267) (lf 8560181054193896308774) (lf 155653)) (node (lf 29140078338053) (lf 954863182198259764) (lf 29140078338053) (lf 29140078338053)) (node (lf 14698586323) (lf 1130500273828397082) (lf 14698586323) (lf 14698586323)) (node (lf 136905775325369) (lf 7305631306099873546252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1188989885118226438) (lf 126450683002891) (lf 7969903275824812474438) (lf 1188989885118226438)) (node (lf 103915460010125) (lf 981884780365398070) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241869909) (lf 1130511270018580522) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 8781370836397368541204) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670547) (lf 8633941003393546321948) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685277846) (lf 8412697198885266473044) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1099005867796758692) (lf 5534689829625983565832) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260747) (lf 7231871356900223533078) (lf 3260747) (lf 3260747))) (node (node (lf 18143888187405) (lf 14630469704) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 1130512367516958732) (lf 15369674949) (lf 15369674949)) (node (lf 7449960527) (lf 7969786148149640167432) (lf 7449960527) (lf 7449960527)) (node (lf 3473791) (lf 7305658338692754096160) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597573) (lf 100064886734902) (lf 7969885246033140170794) (lf 1597573)) (node (lf 56628540137507) (lf 105558888153140) (lf 56628540137507) (lf 56628540137507)) (node (lf 9003002018649834406084) (lf 1130494776672829472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137455329837244) (lf 828755799320117260) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 11610988677) (lf 10469457948) (lf 11610988677) (lf 11610988677)) (node (lf 909359) (lf 1053947873035026490) (lf 909359) (lf 909359)) (node (lf 6376054863) (lf 138002266783818) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 7305703368091958116372) (lf 3227943) (lf 3227943))) (node (node (lf 100615985488019) (lf 11543199788) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 138004682154094) (lf 12684992669) (lf 12684992669)) (node (lf 135805324288167) (lf 6124994647185017716744) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539291) (lf 1071957876451164182) (lf 3539291) (lf 3539291))) (node (node (lf 8117288054694580748428) (lf 125358956118106) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 126457193447558) (lf 1103473178103300116) (lf 126457193447558) (lf 126457193447558)) (node (lf 811059) (lf 7453376393276635529224) (lf 811059) (lf 811059)) (node (lf 1035913685262712860) (lf 8781532972581023940640) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 4630585349) (lf 5771837447) (lf 7969885249331675054128) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1035947767908483124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426882133) (lf 1130494776941264932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 8560172032700990390284) (lf 3514795) (lf 3514795))) (node (node (lf 1433759) (lf 819740897712701468) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 136347495612474) (lf 12953460911) (lf 12953460911)) (node (lf 6913040483) (lf 1103509465343000646) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 7969885233938512265236) (lf 3375413) (lf 3375413))) (node (node (lf 14563844233) (lf 14630469684) (lf 14563844233) (lf 14563844233)) (node (lf 106115490054320) (lf 138001058430984) (lf 106115490054320) (lf 106115490054320)) (node (lf 66527500755045) (lf 6051252706886319079432) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539307) (lf 7231844337501482516506) (lf 3539307) (lf 3539307))) (node (node (lf 10805829787) (lf 7084369473998944649260) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 1103466581167652886) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763)) (node (lf 12885426187) (lf 891813892295540772) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 13221798021) (lf 105562176667712) (lf 972888582535184458) (lf 13221798021)) (node (lf 24741897609229) (lf 8412580088802280210486) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033349713947) (lf 1130500274633703462) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 7453160227091591118868) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 8486322014807327686684) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9150539929242110165056) (lf 1499191) (lf 1499191)) (node (lf 57731139264549) (lf 1130534363923857512) (lf 57731139264549) (lf 57731139264549)) (node (lf 3547567) (lf 6051252714582900473878) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 704570) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 1130484879725854732) (lf 13624729795) (lf 13624729795)) (node (lf 58830516477995) (lf 828753600028393480) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473785) (lf 7305793443383040573466) (lf 3473785) (lf 3473785))) (node (node (lf 2617548835) (lf 7822284272944942678060) (lf 2617548835) (lf 2617548835)) (node (lf 1613965) (lf 1103492969447112726) (lf 1613965) (lf 1613965)) (node (lf 974951) (lf 7305586270103599759372) (lf 974951) (lf 974951)) (node (lf 15436177510) (lf 7305703377987562766374) (lf 15436177510) (lf 15436177510))))) (node (node (node (node (lf 548871) (lf 105562444922932) (lf 8191327237512327004198) (lf 548871)) (node (lf 10773348923200854310916) (lf 1035927976698888244) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698569875) (lf 1130511268944838682) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 6493992581253686394892) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 352267) (lf 1026940570868416602) (lf 8781623065464292442182) (lf 352267)) (node (lf 846771849111306380) (lf 8412697182392592056374) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6241820701) (lf 1130525563669954602) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 828753600833699860) (lf 3391773) (lf 3391773))) (node (node (lf 117108525670533) (lf 954848888681562140) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 9150611997831264501844) (lf 12953526455) (lf 12953526455)) (node (lf 57731273252903) (lf 6493920521460625080328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 7231889371298733047830) (lf 3391829) (lf 3391829))) (node (node (lf 10478164982626875768844) (lf 16643981384) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1026937276495052932) (lf 1130525561656688652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943791) (lf 891813890416492552) (lf 16040943791) (lf 16040943791)) (node (lf 10470088732) (lf 7231916398394055458848) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1597575) (lf 954863185889493046) (lf 882806693846089776) (lf 1597575)) (node (lf 10847144912193109417990) (lf 1053947873035026484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9003002018649834291348) (lf 134702523744288) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 210014640652382) (lf 828759097855049740) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 385041) (lf 10469687324) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 119852807815226) (lf 11745452199) (lf 11745452199)) (node (lf 1827034) (lf 138004682702958) (lf 1827034) (lf 1827034)) (node (lf 3162411) (lf 8781442893991406600212) (lf 3162411) (lf 3162411))) (node (node (lf 12416376981) (lf 11543429164) (lf 12416376981) (lf 12416376981)) (node (lf 532539) (lf 1103464381204840456) (lf 532539) (lf 532539)) (node (lf 127008828350631) (lf 7231799291609604079624) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 8560172038198548529174) (lf 3440993) (lf 3440993))) (node (node (lf 8117414157133615890572) (lf 128658162139236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259987013) (lf 1130500273425743892) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056437) (lf 7969903241739952013320) (lf 2056437) (lf 2056437)) (node (lf 1116978477548142603) (lf 8191327234213792120864) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 2483200005) (lf 119852807700491) (lf 8560262124484747264048) (lf 2483200005)) (node (lf 96218878664867) (lf 100060390441014) (lf 96218878664867) (lf 96218878664867)) (node (lf 5973385289) (lf 134702523777060) (lf 5973385289) (lf 5973385289)) (node (lf 3260681) (lf 8560181039900245147660) (lf 3260681) (lf 3260681))) (node (node (lf 3288473613) (lf 954848888547082268) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1117012562409111610) (lf 3691421747) (lf 3691421747)) (node (lf 6913024067) (lf 1103500669518282826) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 7969903248337021779988) (lf 3522869) (lf 3522869))) (node (node (lf 14564139169) (lf 16643981364) (lf 14564139169) (lf 14564139169)) (node (lf 869298094524989600) (lf 1130512367248523272) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1621353597059760200) (lf 828750301493461000) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3309935) (lf 6493992588950267789338) (lf 3309935) (lf 3309935))) (node (node (lf 14966579355) (lf 8412535047308448284716) (lf 14966579355) (lf 14966579355)) (node (lf 12175328513094792527882) (lf 1103472078725873686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 991349) (lf 7305577262904345001996) (lf 991349) (lf 991349)) (node (lf 14228185172) (lf 1071957877390688292) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 188423) (lf 126452897726536) (lf 1044953873154637912) (lf 188423)) (node (lf 59926672416781) (lf 954863182198407222) (lf 59926672416781) (lf 59926672416781)) (node (lf 12765561280206010400794) (lf 1103490771497566246) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227925) (lf 6272586620770541846548) (lf 3227925) (lf 3227925))) (node (node (lf 12013723795) (lf 954848888547131420) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 8412697187890150195264) (lf 3691307031) (lf 3691307031)) (node (lf 59930162274341) (lf 5903588682303826657288) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293509) (lf 7305631311597431685142) (lf 3293509) (lf 3293509))) (node (node (lf 120407194837147) (lf 15704342586) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 1130488178260787212) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164155175485482) (lf 7969741112153366380552) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3219847) (lf 8191246166121964421146) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 8486367059599694495788) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1130525562327777302) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 6051225687487578062860) (lf 7986798647) (lf 7986798647)) (node (lf 16644137080) (lf 909828290939273254) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 286739) (lf 5771788299) (lf 828759099868315690) (lf 286739)) (node (lf 94569074278532) (lf 4832313396) (lf 94569074278532) (lf 94569074278532)) (node (lf 102762974726248130400632900) (lf 1130522264061280282) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056411) (lf 6494001588452941152268) (lf 2056411) (lf 2056411))) (node (node (lf 1400971) (lf 1117012562409111563) (lf 8781650096957661364312) (lf 1400971)) (node (lf 3288719399) (lf 8634103147273783115830) (lf 3288719399) (lf 3288719399)) (node (lf 1810645) (lf 1130512369932877872) (lf 1810645) (lf 1810645)) (node (lf 3178785) (lf 8560036929110215540756) (lf 3178785) (lf 3178785))) (node (node (lf 10256632915856606773254) (lf 1116978477548617756) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 1035953265466703958) (lf 136352328261814) (lf 136352328261814)) (node (lf 65428391780391) (lf 7453151213295266594824) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359063) (lf 7969786155846221561878) (lf 3359063) (lf 3359063))) (node (node (lf 86322065875085) (lf 126458065109076) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 1130534357749841932) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927409) (lf 1044936277747367944) (lf 16040927409) (lf 16040927409)) (node (lf 85765396856843) (lf 882806692772347936) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1335443) (lf 1026920779927552054) (lf 1044936280431722544) (lf 1335443)) (node (lf 127005875364007) (lf 116554004594740) (lf 127005875364007) (lf 127005875364007)) (node (lf 52232641372183) (lf 1130512368859136032) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 8560081960708442816524) (lf 3219847) (lf 3219847))) (node (node (lf 385055) (lf 128653330300956) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 116554004594746) (lf 1450033) (lf 1450033)) (node (lf 14967062686) (lf 1103500669115629636) (lf 14967062686) (lf 14967062686)) (node (lf 3309867) (lf 1044936278552674324) (lf 3309867) (lf 3309867))) (node (node (lf 14563942551) (lf 128654404042796) (lf 14563942551) (lf 14563942551)) (node (lf 11732417493144888000542) (lf 1103469878763061256) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 135805189808295) (lf 8191029983444245594120) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 8560181045397803286550) (lf 3424613) (lf 3424613))) (node (node (lf 270367) (lf 819749693805723692) (lf 270367) (lf 270367)) (node (lf 57729259986953) (lf 1130512368053829652) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056439) (lf 8560262102494514708488) (lf 2056439) (lf 2056439)) (node (lf 425995) (lf 7305658340891777351716) (lf 425995) (lf 425995)))) (node (node (node (lf 10000343173) (lf 126452897726522) (lf 999906881764573252) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 1026920777309962294) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12691900403601495457864) (lf 1103492970386636836) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195149) (lf 8781623033578455236620) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 1116978477548339228) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 954868679756546112) (lf 3959873587) (lf 3959873587)) (node (lf 15369789603) (lf 1130534361910591562) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 8781623037976501747732) (lf 3506491) (lf 3506491))) (node (node (lf 972878685320429716) (lf 116560447045686) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 5033746499) (lf 1103500665089097736) (lf 5033746499) (lf 5033746499)) (node (lf 16712016101) (lf 7969714090555602108424) (lf 16712016101) (lf 16712016101)) (node (lf 3391859) (lf 7231871359099246788634) (lf 3391859) (lf 3391859))) (node (node (lf 4362346525) (lf 94562832302124) (lf 4362346525) (lf 4362346525)) (node (lf 15772377291) (lf 1103478675795738646) (lf 15772377291) (lf 15772377291)) (node (lf 2040053) (lf 8559955859918876213260) (lf 2040053) (lf 2040053)) (node (lf 14630838362) (lf 8191327236412815376420) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 1237127) (lf 116554004594699) (lf 1071984267011932264) (lf 1237127)) (node (lf 103915728511147) (lf 1053942375476953142) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410684874907) (lf 1103509463195516966) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 7305604288900155785236) (lf 3211543) (lf 3211543))) (node (node (lf 7748434236364146507923) (lf 1053928081825677340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 116554004594760) (lf 101717107957911) (lf 101717107957911)) (node (lf 107598678076773038304034852) (lf 828739306377019400) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 6272631657866327261206) (lf 3260743) (lf 3260743))) (node (node (lf 981871590655615114) (lf 12885606464) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042054213) (lf 1130494775330652172) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126030764498567338) (lf 6494019600652427411464) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3441021) (lf 6272631663363885400096) (lf 3441021) (lf 3441021))) (node (node (lf 11476983971) (lf 1116987273641525292) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 1130534358420930582) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 828747003226963980) (lf 16577781943) (lf 16577781943)) (node (lf 94561892663307) (lf 1071957877524906022) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 1106053) (lf 125351036878859) (lf 999900283755282474) (lf 1106053)) (node (lf 1026915284114751620) (lf 126450682773556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311307530437) (lf 1130531060154433562) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 7453232280287582666764) (lf 2056381) (lf 2056381))) (node (node (lf 9887580933094851559428) (lf 1117021358502264843) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 385067) (lf 105558888153146) (lf 385067) (lf 385067)) (node (lf 6376087639) (lf 1130531061630828592) (lf 6376087639) (lf 6376087639)) (node (lf 3178789) (lf 7231889370199221420052) (lf 3178789) (lf 3178789))) (node (node (lf 84023517546408279781031942) (lf 8634103132980131954716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 137999447662624) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214755541699262988326) (lf 8781316786604770230280) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 909828289865531414) (lf 3359067) (lf 3359067))) (node (node (lf 103914654638221) (lf 15301640278) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 1130488178797658132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 7969876220142187741192) (lf 974947) (lf 974947)) (node (lf 85771235573788) (lf 1044936279357980704) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1089541) (lf 9060286522) (lf 7969876242132420296752) (lf 1089541)) (node (lf 1035927981531652230) (lf 119852807929908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 103367511405016791359471638) (lf 1103509462792863776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 1044936278015803404) (lf 3285391) (lf 3285391))) (node (node (lf 1302667) (lf 8043555121041219354652) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 1053958868151468090) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 193520355475488) (lf 1130534361507938372) (lf 193520355475488) (lf 193520355475488)) (node (lf 3178801) (lf 7969876226739257507860) (lf 3178801) (lf 3178801))) (node (node (lf 10805747849) (lf 12885426228) (lf 10805747849) (lf 10805747849)) (node (lf 106115557171377) (lf 1130494775062216712) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076843046387410583718) (lf 828747002958528520) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309929) (lf 8781623039076013375510) (lf 3309929) (lf 3309929))) (node (node (lf 6375596059) (lf 981879282806980652) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745161) (lf 1130525562193559572) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056419) (lf 5682263784414951669772) (lf 2056419) (lf 2056419)) (node (lf 12214951990) (lf 7969759141945038684196) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 11074117765) (lf 128652189450298) (lf 972886383511928902) (lf 11074117765)) (node (lf 1417261) (lf 864791188845625398) (lf 1417261) (lf 1417261)) (node (lf 52233044189259) (lf 1103509463061299236) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162383) (lf 6272568606372032331796) (lf 3162383) (lf 3162383))) (node (node (lf 5570224147) (lf 7822239228152575868956) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461703204) (lf 954868679890862144) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15772442819) (lf 1130531064315183192) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 6051225692985136201750) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1130531058946473992) (lf 13356277955) (lf 13356277955)) (node (lf 61030211084331) (lf 6493992579054663139336) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375481) (lf 7305676349792728727578) (lf 3375481) (lf 3375481))) (node (node (lf 12953329823) (lf 1035922479140782124) (lf 12953329823) (lf 12953329823)) (node (lf 1810635) (lf 1103489670912180246) (lf 1810635) (lf 1810635)) (node (lf 991351) (lf 6051207673089068548108) (lf 991351) (lf 991351)) (node (lf 15301640203) (lf 7305676356389798494246) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1188959098322862084) (lf 1117009263874179083) (lf 8191327254005001420868) (lf 1188959098322862084)) (node (lf 103915460059277) (lf 8412670160794827784246) (lf 103915460059277) (lf 103915460059277)) (node (lf 9224362949183415074970) (lf 1130500274902138922) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 7231844334202947633172) (lf 3326231) (lf 3326231))) (node (node (lf 10182981046450943836164) (lf 864776896133988380) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 136347495612488) (lf 100617327796375) (lf 100617327796375)) (node (lf 128108474179749) (lf 7969624018563054534664) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 7305649325995941199894) (lf 3457353) (lf 3457353))) (node (node (lf 18143888236565) (lf 128655746220096) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940565910645915652) (lf 138001058463756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693613) (lf 828759097586614280) (lf 7315693613) (lf 7315693613)) (node (lf 3359103) (lf 8560027928508030550048) (lf 3359103) (lf 3359103))) (node (node (lf 15235113123) (lf 1116987273641639980) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 1130493676758532122) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 6272613637970259607564) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1053936880133685292) (lf 8560172046994641551398) (lf 1053936880133685292) (lf 1053936880133685292)))))) (node (node (node (node (node (lf 286725) (lf 100064886702132) (lf 7969903258232626429990) (lf 286725)) (node (lf 55528894341157) (lf 100061329932340) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916739) (lf 134702523695130) (lf 14295916739) (lf 14295916739)) (node (lf 136904835801273) (lf 7453205258689818394636) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9195012228) (lf 128649974693899) (lf 8560199086184591867974) (lf 9195012228)) (node (lf 846773498580123812) (lf 1026920777310191670) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6241869853) (lf 1130512369530224682) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 828752501322055700) (lf 3293467) (lf 3293467))) (node (node (lf 10537312389) (lf 9150449837458353291292) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 8486484175180238897236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892455) (lf 5682263782215928414216) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 7969741119849947774998) (lf 3293515) (lf 3293515))) (node (node (lf 10478164982626875818004) (lf 15301640264) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14295801989) (lf 1130514566540247052) (lf 14295801989) (lf 14295801989)) (node (lf 7449927727) (lf 8560081958509419560968) (lf 7449927727) (lf 7449927727)) (node (lf 3506559) (lf 7969741125347505913888) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1138823) (lf 864791188308672523) (lf 8191327239711350259754) (lf 1138823)) (node (lf 56628540203047) (lf 981890277923356724) (lf 56628540203047) (lf 56628540203047)) (node (lf 9003002018649834406036) (lf 1103475377931894816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974959) (lf 7305676342096147333132) (lf 974959) (lf 974959))) (node (node (lf 11611119757) (lf 105563585773596) (lf 11611119757) (lf 11611119757)) (node (lf 11879702699) (lf 1116998268757737530) (lf 11879702699) (lf 11879702699)) (node (lf 778327) (lf 134704671424600) (lf 778327) (lf 778327)) (node (lf 3260711) (lf 7453277320681902964756) (lf 3260711) (lf 3260711))) (node (node (lf 819742003734659206) (lf 105564659515436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362559543) (lf 1103458883646619656) (lf 4362559543) (lf 4362559543)) (node (lf 128108608413863) (lf 6272568599774962565128) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 7305793441184017317910) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 128657491050586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15436669062) (lf 1130494775867523092) (lf 15436669062) (lf 15436669062)) (node (lf 679987) (lf 7969885227341442498568) (lf 679987) (lf 679987)) (node (lf 1053928081825431563) (lf 7453376406470775062560) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1409392645) (lf 9060401210) (lf 8560181059691454447664) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1117012562409111604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973401673) (lf 1103475378200330276) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 7453376395475658784780) (lf 3178761) (lf 3178761))) (node (node (lf 95668115947654) (lf 85765799706652) (lf 95668115947654) (lf 95668115947654)) (node (lf 12953460909) (lf 1026940568519524410) (lf 12953460909) (lf 12953460909)) (node (lf 7181475939) (lf 1130531063107223622) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 8191246162823429537812) (lf 3391797) (lf 3391797))) (node (node (lf 14564139157) (lf 15301640244) (lf 14564139157) (lf 14564139157)) (node (lf 106115490054304) (lf 1103489669972656136) (lf 106115490054304) (lf 106115490054304)) (node (lf 57731273498697) (lf 6125039683181291503624) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162479) (lf 7305631313796454940698) (lf 3162479) (lf 3162479))) (node (node (lf 10805829783) (lf 819749695013699628) (lf 10805829783) (lf 10805829783)) (node (lf 58829979639883) (lf 1130488178931875862) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691)) (node (lf 12886040640) (lf 972878685588357156) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 7231862348606289805445) (lf 1116998269764829248) (lf 999910180299456586) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 8486367065097252634678) (lf 59926403964965) (lf 59926403964965)) (node (lf 12765570287955625001034) (lf 134702523793446) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 8559964871516177481748) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 8633895967397272535068) (lf 12013707411) (lf 12013707411)) (node (lf 3691405351) (lf 981890277923536960) (lf 3691405351) (lf 3691405351)) (node (lf 59930162520101) (lf 5460866824533992112136) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178821) (lf 6125039690877872898070) (lf 3178821) (lf 3178821))) (node (node (lf 85232590957989897477251082) (lf 14630469690) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 1103464381473275916) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535475786) (lf 7231871349203642138632) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506553) (lf 7969876230037792391194) (lf 3506553) (lf 3506553))) (node (node (lf 2885984291) (lf 864785692227010604) (lf 2885984291) (lf 2885984291)) (node (lf 1810573) (lf 1130514567211335702) (lf 1810573) (lf 1810573)) (node (lf 974935) (lf 7969669056758351577100) (lf 974935) (lf 974935)) (node (lf 15704580202) (lf 7969786164642314584102) (lf 15704580202) (lf 15704580202))))) (node (node (node (node (lf 155659) (lf 4832264203) (lf 8560262118987189125158) (lf 155659)) (node (lf 10773348927598900822020) (lf 1053942375476805684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 981901281160872082) (lf 1130512368456482842) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9187586568371679461560) (lf 828752500785184780) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 614411) (lf 1035947770123173978) (lf 8781695123058330501190) (lf 614411)) (node (lf 846773498580074636) (lf 8486484158687564480566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832853205) (lf 1103509463463952426) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 7231871355800711905300) (lf 3440925) (lf 3440925))) (node (node (lf 954848892909928580) (lf 8043735265026314502172) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 9150639019429028773972) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808365639) (lf 828743704423596040) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 828759098526138390) (lf 3424597) (lf 3424597))) (node (node (lf 88521223397525) (lf 14227783764) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 1103509461450686476) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 909828288926007304) (lf 16040911023) (lf 16040911023)) (node (lf 10470121500) (lf 7305703374689027883040) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1204363) (lf 100064618528822) (lf 891813893100847152) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1116998268757737524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232775721031) (lf 1103489671583268896) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 7231916387398939181068) (lf 3162371) (lf 3162371))) (node (node (lf 647185) (lf 119857237147676) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 125351037042746) (lf 16040452267) (lf 16040452267)) (node (lf 14967062686) (lf 1103490773510832196) (lf 14967062686) (lf 14967062686)) (node (lf 3195179) (lf 882806691967041556) (lf 3195179) (lf 3195179))) (node (node (lf 14563860629) (lf 119858310889516) (lf 14563860629) (lf 14563860629)) (node (lf 4362526767) (lf 1130485978969063432) (lf 4362526767) (lf 4362526767)) (node (lf 135805726941383) (lf 7305586267904576503816) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 8781532967083465801750) (lf 3490145) (lf 3490145))) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 134702523645972) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 8560199052099731406856) (lf 2007267) (lf 2007267)) (node (lf 11543830572) (lf 8781623044573571514400) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 4630683653) (lf 119856096297018) (lf 8781623053369664536624) (lf 4630683653)) (node (lf 129204361732267) (lf 954863182198292534) (lf 129204361732267) (lf 129204361732267)) (node (lf 8120901717) (lf 1103489671851704356) (lf 8120901717) (lf 8120901717)) (node (lf 3293449) (lf 8781559983183671934988) (lf 3293449) (lf 3293449))) (node (node (lf 2214731785) (lf 85767678754844) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1053967664244621370) (lf 3959857203) (lf 3959857203)) (node (lf 15504023779) (lf 1130525565817438282) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 8560199058696801173524) (lf 3359035) (lf 3359035))) (node (node (lf 14564139145) (lf 12214288438) (lf 14564139145) (lf 14564139145)) (node (lf 1597507) (lf 1103492968507588616) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 7231844327605877866504) (lf 15638257893) (lf 15638257893)) (node (lf 3342703) (lf 7305649328194964455450) (lf 3342703) (lf 3342703))) (node (node (lf 14966579351) (lf 8486322023603420708908) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 1130494776001740822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958565) (lf 7453151215494289850380) (lf 958565) (lf 958565)) (node (lf 14228217940) (lf 7969876235535350530084) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 319495) (lf 136348502523976) (lf 1071975470918910040) (lf 319495)) (node (lf 59926403915789) (lf 100061330079798) (lf 59926403915789) (lf 59926403915789)) (node (lf 122610379350171) (lf 1130512369261789222) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277077) (lf 6493947549655459119124) (lf 3277077) (lf 3277077))) (node (node (lf 14161207443) (lf 981870486714007580) (lf 14161207443) (lf 14161207443)) (node (lf 7986405399) (lf 8634058116775067467840) (lf 7986405399) (lf 7986405399)) (node (lf 107598678076773038304280644) (lf 6124949611188743929864) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 7969714098252183502870) (lf 3162439) (lf 3162439))) (node (node (lf 120407060603027) (lf 16643981370) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 1103469879031496716) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 8191102041038283653128) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375485) (lf 8191327230915257237530) (lf 3375485) (lf 3375485))) (node (node (lf 11476967587) (lf 8633941012189639344172) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 1103509462121775126) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 6125012663782550487052) (lf 7986667575) (lf 7986667575)) (node (lf 94561490010123) (lf 972878685722574886) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 548883) (lf 119855827861556) (lf 7969786166841337839658) (lf 548883)) (node (lf 125355869642914) (lf 5771837492) (lf 125355869642914) (lf 125355869642914)) (node (lf 102762974726248130400632852) (lf 999883787524096026) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893021) (lf 828753600296828940) (lf 893021) (lf 893021))) (node (node (lf 1663115) (lf 1035953267681312868) (lf 8781695132953935151192) (lf 1663115)) (node (lf 401455) (lf 8634112154473037873206) (lf 401455) (lf 401455)) (node (lf 14832803997) (lf 1130514568956166192) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 8781397857995132813332) (lf 3211553) (lf 3211553))) (node (node (lf 10256777031044682629126) (lf 8412697168098940895260) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959840811) (lf 1117018059967332438) (lf 3959840811) (lf 3959840811)) (node (lf 61029808136231) (lf 7969660047360073564168) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 8560081966206000955414) (lf 3424599) (lf 3424599))) (node (node (lf 103914386186389) (lf 128657088397396) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630151028807) (lf 1103464382010146836) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958065) (lf 1071957875511640072) (lf 1958065) (lf 1958065)) (node (lf 819740903148535836) (lf 891813892027105312) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1597587) (lf 1035927978913873974) (lf 1071957878195994672) (lf 1597587)) (node (lf 819750800901554310) (lf 981901273039798324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 65427317907479) (lf 1130514567882424352) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227907) (lf 882806691430170636) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 136349911810076) (lf 647199) (lf 647199)) (node (lf 35737416622125) (lf 981901273039798330) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376071201) (lf 1130525565414785092) (lf 6376071201) (lf 6376071201)) (node (lf 3391789) (lf 1071957876316946452) (lf 3391789) (lf 3391789))) (node (node (lf 12416376969) (lf 136350985551916) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 1130491476527284232) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 8559964864919107715080) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457381) (lf 7969903249436533407766) (lf 3457381) (lf 3457381))) (node (node (lf 6375612447) (lf 864785690750517292) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745221) (lf 1103492969312894996) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023651) (lf 8781623031379431981064) (lf 2023651) (lf 2023651)) (node (lf 1138740) (lf 7969741127546529169444) (lf 1138740) (lf 1138740)))) (node (node (node (lf 11074084997) (lf 128649974464519) (lf 1044942878038360132) (lf 11074084997)) (node (lf 1053937981860438154) (lf 1035927976698921014) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16711885013) (lf 1103500666968145956) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 8781650055176219508748) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 819740897981153308) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 105558888218688) (lf 12282388643) (lf 12282388643)) (node (lf 15772475619) (lf 1103503968992739416) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 8560289130689348747284) (lf 3522875) (lf 3522875))) (node (node (lf 972878684649324680) (lf 119858981978166) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5570617411) (lf 1130522262853320712) (lf 5570617411) (lf 5570617411)) (node (lf 136355080093924) (lf 8191075019440519381000) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424627) (lf 7305658335394219212826) (lf 3424627) (lf 3424627))) (node (node (lf 10625612834976808796176) (lf 954857684640153644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 129207314768067) (lf 1130500273559961622) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 8781316788803793485836) (lf 2007269) (lf 2007269)) (node (lf 14630469643) (lf 8560262117887677497380) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 1368199) (lf 981901273039798283) (lf 7969885260326791331908) (lf 1368199)) (node (lf 97318390292621) (lf 1116992771199664182) (lf 97318390292621) (lf 97318390292621)) (node (lf 9224371956933029675210) (lf 1130531060959739942) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 6272613642368306118676) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 1116978477548388380) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1053958868151468104) (lf 101717107859607) (lf 101717107859607)) (node (lf 128108474425541) (lf 7231754255613330292744) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293511) (lf 6493992586751244533782) (lf 3293511) (lf 3293511))) (node (node (lf 981870491076804746) (lf 119859653066816) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11953868501719538221060) (lf 1130496974353940492) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1126029114627145898) (lf 828755799051681800) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3473789) (lf 6493992592248802672672) (lf 3473789) (lf 3473789))) (node (node (lf 12013854883) (lf 954857684774584364) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 1103469879971020826) (lf 7449862223) (lf 7449862223)) (node (lf 136356019617974) (lf 7231817308207136849932) (lf 136356019617974) (lf 136356019617974)) (node (lf 94563771711499) (lf 7305793449980110340134) (lf 94563771711499) (lf 94563771711499))))) (node (node (node (node (lf 1138821) (lf 136347495333899) (lf 1044936280029069354) (lf 1138821)) (node (lf 125355869642884) (lf 136347495383092) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307530389) (lf 1130534358689366042) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 8191102043237306908684) (lf 2007261) (lf 2007261))) (node (node (lf 9887652990688889487364) (lf 94568469331996) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 981890277923356730) (lf 7449468971) (lf 7449468971)) (node (lf 6376087631) (lf 1130534360165761072) (lf 6376087631) (lf 6376087631)) (node (lf 3195173) (lf 7969759133148945661972) (lf 3195173) (lf 3195173))) (node (node (lf 10671546515) (lf 8634112140179386712092) (lf 10671546515) (lf 10671546515)) (node (lf 1414162721943142426) (lf 137999850315814) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108608643239) (lf 5682272789415183171592) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 972878684648833046) (lf 3391835) (lf 3391835))) (node (node (lf 103914386137229) (lf 15435874390) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 1103469879568367636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974931) (lf 8191237149027105013768) (lf 974931) (lf 974931)) (node (lf 85770967367708) (lf 7305793446681575456800) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 872488965) (lf 4832313355) (lf 8560172052492199690288) (lf 872488965)) (node (lf 8486322024707295297670) (lf 125351037157428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1777753) (lf 1130531060557086752) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 1071957875780075532) (lf 3293443) (lf 3293443))) (node (node (lf 1433739) (lf 8412490002516081475612) (lf 1433739) (lf 1433739)) (node (lf 1369129474381430800) (lf 1117009263874179130) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 193520355442720) (lf 1130514570432561222) (lf 193520355442720) (lf 193520355442720)) (node (lf 3211569) (lf 8560172037099036901396) (lf 3211569) (lf 3211569))) (node (node (lf 12416458901) (lf 589876) (lf 12416458901) (lf 12416458901)) (node (lf 106115557171361) (lf 1130496974085505032) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 7305604282303086018568) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391851) (lf 6125039693076896153626) (lf 3391851) (lf 3391851))) (node (node (lf 253975) (lf 1035922479140732972) (lf 253975) (lf 253975)) (node (lf 12101532535098123534404) (lf 1103509461987557396) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2056403) (lf 5903624713299868942348) (lf 2056403) (lf 2056403)) (node (lf 1105978) (lf 828759099465662500) (lf 1105978) (lf 1105978)))) (node (node (node (lf 13221601413) (lf 136347495383051) (lf 999907981276201030) (lf 13221601413)) (node (lf 26941055131685) (lf 7822284278442500816950) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133398212635) (lf 1103512761596231716) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 828744804740546580) (lf 3211535) (lf 3211535))) (node (node (lf 3422773267) (lf 819740899860201500) (lf 3422773267) (lf 3422773267)) (node (lf 1387172460461703188) (lf 8043735284817523802176) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15772442787) (lf 1130531064717836382) (lf 15772442787) (lf 15772442787)) (node (lf 3408193) (lf 6272586621870053474326) (lf 3408193) (lf 3408193))) (node (node (lf 50031738724379) (lf 12885426234) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 1130534357481406472) (lf 13624713411) (lf 13624713411)) (node (lf 59930564976683) (lf 828752500516749320) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 891813891624452122) (lf 3408249) (lf 3408249))) (node (node (lf 12953329821) (lf 1053936877918699564) (lf 12953329821) (lf 12953329821)) (node (lf 1663117) (lf 1130511268676403222) (lf 1663117) (lf 1663117)) (node (lf 8121147495) (lf 6124994649384040972300) (lf 8121147495) (lf 8121147495)) (node (lf 15301959780) (lf 8781415882289246978086) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 9740205138888510980100) (lf 119855827861590) (lf 8560262135479863541828) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 8486457137089800208438) (lf 103915728511141) (lf 103915728511141)) (node (lf 9224371956382669815962) (lf 134702523826218) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162395) (lf 7305631310497920057364) (lf 3162395) (lf 3162395))) (node (node (lf 10182981059645083369476) (lf 8043645193033766928412) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 981901273039814740) (lf 135801968320663) (lf 135801968320663)) (node (lf 1099005867797004484) (lf 8190984947447971807240) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3490121) (lf 7969732112650693017622) (lf 3490121) (lf 3490121))) (node (node (lf 18143888236557) (lf 136352327729216) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295802051) (lf 1103489670241091596) (lf 14295802051) (lf 14295802051)) (node (lf 1957999) (lf 7231916385199915925512) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 6494001599448057430048) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 8634058105779951190060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583256) (lf 6493974566855176880140) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 1116987274648551468) (lf 8781532975879558823974) (lf 1116987274648551468) (lf 1116987274648551468)))))) (node (node (node (node (node (lf 548869) (lf 3892740107) (lf 8560199068592405823526) (lf 548869)) (node (lf 55528894275589) (lf 981884780365135924) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295916691) (lf 138001058578458) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933528) (lf 8560009903114404757516) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 106507) (lf 136348502523990) (lf 8191327255104513048646) (lf 106507)) (node (lf 792728653582860428) (lf 1053942375477067830) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 761941) (lf 1130514568553513002) (lf 761941) (lf 761941)) (node (lf 3326235) (lf 6272640663966070390804) (lf 3326235) (lf 3326235))) (node (node (lf 14295474325) (lf 954848888547246108) (lf 14295474325) (lf 14295474325)) (node (lf 1107986675685179542) (lf 8634058127770183745620) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 61029942616135) (lf 5903624711100845686792) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 8560036930209727168534) (lf 3342667) (lf 3342667))) (node (node (lf 10478164982626875817996) (lf 15435874376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369543813) (lf 1103500665357533196) (lf 15369543813) (lf 15369543813)) (node (lf 13503516619794991923246) (lf 8781442887394336833544) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1105931) (lf 8560036935707285307424) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1204359) (lf 100064618414134) (lf 8560262121186212380714) (lf 1204359)) (node (lf 10846928735012479320070) (lf 1026926274868150324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9002984002601856041108) (lf 1130496975696117792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974943) (lf 7453250294686092181516) (lf 974943) (lf 974943))) (node (node (lf 774704907278172292) (lf 10469572636) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702695) (lf 116553870278714) (lf 11879702695) (lf 11879702695)) (node (lf 778271) (lf 138003608961118) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 7969786154746709934100) (lf 3309863) (lf 3309863))) (node (node (lf 10805764245) (lf 11543314476) (lf 10805764245) (lf 10805764245)) (node (lf 4362559535) (lf 1130480481410842632) (lf 4362559535) (lf 4362559535)) (node (lf 131407143526599) (lf 6493929528659879837704) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 7453367393773962166294) (lf 3375457) (lf 3375457))) (node (node (lf 8117414157133615939724) (lf 136354072559706) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 126457193447558) (lf 1103475377126588436) (lf 126457193447558) (lf 126457193447558)) (node (lf 13651122103079349665842) (lf 8191246156226359771144) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1053928084040663068) (lf 7969885240535582031904) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 2483134469) (lf 5771837451) (lf 7969903263730184568880) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 1035953265466703924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8120901719) (lf 1130496975964553252) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 7969885229540465754124) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 864776894657495068) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 1035947767908483130) (lf 105564995961004) (lf 105564995961004)) (node (lf 6778806339) (lf 1103512763877933126) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 8560181044298291658772) (lf 3424565) (lf 3424565))) (node (node (lf 12416458889) (lf 15435874356) (lf 12416458889) (lf 12416458889)) (node (lf 106115489988768) (lf 1130511267736879112) (lf 106115489988768) (lf 106115489988768)) (node (lf 66527500755017) (lf 6272613635771236352008) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211631) (lf 6125057707475405668378) (lf 3211631) (lf 3211631))) (node (node (lf 14966595743) (lf 7822239236948668891180) (lf 14966595743) (lf 14966595743)) (node (lf 58829979607107) (lf 1103469879702585366) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 828743704692031500) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1105992) (lf 999900283352629284) (lf 1105992) (lf 1105992)))) (node (node (node (lf 1105927) (lf 9060401224) (lf 1044946176573243466) (lf 1105927)) (node (lf 26941055082509) (lf 8633941017687197483062) (lf 26941055082509) (lf 26941055082509)) (node (lf 12765570287955625000986) (lf 138001058676774) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178773) (lf 8781325800401094754324) (lf 3178773) (lf 3178773))) (node (node (lf 14161191059) (lf 864776894657544220) (lf 14161191059) (lf 14161191059)) (node (lf 3691405335) (lf 1026926274868330560) (lf 3691405335) (lf 3691405335)) (node (lf 59930430971973) (lf 5534653800828964536328) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195205) (lf 6493974572352735019030) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957989897410068490) (lf 15301640250) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 1130485979237498892) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164705535475754) (lf 7305658325498614562824) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539321) (lf 7453376403172240179226) (lf 3539321) (lf 3539321))) (node (node (lf 2886000675) (lf 8043645201829859950636) (lf 2886000675) (lf 2886000675)) (node (lf 14832672909) (lf 1103500666028621846) (lf 14832672909) (lf 14832672909)) (node (lf 974903) (lf 8559964867118130970636) (lf 974903) (lf 974903)) (node (lf 15704612970) (lf 882806693175001126) (lf 15704612970) (lf 15704612970))))) (node (node (node (node (lf 286731) (lf 116557292929076) (lf 8781623047872106397734) (lf 286731)) (node (lf 125905692565667) (lf 1116992771199516724) (lf 125905692565667) (lf 125905692565667)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 1121530463204868280) (lf 7969732107153134878732) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1155211) (lf 1053962168901124186) (lf 8560262138778398425162) (lf 1155211)) (node (lf 1433647) (lf 8634058111277509328950) (lf 1433647) (lf 1433647)) (node (lf 1810651) (lf 1130531061228175402) (lf 1810651) (lf 1810651)) (node (lf 3490077) (lf 7305658332095684329492) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 8486457122796149047324) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 1026940568519524438) (lf 16711622839) (lf 16711622839)) (node (lf 61029808365607) (lf 7231790284410349322248) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490133) (lf 7231916392896497319958) (lf 3490133) (lf 3490133))) (node (node (lf 88521223397517) (lf 119860995244116) (lf 88521223397517) (lf 88521223397517)) (node (lf 47833655337027) (lf 1130531059214909452) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407344877742) (lf 972878683709308936) (lf 131407344877742) (lf 131407344877742)) (node (lf 774704900767711243) (lf 7969786161343779700768) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1335435) (lf 100064886964278) (lf 972878686393663536) (lf 1335435)) (node (lf 100617059360931) (lf 5771952180) (lf 100617059360931) (lf 100617059360931)) (node (lf 52232775720983) (lf 1130511269347491872) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 7305703363693911605260) (lf 3187075) (lf 3187075))) (node (node (lf 253963) (lf 125354795368476) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 128649974579258) (lf 16040452263) (lf 16040452263)) (node (lf 14967062686) (lf 1130512371275055172) (lf 14967062686) (lf 14967062686)) (node (lf 3244331) (lf 891813891221798932) (lf 3244331) (lf 3244331))) (node (node (lf 10805764233) (lf 125355869110316) (lf 10805764233) (lf 10805764233)) (node (lf 532535) (lf 1130488177992351752) (lf 532535) (lf 532535)) (node (lf 135805726941351) (lf 7453160220494521352200) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 7969885235038023893014) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 136354877866086) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745223) (lf 138001058529300) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007251) (lf 8781559980984648679432) (lf 2007251) (lf 2007251)) (node (lf 11543863340) (lf 6272640672762163413028) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 4630814725) (lf 125351036928011) (lf 891820490707484740) (lf 4630814725)) (node (lf 129204227498147) (lf 100061329965110) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426865737) (lf 1103490771363348516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 8191327223218675843084) (lf 3326217) (lf 3326217))) (node (node (lf 3288473609) (lf 981870486713958428) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 1053968763756265530) (lf 3557187619) (lf 3557187619)) (node (lf 15772459235) (lf 1103509465611436106) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 8781559987581718446100) (lf 3391803) (lf 3391803))) (node (node (lf 828750302433935496) (lf 105565330604086) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4765294659) (lf 1130514566271811592) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 7305631303900850290696) (lf 136904835916005) (lf 136904835916005)) (node (lf 3482023) (lf 6272640667264605274138) (lf 3482023) (lf 3482023))) (node (node (lf 999887088878043286) (lf 8633895976193365557292) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14698504387) (lf 1103475377260806166) (lf 14698504387) (lf 14698504387)) (node (lf 958549) (lf 7969660049559096819724) (lf 958549) (lf 958549)) (node (lf 1106006) (lf 7969885242734605287460) (lf 1106006) (lf 1106006)))) (node (node (node (lf 581639) (lf 136347495497739) (lf 1044957171689521246) (lf 581639)) (node (lf 11068532857727317475340) (lf 981884780365283382) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122610245066955) (lf 1130514568285077542) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 828747003763834900) (lf 3293461) (lf 3293461))) (node (node (lf 12013756563) (lf 1026906483658801180) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 9150566950839874437184) (lf 65424633159703) (lf 65424633159703)) (node (lf 107598678076773038304280612) (lf 6272523563778688778248) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 8560009908611962896406) (lf 3211591) (lf 3211591))) (node (node (lf 711654513434574986) (lf 12885491776) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734143692867) (lf 1130491476795719692) (lf 46734143692867) (lf 46734143692867)) (node (lf 1126030764498763978) (lf 8560036922513145774088) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3391869) (lf 8781650062872800903194) (lf 3391869) (lf 3391869))) (node (node (lf 12013838499) (lf 9150449846254446313516) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 1130531059885998102) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791)) (node (lf 819749699509993516) (lf 999900283486847014) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 548899) (lf 119852807651339) (lf 882806693443436586) (lf 548899)) (node (lf 1026915284114751620) (lf 119852807700532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726246480931749908) (lf 1130525562596212762) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 208914994790492) (lf 7231871351402665394188) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1155085) (lf 1117018059967332363) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 105557948629050) (lf 7449485359) (lf 7449485359)) (node (lf 1810589) (lf 1130522265537675312) (lf 1810589) (lf 1810589)) (node (lf 3244321) (lf 6494019607249497178132) (lf 3244321) (lf 3244321))) (node (node (lf 10256777044238822162438) (lf 8486484144393913319452) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959840795) (lf 8634103167064992415834) (lf 3959840795) (lf 3959840795)) (node (lf 108203214782563847118798918) (lf 8191020976244990836744) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 882806692101259286) (lf 3490135) (lf 3490135))) (node (node (lf 103914386186381) (lf 136353669906516) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687899719) (lf 1130485979774369812) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908913) (lf 7305793433487435923464) (lf 1908913) (lf 1908913)) (node (lf 819740903416971292) (lf 972878685319921696) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1597603) (lf 1053942377691824182) (lf 7305793455477668479024) (lf 1597603)) (node (lf 1035923583015338118) (lf 1026937269984591924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151174) (lf 1103500666699710496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 891813890684928012) (lf 3252619) (lf 3252619))) (node (node (lf 647215) (lf 6715389547731715719196) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1026937269984591930) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 193520355475544) (lf 1103509465208782916) (lf 193520355475544) (lf 193520355475544)) (node (lf 3457325) (lf 7305793440084505690132) (lf 3457325) (lf 3457325))) (node (node (lf 14563860617) (lf 12214255668) (lf 14563860617) (lf 14563860617)) (node (lf 4362477601) (lf 1103472077786349576) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266394278) (lf 8781325793804024987656) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 8191327228716233981974) (lf 3539301) (lf 3539301))) (node (node (lf 2080595991) (lf 954857684640104492) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 1103500665894404116) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 8781695088973470040072) (lf 2023635) (lf 2023635)) (node (lf 12214919222) (lf 828755800930730020) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 13221568645) (lf 128651921014842) (lf 1071964475802632260) (lf 13221568645)) (node (lf 1053936882281627786) (lf 1053942375476838454) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16644776148) (lf 1103503965503078436) (lf 16644776148) (lf 16644776148)) (node (lf 3260685) (lf 5682272796012252938260) (lf 3260685) (lf 3260685))) (node (node (lf 1812111379) (lf 7084369465202851627036) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1026926274868215872) (lf 12282388627) (lf 12282388627)) (node (lf 15504007363) (lf 1130525566756962392) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 8781695095570539806740) (lf 3244351) (lf 3244351))) (node (node (lf 972878685320429704) (lf 125356540198966) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 6644359235) (lf 1130525561388253192) (lf 6644359235) (lf 6644359235)) (node (lf 1925227) (lf 8560009900915381501960) (lf 1925227) (lf 1925227)) (node (lf 3506547) (lf 8191102050933888303130) (lf 3506547) (lf 3506547))) (node (node (lf 10805829789) (lf 94563771826220) (lf 10805829789) (lf 10805829789)) (node (lf 1053962173196812426) (lf 134702523662358) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007253) (lf 5682272791614206427148) (lf 2007253) (lf 2007253)) (node (lf 14630871130) (lf 8781623046772594769956) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 1630343) (lf 1035944471588290644) (lf 8560181070686570725444) (lf 1630343)) (node (lf 103915460059301) (lf 954863182332723254) (lf 103915460059301) (lf 103915460059301)) (node (lf 9224371956933029675162) (lf 1103512761730449446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 6493974571253223391252) (lf 3277079) (lf 3277079))) (node (node (lf 29139004465171) (lf 864776895194464284) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 1117009263874179144) (lf 135802102669479) (lf 135802102669479)) (node (lf 128108474425509) (lf 7305541231908302716936) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 828752501456273430) (lf 3342663) (lf 3342663))) (node (node (lf 981871590588432522) (lf 125357211287616) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940559313576148996) (lf 1130500272888872972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742821) (lf 7305676339897124077576) (lf 7315742821) (lf 7315742821)) (node (lf 3506557) (lf 828752502127362080) (lf 3506557) (lf 3506557))) (node (node (lf 15235080355) (lf 8043735273822407524396) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 1130491477735243802) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929)) (node (lf 1035922481624170540) (lf 7453367402570055188518) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1204357) (lf 136348770959412) (lf 7969876238833885413418) (lf 1204357)) (node (lf 1368103) (lf 105557948629044) (lf 1368103) (lf 1368103)) (node (lf 117112149942421) (lf 1103472079396962336) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 8560036924712169029644) (lf 2007229) (lf 2007229))) (node (node (lf 95118293049477) (lf 10469408796) (lf 95118293049477) (lf 95118293049477)) (node (lf 385063) (lf 1026926274868150330) (lf 385063) (lf 385063)) (node (lf 778331) (lf 134703329247300) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 8560054943508725055508) (lf 3162407) (lf 3162407))) (node (node (lf 12282159251) (lf 11543150636) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 138000118751274) (lf 12953559213) (lf 12953559213)) (node (lf 131407277777095) (lf 5903633718300100444168) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 999900282413105174) (lf 3440987) (lf 3440987))) (node (node (lf 121506572181645) (lf 15704342614) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 1130491477332590612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 8560172030501967134728) (lf 974899) (lf 974899)) (node (lf 1026906486007955484) (lf 7453367399271520305184) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1409359877) (lf 116553870163979) (lf 8781532981377116962864) (lf 1409359877)) (node (lf 1400875) (lf 136347495612468) (lf 1400875) (lf 1400875)) (node (lf 5973401685) (lf 1130534359092019232) (lf 5973401685) (lf 5973401685)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 8633850931400998748188) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 119852807929914) (lf 106114751783085) (lf 106114751783085)) (node (lf 193520221224992) (lf 1103500669249847366) (lf 193520221224992) (lf 193520221224992)) (node (lf 3244337) (lf 8781532965983954173972) (lf 3244337) (lf 3244337))) (node (node (lf 14563942549) (lf 14227767348) (lf 14563942549) (lf 14563942549)) (node (lf 106115557105825) (lf 1130500272620437512) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 7453178234893030866952) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 6272613645666841002010) (lf 3441003) (lf 3441003))) (node (node (lf 6375596055) (lf 1116987273641361452) (lf 6375596055) (lf 6375596055)) (node (lf 12101532535098123534344) (lf 1103512760522489876) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371)) (node (lf 475147) (lf 7305703376888051138596) (lf 475147) (lf 475147)))) (node (node (node (lf 11074183301) (lf 105562176553024) (lf 1044943977549987910) (lf 11074183301)) (node (lf 26941055131661) (lf 864791189785149494) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909905995) (lf 1130534359360454692) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 7231799298206673846292) (lf 3244303) (lf 3244303))) (node (node (lf 5570256915) (lf 8043600157037493141532) (lf 5570256915) (lf 5570256915)) (node (lf 11363716796102272647188) (lf 8412670166292385923136) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8634112179769926238370) (lf 1130534363252768862) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506497) (lf 7231817313704694988822) (lf 3506497) (lf 3506497))) (node (node (lf 50031738740763) (lf 589882) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 666609718516678668) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 7969732104954111623176) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424633) (lf 909828290133966874) (lf 3424633) (lf 3424633))) (node (node (lf 105563922088092) (lf 1116987273641410604) (lf 105563922088092) (lf 105563922088092)) (node (lf 13624713357) (lf 1103490770423824406) (lf 13624713357) (lf 13624713357)) (node (lf 8121147479) (lf 828744804203675660) (lf 8121147479) (lf 8121147479)) (node (lf 15436144742) (lf 828759099599880230) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 9740205138888510980100) (lf 119852807929867) (lf 8781623064364780814404) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 8634031089679745056822) (lf 97318390243469) (lf 97318390243469)) (node (lf 1810525) (lf 138001058709546) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 7453205263087864905748) (lf 3195163) (lf 3195163))) (node (node (lf 10537312403) (lf 8412580074508629049372) (lf 10537312403) (lf 10537312403)) (node (lf 828762948696850582) (lf 1053958868151484500) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1099005867797004452) (lf 8559919828922833928200) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162443) (lf 8560027923010472411158) (lf 3162443) (lf 3162443))) (node (node (lf 15944730714125) (lf 14227767368) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 891789699885613068) (lf 15369543875) (lf 15369543875)) (node (lf 7449960551) (lf 7305703361494888349704) (lf 7449960551) (lf 7449960551)) (node (lf 3408255) (lf 828753601639006240) (lf 3408255) (lf 3408255))) (node (node (lf 1351717) (lf 100059450884148) (lf 1351717) (lf 1351717)) (node (lf 5839151171) (lf 1103475377529241626) (lf 5839151171) (lf 5839151171)) (node (lf 1693419988130267224) (lf 828750301761896460) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 1116987273641295883) (lf 7969885243834116915238) (lf 1116987273641295883) (lf 1116987273641295883)))))))
set_option maxRecDepth 524288 in
private def p33753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c615380c4a403172c900522fa21a038c0d5522d854e0b1a915c2a504b1486e308921a8d9f1dc4367522980d203340d881d50226459434b46b18e921ac2913c07100a60212912c07706b60e82911c7250cb1488613f82c6a43f096c15d521d811e09fc8cd521b83e60aac12c52198c2612aa90bc6b300321c9431e52158c522fca909c2a7046948462fd920f8c2e1d743b8876ea41b12bc60b520b803e01440d58174a413186c09d81410689481e09581270689190e321870ea40b0a9c88a5203a1ca12e2900c5db0bf547fe3bf871d8ee21c728fdc57d0b3147e6308896b23f647e4087861112d616fc2d9833112b60c2c181475f8ec21d7a8fec663017147ee195897aa3f347e4308896b065625ec198830b12b547e65ec9129180d1c2e3b8870aa3e3174416682dca3df0cd430891f123dd47d630891f4a3ef18444ee832b13d947d68f88aa2a3e701b4308912b044e461460051f1866218441958a66a3df0cbc52b51ed84921abc35687590ed61a8c35e91eba2560cbc15e51e9859a0b6a8f3c0910c22095c12a8033018644328f2c3b9008601fa8e8d1d11789478e0e19146a253072489451e18122184c071819302e9477e334876b0c8d47766008561181d430e8618b2ea3b7007485f51d98c2642f28ebc06b167a323c64283b3010546de1f883ed236d47560f58212a23b02ec88e4b9ba3aa2e6c5b1817b16d52e6e0c1817d173547565cf8bf702fe2dba8e9c0d116dd474608980d901aa2e6a8e7c7690d5547368d6803d00f5472e3098611190e437464251c983ce145411651c780da44ac1158515190947163ac86a2a387033c0658b26a3831a5c8dfc7590c9146f60bd81d4a377184c3088b4f21ba2d2a8dcc06d234546de63790dd18d946d603580b922c6046a8d9c613086646c62598c708d9b1df436651af8a12145466251ad8c26184486e83dd170546ae06880cf166946a62e882db220a17ea8d3c147167945ae8b58652a34b1ab48b5d16b0571468e01f807aa34331bc28a8cbca33f1dac3295125a24a0ae28cec6130c222ff4607851521ba3032857c5a70c2e42bc3a8519b80b6029a8ccc76b0d5945868b086a2a32f01b48c15195835e05f405c809b2327196c3b48650a323032c13382b88253186c30c812f025206928c7c61b0c32014402981a88c7f0fbc1f98cbc8c5f1a7c353862f0c7e191437a915ca31b197c05c46378172196c32f862f0c6e1914378915da2ba01fa8c5c7590de1462635387250de9461e036806f18d946160f08258a307079c114518186a610cc1cf517f8c2612ca8bed147185145ee309861107de0fcc8bccc9521ba324a894c091225145de86e8cc0a2eb303486e8c0ea2e7036431d517180f6000c089516f80aa42fa8b6c65322d71dac35e5169812a03128b3d163017118ee31d80b8a2cb1d6433a51638cea45863ac865e8c7718ec33046c18c7e1b028afc1b703762faa8aec0070735456e044808b1801456602d8212a2af023c0cc911c8ce31da4338515580d60104066915380f6448e05c91230c8945463a48682a29f01c48a6c0510109452e352863b8c7619dc0895137a26e1a7a10ec613224e446c10e5149836e044a8a3c18f227d451603d803f1781450e3b4869ea2831dac33f4703851a07b412c46338ed21bb2005c1630cfe1a0c319863b0cba1c0c05c800b079144fe3098173812205ca88fd11f02fa023c5c9513d8cee1d24352513b822601ec89cc671226f1da432251358ed619a2899c09507ad44c631f86a68e7b1dc439e512f8d4e02e431f8662a253184c894421da17a337a10ac21500420872896c091225144ae0f38226a25303a40bb5127856e449605c86bb22471da432d5121895e337a88fc17902f605f45e08b93223b0164053511b8c2618441f883ed2233332486e8cd2a22f317c88ac1eb0469444e85185f8a223008c01b8212a21f015c85f476d8eda185a886c613221702440bb41f583ea07dc2e351098ba60c4430546438c861d92883c3210bae188a882c75d0d8b1dc436251038bd20e5c21b51018ba60c3c30550ff8be2174c186860aa1df174c87750fd83e200e287dc4950c4543e62488622a1ef12dc38587710e51434616e86c78c2e434436345fd8b9617f287ac4ab21e7123c31147558eaa169a386c7610e191c6e3be871aa1e31c6c3be875aa1df154430350ed886e1c24389c77d0e25137e26f85c6a1d71d8436342c38586031226fc033006a137a859c5bb0b5a42ca874c3210c45439e25b90e58ebe1d8439550e38baa13f2870c5cf08820fe42094e419c82099c81d50df83da09dc12850dd812a0d8c1eb50db8d3e1da435d50d9839a12b286bc31f0c45435637990d38e9219da399c6170e6643463b0877283e307bc0f885c6a19f01dc1d050cd812a18441eb460d8bde1832865c49f0975432622c90bd2185431e05f81de8c1f174c30750c58186077a861cb4f08c22d5a860c07706b60e8a85fc071010942f60e384aea17716f42d790b9892e42de1918622a16b16f42d790b3864242c624b8622a15f1df43b650ad855a0952855c1f304a142a62e585fb09de429e3ae87318ee21cc2852c5312135428e3ad877b8efa1dea850c0f102e1427e2e585e10bf9427620284070071426e0f982ab04794266240849b07fa119256ac44708a22b5284bc44708a229b22fcc5cb0bf1) (ReplayFast.packedGroup 6 0x209601e8824973f0334149913a904b05f404c423d9922491462f41118b1e3272058c1ad018602ec30985bf0b66184489481cb038620945cf80b102220c248f18c71184646dc9438c6123ce096412d8033006e05d41eb817918de023411e833724f2318c93992530e922dcc32b8098847b46dc8f181d524521a649258749174a195c8f0809916e504460e180c30c3618449238111222a08f41f683f507e2446c8e5858f107214c46628c33197a16548d683dd07b20d1c1448c93195e0cdc12f83b913c144560458087011a2dd4376c3dd190d08f692381c3035a01a411e8c27019a445437680b8a22b491c15182951922165463d46ed8dda044211ed115038601e406691ab018e08f46145115853604440d6806901721bb60588b9f035a01a432f87590cea49ea11ec15b23f2070c0668b6f07ba49fc61a4111a48e02c45cf81c3039606b406180bb00d2184c61c8c8b019a022c14d81110172196c32f87690eb2194434986752346044c19a833701a6000c06a8c9902ea2eec163817923c2096c04c8b8a8223491c0e58c8b011602ec3098611251e333486e83d7198200d41ae83f302ea32d466f817900860eb41ee8b8b0b2a48fc12f8c9881632e7c41281c3039606b406180bf017601a4309861105c602c46388c39248e0334645808b0536445462c804103ca455403d86450ed21bb4316928f199a43741eb8cc1006e0d341ae823d003232d42828111075a0e72947c0c30c220fac1f78cc119be4a36298858ea513158466640b1904a070c0d680c3017601a430986110162478c6118c47236e4a1c63091e704b2096c019803702ea0f5c0bc8c6f011a4a243b5865301322dcc9298c63066e4a2e14a9126a513197434a80b9065a0752943c825236e311c8f181ad00d2022c14d9152a4e3165463151b7807a00fc5b991e11749445e03491e4988f184c30891b68163030c05d86130c22491c62380b107da0fd41f8911b2396163c2988839197a33141eb91ad07b2165401a803d195e324c0ba83b904be05e491f4c47988e010488b86ed0ed2191492381c300d249c461380cd00f54a161518c90a4e3445c37887590cbe056c8fc81c3035a01a403c808b053602e406691ab185249c493fc56124fd311e88b86f10eb2197c17181c3035a01a488a8c471842022c14d80cd01714a0e19b82bc988f491c88a8c46a22f445c938d24705c6070c0d680c3017e02ec03486130c2208d4019803702ea0f5c0bc8c35190e0334045829b0172196c3b48693065e075288bd24705c62e7c0ad91f9038606b404691170ac2309c151911522aa311a88ac0c3017e445288bc2e3173e030c05f806924e24a0c2829181222e14c488a8c50a22f0b8c06180bf222d4a0e06180bf0c2208f42c781eb18bd49c60469247173e070c0d680c30c224a0c2c7808d248e01a428291810a6230cc9388c84a50730fc64892718536455290ac3ad07352e7e89481cb17d649944128bcd248e2f4414d81c3179203340d68069011602e432f87590de2196c3b48645173e4852934c505046d2e7e06180690c22163c29888390a0a2f845f783b322b920e606186110a42163a412c1c3039644a40d680c300d220e45cf8bc917d6033414f9265104a49a405c865f0eb21a8c8c2c0c3017618448958227230a2f42412d129173e0a7c0e18bc9019a20e42df85b3043e0c24034861b068e2f5419b882524e12e7e0e18079173e4a0c06691ab18514a0e41c81ad24fb0a7c89d5171818602ec308912b044e4614613513b80d2452c39286a7044e004c002913a973f20e40e581ad018602ec0348611053e2e7c93e914b0e4a1a9c8958227230a322a8a5c0690c9a19e48b84b9f853e20e40e181ad018601a406680c716de47849298b9f184e03548a5912aa4fb0a7c41c81ad018601a4308927d0e92198435282270456003c28280b90b1e4a061fa911aa4fb20e4939927ca2c34584115527f8b2a30fa93ec839225216fc2d9821f0612184c4aa527b894a046293cc6130656294293bc59719b949d661a90dd186549ce33b81ad00d2126c08c52638c5232428d1c1ad017601a4309811303aa034c931483985d6070c89480690c362f24066829f23460d1c930833724e20cc441c5271a252070c5e4833703962fac93281ad24df02e4936c65b0ed21aec15e526b8b2a2fca8d1d12923462d9c01e81cb17d6499414f81c3179203340d68069018649a405c865b0ed21a4c32880bb0c2649ac0ba817903aa026419a825b058d49ae89481c31792038c5cb81830135468e89481cb17d6499414f81c3179203340d68069018649a405c865b0ed219148f091a3172d49a6045808717a2499e9298b66a4cb184c30883ed07e22f9486e8be0a4c705e40ba526185d62f5292fd1650d0149768f78aa28d67198c12187250d65496e92d8c1ca48b07b4922525b8632324292cc3d71929495e10a821924ab07b414446f78db61bda929c08f0c2209d412a46858e4a1a128c9d1930171494602d8279249f07b4109524d8cba02e28f1c0cd018e308c8f18b72a497035c06a8bfd22522f32924c31918f5491e049921aa48b1844049827104ad490e0bc81d4a38347040ea5241858a0a228eac05f23a948fe03480c7013201f491ed1bf0ca948ee06c8112a4730c64121523789020ff424d8466a40b01d49025235814a0a2a919c08b0485)) (q (ReplayFast.packedGroup 6 0xa5493343a3a48e323c1489266843b02c40d680690b0208740e2921524962ff46118c71188e022406680b90cb61da435d83a32506318a1d1c5950745492e0618611074608740e28581017601a49258c39019a165464c8337253e07840f382591915492e90a80c30c220e8c2c78505043a071405881ad017601a4309924b17ee03348ba926504b200dc0f083d7225e02346075265a2b630040f3912ea2eb184c30883ed07e245d2925d215018618441d1858f0a0a08740e281ad00d2184c044924b24ca49ac89783ed07e249d2935c0cf0b2a30a2932c0c3017618440f081e72539492e0449215018618441d1858f0a0a06b405d80690c2616ec2d980cd2496150429d838d21ba49940f0800503ce09648e583ed22a54996897822907da1a7c3b485950d764a0c64a524b819a022490a83a3035a01a42ca92652496499e05c833724d9499606186110b1e02ec1f683f124ca0cdc94f81e103ce09648e552659936147c649524b874616542c88c9aa42b0a7c1d1829524e10e8e1d1882585460a7c63c43a3904a08740e28581016206b406180bb00d218441d18c79183a30fc66f911b011202e432d87690c8a4854648825903da2e9462f52158162307404481ad00d2446c05c865d0ed61ab433f831903ce090c12d911f02c20594001846119a646548f9c3dd17250e8e41285810162184c308862918e2305c1d18c8b063247cc1f783f322ef45dc66651f38746322c0f380b1182e02240d680bb00d2184c30880b90cba197c3b587590d5a1bc41248561199a43741eb8cc1069a0d7428a91cda42a32d21d1c0b1182e02240d680c3017e02ec03486130c22096401b81e107ae33341f7912f0a0a14541d18cc0a30b118464a46d78c26184436b51718ac22b22412c21d038a160405880c30c26184406680cf018e2fdc61c8c3f18522dbc92983dd184e1b5e61a8659863215842308ac8843b160410e80b1035a030c05d80690c222f145e68beb01121b5c932865917a2096401b882517e60a848b8912f019e031c9338bd4a2e302fc2828515074e2f82412c21d01622f142c08beb0c22030c5e692650dae02240d680690b1e141488a912f05262092897d12f0451196610e858117d649945e686d701622f1404481ad018601a430882990cb22fcc2c7850504521a9c39286630172445606788258b2a2f5232cc21d0b0218a45f54581843a07345e681c7179216fc2d983090b020cdc8f7927917aa49ac36b80b1178a022414f80cd035a01a432c86a70e4a198c32680b9078a0fcc8e68be48cb30a7c19782268b0308740e68bcd0dae02c45e28089053e071c5e480cd0b7e16cc18481ad018601a430986110cb208a428285810b1e2f545f9851517c243745f283ef0172196c32e87690ed61944356882517a20c642b082488b031b5c0588bc501122f2406681ad00d2186c159834723ea4a7c5f9858124dd1b5e06180bb0c2207840f3825917a11966034821d039a02c45e28bcd038e2f2406686d7053e1a7c3b486bb0cb20af49304659839a08740e38bc9019a02c45e28089179a0a7c0d680690d4e1c9433180b90d461d643578659104a2f440f383190492160c9354825816207345e28089038e2f2406680c30176184412a925304b620945b346d781120a7c0d680c30176184c30891850d4e1a7c35187250ed21d6433186bb0dae02e4199831917a2096412a803704b60f5c15b8be517aa0fbc935421d8b7e16cc087911524964a6c175830923e6087494a82eb021e45c406c82eb053e030c05d80690c224a8418c92a70456089c28281e10b1e096493152a7835a1a9c3928679094a046a93ec2eb24f94a66309861107de0fcc93a51718162073c6538c99068249fc94c8a48843b4454925929b05d6043c2df85b3061247cc14f8069019e4a8c10e929522e2337a94ac2eb252a47ca8b8c089053e45c46458319129945c60d680c30176184c308825904aa00dc12d83d7224e0fbc666421d80d20a7c17580cf254647cc04480b1035a030c05d9171254218a4308821d24b64a9612d8254a547030c308858f0a0a436c11551f3853e02c406180bb252247cc34f87690d7618a460e85951806033c15e52a18c264a2e9458a50a4df0a8403480cf24dd4a7e14980c30c22163c282822921b7436c15e529d84b2309a3a9c7710ea6169a8b8c069035a45c294dd24b021e16fc2d982eb06124a5a94cc089053e030c05d80690c220c640ae8c8b04b2095492981e104b62e2c11380c7007a0264911d2230d4d4a5e195894ca52b0bac14f81ad00d2071c8b8d23b0cee1d243529170a527096c1215291982e071c5fb528b8952293a925d115021e02c406180bb0c2616fc2d9861117fa308c0e3830918e2492c93c846118de43741eb8c6d006e10cc12c8c6106324a1e1978a4ea4f30cbc93c524ba22a308c0e38c71188e030c08785bf0b660c240588bfd011206b405d80690c2618449258c6104b2095401b825b07ae31bc230927f058a318c067928aa4ff184c530927b86622a72925d1151846071c63880b117fa184c18c924b153a49ce2548a9aa4974454611829b038e31c462381d92496318c1a08c66a49702c45fe8089035a02ec03480cf224e466e12d825f04ba2dcc8cd8c42974b01a45d25229858a0d1a8f1c3190665468e8df86bea22b02c40e8810f2432073a5d2c04100f5) (ReplayFast.packedGroup 6 0xccc08880b1043a491c8ad81ad018601a43098611048e071c619924b177602e432e876b0cfe1ab43808839187a43746288bb324e318a4666526f97d611845f24c5199be118488c4c3d999218a46604c338536491c642863719052fbe3ac8634848f48641234bb3878e2fba5c1c179186605ec0be8bb31706487488e8c3d18a1091e10e811106662eec923924b0162456c0d680690c26184418c829b0172091c32e876b0cfe1ab441c8161002609249378cc119be4374944526f866649ba5ddc6130c2216549408cc1251e475a123c179043a491c199924b05360c64058915b035a01a43098611017219743b586ad107249bc6608cdf187243740bd817d199a2eec5c58561223a096c123526f88c218a488cc6130c224462925d1cb08c2322a8e6d24b192130f60f2929297bb01a408a4333843a491c41c8333239a3242199c83917ba49b4058821d248e456c61e81ad00d2320c05c865d0ed61ab418c926f0486096c199526f907208741c68111018602fc0f085bb0b6649bc11b433390722f74936831901620874923915b187a06b40348c83017219843a486d9071a044406180bf0b7616cc199926f8b2e14d2199c23b058e0b8c19a8332a4db087492380b124d347e48ee8c1ca4cb15841e65259862e42ba8e6c21d248e18a490c8c8a99a30c940ea4c8385364a125eecc3d107202c410e924722b606b406180bf017601a4309861107860f5c1ec83dd17ba324464182a319a202e25eec037187a20e4058821d248e456c0d680c3017e01a414d80b917ba33443148cba99a3197c3ac86f1069a00dc03483ad24d20e6a5eec0b1043a491c8ad8c3d035a01a414d80b90cbe1d6437880c3017e2f740e3926923992f76058821d248e456c61e81ad00d20a6c05c865b0ed219145ee911b185d2f7614d8c3d01620874923915b00d22f740e68c17196a49645c54bdd853630f4058821d248e456c0348cd117ba2d9c5e2925980864652668c0b1043a491c8ad8c3d035a01a414d80b90cbe1d6433a865b0ed2191406180bf19a24856605911b80860eb403e4cd1a47632be1718234987b20e41f983f12432337a41cc59502210bb61eb8c868223087492382ed18f602c460180c30c36186418c811122f6327441c86371936324c1d983f107d6326464a81c707ba30a40d38b7702fa23a2088c21d248e0bb463d829b0162300c8ad81ad018601a43098611017219743b5867f0d5a1c040888c9321ba32541e38637193a2fbe2b083ca8c6f184494643c785360c6400a801702ce0f1c124411181620874923915b05da31ec14d81ad00d202e432f87590de202ec30986110c6e326c1d9811107360d341a992588223030c30885050a0e044231bc2ed043a20e464e8629243232621d1c62919310bb6058821d248e456c0d680c3017601a4309861107460bb42c788390a0a14c414a8c3d038a071c31b80b90cbe1d643788caf198a33745f79181086633441cf834d07ad33161d98580995f02c410e924722b60a540d68069017219743b5867f181a33046428be1063203640b3912508c2097c8d68cbc8c6f087492380b10c3618dc6068cc1190a33141f68319197a46b41ee83d904be0a2465783b913a518de10e92470162186c1f883eb2522322c66e8ccd06320ecc1ee8b8b051218da61ec2950c22030c176821d1072163c2988505074602c4923915b035a186c5fb8c27187a30cc18c83b30b020fac61a83dd05122dbc31bc25f13a51606034863685db08749238295074602c48ad81ad017601a4309861105da307461f925b038a071c5f98cdf01b2446c05c865d0cbe1dac3ac867f0de2059c2308cd321ba0f5c664834d06ba10cc1cc83ad19750bb603480b1043a0e8c923829522b606b42c092650ac20bb405c865f0eb21bc417680bb00d2184c30886290afe47340e38c3521ba0f5c619834d06ba0e6c1d68c2ea39b02ec03486130c22333486e83d719820d341ae91cc85db184c308929907ea4852173c2ed05ce42ba2c0d1f90b02499661381c7249718a464545818632160290ac3f3038e45da8ebd0dd19991606308896a874702c410e924722b606b406180bf00d2186c2c083a30b320a548eb825b050a0a240f583dd046e149431f8337224d18fe31f8cc907d6334a8ebd1d700d20104324807aa3af087490c80c3017e485462c4b8f8cb602e21d1d24b23ae097c10e8839018618442c785310162491c8ad81ad00d249b49328cc507462e3c1f583dd19a149b68eb82910c9319243ac86bf250549960348083222e0ecc65783e31705475e10e80c30c22163c29888390b02491c03c8c8b039a0a545e892832346475a925c21d018618442c785310162491c8ad81ad00d2186c925828907ba49946428c8707d60a548925265843a186c923924b05120f7406186110b1e14c4058915b035a01a41489265066e303460783eb224d4996148821d1072186c923924b05120f7406186110b1e14c40e880b122b606b40348613068e0cdc18c912705762a7455186bf0d7a0f143ac876b19a232f432486ad0766090c002807ea497074430d8347066e249245cc337063227422c0c1d1043a491c05880c30c361864308858107ea0fb41f891752236472c2c788390a6232f466283dd07b246b40d38289195e05f412f83b9117148560f582370a9a08522c0c0b1043a491c8ad81ad00d2))) (q (q (ReplayFast.packedGroup 6 0x184c866521b85d648662b08a56a3e701d491851ed8c2642f461451858c2642f4613850f16dd4576648850f172532d62dd85b30c2232d25d9c67f0d5a1c045d94637855e18da89dc337154532ee0348505225d02ae0dc808901552ece0dc8089176532d6154858f0b2614ea012c2ed004908f632d87690c8a2e9411e4c3385d644ea5ddc295053e318a42bc2ad18650bb630980b1096502ae06c82eb2369009601282ed0156215c172cbbb011206e41724bbb818e2eea172ccdf053a184430990dd19820fcc03480b90cb61da432882e519320f7465d8b8a85cb184430990dd05ca337c66083f3053a01a405c865b0ed2191432f87590de2461466f8cc107e601a4638851522b9215e01282ed19be184430980ab21ba33041f980950112322c90d8c710542145465a81b910ad32d61768c8b0156033c8f682a51931215e17286110c2643742c08cc085cb184430990dd19820eb41ec8cb4815700941768cdf011202c43088ccd05ca033c0638c991716023c2878c8b0ac20c6442b923101552b3e2838ace8157033c64c80c71716143c64580ab19be31c40f382490d5e1d6435191f30a1249da8f9c0ab00d2460a62ccc7119be16ec2d98611198214fc289c515159d143e152925285cb0bb4666802505da337c1f7808900d206e415180b90cba1dac33f86ad0e020b949238bb319150b9601282ed19be0fbc04481b900d20a8c05c865d0ed61ab463882e51916158418c81e704910b961768c71004a337c1f78089037201a415180b908ba118c8f98c9901260a8c05c865f0eb21a8c5908611224a096c12b81e103da44bc1138c590a26143c1728269215d47ce049865b0ed2194417680890c220a9492982551716096c8f2518581620a9c5c14cbb84be4792176d185004a0bb404a86130c220f5c1ae834d051e437494081bb011201a465d80b9018e18a48f94cbb8c5232ea90bc5070b2e31d265dc65f0eb21bc49408069199232ec1d684a907310bb68c286110c26025405882eca23701a4664911b197547b604a80b10c22031c61086eca3cb00f404e51ad861204c41805185804a118466ec62919a5009604480b100d2184c3088025093e337404a90dd048e0f5c6608c8b06ba32d402183ad07ba2e2c0638b83051e0aa41578c9918e2097c0f3824300fe457e8df86ae99bb127c012808900d233348af828f05520abc1568c9918e2322c06781e7037246146608cdd078a47b266ec069017244bc32d85050ed243043228591196a479466e518587d644bc285859119b9457e24f8ccd004a022405885950b2232646198cdd191646148af80730f8203128c2c291019e18442c7850500d24564660863718e2079c8c1912f0d460f143ac86af0491456606783eb1989436e86d912aa22b033c0638b769927033c1f8850b1989044608880b89707184c3088b82986718440498c2184b200a436b4b85970a0a2445cc25f11711b5e04980c482bf000c03e402582be009406086d6804b184418c86d7191600a4012825897070254176c3d7005603120afc4610c26184418c815f0052009401580c104b20bb236bc0b106320ccc645415f81620c640af924b0667024c15680c4848f024c30882ad04b200dc30983d682bf0c64230815d02be02240588069071a0fc410e8c870dda0254063803d018a026c1479192843b16ec2d986110126486c156858f0b2214ea088c65f237e01fa058c0b10222033c063821d18062dac1ee859524d9087608880c7019e087406186130c22091c0e38333235a1b5c41c8b831842333466f831922e1308636b86131842129455f4c2186322e0e061821d0222033c1998839048e071c557d247239920e631b859519251b5e08880c7066646b412381c7019e1b5c62892710666091c0e3821d0222033c06386d718a2491c925831908c2158408881c7018e2e2c0678c990c222abc1f18597196a0ee466e4333848e071c0e28111018e087492386130c2220e419991cd06322b2455f8c2f0ac230845c14c2f99be10cc5f943339072091c0e38111018e033c6108b8308c20ccc64c4c21a3e618a45ddc3dd17152e0e9388cd2866708749238111018e091c0e386ed063207145c180d9107202ac058915b01860d4c2308cdf171615841998c59243a07649104b83a4de0f745b346ed99162dd423086ec9073091c0e381c50222033c10e92470c26445441c8595249232642198abe907304440678247038e031c36bc59516ee32641ee9184848f044406680c716de0f7461a824706a20f8c6174247822203340638b6f07ba30d410e9247184e091c61f8561019e30a405580b122b61b5c18c8c39039a2f2406c8333184207ac13f9158866701a402081e5242e0922123c111019a49aa088c21d0162030c30986110666044460690dd0c6e49b2088c333022202c410e924722b606b40618069048e20e40e281c718662eec05c865d0ed619fc3568701250a18dc3088613250a43748e6928924322e0a944d21917e54a165f08c852433036418c816697072f941e392649073486410e883901860ccc61948399072087408883331776091c058924722b606b403480b90cba1dac356867f22b606b45c1816502c6005418c865d0ed61c041e491ca970706b48e6911f0c26184418c8b831592437493ac6292511447e61f911f0632096c0b380130485199633280b8848f) (ReplayFast.packedGroup 6 0x303401a817698bf30f42ca88250162184c62f888d09660a940098025223645c433fc6290cfd45c63098091016205dc0699129002647e4034808d07de15846308bd105d6044c33b87490cc202e406680c7184e451c5ba511b802600943098091016205dc069912900d2324466f917101164a0433b87490cc2446c05c4c5f802602c4606917b00ee1b5a61ec0b10c2612cc2ca80130162184c3088c5f012a0f5c01a910d1879317e2ca838d104a004c8fc80b10c7e317c44682a5239a022c93a8613012202c40bb80d32252004c0128bf3185e31e417591b522370334063911a911b184c446517b802649a25c1c01323f202c460e8b8323b945de175863aa2e301a45f9915718f145860de8bf317ca45762b08bd0a2af0bac089511b987e451c5c950db992214546304c5f802630f660e8bc18c52305a557c29f18c12236048870182ee0e8e01380c482cb18cc3224025837a07045f59129182d004e30980250e02004a06fc1310611004e00980cf02ca033406f91ed0745037e00980c702ca03348c28aaf0026031c91880cd230a05948ae80b1004a223461e807701bd223630985bb0b660e3428a853f111a037a0b2c013019e009405886130b2a1c040b2484d866e2a72380c31912c9004e0098319004a184c4b2421d84be276206ed27924fd004e00980dd004a087494082e5078e0fcc1f782ed0cfd1ab619b927e8cff184c3089176878f186c3098cdf217a0d1c61f833712e90b968bd8c9c843b004c058885705ca472c1f6821c85cb0fc410ec2ed1915059642b8c7a82bf01a486d401382be009404480b100d206e410e9247052a02e432e876b0cfe1ab41e3911b05ca0a540dc80890c260c64426816702ca004c06b81790486096c12f825d178218a48ab42e5a2360f1c0dc808900d2057c10e9247052a02e432e876b0e021ab433f80250162184c18c884d02ce059400980d702f2090c12d825f04ba2f0431482e497832f045c98c5f00be029a88dc21d078e02c49238c8f8c2612cc8e643c7837202240af821d052a0f1c1578075004a02c48eb43c7855e491c308858f0c6e14142908c85198a323a10ec1b9011201a41e388250172196c32e87690ed6191433f821d03720224012831902ce326e001883980d201ea10ec3c7193620e40dc808900d20f1c41280b90cb61da435d815f004a458410e911b018214148b886130c2215fc564832b057945c61d28cc8a2c320e41e3802519220bb4925511b812602e432d87690d76184411e912f05c6078493c921f04ad0876049815f0c22087241cc1b9011201a41e38825017219743b586ad0cfe196c3b4864502be0e3441c83190b6616ec29f80250112184c3088ac9109a059c0b28ac70026035c0bc857f04862f0488d825b04be01840538b9290730f1c41c8c9b98f20bb43148c70907300941e385b30b760e3429f81b9011201a441280b90cbe1d64351865b0ed21aec0af86111072024c89282bd04b649e412b82e303c2089a41cc38d0c2632448e3851506622b1a10ec259043a09521e3c1b9078e20e2591c0690172197c3ac86a30cb61da435d91ea907306e40af8025011201a42df85b3052a02e432d87690d76458415e928324f246b461343c78536057c012808900d2184c05c865d0ed619fc35683c7063221340b38165002605e48cd8242878f197c3ac86a30cb61da435d806922560b8c93c82bc843b078412d917082bf03740af82ed0745057e06e81b9043a491c157883918f6057c2c883b31935087606e81b9004a02240588069177602e432e876b0cfe1ab4380821d22f2215c1e38c7a843b03740dc802501120e3410e8c7b2492057c0b383b101ae0364591526586320bac52851798c2618448bc5263a2fe32628b8c08900d202e432f87590d460094893822705c649e28b0c0b110ad0e8e1d18c9c82bf022403480dd053602e432e876b0cfe196c3b48645047e0094924815e975732642198bd496472f5464b812d1755037605882b301ba491c1538b2322e220e49409160a2e30a9c1c68b830b2a18fa591c1b916460374153924700ea0acc01280b1107245c493191d78c26475a925c62919812c8e044806901ba491c1538595190602e403a80250162184c59191d7863221340624b238cba1dac38080dd054e491c012808901622e0c5918c86a2e3491c8b0c0250162455e30984b31983184c3088cc11916337c86e831922e23332172c4b3004a022466f8c8b05ca333488fc35324c94466219811496470d4c1e44511a2fe333211ed16101710376058861301ba12cc30986110b2a4a0466f83f307de475c61e40dd85da03720c0c2c504a903762ca924b037202240348595104a02e401286130c2203741c690dd030208f418c9275159108f603b80b101bd06060dc808900d202e432e876b0e021ab433f8025047a0f1c88c40dd904a009405886130b7616cc29f8c3d01ba14544468ac70632037e31486d71915037632e876b0d5a19fc0dc80250112184c3088cdf164608f418c81e7159205940b38243158e189c88f80d701be037412d85790a2242bc5e0818122ae2e4a1e3c3c7079149b6377926b8ed61c020afc15f02cd1b5e15286d6a4a701a405c865b0ed2191403f8005225d492e638862918f148c6630850f16e5458e05c91630229487605c865b0cbe1da43ac86450de201f40038398a19b)) (q (ReplayFast.packedGroup 6 0x2992605c1cd24e1144e175851306322f42336c6110cda2fbe18c92188cff004c59e83190cfd2a560148a8380420212176c2ed0c22024c1528c208c4b16cc2dd853f0c26189463c8c6d18e231d42308507151918963098625151a2a0c8d78c2f19911896308846108c6117466f8b21235e2a5452a855f0ab20c5e18b8625215d2f560098b5d170718a45ab485597de19521ebd19301390bb617681b922f90bb6176859524d20f5c309885517052f1639286790235215618c85bf0b660c24309861110aa2f145648bab0ac20bac63c4bc590aa184c2598ba897832ea466080dd0c520d046554ba988c249bc1758c7090ab0c64309861114a2295c230856122411c0646a832f11cd144e30882eb17c22fcc5d585128cff004c3088b3b165a486c5ae466d99222c7c30985bb0b661844642853f21b629545468a950c4f0c5c231845d0c4a157c2ac90ae88b7189c18a845a878f16fc2d983090026184c59d8b2d21864992176c3d70b2a49a4336812f07ae165493487010cda0bb48bf838d24d2456c5d4867f063245fc309861107de158442a8ac908c22ecc61c876b0cba02e406483c717152ea618c917f071a184c61f8c5102520f1c4768b9782fa2e4a380c6130e022e0e6698629172d1c0630984b306321c042b0862918b11c062d985bb0a7e332466f84610b2e1c02557c13519451c0630983190c522b1c63c850b19c519b600986130c222d3c5ae83190ac22b248bf90c288bf04d465343d78b2a323a1e3c05100e60212176c29b155d0b96651824788c2329a058c7490cd901fe03480b900d2197c3ac8675195e044a009cb83002602c430982e500fe491c61e82ed222a184430990dd012a004c05891850c22184c04a80b1078e091c00980b100d2184c6018bc522b6307406783f30172197c3ac86f1219a0d341ae8c0b075a0e64219920c878f004c03491291806456c60e80cf07e602e432d87690c8a43341ae921485db01d4157916880ff184c00980b1222a2e0c5dd86110c260b9486e83c3002601fc8bc8c0d18da033c8948c1a80ff2e0c17286110c260254058807f048f05dc01a83d680ff2eec03f83c3002601a460e8c0317fa46741f980cf219a0d7460583ad24a618bc007822880ff184430990dd002602c40348247219a00d41ae910d1816300c6068bfd1802010c1d680cf00fe19143b4869f2306142c62f42e5802647e422f82e5248e45ec894916108be0b94923917b0c2602440588177006a1c0417683c719792e5e2598ccc878f01d41d042ed88be0b94923917b0c260244058817701c600d45c18ba919061c04034808d05da02e41f683ef22410bb600991f9248e01d4176856107423212176c65b0ed21914034914485cb004c0588613222a2e0c22f8701104a2e5c5d491292366117c4128b830e022e5c00991f905da2f0417283ed07de0f141e34bc1a3ce02343098091016205dc0698ba9225201a405c865f0eb219d45ea808d17812f560348bd522ae318a176d17105da446a5cbc013016230748bd8c03181e303404683ef22fa033c03480b90cb61da432286bb019e024c3088b970066095c623c25b05712e5e03b8093002601a45d2807b17f600ec02181ed00720d6c605470188be2e0c00991f90e02491c8bd91291752458430980b1190612bc5cb4beb866e07525cbd17b0c260244058817701a644a41c6863f002647e40348b97011a02e432f87590cea2eac5f58561185e04525f5c0692232322a5d5d15d17e52e5e0348c8717ca3334045843322c5220e64a8c7b0ac23272380d19b0c2602c4259845f104a2e0c380809122522ea430980b102ee034c1c6863f00d2220c05c865f0eb219d48ac845f1706209438091291106184c04880b102ee034c5d4838d0c7e2e5c5d591e71783096c5e048838b660e342dd853f011a334c5f28ccd234210cc4414bc180d244925d5cc9524c22f545d5808d23692e5e3808ba9071a18fc0348b97239a446c04581e7234244ba380c013183a004c1768bc088bf004c058870108be01d41578637181a2c8e04880c488bf466c058861309662e0c22f809101622ea43098177004e472c1568bbb00d22c8c63091b718e2022c623915296472e0c380845f012244a40588ba90c2605dc01391cb055a00d45dd8b2318360e9c8d681e7011601a42828cbb23060fb43538beb0e4a0bac8a551cb8162031260dcc3317c12c8e6198bd088bf2eec00980b10c26303c5fe84b3002602c442b8c01011a300c0678025182e45d4591445b88be116c85747018162184c60d809102ee009c38091c7855e0312380cc1b2252466c5c18ba917761c041568b97236731bc8d6cc3317c9466e00980b122fb184c88ac4b300492ea605880cd019e45f488a4b9786a60fac0468bbb0c260244058817701a644a403480b90cb6197432f87690ed61d6432286310cea1a8c5d48b9722b32f348d98114972f184c04880b102ee038c069912900d2079c00c803f172e0bac8954ba98c260244058817701c62ea48dc8c608e03184c04880b10e01306e5c180130c2618446018c0f052a02348cd82af0b1e14142908c1b22b206cc01290bd17ed466e5c18013180602c430984b300262ff40468295004a305c6498c5f8b22306a61ec29b052a31ea5c1c595016230f492382a7111a2e0a61ec0130162184c3088c3d18be025486e918587ae) (q (ReplayFast.packedGroup 6 0xbb419b80d123ea0f1431f855f0ab2189c58e8bcd05ce0c5a31fcc790c4f01b4893431781ba1174231831723e902ae2df85b30612186c1a38bbb0c22189c0558c23184e30fc5e482eb17dd02ae06e845d08c606e4044833701a247d41e28bab00d602e433087490db218fc2b0855f0ab22c7c63082eb015629242f292588c7f06e463c8c9105d6478a313c6111106492492e445f8c3604a41a3801308be2abc59f4511843a189c66e85108c4f04a431f917f08bd0c5e2af8559062e292222fc129043a117c8a78bd488bf186c1a38619034e2f5422f8c3f0c5230e222fc6130c220cdc331845f16422e2c0be88fd11ce189c48146638c26337c5c9846102fa23f231fc61b068e004c59f845f24c51896049861b0c221c0c12a445f8b7e16cc5464247802618445ae8b3d166a158418c913a843b087412343c796de2d3a10ec61b0252184410e8093055a095412c81ed051a0f1c0f080291776163c282914d038e07140098b3b16ae2cb4036822901b20bac95342478c22091c10e43c78252184410e8093055a09640f080290042215c176808500262cec59a91ab00da0cdc94f42ed805200840098085167d091e04982ad184108760dc81290b7e16cc30882ed0186163c282821d18de321c1e381c5038e0c245f2824719990f1e0098b4f017e186c1a38243986a4534336421d8c220bb4061858f0b7e16cc12181c5038e0c2410e845f06320f1c0a490ef03b603742308ba919ae29642238a4e88bf02fc009914d167908760948b67043a18fa121c2ed017e04a430d85bf0b660d1c22f81cd0612090c3128319229a004c59d8b3f166a2cb419b82eb149118960e6884c8487186c09483470b7e16cc17686110186163c22f81cd061203742828bbb0372022430c8289034e213418c86250486308c45c8b72848701b48c181e700da1a9c35187250eb2198c357824904860f1412f91d3017118962df85b30612318c61492610c4a2dda426cbbb18f631846138bd100da0cdc06882eb254519fe30d828900262cf44268b3e88bf186c09483470cfe117c638846110a90bb6094801305da2d3c5678b6f828e328a567cc870632325430d8613068e30d419b84b30c262a749398ccc8cdb321c64a861b17090bb60948acf16de19b41768613217a11843f8c147194d1ace30d8147068519b630990bd0252004c1e390c30262060210ec31902522eec0dc80890c36184c3088289043a19b412f80cb13b21fc44ee8461078a31c405c81e70d650876009861321860874593463f8c2642f40098b3f0c7e32625b7c613217a2d9e64584610302004c8d34acf8252186c3098347159e31846318c2306320cdc54e846123612b3e30984b308bd21360098b3511722c9a376c6610171117e036861b02520d1c5dd81b90112184433f884d0dda0c64557885508c230e419b80d115460f1405c86610e921b648f1845f1751215630d83470b7e16cc42a4aaf8b7e16cc64c8a8d88c221560c0885501b91bb604b861b068e16fc2d98c7b184e1bb4356818110ab04d4184484d8c36186414481a7109a0c6442a8a8d08c230e445c8b8a951b184c54e89d9066e097c5b748558c2630a45bb8c9902fa1184476484d8c2631ec5ba8c27191605f419b846111f919fe0098613167a2cfc59a90c306322132336cb8b0c7f1184176c1470303186c2df85b306020d0c06e41298c220bb405d80c3035a04a46078bfd011a01b414f859524d23074922850f04aa0fbc5fd8b6b04b6011c1eb80c90c524a42094c2ed018602ec00985bf0b6618442ca8129169e31bc0c0830917ca0bac31f8c87152a096231fccd30b7616cc308831914ae15fc52a85970a6d06060948013155e2d3a094c595104a0bb406180bb0c2206040e38129248a143c12c8a950112004c59d8b5d166a2ce4593806d07de011c289c0c9232904a61768181038e16fc2d981290612165405f867f229a16fc2d983090cfe186c30c8611034e144c18c863f0ac247bc4798aa324122e6a31fcc79187e2e4c5f982eb0c4b05f446a45138c2618446488b1f18c22dd45e88c2705d605f446f88d50c4e23920c0c5bf0b6604a4184859503020e3417680c3017618440e7851304b22a545ea4513a39a0c645e08512825316540c0838d05da030c05d8611038a07345ea81290c7e008402882590c4918fe05f80848c4b184c8e683190c4a330431488ed172e30fa312c61108c2314461c8b8b0ac205f447945138c26184452b8a510ac23142123c2eb01b20a7c03686130632079c528822d09522f1435341818b660bb465a85bb0a7e030c05d85bf0c2206041768cb5104a16cc2dd853f0c7e461c04481ad018602ec30d86190b7e184412383090c4a071c6058513047e4914287825504b2069c12d81e10cda2a346368bcd184648c4621835301b205f402380c90032215404c4a8d85d62f845e48b670a2a0324897466d8cda2a3490b8c6c951b19b42cb91ae8cdb184c52a8a8d02ba238a289c5b30b7614fc308866d0b2e144c6368c6118ea0c642b08ace981716cc2dd853f0c3618643098c7917e633242cb82eb19c6142c52a8a8d24b6057428781a711c518962df85b3048e0c241768cb5039e165c3128ba903b60372123c5b305da32d430d85bf038a07345ea813506020d1412380dc830331bc66991a118160c245f282eb14aa0c641958c870302) (ReplayFast.packedGroup 6 0x1d411a45718c2215c211cc075047108de03a8236847701d411d425981260962128c09304a1094e049825284ab024c12a465d812642aa12bc09304ad181e2e98606884b175c21244778c2611da2bac6110ae911e6309847888f7184c23d44758c2611d2092c0730249029e04780a68a07175428145018baa1402215c5d70855109e2eb84268847175c21144298bae10a22b9c6110ae515be308856e8c13174c304460b8ba6182a32dc091214105c6048817082df02440b74175812205d223ec61308f90e9603b83a48ca70f0c012445f8126117a31fc013237518de2f790ee8c4f0d8c86745ab80ea426a2c1c01316b9158e0098b568abf004c5aa455d80262d3a288c0131695143e0098b4689fb004c59f44cb80262cea231c0131671116e0098b2c8803004c59443c580262c9a1d3c013165d0c6e0098b5a84c303440d781e701120a4c03680d702f600fc8dc86450c8e1da43b5862d0cfa1a7c355866900320e840b191832256091407d84cb08020c6c2f58261090e42ba03dd1c100f50e8604480d702f6058218bc4db00710b963a786b6850b033c8dc41a3863e0a120d0c1a30c42068215dc295048703440bb4181837201b4175923a82ef0cdc15d412980ee0e9a06fc1c709610376358868281731a1435340ab8db61c1a042c7690cf900961728ca3015644a417280850386056c2df85b3060647e401292470c2602440bb8027006608d415783a0804b02ac0ad85bf0b6644a4172830323f2037c30d834301ba0f1404282430c2602440e1817701a6451c04685ab025206045dd90bd029200943058bd9022619dc3a4866101720c5c0658b7a862f326464b842f212e2a22172c0df0156004c0428147169e090e04681c3227e06340bc91472252004c3098b3f165a470c5938b29052a01ac0de804504860264329876b0cba02e41f690bd16ad090e009825b04be479c59e408585ca01d4055831700262d3c1218084862f0b9405580df0c360d1c9238c3d062e02348948013167e46ac5968b3500d606f419b845b1652035423181cb16ae0fb405c865f0eb219d4089811505c6126c06e4463802644a4596806b011a184c89f817903aa1a643a4866101720fb42598b5688b7004c59e8b3f1632186c30991e101c62c9c144910d04be47dc4f381cb13a215742b1845b16ad0b96055801308c60b945a744638156037c89485bf0b660c2430d834705ca03740ad91f9078a02345dd912902520244009861316762cfc8d58b2d166a0bac0de83370172196c32f87690eb21a4c33a83c71652038c9218174878f035408940df81be0a9c05583c7038622321e3c0df078e02ac18bc243062d0f1e06f82a700ea02ac009859516ba2e0c04881cb0189037e05580910c26037c0e1817700660f1c22fc61124550f1e05580df0c2602440e18177003e056c8fc83c7217e11720c0c18117b111760098b42878f051c0098b4f167a15842ca8b5c874331fc2b08caa81bf02ac06f82e5a17e090e02980910c361864309920a83030bac633412980d601b45e640df82b647e40098b3b169e2cd4036829f011a06cc2ca8b5d07de158459e91e7248a143c12d8b39164e032402383d6815702ac92380df181e49a431b8c0d07d60d4c0c08129248e456c5fb81b30c6e30340378c010536300c06880b90cbe1d6433a86f1066e186c1a382af00262cbc03a85bf0b660b940f58243046a08dc1818505026e0e6c1cf844518250b9660192471802186c5fd828504ba2492121c637181a01bc1578013165e01d40f58235028204d417191d08303037c05592470b2a49a206fc1810486037c0a3812f0b7e16cc18180dd23b20b9206fc1810486037c359424384860c640c0861312ca004c8644243815606040099247167a051c63f41818c36037c1a380ab248e01d4009818104862d3a18bc07501090bb60f58218848f047c07941818156037c30d8347030201d4042861900a2015c1f44181a48e004c59e8b3f166a19fc18c8247066e18dc5a5859116b60f8c54b83ab168d037e2ca80ab054e01d400985bb0b66037c5a783170b2e060206fc0ab0b2a037c03a8317054e165c1764317810a008c1d042ed80ea16ec2d981818a6a2a0c11b40dfa48e320c1538075002616ac2dd861116ba2cf41f7856106322ecc3b5874701be2d2c2cb858716b6141411b90c103d62d1c27e8b3909d22b3206fc3ef0026165c2c3850716b502ae06f80ab0253301c0098147165d037e0558bfd00da303c04681291776300c30d834717ee06cc06880df030230741f792668303034419b8bfd00da47e40c083c50d5a0b8c951917e8303023406881b300da0cdc308912704b60604600821d812642b20c0c013165e01c412f914d16d5037e09480ab17fa2eec6018bf701a2303c04681b300da305c8ba92668157184c05590bd0156037c00983c681bf087405581290026037c3f88b5681bf16fc2d984610302037c06e42e780262e0a10ec1290c360d0c10e80ab028e2f52055c21d02522eec0dc80890c3616fc2d98611068e144405d80c3015631bc64a8cd3186a01b419b80d119ba33340e6830917ca47d41758a490632160c64392a5224d02ae28880c30176186c0948347043a16fc2d9861108be073418480ab04aa09641738c23163630fc5e482eb252e0c5a173c25b0b7e16cc18480dd08ba118c5dd81b90112))))) (q (q (q (ReplayFast.packedGroup 6 0xee4886c4e9130943be88b90dfa272044a86dc2a7219109b62e886c50cfa09b417041f983f207ec2e350c983d608da316c06d03c618b2861c341058d42de1f783530a2a0e7a856c08d07da1bf2855c0cb01a233aa852c55704a54286152827103da094284dd0a70bf52d765ae83989da73a742b08ed2a08347fc23340198156006278ac293052e3a523a6c5610e99393623083c89c0b1bc433f4855809a215266fc3b70822337c03e4ce381aa03646dd4cdfa3be03ea66ec6310c8d335e035916299a703540bf8ccd836e058492f81149993018c01c4cc18be6171a65ec351069e4102122c29103ca09741224cbb87e6141c1cd4cb5839203a40924caf8362459c08c4cab890e12dc394872b0e161d7c20c8415075616742fc4ca7892e02940d5450d8a1a10da651c3f9087e105264ec6f10f0932662f885530c11325e071816e992b129425b4c1b8e3a306a649c403084532461568660991f0d8c0944c8b8d220622643c6130c4532162e990b6990716ec3114c7f85961b2c16d4c7b8db219fa63cc49f090212e263ac48d08061092638c577178931be2e5867c98db100c2144c638c22188a630c40318bf0e0c2144c5988a217f2628c4a5088e12e2621c6770d6615a261fc75d181530f62608c398706140261ac49908ed30be2218c0f082930a6267856e984f123c1e9847498471a3c33f4c218e1630762528c1b8e5212da60bc4d30071304e24f8468981f1b643b285fc981b1c3420a4c0b8bb617f2603c75d0bf9300e1b684ec9803042c2144bfd89a6134401c4bfb889a105407a81ab17ef074425f4bf3880611d25f7c2c101892e7e2418b9e97cb041c2124be181f206225eec6b904dd2f66359867697ab133c27f476d8eda0b34366831c97a3483c2fc4bcd859a0c725e4c1ed04a52f16046808b17512f0690785fc9777074c0c34baba46e2eac38f4bb383a20d125d5c75f0bf92ea62628568973f0fec2354b9b80da1bd48c59131001f46340078228972f02341f786fc9727007c1094b8f891e11ea5c5c05f04312e161a983b316cd2e0e0e380c496f7011403580c916ea0f1c338865096ef3c541d98f1096eb060c04c4b738baa08625b7c4d50add2dae065804907ad2d9e1cd8b5d82ca01f25adcb5b20860edc81b4b5b875a0ec481d4b579c9a14547224b5596aa35440638e0496ab03340648cf8969f0724074816e969b06f417581128eaf033c14c81e70ead2d2e0b7817301e211d25a3cb4d0c450c5e26e83168a5b116425645278a4e14b42e34b4386ce0d942e34b3f85d6060489e8226867f0cfc3114b3da2a2195c04d4b3b83c62e9489b822696730cec3114b3586320922597c4cf21c52cb6240867496530aa41634b27863206e40b04b218502188a58fc34f07312c762678574963719ac32a4b19a26a03ea567c08502c52abe32a809a951b00f441c4a838e9620e2527c4930849274601b821892070454869863891cf0a0c31148b985c6154c189488d8ba6188a441c1150ce2199a42bc4330235215620880fa909b00a4109475784be00f43ab47f18d820af23bec4930c451de602d82830eef066c053477589f60e2a36dc6db0b4d1dce07d8771881e115a3b7c3e50c451dae04c87698caa1d868df88388eb30d6c1c54757848a457c41c4755a2be01f21b0c36106be171a3a8c8390e9f44e4336474d852209740f291a504891d2e323919f01351d2624b83078336188a17fc2ff0b720c1a3a3d189073501fe03a807e8017023400543d7810e0f5a3a2c06d225d08f6036823c8e830a4c649415f8526057a317c06f0c5d1cee0d891548e73022c91c4735852a4a0a397c08d223d1cb603791c88e4b0fb48c04721810e48fa1e3c1b1078d1c6603b80c48e2f06c45ee471583622e7a387c08723c91c1e02f8212810301a4040407d80d201f2041c069010513c62e684f082c302240b0422780da089a04ec08701390916045824482c702240b141678112059a1cec06f07390e6e037839a8133021c04c43cb811a0f2a1ccc06f07310e7e037839e845b01b4116422980da08a2115c06d0455046e035811a822b01ac08a411780d6045a08cc06b0231044e0358112879302341e4409b810e026a16fc5d105bd0b762e882dc85c3174417044198b9e106220bc5cf082d10562e7841485b7174416d4249811609221e6c08d079917ee2e585fa8bff172c2ff44138b9e104a279c5cd09e513b62e684ec89df173427747038ec21d5237fc7610e2919f63b8867c8d6b1dc435a468b8ee21a2a31ac7590c6919ae3ac866a8dfb1da45c7462d8ed218b237dc7690e891b8e3b486fe8dc31b8c37046d58dc61b52365c6e30d951ae637186b88d231b8c34846f18e5e1cb2373c72f0e411b6e39787168db31cbc38746b78e5e1bf2347c72f0d1d1ace3a787408d631d3c39c46ad8e9e1bea355c74f0e6919063be86408d4f1b6c3a646a38db61c6234fc7250e951a76392873a8d331d2434c46318ed618c2342c76b0dcd1a0e3b5869c8c2f1de430b467f8eee185a33ec76f0c2d19de3ba86168ceb1dcc30b45a78eae169a320c7510b4d006632080188c7b18f400c46398c72006231ac635003118c631880188c5b18b400c407b819a01a403d466d81b201ac8a443a1835e0e82334c0752425198e2e891e88c1b174c30646618126437a27fc5d509fd197e03a90a4846b) (ReplayFast.packedGroup 6 0x1d748c9c6c505b5212642485fea31334e46838ce502fa341269cd18919d605fc69c5189830605ec6745185840a15ec2794b1b81362c6c07d518385420a4c6ca85931af546063858729090e12e25b3c017000a2d9a1bbc04300fa0ddc3428646a2ff0fe4881434b863e0b141a5517d8be20c34304517b87f2104a879c4870825219e21f844b10cd400622287ce8e57214c3954f318fae0b6a6d3c07700e236d428a8da490d70c8441a472b8e56369c03a900b00e621ac79b4da78e561f3c6d3807700e6400479883b10f8d40463428374a00301d403b87cf08624004435c86b061e0bac3db4da780ee01cc0388db11a6610c46d3486b80e2214c6c8872b10a601cc03b906920ba3c7c1d8843110cd214e05f84b0906b184c879482780e601c41758d328e571cac30280bf00ea12c47f7872b104e02fc258860500ee164482e851520e1209e3958605017e1154258802b003615442a9886b10ee22541c5837320a51cae21e8455104e180c395482788aa10f48bd879710a6209c41a4853817e12c48be8455087a18242ec85ef202245fc1cb833110a545fe198883aa02302fc2588075110221c424384b70e4e1dec31585150a0e40428bec07720b945ee2f88608a2cf0c8c052828c994f0c8c653482d9e9247c2413c827105a459c414517980ee01d48ba472b80ee01d43e787c70f96121c1fc84b70e521cac38586ff21c2440c1b987df0fb245d6266853aa2e3006c01482188db717a436d9102a2cf121c8b1c3f92206458625b87130e4d456630f9158a2b70a4c5cd514d85261d12317c62f0451451e24881aaa28b0d3c1d48398a27f078c883c2a1045100c6011802b006200dc84e84269f5f035c0bf81628e0b0a5c065918c8d3f0f2c2c3869f0e093dce2308166823706dc06c811a9eb30a6411646a78a2a15840f382290d521a9c2c34f4f8712017c2804f47832a325a779c7d9040a1ec276ec75d0e6213b276dc5a305bd39e61b98e6f898a13b2734c59d0b3e3d62648c4cf163a32442b74e5787a60fa26fdc4cf049a15c26f8c481093e11926f7c323014a0a226f5d0571b2a0eb483046c78ba21b1a61fcd631fce0eb47f44c159fb23fac2b08ff28f1b1f343c6483381ea0b7a418c5cb08a212245e0478d8f1a1f02417c2671c4520ae7d78622900b130c2e690ae8fdf0254048849108f11e5e2f786088f1b0cc43c6809501221fbc4198c151062457441585cf090e19fc36c882f187e328c24c847909221e5c07c8804987f20cc24385cf0cfe1b640478091087e0fe46f681d1082a03d40d0879702f6451260ac08f012230543cb8321187e37aa6f6ce05097137ae60a8797064212043f78833011e024441585cf105e125c0d480f518f6328a60ac15d090211643f7883301760244256882f246e126c3738c150cfd169e2d386d90825375e24a9106987f125476d4b698cfa30fa447c5890b31216e33e875d0bfd214673c8e6f02fa371a424c75d0d8a47c23c6c78d0f9a1eba411c2dd0d961d9c2fe47d78d561b223e6c31f22991e9e16582dc8f1b0c443f5878d10461f5c19087cd106e1d743d38840906f023c0488495020e06a23d3c7a70b96121c33e47d78f4e172c3cd8489241e1f3684f844710911e9e04a80930af215ec42d8b1d10a11e3618887eb22b63d1c5b487a70f1a1f346f88dfa8f9b1e3476e815d0fae123489f87cd029611348a347a796d2456c7a380bd005e08d412d8095012609046f590c30f4e2c7418c825b005e007410b80bd046a023c04887bb106e098c73448379bae0bac6f647a7906e1e9c4478def1be3124c89f4c8b9916185a6f7c08f0122395a447c48f111d37ae18c825b003a00bc6f74b69a2b63ebc00e802f16d20d047798edd1be237ac5b98f729dbb02f401782350126024476e8f4f05d61eea7b9c33d0c453bce19e80bd005e08d43dd83191de51b1e36386629de7096c00e802f0426024c7798f73225f17543114b699e8e3ebc5b44e098eba1b143314def9be2084c6f54b6996d2023c0498091067638248978def1be3023c048826304ba37c2897c78d02ba44bc18c8dfa9c130cec3c6825b003a00bc1098deb06323822897d13f22ba1f5a7b9c7b5040a1f72735c4c509dd37ee0498e6b1bf605f40bf8e749bf739ac04780931b8605ec6fd4e09811e024c704817d1ee52da604a80910c4616bc897847b0f1a1f5c047809102ba2da45cc818317e93ebe04a8024911f223c3d34ef39de60bac7d7515f87f610528aec095012212348ae4f47892e3d1a7acc4151e970b747a4c6cb0e2137be6f782671eb137ae0478093012237ac7a4825f1e954576201847a9e8f0c8404780911db707740d34ed9803a00bc1094e699e8e0bac76d4e579cd20bac72b8ed90306375a8adc0bb005a0492734c08f01223cf473481831bd945665b9828a9e7f19dc35584ec9cd7023c04980911bde3cfc0c18e6a970b0fac5c251578516455600e802f04312f665ec8566a29b023c0499240911f057444751498c42481a8a3c08f01260c64714817f1d39446e365911aa28b023c0488f411be6060c737513f805a00740864833812a024c2bc857b106620da89dc2cd21a144be016801d0bae0432895c49f08cd44a601e807d247a1c3a419cb1d1065449e0ee8344a24303e44044c0d981a19d288fcc7b0825446e3b385faa2330aac0f98236a22b)) (q (ReplayFast.packedGroup 6 0x3686015801b0bae17541c54d9d828a364268bc07100564334329c6530ab932ae241915e9763364c1d58d889133167c16e48538eba1b143d343578eba1c2c20c4355810e023467283df1a250bbe28a82a1231a462c1cf801506ae0d548da82ef05d217e410dc6410eb50836038820d0436214c68b489580e601c468181b100ea342403b8d1100ce165c2c88d0b1a363c5406883f30a2a20541cf8011002a335a40ac6f32316434c8c6800d0229203e285880f1131086e8eb820d00ee01c410d8d8b028a369210dc72b2356086a3fccdb70756368210dc72b041a086c03a8071112a358c6ae88151b2616446ca85150ff215348b84895841a01c40a288531b612196262857709dd2056038820d1b1e1cac1d591b91b11086e106872b043646ac03888151b1e04fc6a54815828a04f46a9421b841a1cac038821b102a364c3f48451028a36ca40ac1ff075e219440a87e90a921f6443cc4cd09fd219603a80711ad605146b148158a161f7a407c5470a9222523d4c0270036124c24b810c843708342c88597043605143c8c07500e601c46b18d291b2a35ec0f181b107e6145406887872299086e106872b0436472429ec451089621e210dc5410e56041c249821b0a7a0db43c884510bfe0f0435bc6b70ec91e463d481d310c914f605f80710846100c2568db10752367210dc4932336175c31181070b22030405f802b003600a418f8f47014e094410d842307d2170420185712265086e39580bf00e20f6420f8b8f235612bc6d8420d8a7a08340a28e98841b086c2a0853d00522ec41d683b11cce32ac2ff875d0eca1cc436286f1097a12dc30a847f0902122410681ff17160b8440a8c93101d08362a085910b2e39d410682e1101e041c3c8420d819a01d40398067008208347fc900f1e0a0f6414b81b1107240145cb8644841b08347948f3b07b20fcc28a8f35227e0d4c1e48715a4d61a82106c1e305260104066871510720ba4322864705ba450c341820d0452130c2764e7580ea01cc7f2903b209a3c4c7e083d907e60a848238e6d811a1cea733c72b0fd12e2e27d8b8a9cc7164483f4bb18e5646ac10d872b00ee01d47ff859121160a843f4807700ea3ffc2cb9043019e01cc79785410bfe1d9437884bd036230ca10dc53d1d3201dc5d88e630776086c0a2813d1f4d086e0a280cd07720eec03b907507c6391c01e88390c8e467c04d870f02f2009c00d810d04b601dc00d80290706086c7798fce9cc71cac8d58077028a42225d8c3b11d3214f40a283b310a642423fcc899195617fc43b8765020e1bc43d18489096d14f63fc853d0766214c76a4b5580ce06c48a947fd8d8a0b8229ec0bf00ee12c476245398a7a16d429c47f98e5601dc3fc85911d9246ac03b85971d46033c2a08b5503fe398c5d8862107ca372c14682670ff92ec62a08bb09cc7010403a80771d1e0a840398e6100ce17fc3b286f1097a12dc0d88489174a19143238b97233e3b0404d8e5987ba372a5d8c7e90bfe1d8c3b286ad0de20ef425b836d090e12043e58c6d0fa52d5603a80771d1e165c75180731cc215043f485ff0eba1d9436286f1097a1c5417482db0f611fe674c919b075a0ec435e87578056006c2eb85d507162ec235ec5910eae01d47468ebf0a2a0a841f980c100521af475c83530d3e155c2b082591d351af603a8e8d0b2e3a840678ebf0542030401483db07ba188c6e480870d7a094474d825f232e488c38747578b2e0f641f183e10c461fe43ab8ecb1b9a3b3c04383f30d7a052c5aa4757818200a404683eb0d7a09445aa814b1d4e373c76987571d391af605f8067004e096c191831f02de077c35e8e771b8a3aac736803d0542144a35ec07300ce033c149912505721af48cf870f1b7a06c46dc47f9817e01d40398067004e3a2472c8e911b82033c78a83eb007a1fe412d8323063e0f5c0b781df036e06c479e47f980ea3a5474880c1005209442b98e8704be15843fc4b5580e6019c5aa8e671d563a0c7678dd5019e0a4c0d8808d07d6396e01e915296ab01cc038806707e6396c5aa8e7f1cc63a946e681b1010e00f47564e5b8a2a0a841f980c100e6019c014808d06a61a7c2ab856104a6396c6e18e971cea00f406381b11d5b20e48df87049d33030403b8075005240647578e8b075a0ecc7568eb307b216447588eb507d60d4c15085150d3e155c2b082591d3140668e6813f018201dc03a802923a6475c7f6905b075a1644828906d07b20fcc150851520c60d4c34f85570ac2096480c51d78e5646aa8e9d1d307760ec482f51d3a0b60ecc83551cd80e601c40ab872b00ee115c21091cd23a347441dc83ad20bd474682783b320a9473603880770b2237ac2cb80bf239612c482951cb80ee01d40398067075a010c7f48f191f2a40b415080cd036220e432286470c9a2e5c8cf86c120b20af41ee81d3013638da3bac02b00361dd28e4c7e919561f2a8e1d15b00220e7a8e0c19d014d46ee013801b032a04328dcc42108ad3d1627d9170950700f45414b1b83062c6a6fbcdf71e8a05fc7014df7830605ec6fb51b79dba17fa62fc49318bd46ce2ed862aa3630f4c2b751af85020b1a8d6c2eb053e32ba8d5c451088a221a8d3c72b08ad46961a983c8a34302fc013910aa33b0fec20987090e36119c0bd83a1064e07528cdc0bf00e2184c2578562a32b) (ReplayFast.packedGroup 6 0x362c2228da5044a150430283bf0d5a1d8c2ff87e8844b01c403b84451b4a36a411286a708ad1ede87187058b8210a2353c7e90a92151c3ec87df06af0e0c35e42ef8b2a14e2112c4a50e55083603b8071041a0bbc11283570d4e1c1403887b7028a343a3dbc7b700e20eac0a28d188f6f01cc038814b028a340c683843311291a9e1ab8225041a01dc03a807300e2019c22e8b411a1a362c6b18d291b120fc45d881bf08660d3c2c88597230637ac6bd8515073e1bdc3db8cf307ca0f743118d8d1cee1a9c13d8d748f6f021c14980cb0cc91c160a28d108c070a4c14c8d7286af0d5c17786030e0a01dc0a581451cf91e4624b84288e0b0d5c17780771d5e04fc7ca46038e0a010c1dc8357044a0bbc106807703a2180c8e885910b2e472c8304603836a033403b8067028a3b1c30185911d920fd441c8645215a1bf476080871cb11d5e133809c8e0b01dc1128357209e0bbc0a28eb68d7b133487144018526144a1abc3ad041a0fc411282ef00ee01d4038806706ae06fc219840123a23f9c2c885971bd640ac28a80cf23862d42200c2ef044a0eb41d9843d028a004c3ab86bd1d790d5e0398f17028a397a112c35705de0514112435580e601c40da81bf1a3d08960388401044a0d5c6d0836d05de10f4106807306aa10cc68183b30d7a39921aac0710802083411283571b420db4177843d06aa0ecc35e87048eeb030459c8b21058d1c9627d82168e0b0d541f8807500e6019c7498e6507b20f8c0df8ecd1ba602341a98705216e3b5c2ca8b511d511c16063808d00ea3a4c060806700521bbc8c5926b233e46341e5870f0532155c12d82531d3d0d5603883f100ea01cc0338d031a120d541ec83e3037e344c67283530e0a346428587250dde49ac1e4845908c24684682470580e201d468480670b22165c68d8d0b216e462c38246b783c6089a301c07500ee3a3c14982a11d46164c764453d8c8617fa112c2ef041a12641ab8077028a0f6476083ed044a0f8420d847508aa0e0c1b6843d0a7a222c44885490bfe1adc1de453d80ee11848d08e72844b01c403b81451a220f8c6e580c7007a021c015801b0716115c302860322f201c403b8d1100ea3a3c0398e6102960c3c73e87df0f6e08945aa43579b42083403b807108ba0f8429e83d906ae3abc3e5807720b212647ae847908c21f4a1abc53d07c201c4177820d06ae343403883d91b1a36843e78d930eea04fc2c885971aba1e446a547cf86a601c40398d2900ea358c1f8845d00ce142c39286ef24d60f242308d3b0f9746ec3114357841a0fc41f183d900ea01cc03383b306ae419c7908ff11c7602340df8433018e1f2c5a890328f9701d47f880731e420f6483380670b2a41cc1508815216d0d5e1d9802b003614f41c5836d05de10f42a987cb0fd217fc24383568a7b0bbc106807700e610847578e6d1cb90bbe177853d0f9e0f8403b8071110f221c6c583b7209d221e1d883a91b111f3e29e82ef00ee01c46c7905b07c20eb482847a98bbe17f229ec2ef00e601c41f08493092e1ea43e7853d02a20c4486347cf80ee01c468a8ec3075a3aea3d4c7a905dd0e560e984be85df36dc10682ef072a1f3a3c4c5fb220a0b721cac07700ea01cc800839520863cbc7ff80cf052606fc6194395910e16448008013075a3a5c35e813d19360e541f8807500e600a47828ff9201e3e142198b8b052e1e2439d8fb4872b033c1d6807300ce00a47368eed1e5206d45c583e31dfa3794020839499370eb403b802916b63e3c5c58e7496a3033c14986fd19ae191464d4887a00201cc44383b31cda3ce2443d00100ee01d4039806720863cbc7ff8ea1019e06fc14983d907c6420c72390ad007a220632288388f9f0bbc03b820d00e61f3c82d8e6d1e391f3e03b820d00e60ec478c842f0f9d0bbe106807700e20bbc6c588871b1d0bbe7488db7041a0bbc09e8881110f10b43e7488180ee01c475642ef80ee01d4039807100ce360c6d28d311ad60fc40df843305de36cc1d5850b1b360f641f18dab19f61c94065915a85df1e240388b5100ea35ac0398d3100ee369403385410b2204f46da8da71aa62204068863705de221a753c07700e214443114e9d875e0ed46cb4e91841a01dc03980711a22340c736c4330f9d36de03b80711b6e39b46888d15075e165c68c4e6d9b6e39b41d983b10b2e3b42736c0771d860eec2cb8ec69b6f08346db80771d4e3a7403b807500e600a4748813d0b2e165429c8e6d07660ec48068f39212a10cc28a88809cdb01dc03a80731d420f6475583bb1f9e3e9c7978fff211639b48414eab80ee01d4039908d1fa2400c7998fa9210a39b61fa82a11cd93a9e03b80711d4e04f42cb85951d563694756c4b51a9d3aae03a80770a7201cc0388eab1a6235ac6d3843311013aae03883af096a355a753c07700e2362c6c783af0b2e364a750cea120ea0eec83b4ea1876e0ee48444db780ee3a846d08db70b2e3a9465f83b719593a961d683b3076241f2750cd170c453a762cb91d29d37145489f4e9983ce1d1274bcda119653a5614c91969d2309f43834e8d8b2e2d6a744c0cf00ee01d47d98e1900823a1e13387690e1d3a0e0de8c329b3f36a41d48d9e9cff17cc18943958526078c13383949cef006c8e0439587ae02741ca8655238a08a26dbc07700e22d4c5a483a91689))) (q (q (ReplayFast.packedGroup 6 0x19cc11081b71a761f2c311409d810e01d40388d630182019c014926b233e18c43f483cb03c635d42ab8d5d04a6096c138809d019635ea110c0af00e2019c10680751ac601cc6948b4107c633cc0cd83d91b1a0fac1a981171a96035408a84310866363c6c8872b217a115c2018b8f0f9620d208bc045010e03540d887d30192195432891650c6a1bf41108112815f066c03b83b3015e031c08b91d107c638ea08bc0af019e031c0cd83ad0b2e40ac1f18e2a815f083401f883903360ecc106803f018201dc03a807300ce00a432286470dc6467c05791d11fe23c8406a83d907c6419c71d83eb06a60f2c04e87e90aae096c129901c815f089415a8647233e191437d820d007e066c060807500e600a41f180af1e02377c2c883d90b2e3c8c04e8f1b1e1a0fcc28a82970b0e158412d855704a63c22057cda10c8e44d43228671041a00fc0cd807108ba03541b7859107b20f84311841b022a045c05780b5036e088c3e58f5e8447191437186330c8e01d4033835307920e7c3188459044646847a8441b841a03540cd803f018202fc013802908661cac22b840f083603ec0bc90c7063e05bc1288b8f0ae642f43f28725a0e241942b0901a86df01c410680f500e60552121c1bf08660452112c19b075a01d47f3864d0d82191437d9143018201dc03880290b22165c6f5902b07e6145414b82b9232e161c12d90a5202d066e10680bf00ee01d40388511044a00fc121836f19423fa439291d10b22165c830902d052e033c14286470c9a467c36082bd066a077c25181790c46026c0cd8e368e4b0894106807706de00fc05f802707c638dc06388390c8e467c04d817902fe05bc7ae436f8486089403b836f0ec21ef439290430776411403b83e31c5e031c03b80731e2201d47f18f451f7e1e7e14f82eb16751c963de8761041a08941f1872501aa01dc03a884d0f3e0eec8018867850a19143388b4c909b1c9406a80cf007e20e432286711e8a2d347444725819e00fc03b8073003600a479783bb10723ccc323919f07c6378c04e825b04ce1c9477d47bd8296090a3d8c26701311d86121876104491eb61b9844120e91d861b7807700ea01cc0a58b5b019e1e7c1db8f250ec23fd23cfc0cf00ee01d40398f2f1ffe1d861498e8286df1d842cb836e8f0f09f43ec47618682128c03b80710a2202fc31181df0646030486144a3817e125c0ef436f80ee368466183b91959090e112820d00ee090c7ca836f1f1a128c03b8c3100e214441f28774894701dc01f8e03018e128c55780771c06031c3b044a380ee02fc01381790f0d0dbe10680770486089405f802706de05e4251878782de37da251c20d044a090c03b836f02f201d47c182850c9a1b0414980cf0036311c053436f80ee01cc77580d500ea3e0c14286450c8e44d48cf80cf007e019c07d84a31f3a0dbc04d87e91c063e249288f790c5a02341ee8fa4894701dc1f1809b1c050d660d880d5019a00fc03386450c8e19c437e91350e2e03ec20784a3234d0ad610680f500e601c40a74261817e009c0cb816e848706cc112820d019a00fc05f8077004e090c13083591d4e125c247817105691d8601f87608ed31f4c91e828486b303d403b80730baa18746d08bdf195a2e040d580d503062c6c1b9879e84c301dc1f183e51d4e175c2e98cad076e115c65f4243844a083412182610b2e033401f80771072191c326919f0d821f4c39a8e2e84c3090c112820d019a00fc03b826107720d6472542618486089410680cd007e01dc03a82611c320d663b487d284c3090c112820d019a00fc03b88390c8e467c3e983591c7e0f641304359818202fc03b802700520944191816f056b37dc3c54261819a00fc03b807300ce20e432286470ce2450c8cf87d31bc62dfc7258e451c4a035438b83c707760a643f4919705d242b41ff83590db5090e112820d019a00fc1f183dd048620e4325869903aa0cd401f80cd107219141f183dd048603d4060807700ea01cc038801b005221343c3878b194e065c0a787ad042609443de8867056a09847ed825d1f6509863d885d1019a01dc4388f4d1f72090413048719de62cec45c850290cf01dc03a80731fc63c4481b8fbf01aa32f4316484d818246ba3ecc01b10991e760608b39058d090e0bc801b014e05ec066803f017e01dc03a807300ce009c13d828302de3d9c7a68f5b1ec63d547708351174a03543f48646844b01c403b80731a5a08346c582250f3a353c0d880d5022a19e4360867300e201dc6a787d9048601140268cf707c6365a121d19f00e201dc0398d2d01aa01d46b380670fa633dc1f18d9707ba090c6d18d7706a21fa2121c01b014e096c03a807700e2359c13a8d7f0526090a3e9c1830fa5211613c80a68fb3467c038807700e634b46a780d500ea359c07a80c100ce00a40bc8ca70fb233dc1f183dd1b2e368c02683510fd209446bb47e98116079c31847d9808a1f4e064809a8f3b01dc038879d029636923cec86700e201dc039843d01ea02fc01387d30fb233dc3ce8d3d02e2063c0a8479d81ea1f4c3f4879d10fa057442247e980e201dc03987d919ee10f407a815100e201dc5a485110e911f66038807700e634b406a91a11a7a06dc44187ce8fa710f463a88708f9f01140bf80fa8f9702fc013819102dd1a9e02283bf81922c6a112c07100ee) (ReplayFast.packedGroup 6 0x156470284be8abb01d4022808700e2019c6a286331ae206c406487d30ca20a8c37e44a3808a021c21e80d500ea01c4033855d1a8a35a40d880c90945157604b807100ce045c6a48d5121560a4c1f5841b037e469a20dc067010e03548bb4117808a021c06a81b10192045c3e942b58296088606a80bf00ea01c403383e319f233ac676808d07d60d4c0d882b519e203441498393044210cc9358cfd0a5a0f2215ac35307d601c403a83e319da0304014859719fe16542858d0105421a7c2ab856104b233ba140c3d90165045e32a919f22ca088408a80b7071e045a13ec47102e102ce0078225013a052c106819b01660a0420d80d500e2019c15a834f0756157405b80b5015a0fcc13e86310b0e355c2c88d588c6301c46c285911b0d161e05f8071004e0cdc0ea8179030605ec0b783dd19d10ad606a807500e2019c6b28d4d1afa0a4c0d880d1066e09f40ea81830569106e0cd8225001e0a04059809d0296083406a807500e2019c20d83eb06a615746b28d4d1afa0a4c0d880d122ed157606a807500e2019c026855d1a8a352414981bd169a0bac31d8673215618c43f481e31a8e49446a1455d809a035403a807100ce06c42ae8d61169a0bac14f86730c7618c43f480c903c635cc67892511ab515760d883ab01aa03d405f807500e2019c068855d1ade181419b8295072609f421981d51ada060c22b84ad19da0f94636455d81a206c406a80bf00ce0a4c31d8393086612c4413441b80ea01c40338d511ad236646c081b10756034414982eb1b5a18ec1f985911b5d0e4e0d880d119ad0e46109850086df175c2e98456850301c4015808d050243342ae428186de0a04046807107ca0f745a3436f850202340438071164a0f1467c835987b6188a140c089010e022c06080bf00e2009c014828119d233bc128832302dd0a06044808d00e209841ee8d3e844319cc110924c84fb1a5c34991650dfa08861c981148167003c112809d033608340a5807700ea01c42cb80b30b2a14e43fc82210c4220d48d0849707ca34e43d185070a2a35ba110c0710b2e02cc0a58d170c46345c03880b30f3a02fc038802706460a040b78d390f1502ce5ac83ab1689003e112809d0296066c10683ad0766003c05983e31f4208842cb8f8a844301d400983e31f0230b403380cf050a0a4c322859107ca0f743118fa31f3e09845cb81b71e8502ce007819b07660eb4106803f044a02740a5807501663e1c7c08df91e8a031c7b885971d0e3df2059c00f03360ecc1d6820d007e089404e814b01aa088405985971f4102ce1d980130296019c6d083e10b2e381c06380b31ef6188c13e879c8443003c112809d0296066c106822106b2031c0678dfc86b3052c1ac83b3007e03540338dfd1f2202cc7a28f7486b303544334221801e066c1d6820d044a02740a580d510ce3e2a007c19b07660eb4106803f00ce03340d8822107c20f941c8800f0b0e106c7164221819a066c1d983ad041a004c112809d0182019c014836f001e08841f183dd06b2165c2ca8cb720f2420431183eb06a61454150869f0502155c2b0825320410d661ee83e30362083406a819b00ce40f481c8591011a0fac81f82a122ed0886033800f07660eb4110858706b238b22c3c0cd0b2e390c20dc18315050886033800f019a0ecc01f80131b42088433990d3233e192c3e98ba50836165c311879d04fa384220dce331e8a382a1b7c19b07660eb41068225013a06c4066803f087a035403a806706de0e441ec85870836387c80384a38fa62c6c1f583530caa194432b9165010a1b8c37e869904860f24240919c88370f640d880cd007e035403a86050b22165c319841b1c261dc458d441b80ea161c066803f0946106a319c3f307d640222c3c087011a386a251c0c100ea00ac00d8029052e0a447108fdd1636103c12c8c290715106e066803f00ce454a1c8c07500ce3fec70b85910b2e021c3e98ffd1fc219441f982970df90dbe0d880cd007e004c06a807500ce0f8c1ee8ffb18d23fdc30285910eea188c04683eb1ffa3f8413082971ea649340bd836e801f06c406680d5050a0a4c32291bf0ce2450c38b83970726003a1acc0cd007e0d6441c436fa26a1dca1acc183010e0a7c1ac40b3810e078c0598ba5071e3372059c1e3010e031c5d286450ce2450c3168115072202cc1144225833639b4733820d044a066c1d9803f0762035407a807300e217fc0a8876503a21bc425e84bf0486121c2448b190ce508968008224867b1d7c90042b587ba33d2112c20d01ea01cc038815100e22d4c03a8d6b0abe02741068225067a188c175830b03ba124c414879501f22002112c071033602fc10681df0946089467d8087008a05e40e88b5300ea35ac2af80d50182019c01482b51b6242f422c862303220c8c6a08251036e3ebc6bc868122a2079c8b28639071e045215ac20d008a03540cd84330486218c339919f226a026c07d80cb090e0ce425f86f10dbd08960388b530abe0c1a111c5b70b8a0c22057c55f0c450276057809d044619ec37b819b00e236241a78bb100e634a403a8d63017e01dc2c88deb07e614541cf843309623642111c071015e01d46b180731a520834110c0d516990276106807100e602bc69480d500ea358c5a0845d0336019c1f18cf3008a0f641f08d8d07d60d4c08b8d4b013a)) (q (ReplayFast.packedGroup 6 0x33b62268b319cd22cc2675c57f145133a685385fe99cf13342a684fe8f7b150c2fd44178f7a105a66ec5d11781333625291810ed131ee63d8418997b12946f64caf8aee19f2651c4c50aee1cce39984ee993b0b2c8ca4c9b8f62206a645c49307b2108c2028403226531a63ae871d2131311e8f882dd0596294a621c547135130c658d85fc985f040c01c4c13993a12da600c4b917f743942fc4bdf894a2c3a5eec493070a30025e2c31f111921b6005886c9763056c5e64b75889a2dd42ff4ba983ba0d1a5c5c0f505b92e06159833896ff15dc5d44b15887e2c525bbc1d701892dd624b875d0eca1c2c3788bfa803713242ee801a96cf174489d4b5da3e22d56882920096a307ec0f684fe8f030c7c162830b06850cf619e8780968f0db48714b3f839203a40b84b3983fe1402598c5fd0f971d74362870b0f951cfe8ca85fe8e2f176c38b873e913319f433a875d21d622642fd4b258a9e133459246bd8a9e1af2592c5ef0a692bf624f84a515f92bce223845115e52c6e3fe875c96330fec6f84afb944a28845168a8387f637c42ed8a8290ef0fe443b4aaf80460862541d0f10bf521c61fc8870917312fc87285fe8a2f0e5c28b48958aa613fa2b5c4c90afe15aa448c4a50971222e25290f70ed1220e07c876890fb0dcc87040b3887e03e40e980b30ed1030606080388873043c21c487781f221c62ef8c2e90a7214c84f48678e221b2c3d34863870e2136108850090532ee43148bbe904f172c2e78a38901f19f43ae9200900301ac657418583a606123fcd0bf02a11fa60f982ab04b11f9607c81d31d011f66071810c8fa7112c226843f15f51f3e0e181de8f6317342bb87b08f9710543dec5a505b91ec62628c428f4b173c07c8c8a8f47112c2268a308d3f0fbc34f40678a86019a142c0d105091e8614f8b3e82bf033c0af43bf8bbe0efa3abc0d70f9d011e02387568f3b3a9475041bb83763dca3cac5771cf11e3e2478e568f1703646664787808a2dd23bac48118251ce614d87388e6b034439a472f87d61cba396c29d0e591c8601e87208ee7120486547718396083213ec1cb04f91dae02287d28ed3121c6514761838e077a1e3c06b078d1c3e063870e8e87184c0ba80350c2244cc012465d85561972319c08701161e943c786330f411cae044808b179909be102826e8e2f1d7c2fd46fb83d608d2319cbc5040a2f743a146318b6e181a317c2a70475180e019801f0431161e90e800100222d721a0c34103bd15760f582388a27171418244a3869e0e7215dc25d0575116e5b3862e8837079c7ac440180be04321dfc44307f210ea10dc03d04350d560f1829f044d085e0f68216856b072c64b42998b8e0d84140c4d9007109862ed91130c55089628f81288437031c3b5420d88e212ba0cdc89d115e081444f409d854e08da033c5dd09863b742fd401b843617ea007c515220d002e03a8073041a066c007800b00360ec401f83ad07663c147948f3907c6165c6f28f13018e164479d85151e8a3bf43ab9223227d006e0398071200234c2005c07300e2003c04e819b0016006c033814b1a3d019e1d6822500e6052c1f08ee88037002c0398071001e116c0cd820d003600fc1d683b305020984311807300ea019c24791a107c20f6c7818f2b1bc23b7c7938597010e0fac2008f0e84c30f94112c3ad05020efa00dc20d001e01cc038801b19ce011404380751a46002c0cd80c100ce00a43e986510dc608941f0848f07b634ac8d08d2f069e0eac68e83eb079634d428985570b2e0964301422580e201cc59582b48133125c0d5401b801e002c03880731656116c3b7400b801e02740cd820d017e01d403980710296006c1b683ad009a0eac6918d1f1a6a165c2c88d271a6e034414983f3013209841ee8d1d1a5e035c0bd81af0016118422c84af1a650266038807300ea348c2cb8d270526347c06882250c42019c67383e90306144c04c8d1d06aa46842388d32803702740a5807300e2003c0cd820d018201d403380290036348c68f82251a560f8c1ec8ce71a5e01141f583530fa6194437183c9079611642ab91a11a3a144c14c82591a490a160c187b080370ecc01f807300ea052c20d83e3050a3b947778dd90b2e3d140638ee71dc6099c149801a850b01cc1f183b3007e01dc03a80cd0946379c78387d30caa46fc5d282851dfe1e1c5bb44a387c6165c7a285910946033401f807500e620e432286472286467c3e98ddd1d3637a2251c03f00ea01cc6ed8ef10ed23bd220dc073018201d47818f2b0b2e16447878f2d05260a1428a86452286465c89f8f0b0cc23be21dfc07300e20ad622d8622850301cc6d08bda813301c403980751a46019c2cb8d27052649348cf87b10132348412d87d8844b030403980710052022c0438d2519ce09ec1284221892610a208bc48307f6104a059c70b0e5212fa015c62b214617f200dd16b0ead003e112820d013a066c00780b30502052c15a802b00360e2c22a8221003600ac1c5840f01aa01d40388045022e0efc6a24117812e02fc0388067022e35441f584a30aba3524855841b037e12c46aa455d80ee01d403885970b2a355c29c880e89470a4c1508d490b2a356215ac2b506da052c21e807700ea01c403383830946165c2ca85390aba045c5988d511aae35641f583530a160a8443b869f090e) (q (ReplayFast.packedGroup 6 0x17444134deb8c520cac6f58e6699d70c0457dc13906112a0e06184b093af12944eb49e19542151c54b4779a05218a481243919d522782158c39100b602941f185d50426134c15890e28eef2a0c57d42b1892e0f742cb859100b6084c0f5802924a2453c04782b1004a0314311819d0ef2115c6754391892e17541f185010b76028405284d30722453c0478623033a1ddc22b8ec31d4600e2766c32f12993b2e2678c290aea07b47534391814a0f8c1c8415f9b624094824815f20151c5e2bc87169d9336c4843907b06560eb44af4ec79f560cdc8244ec587563692761c07302a13b06834862920d93afe7d68337209929d6535844d14e93af675489269d73262c22589969d6f16dc6b74eb58be627cc2e34a699cba29a2758c32b14953abe01f807c9d5b158434f4e97979a2572744ce97252e253a130ce8904c13aae2268451154d217e571832b157920ee005885f065620ea754c9350a8e24c2753c5750b16094274dc4cf0aea493c27f49db93b600aa4f9c2d51d3527b6012862293d727cc22589f893b727ac19589db0afe27724f5c9eb13d93a8e0ac83131d43047c0a8401b8b96006a74fd0950c52424274dc2d700713a5e197833112b93a4e15782369d23030c2c7402b8bb600aa534caa5066229a2747c4991c9539de09982fe99d739dc0ac426184c23a3c1988cea9d1f299c2bf8a6499d72a8c2bf8aa0945733ac5154e89a4021d6c195832f0ef6295c68e8a549c7338e481790631fda416c6c780cb0a1600f45c24e8787fa12a48814e6d9cda18aa741c9790a8e25ba740c5471279075e0d581a903ae442a73cc499067939de1898e7582420542736c32f06564a2a735c5c50601399e24f8aaa8edb17443b64e6586564a1a6d6cdad150139866d48ad908962b8a6d4c44d1b51397e81783371f2d161e037858695332a641988a5c9cbb0cbc1958a5895672acc2548ab481cb039407385c69c3f176c70f4e59892e0fa272bc30906020484098812b22160682725c49108e939162ea832316ab18448584a8395062a765aa866295072a745418a989c87102c23b433d867a46ca720c2051ab515a611f85688437099c10d4569878615a22b2c4c50ac938fe2098e2f87f22662716c205125138967208fcc9c43413472982671fad387e2f285e7151138662f284a907fa41043154d2787f6349a6accd5909dd0a0626b82809c2f0df42144e1399d213ba708c487131d27d6223844d13e9381e2bb8e069757111c5d54e0b8dc61942702ce050bfd301e2f08c069c0f17e4702d0a71cd5380e2f785510c1137f605080989bf3056c0d24ded8622449a680c5ef1a0137a624b888c9a5f121c6974ae5893e2b924f5c57f13d5159e26285669bcb121c2408b029bc7121c2408a349bc308147988e6a9bbf2d0c0944ca38b9a328a6eed0e300c6084a5d5c5df1755306e2408c1b08c930862258c2121c1376e38f870d022d1dfe33e877f0c5536061658d808c6b079431a86af2465376687385fc998317542668cc09b6f0fec8954db59326151c4bf4daf893e279a6d6c44b14e91e8e3d18a31089628e23d1c7a3146536a62288ad29b4f453c0a74b01895641a23e9c7d315e62c02584c4811611368e86785389b3312046cc4b019602111457b4391806e008c26883909b4336842288445147d36865188447145d366691b849b1835365e252849f1475216e2e5885a9b1b024404781a89b0f17842ef8a5e9b0317448684d7fa2660fa26bec4550622183a6bbc49b183642626bac06b22e5348e0838d229ae710f42154b8b87ee16945c54ae5894a2b9266ec5df089233726b8c2c905b535be867853a9adb1294223826097172e2c2144d6983e2084a6b0c6dd0671333621f8ccc9abb099c1704d5ba40242a43ae85a3232535662cf8f309aaf01640534d55963617fa6a9c1070855308e2e88c22830b12240c24c7f8af631fa48dc91b0af622fa5efc49f17bd35462f884552201353e153859895df43ac76d4a9195220cbc5774c7f840a31fa6a6c5f309b2171a69ec5c10b6e34f2467c4810912233a6a5c5cb178135262a4896e9a8f08144964d45890222b247ec48111f9350e2498d3f820e10a269ec2310a7d2f462e58bd09a77480c2fe4d39a14e17e238bc5470e2e33d25b4c5cb16d134de266854d21c534d63138538917b15dc2bc88bc93d315dc4f442998be60a62699c48d0806018c02f842898ff174463f4d2f890227da486c48109122432695d0e70bfd34a62bb909b1cdd340e1598d029a4f0ff45804d258af619f2492c205124931a663485f89a4707740d54d2188960dcc2094d1f80c60e2a68ec57f0bc618aa603c2cb0ea6301a4f4c57913d1346e2d485ad0a6934661b591328deb3d2c20c469d8d3a1bd268acc950cfd19a601086689a27129431545eb859617ac3204517899215fc28b4c178a0613fc1c38c169a23122433e4d0f8bb63372519c447146532563788c9490cf219c3b44c99861e3262686c4cd0a9a342e1ec90e29a13173c88f4d078be233fa64ecc9d213d34162ed8205059646542fe4d0383a20ce23cac5490f2934062a88cff861e1822676c0f9091633b23dec5dd0f7933f62268cdc99f7081467cc2cb05b533de0ff8ce686d700dc011836a99eb13242bf856499e348b42cc4c7f98fe185a1b5c36b06ba0e42677c44d01f22cc23ebc7d705bd) (ReplayFast.packedGroup 6 0x11fc5c54db3858a16626d7c75d0e1645ea382c7050a0136b62988e92850b01141424d77814a39622b2c5770ac9159e2bb8566921b121c4864d618aee39ba023c0cb008d1e1e0648786992712346494d5d80da46b231dc06b0c75205603588149aa714543a3800e8dbb06c46f5426d8dba09ac1368d608dbb19f433a86dd21d6357419c4d258b9a349263dc5cf18f50afe15f80c4941b46145064d3f89ae433a686c0f923e1342e1548b829917074c24484b8984315c432e853e9753023c04a83e89653024404a847a96331e746cd8ec51b652b962438c2093cb16dc2dc80f2818313441c090e2817b02f406049db8b8616d4181497da282191a29dc52f0b8d09862f9853a815f399c6d6402980520c8c13080af070625f43f7916f08ba0c8c24a912e93af100c203910a92fb125408381ab029610aa4a7c4d3041e13fa436c7e906ee14da41dcb5104b10dde2c4858d04b102be014826106ee17548b784970646115c3e980ae86ef125c19185d50fde0ddc1c390bf0ef200cc31186131a2e20be22e813d03ad1fbe145828d0a020b0426984cf04b11de6145828d058209623bbcddb163100a65d48029087a125c130877910da1ddc1c183e90856108c04a8c8b0216170484e8c3921c607b45884779887a1de41c18d528ef339841958eaa8eef1f4c014456b890235da1b5c381080a10a2014c02906d612f61c18d36872316242b8436b8052125c130839107060fa41b58d3f1afd0e460148ba904c2133c1c883831872438c3c78b930b2215c488c924f17ba16dc2e28e5714d10e46267861100522ea424b82610baa302c3b286f1070630e487183e90f1e2e4c31185911d3e15c488c924f17ba042c2db85c50342395c0e8839106563b321c8cae509790dde308912e86bb0cac50e402980522ea412bc97d065625b2117c3ad06ed07f6809882f1f6d07be829862920ad064604a835c805306442b58ba904c217540fe8d3719ce13341bf8387172607bc1098029005e07ac686910f004a08bc22b8d6f219e39fc71c422f9d6e3a0a0fec1910ad607f424c91fb005507f61178db503fa302c3ae870b092e098412b8e4b07d20fdc1b690f284af1ddc1178ebd1b6a2ea4605875d0e7a0f0c1c8832b165108be5d48777032215ac130822f09321de44ed422f9752302c3b281910eee15ac13084572122095c4eb89e483fb06443bb856b092e098468c83e906da08bc605875d0e1636d408b8ebd0d8a115c0fe81ff090e104c2d283f905b628ea0fec1fd09fd08be2b58777032209845d4822f0ef3115c12bd04b1ca2099c12f8fd51d46409a117c9db0fde36ba0fec4d304ae383c80a8e3104c63f020c8c5410bfe1d9437887770a9a07f40c8849900560cac25b8487157215fc55d419183fa15ac24b85d5045e184c3bc84790b22188c22b819110751de60fe8ba90eee15342b58261191e0f642c88d0b129e45bc75184570ef23b24314904d04be394a4a7c457129e18a47104e0f9c1e09741338e289c1f383c12f8fba9a17276c4ebc32b13ad253e7e98e4f04ce4122117c1fd0a8217fc3ae870b092e098411783e906da0cac4b2811712c120ee75f86291d8d1fbe4ed849f0e2f0cac4ec422f8eee34620fecba90a8217fc3b286f1092e098476e871707d20dfc1c384f509f607f424c8d0a83fb15042ff875d0d9e20ec3f78e431c9611e401c85c502b605ac4a780c5045e07f411f8e9712751c5e5d487770a9a0f0c2a085ff0eca1c5c4f2c9e51782325238bc97b12f21c5c4b7494f92ba0cc44a74edd8a8217fc3b286f115ca342e25b848712e12f0624389e28eef133c3bb8d0b1d351dde3bb859118511dde5d4854104c22f042c883d3078617fc3b286f1099e15c41ec850103fe493c02f81a103a21ddc19589611da3121c25f4bc19782164474fc3d3099e15c41ec850117261984061910a978318444f0c497225d15ae74f8ed113c215ac6da832b1d7a2ca62438c0b0eca176c2e58bc10af23254560456b8b2e2ea45948ddd0ad527864f08e9f9a6e339c2a6837f070e084c0f585951b453a0e14c831308ae41aa4f0cba9165237742cb8e830ad712c474f439193c20e444bd8979048215aa74fc4571d3d390e0b68e429db70a9412a4ed58c4648bc0d34ed3896211e2768cba9099e0b1c15282a90ae13b3e2678ce70b1242842b84e9b899e13fc74d8ec380c6438a754c54d111d39762268db49bbb030c1634ba9864209842ea8e5d092e188c6ee82c5175137760ee8ddc9d4707b412b4ddd864206ac158870683df170c0f78ddc972700cc5c94e5d864209842ea84970c4616ec28081dd1a2f345c0d381ab01220ac40718061004a0d761ae80389bd7035408a4c83858a0a324f6c3dd0049098613089ed092e0c842ea86230b7614041ef802493db098424b805b0642175431182b1014a084a158c037219a0092130c2b107c609844f684950baa320c28049ed814a1754158826100b6084c24a803713d934fe2018d3e93db27b4866862284c30ac424a83e31a6e06741918429085616dc2e085c50806101428090e324a20984588c5910ae12a4624f84a5162109862a0859104c22a4257dc481096d2b2e1958aca9523016c10981eb24a212ac57d830122662a4472e849f0e4a2bc2130c43d00b6084c0f58129229e2bec18082611bd62b9257dcafb0625399e2288a74904f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8208ecb4500f2175430180d30b62174c2d782c5197206b408e80f30386053c18982e317e22e845e58c1f007e044c667c0cd198f434c2cb864b0c0e01f25f8ccb90b6216bc08e80f3058a174c5a280790386053c18982e30396034c02085970b2a181c5f8864501012fc60d6867102262fc43148be89973009c0168bee9963165c3034b45803e42fc5a24c778ba6175c21f8447132d31ae63585090a16331a635cc770a0e31aa5a2c01f0b2e181c5ac85d50c062cdc01a85d7071644345a24b498c4e14d2595c5d306262d023acc5a90b62048418446399e5625fa303c2c50c72181c3ac85ad0b5216c430f85950a6a2cac65b8cad075e0ecc6598b45029a453c09b8c8106092cae303910f0ba6175c22b8b49165532862ea861f0bae0a2c5c48d1e9903446486d828a9693174c2eb87d3197e0ecc5a94b2b96b2330c1d88cd88eb3174c1898ed31942327c1d9910f1681181e3ac86390baa16b42e98595165609d43038571190232e43138cb10ac226ac2a489b096573c0c31c8b2b244a2d12595c639244a189c5be8cb10eb20b042ca863904b62cac9128cb8965700f406380690f1a1c640d683ef05460f5a3acc6390b5a187c1608cb70eb2181c2ca83d90042018c2b78259051518e6162825b169201e403483b70772336476982e31ee604e40a2814b16562ef461d80d5078e2dec8698b8d04ea09fc6468c5b07ba022c0f28639199d3dce5a483b919512d262d685a90b62187c1628b4916b23b4c2ca916f229e3c0c29a828b198644641d48cd9029a04dc1824b498ba60b141d58b49062632847818b4096930ed41d585ad0b5216c430f8f73169232fc2ca814d22de453c09b8535060a44641454f73876a174c2eb8f0308ae2d4a769c5d3062632a25c4c03700464562595cb2b07722fb23fdc62917111fde0a68ca88c0f01743ac401599ae205400a8398867718442e9833b21e911b60e5846d02e50cee3fb8607087a18243fd8499067615f42c48d0706223d7c2438c131da53d7e4b0832b12e13c66243848911513b4e31585e30bce2562758c4af0f82031219dc7f70c12166419d84ab07a612c42b982731bb933fe077816e99a30cbc7584925927624944bb47fb896212ac0e58f188fef16dc25587e38962072c76e4657861e0bfa0b0c0d90caa194432b9165010a1a643368cd102c11e363c68f5e8fbb17dc014478d8f9a1f743c6801d005e084c67387e28f1b1e342a387c88fd7024c2bb857b0ff60e443fb47dd8f1a1f742a487c88f8b124c1c18ba88f8302ec04a80911da51eee2dc85c30a691e363f5878d0be233fa3c6c7c10f1a1eec19287c48f1b15048be878c9bff031c8944df79bee37fa7b8cdbf09d237227afcf5f0f813d9e18886089ec70254049857499ff150467f4f5f86561f1258dcb1b24013d7624983830e0923ae244848711d53d6e01a84091eb32e3c77284749eab122447c4d399a7235823cac5490f293d4e7a98485090623aa7a9c8ed09162ad27a6c481091223b247ec48911f93d2e0498095163921361c4884c9e8b134c1078c389e8748f43874f41a14e13c22d1c7312326168c2784f3d88e242f25e9c59717a507a60f181e905b531262cb8c489e77174c2eb87d29e73178488d8cf893a3018c4e8838a9e6b13c4799c5a305b53cc60c1819a82cb059473f4f2fa33e1daa796c1bd1bd52c562e985d70f4617544f58205162a2c2a3acc5d50bae1d62795c93d01f2229a793c58d0b313c9693583c89cdf01347374f23859a090418e446f8bae0c8c87d436986d211bc89942b5971e0ad423a4f1b89260e0c211429993e60a62696c06900d601bc69642b7856e2e92720c5db0af6390278cc4031db93c5e2eb8613091a188a78ac49f23653c4e31082888f2b1e542278d389e2301842114f0ba2f63bf61fc90ec872313541c84df39e163bf46f94f0f81c6039c23b4f0d8b122dba785c1831be53c2614f822a9cd716dc7354aa195420cc45324f07855a0962782c49308553b5e2e7848b0cf9380628585151dad37d66fa817f02f638026facdf503063d0a6ffcdff1b95210689088409e07433c01190be9ce739c40be8e7a9bff39f40be8e729be737fc0bd8df29dff0ea420889069dfb05fc7a04efb935a252c10289349df3010403e4ef5847608dc17b81f49de7036408a4ef181b2058a776c1f30a4208da15bd1a3056d3bae28e85c6874f1d0c1d34ee9807a01f2773c3c308e93b960e5816e8faf1f5c8c242bd85220af2771c1f3055608d2770cb9b07363b7e00880170e893b761e98b8e9ab70abc11d4d599ab6166c6ac46438c861ea2603c5d1180d3b3611882129d9317742bf862a9d8b18444464ebf83b60d223c1c6b10f05080e10186629d7b0c7c9144daf888636bc6054eb78a2a142482f4b2383862c8a31cc351009e18e2088c06902213a8e0df842f1bd53a7e1f891449d2f19cc89a80fc9d07024c15580c49cff0fac1a9839884ab035c0d7816283f7095412881fb0add337e01f8cde90af06fc42b4e6f869e0ea420883749ccf133c2b846f98e161be272bc2eb1fd91f1e8f88f490ed1002e00587c69ca7031c01e87509ca315c411f8bcc9aa70fcc0f18d529c970f0c2b74be5892a2f92721c15d246d38e607c87a69c630fe421b4d3b890e113469d4e2989161062710c1ff1aa9383e16686409bb71b1416686410cfa) (ReplayFast.packedGroup 6 0x325a13fcdf310a109d6195896084132b7c0f1c32b156d06660cc8a6306622a7a0ccc32f0656294a088caa1065e0cac52a40db95c6241407c8a2c80b3016406d81111666078c0a5819883c701645a0811181b604440a3814d1e7630da088c0db18563cec0a48ca481b7016416280db05c62cac91382c501b60b8c2e9831303a2187430f8bad022206ac31c4111858a036c17180590221036e1b780db00b2066679d8b5281b7036c2d685a90c3e165c2ca8f030a6a453c640411d9b5a14c401b812881b7036c08e8073058a016459581210e9d047606d8137026a3cec65240dd836210c408c40db81ba16a42d885d3058a036c08e412ba17e008c094411d80b216a42d882c504b60c145958b7917ae2dec9138bac81bb01642d485b1058a03741828111a29e2caa06ec5b10b52174c16280db86120c4a02cc199058a174c06e831305c6078c02080590272051406d8b9d178e06f406a811321a6192c39040db81ba016409c82b301b62f4c08e80dd0ba60b1402c813901b60a6c0d980cd03c6079404585b10b520c4c184807504fe010412d860717da3be432286470222473c341873904161d3c5e184e903962f6c5f483df07da2f8a06dc0cd03c604740f285b10b520b142e980dd0626016409c830900ea051417180410b92096c0d8812b0eb20a6c5cc85970c0e2ef477c86450c8e473c33886832466044c08c820904161d3c18a80db23e2138c0e586c3177210d4320412b819a078c16285d301ba0c4c1718041198e0f1a08ec2c50ba603741898059027205140cc82e304fe09d40f18041179e2e9c6128ccf078d01660cc82c50ba6037418982e304fe09d40f1804100f204742eb878b0256054402c81930cb209fc03c85d3058a03740cc81e304ea0c4c3c5812b02a2175c08e805903260b8c12d81e5068203343574341978e0d045fa46af84fe174c16280dd0332078c13a83130f1604ac0f181e504fe01e42e982c501ba06640a885d7023a01640c9831305c6096c3578be706823042357c1e303ca09fc03c819902a2175c08e80590326010412d87fb17861ce435791bf00fa306430347fb8366078c16285d301ba0c4c171804118ee331c08c412b85c604ac17a8b9d174e2e8c066829b16751e2e0cc82c50ba60374189807901ea054473a80730e9d1d660f282e306831d64336419981ba174c1628131029604f418982e304fe09d40f1825b03322edc5d38b9518ee07941a08179031e2e6418c878a86830d043e781ad173204643acc67323321ce20ccc0dd0ba60b14098814b06260b8c13f827503c6096c79d8c8917ce079406a81bd022619cc8cc80a50f9e1ce460840dd8bae047413f8759033209d40f1825b18fa07945d687fb02f2063c60280d70e72037459347fb8bae047413f875903322eb431cc5970c0e18e20ccc19900b11d6661580cd03c609fc13a8c7d03ca010412d88390c8e1a0c105875907c6327a3acc4e90b2e32a2390ccb1010119665ff8bcf184a03343a8427f9962187c0f181ff051604742eb82c504b609fc32c8721021a01846ff87588f3f0fd437e47598baa2df42cb911517191c8602085d302f21c845b680cd00fa191433881b316f20c4c0a2812b05c62e1c5b28c770231196609e81270b5216c41818ee317ae2de463280c70f3d09fe6588069023a0b1412d827f16c2165406387211dd22efc0bc86450cb22e743b088288cb305e4043817d173206cc15186fd172e0fd45da827d177109fe658861f03c607fc145861d04b609fc32c81ab0c71196616285d3062616542cb80930b5a16a430f82c10296196438c853519022e8479d8cd88cb316542cb85ad0b52187c3ac87e919022d242b7427f96f21c840bc863883c732c413f865903c62d142ca85ad0b2e2e342ea91550b520b043fd87190a6a436c5d047fb9722071c3fd4b4584b637fa32cc27f04b62dc40638cb12251016602c810c8c73175c31c427f84fe09d4622808f03c618742d685af05820acc62485950c0e15c462e8b4500ee1c641ee8b830386314c23a8c570cb22fe25a2c59518ba16b42d48535168a01d45c1862918ad078e16082c503c603340638c1f24422db23a3c0610219078e0f185970b2a16b42d487470a0a14d430e85d5219e189c01b8023043231345c4827507d12e2662e861f0516311414e83dd18a60d4475647478b2e181c2ca82c10e8e436c11b8c5b18ba00dc0948c4f0a0e261a3a3c1e30b2e181c2ca82c1058a2d149108271171204a45d08cb71da633846398c8d19860b8c1a783f30e5a14543a34ba198d6261a5a2cc5b18ba310428489868e9f175430f8bef0dae023c8ab41e38b2e181c12d83e3194209c48948b70823b17542e982c50566034c3018b45023a038407181e3062604f4171874f17962fe460f81b70cda0334869864b1892181c62d8ee921de2dc41f18c4c8e9f00d400f85d50bae0e2c5a28041058a174c0f1831305c6047409e80e301c217543018ba10e9e2fc25d0c0cd0b2e2e823a7c2c50ba6078c18982e3023a038c0708b4518121d3a60cc2b317a530262ea911518111d3e16285d303c60c4c171811d028a038c0708b45182232c45f3874f1df130261db8ef90c8a19c42cb8bed0cda30625f8cc090ea22f6a5d0c5d5183e30ec88a8c2c83c7047407080e3180a17543018c4b00660b045eb85a90b620c0c11a8c6503c6)) (q (ReplayFast.packedGroup 6 0xa1c0024011902a0e62006cf031b9637241d48739002e36f4068808d07d6371c09a8db9036210c400a400584ba249a000c0011ba60014672910f217e45bc6e48f710046140c4c283ab000f433c6e54001800a339400b8dbd000237042cb8dc5052603440008dc1022a37440038011011200346dd81c91b7202dc17580d8822b04540e68db8822b072c6dd80011b820bac0c080d9a27a0362003c3f1000e372a06cc0011b820014672916f06aa36fa008c00519ca00046e0806d035a1bb486983151b7200446e881cb030236ea008c00519ca005c6de80011b8200446ae40b7800a33940d68115002310bc31c400787ea0fb46ea80111b9900160028dd3000e0472008c3630449001e0038db9038a36f406681c91b7602240e68dd1000a374c0008dc1053e01b40d685910e6a37543cf86ba800f00046e080051ba606b493e80cf023900160008dc1016e03346de81c5038636e46dd82eb000e1e8433c90d3000a44c432580110a0a3c2205bc0b7000237040d680d91b96142c1d9829f1dc103663138dcd011a00046e081231ba202dc0d688291baa03640f0d117023348946e440d98002370403681ad0c8a42b414980d8816f02b40918dd107da373405b83b90b9102de05b8dd5015a048c6e883f11b9604643228082824700046e081ad024502de05680b7000237040d683f51ba2073421a4119a28602dc0008dc10232141474a82290456370c0f0823b05d636e211dc0c3039a37441f681f79b9a07ce2b68258823302b40008dc1035a04646e88123839a49f46dc411987da323c6e640bf81a2033c6de801719c901fe0678ba4802302041dc83b31b9243046e54007838a070c3368db8800300040038ce50d3a0462003c007000207146de80cd00d207346e881ad018620e432691bf0d82004411a8ee303d6370c6df82bb027237141fa85951ba9004634e8000800f000406180bf01762d8c5b08041008636fc6e481eb046e08d42f982fb02460d82000c0111b72000400340118c0e0042003cdbd038e374403f800701bb18a46ea407f9b7a070c6dd80c3017e02ec5af81eb03e636fc6e1831916ee076c451895d0912062c348868f0c2e1b7c132892317020a1a000cce5019a00046ea800703d607cc6df8dc3008220e432686c100fe0aec15c400199ca03340d685a903ee03740008003008218ec6df8297053a37148508dc281bb07dc06681ad01ba20e400690de81bb01a40d680cd0546454a008c119002e2d8c5b0815305e20bdc3ac801702a6373c6dc811905c636f46e5843101ba19ec37b80111ba20fc435740119b96046417b80c3047607cc88c8259000e13546ea80110a6908ee0e58dbb1b860c644b1411981862a5411a401185c6005c6de801101a20472003c0c3046e14846d68dcb0476374c0618235024236e400384331ba2071c6de860700fd001e0618235024236e46e982e3046e14140d681190cf6434c37b864b0c0e33941d98081000e0e7211dc0c3046e14846e98dad1b9608d41718505035a373c1d781211b7210c408c867b21a61bdc325839d0946001c6e48081221e33920fbc2e31dc6370c14e808b018608d40f58dbf004208ec85f8ce500fe1cec6e983f30a4a372a08ec5971b8900460d682a307e600442198dd1039636ec67180890c75004640a8801011600446e1839f0a0a446203fc25300fe375467280cd035a030c0348b6316c2047417192051b7e01046ad82351dc620e4282852f0a6207846e18645237e07d46e5829b0272473c5c283f11b9a37441b481cb0aae2cd46dd411d80fe375467280cd035a07dc6df80410ea220e46dd8645039619c46e88119086604746e541f780fe375467280cd09d2372c1d981f70106374432281cb0ce219b2129c07f1baa339406681ad0186371414a833704a60b8c3f8914a84a7339419b8295019a1bec6df8041056e096c12e8dc303e6197c2d582531b9614142b68b851b9901fe67280cd00fe36ec0e586291ba113a60618531219107de06681ad076610cc1f8858705460a546ea80d98b2a371203fc2a3035a3394044807f1b96141c1f98cc480ff0744087815b039e0224151857d19ca2d8c5b0807f006e07dc0f581f31b7e04a4299873b03ea0fbc3fd8dcc80ff0a8c672807f07de13a203fc0d9011206b4061807e90a30b8c11a482980d20a8428487458e8a1bf400288808ff715c41b4454b9b920d3c2a54593877204a41ad8dc88573164c6e2422d855e375406186290735046e116913d02350a46148825d05711e2e6e68c8f1b951d3e2cb8dd28b27164c6e9413981160a6c8c64073827201cc179c1311b8d04e609c8dc680e7048403982e31b9e2d8c5b0831519ca056417a82f905e637043a78dcb0eb32d0c867474f815a02dc1d883eb07e637346ea8095018a0ab46e181e7044e44dc041436186c2332239cc28f05220a4c14b8dc31b823bb46ea46afa28a1aba34ec2f51b8d152e2838dc91ee20eac65d869d0a9519a633490be8e43189c6e5466d8cda36ea357d10f1b911a0e0458e988cb306b40da839b8962374211ec22b047a450c0008880802f051c6e3400f8a2a0fcc8c591c50736005c00746399b9e181e0a68dc68b930f646e445b18b22374a2d4c3f307de372c274c6271b99138e0418ce4886b30cc6dc43c79b8e0d0609a813919ca0ec46e74315826a371a182c42517ca) (ReplayFast.packedGroup 6 0x372c28283a48007001c00180111b820a4c0028ce5017e01a43a24001800207041cd4017802a1c82003c0030022370414980bf000a339404e8007000201ca00ac0070002005c05a801500e701cc09240178022370400b800519ca000c1498075017e116c1d88dcf0cb236f40998db9037e037c6e840758022370400b80030526001467280bf000e000400a812505c608f200bc5150a1616c46ea4015800600446e08293000a339405f80750a0a005c6ea85b101720fc400a4017800600446e08db9052602fc00083f3002e10cc1cd4075800600446e08293000a339405f806900ea375428a83f30fc21d1203ac003002237040028ce50b62142c3f08741002b00546e84011845a01d400091691b9a01d400083c31d0603146e1878d0b6237542b0878d0b6215cc3f340039b8a1d3c3c6811900061e3400085090a1637546e582a90e31000e00187df000601dc03a854105dd000e008878d0a820014672800101b202dc6e085390dae03146e180031d2a450c32281e0816f1e3405b40d98f1a036408cc0b71b8103760fa823681b300446ea878d000a339400082a10dae03146e180031d2a450c32280d91b960fcc05c40d9800a33942c9800509c502e61d9845a80231e3400840b7800247ca04ecdb9037a10d2041c4cf0a0102061ad82248007339405f8dc505520a9c1528dd51b82370c2848e950d521bdc0018dcb01060d4c1a7809c800733940668dbd05e636e405f8dc5054e370417582a91baa14241528dc31d2a450c32286a521a602a4089800301020ee408c4083876632ea013c1b52159005600084b0800f020c6e580151b76001c1f883eb1ba21dc46e64007816e37040138dd10106372c0008007017e046c6e2818105520a942568dd51b86145420d87150171001e0038db9004e374406c81b101be36f206cc0071b7202dc6e082eb004e374400a8dbb00020364046820d1b99036600381bb1b7102de0138dd102360aac6e182af1baa022c05b82a71b8a02fc0038db900d606f433280ab0172000425640b9802a36ec0418dcb08b211c43978dcc813b17246e64027804e370404e80bf1b8a0a9c08d409d8106372c06980071b72027442b9165004e37040df843300d602dc8da81391b860aac05c80dc813b009c6e082e3006608b411a4027813a37140418dcb004e375428a811b0106372c0038db901a60a946e182eb026a215a013c09d004e371205cc033011602340fb8dc2813b001c6dc81bf0106372c21980b701a602fc05c8dd519ae00cc04e40b9817e001c6dc81bf0106372c21980b7002f145400b409d811602346e18dcd055a07ca00bcb9b1dbe0e7a00ac017002a371200bc0171baa009e013802d002300040084015823602fc00b8dd5013a37040038db9036e020c6e580b701a600041568dc305d60c6400a822902ce0fc422c80d8802f02746e080071b72005c6e280bf05d602e200bc11b0106372c04e8dc1000e36e40db80d300020a946e181e706320bac00b872d1ba21a848a0811d8a5a059a05cc0830456372a04ec033023a02e405f809d1b8902e608e8123006602e411441238106372c013802d00020fcc8e38dd4823b089c6e98123017e0472091c2271ba6147429081230106372c6ea822b87e608a60038db9011206dc0ddc0d3016e18ea091c0831b9637541f980071b7206dc044806b016e034c01a800105c6048c6e280bf1dc649346e191410632059c22c8571226637340dd80d8844f001c041815b0a82089c157811a844f27943dd85350b8203ca0c0c0071b7200b400091f305d6370209ad13d0835048e153803310a102e61718238810700d486740158d0247140f382eb044d001e01a80150456046c0038dd50552371405f80b71b8e04d467283410262020c3248dbc802b046c0038dd5055e37041568dc303ce0aa46e280bf01d236ec07680eb016e2d8c5b085050a4e372c11d80b90451001e08d80071b8a0a941538dc31b82048c35080150a0a3a5200ac1230236001c6e282a71b8201b40748dbb04a6022405b8181249a0c546e38ce5019a0052091c0e91b76046c0038dc5054a370c18c82a71b82079c12980b701a600d48cc91410492059c2ab856108b244cc6e6400781da03ac01a8b6316c2001c6e082b71b96048c09442b7800e370405f831519ca0fcc6e380e91b76094c04480b700660bd411c850506821602007c2390a463baa003c035001e0fcc003400f817e094c03680e91b76022405b918d006a433c6e583c7001d094e07481b91b7508ee0dc80b701a600d40f383190d063a540b383eb0d4211646e691992266155c124422b8252372a0c0c3f307de1e2a091c52b0a66171a08dc027005a000406241158a5214ea06cc4b31ba102de000802d051e0e8a038c2d51a7a353200bc2a10866145408d4015826236f2008c2a901890036066807c800b18e47818dcb002e36f40388001000a374c3c683af018a00346e280d100220abc1568dc11b860cdc2858e95238a1afc15e40119ba6372c6ea910f22de152a006c0710002374c3c680c51b9647cc1548dc11c0214e44c340059e06372c038800122de36fc0028dc5221e476c6e480c523e60d3c1d482a91b82354c6ea4005a21e45bc7818dcb00e200046e4834f075200346e68095018a371c39c80171b7a03441598dbf026a36e40d8843100220fcc6ea82ad1b86))) (q (q (ReplayFast.packedGroup 6 0x241a40ac497102911be308846e907329bc52d8951138a23a4198883891d30cc460587650de21d7455688e91a4a274c0b18aab167b31e40e88ebc94df296c19089c514de10f45f28aa98b7a1cba537c32114de29d6198895e94df3c5c2ed8a6f167a29c624f8dd8938b2714525c44d12fd27164e2833114b627142f08aad14e23af45254a71954e074469d84a51551271652d8a7114d629d460584870eba34944e28ebd03a2176c5358d3b094a29b2256c49f0959069e0528497034d2a5e7718d3494b7334452d8cd106622a5a436c86d16dd2d262e68f3e968b0c7c3974b41891208b21cdc4470735019e26185dd0b96019a59ec48114dd2cee1b680f51ae52cd6440842491d312244744b3381e602e401c4513859a144a584cb0912792cae0ff8af8964b03d457c4b2386da2e2c6034b09840a249a525ca4b13a634145094af9994e340c8b34aa19c0a252254fc32324691d462ef822c8017002c3a8474f80161d3a3a2c00b0e8916fe00585be8e73002c39c445b8016116a2c0c00b0b010a6600582988207002c08143c780160f1a0fac00b03e90a060058280817f002c05f4a95801645a2546c00b1d6929560058bfc948b002c758433380160cca15fc00b057d28460058b2293e7002c68549e580162dda0c8c00b032125f600589f292bb002c60b46d780161b5a44cc00b17050b0e00582c2818b002c0624039801600e2440c00b21390e6e24d839a90f310fc684486d8c4e14fa23ccb4b08f1205600580a51029219e1908de889cf13ac273873e90af135461048518642125c76245438a86261a422c48d18c10c5e00583169073111c554482d86fa0a82001c0cf000520a600580a522ce0b0424b8815994e2c8c0d4480f869e0dd2400c3f904751fee82d8fed0a2a41b23f8c0f910cd0bde243849f05ed1f9e1fc85228f6f123463646a585961a92054c0a900f9190e221864309161eda3efce571e3917be2f7860a8f7b3f0c7d885151f951ede221917a8f53262c4d68545135d1e962528c008f433ef43028fc08f3f0e0c24987b68f23134c0f584fe8f1738ec0c18f9a84bb0974706478990f20e2a15ec2bd01f216723bec0891ae91d4684e842886f3104402683788e9f184c2e387458816102401c45bf8b8216fa200c0e708011d0620087470a011c5612a897d0e29137626e824f0ae11cee20580f28e73136c26e85808e6b38242fc472f8bae1df2396c1b5037e3bba390d0731d6e3fc2380c70103411c6686a82fc8e2b00fc06688388e03451c29346fb889a254a37cc53124da39fa2dcc5b90b8614da35fc0a51afd0ef622090e10df20ef235dc44507fa126c36d424785ae091a357cf4919551aa60e58172850709ec141850107be15d2352c5e10f111a86023916d23211a762e588988d070d6c21146799d02251a29ec5490a7a1582336c3d90add0aae1f182aa8ccb023c14342a7846e446415382868cbf00d4011810c8cb335244bb46498bb61e2231dc9ff11aa03e452646398e020cac19888d68c0f031c54645c994220cc450045bf81e60a022d8c48911e9137e67f84df02dd16ae2438f5487af032c1eb45a992ce15dc4b545a7929223cc07c8aba85370a7c14d8fd88b3b3d2416f459382b630d20fcc5c30b7216fc2e281f910d9161e1fe84a9086d1606080810900710a6608f8298856f178c15b431588820c522b0c4871a41152e2f28d12879f0f3c7ad453b89162f82299c489177514c61f591a4883716b420d452f8926385a296c0c71dd1068e16281a28a5710b474f425582f60952294c30b1d7d06362468bf28273063409c4527839244b2292c14b1ced148e2e785a68167122c059451d89161e9228cc61b1a2d144e2bc8de084df15ec13744e9863e320a241c4831b6d138e2a48c4289670d6c1b28428895b129457c44678b961744522445b80be43f217ec1b71de50bee17d82fd168510e6156856d179110d62db8512883716d42e185bb1bbd040e085810305010f1e1c180c121c61704269879117ba30ba1d7c55322f90e8e2a883110f2d0e761cb84a51e150e6e90187a887330b1492b8c8286d317bc592917510f20abc37d4361891219d21aac3f7087201da1a0c3211e2d0c562438c9483770c840dd42f787f6457c23380f51bf10bce2e5880e85df17bc8844073863e01ca15ec0f91c51019e033836d0f7a1d746ed875a8577123c1e7837f07d10ae60438069018e396a15bc4c90afe1462155cf07050d0a86249842284a72e4c2004249859a0b7a11ec3191fb108ee2e78c0c845b172c908422b8ba219dc30b86ab0d963ccc27742299c12302a113c48719f908962288c0a841b001429b41f7839a12c20fac3170ae907ce20183d3056a10a20f3c4cf002a020c3c7805b108907862a185dd2351070e0b78175039611d20e0c09704be07f20ddc30b224d02b63778647073202b403e418181ae337a0b3c3ed1c9902ee05d81de82c70c7c78b413981c6070c0b841359cca297a091c5cf1a29046e2268bd08233137400a40d9809203240be8b3d02c502fe2c580c481730e1411040b780be01540aa40a18902306c25b859d17f50276310834480ef16dc2e2830280eb3a4c2b84073858a0d0a00bc48b01f220b420c401587a615d2008c4871611001e24a80a1070a0fa2002c5c30b6a0c02001c11322722e92000c001002e37340468003002a) (ReplayFast.packedGroup 6 0x270231dc63b0d061c964d988b7057b0b3415e4683848234242d08bd88c7718ec63d4659866225aa2dfcc9d066224e22dcc95b124222842bc848b18f603e449b4535863e14d22afc5f71071150e2a488388a6b1e342a08db3058a16341a381db0189140e2dc8331000a25442a4895689af0e0c28144bf86fe438a20cc9e503550d6e266917506b635ba1c0c4870912232a180c381060110061c190e2871333d424c8ee6860313341c481688557253c2818bd505550be67278db11e6e394c7b64075a23201d2161c2371d26353a129c30b02420bfa0afcc0f082503ce4538055130100ae281837f12b90016002910f0bee00ac01484d709c600141c3815f01e6094c27c87d318161d74385830b06fe0db422b85d50f1a15042af83010262047c17c803903e22d4410783f7081a005420088e908260b0c57a44018a8e25e44a388b10fca264a180c5f7005600a426b84e3000a0e1c0af80f304a60c2c3c6837f12fa115c0a890c521920c042db83088603057c18585f7005600a42718005070e03cc129845702a21f4c60587650de207441ec83e10ec211d448684be84a7100412940f382be0c2c3c6802b000a0dfc1c3897d0bee138c22b80290a8213fc4ae85c1023e094c07987cf221e0542129c5db01ea1f6412942c396d215e44f842538bee1f4c605875d0e160db41ec8b8f121a106457e8dd882bf1e34015800506fe0e1c4be84d70bee138c22b8029058613e40af8253023e04843a0910f0bee115c3c68159218a0312129c78d12fa0b0c05b84e30a82094c4a78233218a08dc17f42c38f1a150427f895d0b6a047c181415f800a443c2fb802b005200141c3878d06fe01cc92784e308ae094c05b8b4f02421504109879109ae25f41718159060216dc19a836d0bee1f4c22b878d07b22e3c85e82c302be12b457e854703bf2b944ce40b7a2de0552002c4d700561504871841b0b6a170c2dd85c10a0607fc2fb84e30fa6115c2ed80290baa1e340028a55023e0c0c18580b7217e0c0c18581de816f302c3b286f101ea050458c8c31143e28bc4648055894a322a002c4d700561504871841b0b6a170c2dd85c10a0617dc27187d308ae176c01485d500be015458c8005016e077c09084b111d217dc3e98535095a376229ac48f169e11da0efc151218a3bd418440b780aa017c05b81590242077a002c5410a06438c269830b000a3a4c86d859889c71e342a084d981820e0c3cf90e309a6160226bc02b0a8234dc1bf85f3099a35bc1188ce700c61e3401c897d0bee0e0c3e9845722de157c2ea80e50e9e3a84014890d14dd0e6618f83e1225d00ae0158114868b0c8469140dd80ee03720ecc1d906890456271854309c62612015c02b0f1a135c08a423382a6489c0ab4115805615041cc85f3061617dc3c68115046603140ed812113b6136429a45b99696257a26cc4571e06055a1ccc02b0f1a0e6426bc5950b1a14a4062439983760c2c03985f30a82124c1cc81db0242276c03b853509ae4894313911d07d1135e0a7910f08510ad6201848d05690e663c6854105863c9c06242d59a8e250a106c31f07310826244819a83f3175c30984030b8d05a62eb8881151904562f9820c805708240b4857d022a171416b82d503f2126425584b1005612340e5843d1432108c0c8847a83f3045416a82d7059217140b485db0afa082432c81f9087a00ac509832b031a123443b882301ea10a41c2819083f304542e2820909b24894150411582d215f410485d70be61e3408a8499095600ac3098403091a10f40fc85c6822b05a42be82090bae17cc26b84d9087a00ac50986130806045467544d984121e342a084d904c208c42d4c49305f61094211837d0b010bee249840505f6220226cc78d092607e226bc5d7219e1d64202835b0c3229c421142fb8b020e1421541f989b20bea0b4c2090bae19642a081690b8a16e43dd82f10c4e3c340fc84d70956124c29bc4b1039611ea26bc18d14261c94195896a82d308240b485410be614dc11885d70f1a16a429a84d70b02170425881cd03962cca2d4c627004a1d6214cc4950b82040c21241698a8219643418a4b046208cc21e82090bae17cc3c6849314e214d42e085bb09aa135c2c08429070a0a6414085bf15560cac43b81691e9a16a468741698f1a05a40624aab87b20632538c5d70c4e433c3ac818d004612cc00990bf14263672525c5f30a6d1a0e10485f3149608c43c6854109260bec29a90cf080a1a0a17dc5c109ae1604212420985f616241044a13895a15245ef42fb96be12c42f985410bee115c5af853705f614d426a8a130cb20cac255878d038e072c2478a71155a069408280ff05010bee2558613219e2aac258802305f62d0c0e390bf05e2055a5afc5f708ae284c2f98ec116be0bc45b08627219e00945558b4296c317cc2a0853509aa16b42dd8b5f04661e340628659142615042cc8ddd065642e45384b5f8be6292e2a085369427284c52545378a7234fc29b4b4b8a92259a556c32319e1082632c85db0656082443b85a9044d2aae3c685410b3247cc02c8ddc94e323ac2d48b6894df302c3b286f117ed2866788842494271524227899093a7176c2408a70841308242a48aa690ef284c2a48a18873712041cd473b891621da2cec16d0e7510561fc80f90b3a10524e2c4a5088e00aa474c4870912)) (q (ReplayFast.packedGroup 6 0x1d7c1b08481016e121c4f840b782f2041c05b840f0d9e1b140878a091396294c6238f230406035c07d83290ccd043e39885691ac2046c50340b794c615a450040558036012c0af90970c2a28cc05b80550bfe1d9c370875d0d8a185408385db15f20ffc0ff878d141102de2ff875d0e7a1cc430a8503145e21da02ac5ff0eba1cf4398861514c612242628e131ac2279446b401b80aa0614025815f0df617fc42d875d0eb61c2c00d85790096015437d8185138e26cc4e483f922f6177c1b68d3713822734264882880371bec2ff87650de20e543ee801b1406230c0e985aa80371f7400d8a7719da237200dc7dd0df617fc3b286f10eb61c4c3ae870b0bee0e6c39d887107f245ec07a836d1a6e0c4c471801b05b2115c46c8fc5072e02dc08783be87371bec29a43959402297452f8ced07f2214c46b418580aa012c2fb80af00aa012c0af85cb0bfe1d743b386c50cfa1b842bb84e314c628243c88a7b10a62cc42d280f516560b6a02ac04b212e057c02585ff0eca1bc402a885b0af217dc0c289c300520e5445b418582be012c2ff87650de21d74362868b0eb61f141c184931e8a03dc3168633073603d40808109030a29545028e2118710e6e2b28704830b177c3e2849301ea0404084841d14aa30e40ff8c311186074c0c2839b140d18ce0258a011b0e2e2c69b8a65099220a4524462d8706124c0838d7706d61edc89940558096057c02a844705e615dc54240558096057c42d857709c6298c54285ff0eca1bc4316805511c118b60528107064602640e888908bd717ec3af86328097012c197897a8b57113476845939eba0e0c7a285658422002a28dd14f1ac50ffe2fd875d0e7a1cc417dc4c51a52279443242e98af2216a14ecc710aca2dfc14e86348417242c4878397120d06166458593030907a62f085fb0eba1b143d380f514263ce2025c32f0095046e1b687b681ef1f147a282fb1e35012e08d815f15aa1e5410585ab0bc217e43ad87130ec61ac43ae870b0096288c50f8a2111b64382025c4e10bc217e43ad87130ec61ac43ae86c50b961e9c67c867d03fe012c2bc8ce705d238e407b8ad315b6218457084c9072e07a42f542e991ee23ec47c82e91201082e3ca893b02be178456a85f912361d720f4c51b07fe18b40f4869b04151e560af85e115aa17e43ae883113c6287c5138795144120c60af85e11062231c513848912b920c60af85e115aa124c4f58615119223fc4188ad693d7057c2f08ad50926232457389e9894a37624f1c5ab13c6172c65749e395be33b447f495d8aee08b246dc36d05d234dc514411b8fba046a429c32311b5199e56786668237057c2f0895d1b5217e43ae88530235236e05288da8237057c2f085f90eba1b144f18adf144e046c67c89e903fe1ea24f1c5e10bf21d7439e86c50aee27ac08d89e290a71c2c07a885314421da4511495d95aa25740af85e10bf21d94378810707063d743db81ff193a2894511849b15f525760af8107033212542f08577119234a46a5836d09022572525c20f0a0128ce3dd88a0945f131470989e51ac1284e0ff8f5c92371b1467c891b0f4d20e602c86228f77122442d436182be172c271867d0f7620e472083608acf09042bf856693c72b7c4f18cfb144127d61d68d9293d715dc4f549f1940629ec72089c685d30fe42f082e893d7381c2628d3913cb07fc1b684c685d3132400d83970a360ba41df436186c2230a4ebc5791a2125763db8a24923707fc07a8f5c9053174470747a9864620a208ac1150f51161e2f28586879f123c1e745198c32146225fc4d1097d14be202852e88bf246c8c7428b8c360a3422f828a9237007c3a1861b0c32184c028805303ad23a62e88dda91b7121c5ba426d8ba209b2319c5cd0ce9110e03491528237121c08d4161837205821b4c4430c650ace2a7836883830acc0e041f3891e07ca182c9d7060917ae2e885ea919727d44f543c78f8a0f1a2b4c7310b9639042628d61139227041b685df1bb5131e54f85691aed0dc61b884c709d923262ff875d0d8a1cc42628b231ac122f62408489122921de2438a7a9073122445b482389022ad23f2c0f50f6d1f662268a328f771224470479194f6282467788e08f1b198c67c8a528e4b045c71f4683890e2b7a31dc5d521d117f62438a7e8a07121c24488da89c7138c4e58577139d138e2bc857b1525110e45e891a82bf057c27185fc82bf18ec281815f088519e624580f90de9140e281863b8bee00a42fec15f0229140e0af867902be36d40af80050a8e113c4ac85e10bfa1d743628e391161110e33c8db511d233bc4534399856a31d215ec3e308520514150415f8a82140c1ab850319ce07fc0af8af3000a0e620afc2bd000a057c22784431b520cbc536415f857a140c67381ff1a6e0db400284870bb6302c0af875d0b4a1b1416d858d92760cbc49b453594ba236c02a8a76873324fc64e8952857b001429a8399057a29ac1988aa68733140c69b8541063e0b146d9858d07c60a243128398857b11342a0850319ce444469b8063042607ac6d1857d0a6a07fc1b685f70052001447482bd193a36bc51745358a6a00142dfc9530b730cc44b045358a6a16e215ec5cb0c760af22dcc44f000a140c2fb80291a6e0db467381ff0b7e16e215eca5712920af4472463b8d0615e431d46838e4a) (q (ReplayFast.packedGroup 6 0xc0e76e8c27169e072c67f830283b30c840ec48b786e60e72430c3d11aed21162438a389033121c57147e38af61f8a087c44b021d1f8e10286348e5f0fe42f48522873b112c2f1839c8d3b12948814015984e46c400a8edd03960cca2cec11f0b3905ae8d88edd184e162c0b58a448ccb120440c4107840a173408342f7890e0bda29ac5351e1917ae30885ea8cb307fc07a87a88217027c0854065814604241c280648b93124c26d837d07a209e41f445bf994625222afc0930cc9152603d8e888a07093c54f43df849a37ba1a2c5c1062e05b476e42f789022b7203dc50300f5041e33a8aef0c6901ee03d80af06421cbc85a8025020e0d141ef822080f702bc0ee8ebd00f60774057407b815e0c8424b854909c242fc46682f7042a0cd40bc85f710d6115c61b81b300f50bde2ed85f90eba1c7438580af108a0bdc2df4549820a37f203dcc55186e2d4c020807a89c7237465f44bb806e2aba1ccc3d30731120e0ae8482831b0c7c10440af8a0602bc0c6858d0a9202bc2ed92010eb61d943bd86f109c639b431c848903a618a425d44e3a4021d742ed80af0b9a23f427186390abe1a9479c82cb01ea13943a983f7149e10f44e9927a8abf48043ae871d14c2292472181348a9306342af80af116e111c2a4455f815e199c67686388a93176c05785fb0b921d6c3bd8e6d0eca1bc431c862919150636057801b07a6152420187e303191526057801b0bee0f4c78683cf0fa6115c094831310c111261cb84490b0d02be05785038a9213842af44e389261a72104c48f07a620d42d785ad08ea2e3c8d881cb017d046e46785cd0cf902be900875d0e6202bc43281ff0aee138c18f873d0b9a068c274823f16fe0f0c1f2811b004a1cba08dd2010eba046c104831f0bb6184c31185af08ea126475e833103a223ac7558c008237140c17940af815e252445f84e30cb20c7c6768a7f02c61cbc52b811b151d22fe05788b289c702bc45f92010eba173446f8d1109c20cc427148dfa4021d742e688df13ba15dc68848dfa4021d742e6857b1a2122fe05792010eba1cc4270819b10ca252472088be91933c544648df0870312246a24209921a19f2057c209063e0e04308872f24021d7436288e1015e0cc44b08e39114502be2fb88df015e274a47bc44d13a5237e53c8ced11bd238618f83810c221cbc4a187d913a50e0641a85af0b5a238a104d2010eba173427088e10cfa0e041048d58870348043ae8731119e0e0420188e30e6607ca470c57b11c22482472c40311c746c4613857d1cf123861988922905b1294488444f86e6113a34ec85b0b362cec34e481581f20b8427584168bd71354546459b8b9617ac2cd8f3e8d370c8c40a45fd8bae1a6a26dc4db0bf91df6202882c89bf1d0c26f44199b1a1062141c4cf050510562458414836f06dc3be453d889a14f206cc1af01b123761d68cb291b70b2c166894c91b300149008d250eb914d6313853491af318c4a448cd8bee1e8c72088ca919315f472548b98b021eda45bca150656288a246c3fd10510c16201848d0609042e24a801f0216075a1a2c4950689221e0728740860b0c1423b48718922184c31d42d385a60c723e5c0f91cd21f2c2fc486d9476057446646079e86181a430d05b10af04d452d839702210566310828c82ab05640aa81c5024921164aa833112c920c62c883d91851113e22781168f4f15045ea815e8f4b121c494479d8b220b623cbc4d510d900661a980190a611e5611f83c316391e4607a80548f1b0fec7174055908a015239dc541165e057a35fc4970d7d1cd62f285e3162500066fa8e7300011cce2608c028e0b02fc2b846b19ec61704594469b8926318a319cc8f025200dc31946778c2643e2319c4db0c6504d609a83311cca2a6a333ca9906560cbc52646358b9a1cca319cea70add18b61e7848f0f8200e22fec3d10ae911de258847685b32c643ce8e9d05b116866fb9189075a37d400085a102fa39c22d5c0d51d2e37aa2d0ce7b075a39f22b4c035071515961b98ae48a9f16247868a97072114d62c488568a17134c2804509a19e2c62283c49307d10616443818487ff359c1d48d64877f0efc284850b20c10efe7f485071fe50ef61c88e670aa909461568250873701841c541df83be264a1cacfb11c2a098c7ec436b8cb2256a194c3291ad50d8678f82eb1fdd0ca67fc83ad1ffd0b663ce8d9e830b061482842038a9e1e5a0c2cd8f075a416a08dc15d23f1043e2e786770d560dcc27685a11a1102de1cb83bc80ab3d743e2838309260dac6bf805b00163d14053404b8c2a33d468e83c31d1d006e025801b00aa239453380b7088e2a1a05bc1d30912057c45c40558096006c0af8a870bbe111c2fc875d0e62015430a85fd0902041c54787b706da0e0c54984f303fe1ea450689ce80ab006c0258a870bbe057c22385f90eba1c2c3ad8a7300aa29fc43e83f922f62a4c1b6894914ae20a439a84c11671015600d804b150e177c0af84470bf21d742fb810700aa273c69280291525015622385df02be329c0e887a48037012c84b801b0096015405b87dd0a0502de0af804b0bfe1d743628383016e04040ff84890902230c46f87e51aa904063e28f5d187204040848a54816f0e0c0838f5d0f6e07fc2408a070cc6294202ac04b212e015400d86150096057c2ff875d0eb6) (ReplayFast.packedGroup 6 0x334021807d0c8e1a1440783751fd20d3486742418b2a3f7a10ec5911fe5078e9128fe883b306c40d3c1371e0102061db83bb07623f9c7f880811fd105ae6ff804704b6097c7d884391fb1004600888de8127069c008c8eb1e320c84008825b0126076433b821502d60c2c625416b8022096c466816a8127024c03d8f1911d6184c19089e110ee0cc415841d99e3223ac309847f0c75024e04981d91089024e23f8f1911d6184c31d809307ae076678c88eb0323184c433416b890e2642049c47f1e320c844758613111a00441d38205216642d404985410a26005447e409388fe23ac78c90b5216605ac23f8f19064223ac309888d0cee004412d83a711fa09040c885991db6024a0c8c01104b60e9c47e8241043a024e10a8c44802323ac78c801101261e9423f87c106160c840ec82bf068500463d2809308fe00440f187c1031900460498f190f4a14d40c8801100f637920f1c1910126078c03d89cd06620e9a0f1c0931e321e9429a819107ae21dc0af81e28563121c55b41e38322024c78c87a50a6a0f5c0ee8ca701ea1a942438a368323064404985d31e320c841c44191812611fc5e2802500e60c340c890cc835306a411f8bb081270aec1e282bb0562078c78c80a505ee0c8c23f84f3012607fc8b38059190e23aa049c6151ab2024c6f144f391d63c64191847f0c2613cc30a8d590fb1024e2ff90a7012513ce0ff883922cd024e30a84f3120e024a27ec2cd0bfe212439f85050ecd078e24381e287af121c58542f785ee0f1640c832b074f121c55e42f79e32001417b802b0a861a0a17bc0051e3200ac2a4832f10ed0ac6158832b178105b60b6840b1db9078e78c802b03c61a0a15dc5d31e3211fc15d8389190a184c17b848710450bde78c847f190a184c19582f687133c6433b8d2e85773c6419187a48563121c4ea427188fe18541c48ec8834f121c51040ff888245fa00cc06f011a0062024c5bb0092069c87140498c32184c308802b04b603fc3f482b1041e09c427d82791e0e0fa441283c321ba45bc31f91870a1e0e9c27e83c50b060fcc02481b907ad0ac62dd8501034f443c1ec865281ff186c4f68597051100ae2ea8323014a00ac65381a701c603fc85c890b0b76146415880c321c609644a740ff81fe133c4318f4b0462140c01c40ff86fe2182015ce450052154c15d856301fe00aa2b1c4970646175441540ff857600a40528497064603fc0d4816d0d7e0f64012888c8577029424b83230baa00d41bf84d1057614048b7882f0c4514d629a853f8aa600a229ac535058a37ba29ace4510760ab46d9426d8646318a134cd0d0d861c6c3668b9f0f2a2f320c5c26d03161a343478c2321d61b7c17082690671043e2bd810e8a0b07fc3708b248997100c4ad44af8c26123c8974495863e17f220fc4a51826152a01ec03d018e059c1a3ce0b01350c6e22c84aa85cf23e44df42af9f9640d41338e3c8323008c01b90bf083e0abc01284cb0c36184c2dd85b30c22008c01a8037078643740c8863f0a1e0eac18d85970b22160c29f8515022218a41a390bd0ac50abe309823501860abc2c184af05cd107e53a8950880b11544bf4357987210040ff854115390ace35e922505650a6638586c51dae122c40a4281800a3902130c5f3099a12fc1ab90e3070e35bc7668788846308441078038821745bc8878500820701bc04683eb231901c614986b6800f279408580710be6001a049cd59154101c603d801a800f042c2eb80070c26100c1a0915d17ba006c0388405151901c6003915d02160d0400d840317ba170c14081030b39001e28280070b8213040388299020610f4110836d01261ea40ff8f410bfd024e21e810b012615ec8db4093887a33a46b0893280e312545d4883706da0c8c3f582311691001e24a84e10a0a001c0388405083e024c5d4836d22aa2a7c130441f97ba175c5468548880b0df46a14071804a0f646a14007880a17142de810b092a175c27085050eb244cc003807111022ea41b6841f22aa1ea4130c7eb0b3608c63328e410f5d01c62eb854900e208c42c882608217042c2a441698be614d2085c4d51ec61624786839123620f44085865d0f2e175c5ee85ea8217135430884dd0646042c0b447978b6e1e5a4f2c0050a91278e0af82f285b304a416c49cf888e31a24e6c487150123762a6854e8b93083c24985c90b02164a464c75d0eb61c743bd88c88a3f147c1d246319af2408c1d6901e8ad3007c2b445cf91ba25da2e6c5cd0b9d109e31884269397220421349c99c6e33cc1d68e3487eb0fd41f9905c8b1f3fa41f88fee8adb15b42c7494f8b2e37ba05bc97912e202dc4b9482d893e20b2015c94f0072084401549c389a6292a426c5c1109a22024e0c613091e2f124d9c4a50a2d25761e98e9a8eff15fc2bc877e92b7123c1e98f5886b717cc69b854d19ce0d6c0318ecc8a2f179468e87830a2d246e20186130bae34cc6b4490f899e46c203ac1eb00e9242e24b8ed48b9f173c2e88a368e070b342f2848902ba0ff470c8e430afa1c7c39187030daa1304728490786da1e3a480c489116923f62438b0c91f703e44cb48f993f203e446041078af6041a475c4811c21112e21f844b130123865d98cbc91bf121c7af48dd92e20dcc4b748cd890e1e94102893e917f2524102893281bb17c42e980dd05fd))))) (q (q (q (ReplayFast.packedGroup 6 0x38540478051012e05e40bd80a71ea2096c0e580c5055205dc7ef4097836601847f5808d0dfa1a4c04b410d836600f47458183012f06541204043836601847f5808d007a3a2c15180431fce069c70a80450192025c08680e780d206ba04bc0431fce018c7f6809701ce358a04bc1a71c2a00f474580c900863f9c151857d036601847f5808d244a3fa4037924d233e45bc04b8786835f448c00641a78086067e1f18fe680870a8c0d980631fda01847f5808d007a3a2c20880431ac6067c00486a7027103ee0308feb06a200f4745804d06ea1b9437486e301620f2407d845902f205ec59f8f50833f01847f5808d00c63fb40d982a30086358c01e8e8b229e38540648f2f2499010e03483b7019a448c02140e78762078a05ac03d1d160f8c70a81830465018e0738fef00c23fac05a8fe907d601bc046803d1d16018c7f38c3f075607647f885970b223f7c7f980d1052e49348cf876b0273453c70a40639fde039c0308feb016a3fa41a983eb007a3a2c1f083e31c2a03240c1876b0ca21b8c1e58063026e04e4780406380c231946338d6307663fc42cb85910c46086c60a806309f609dc10b40e79fde00f474580e7033e358c01f80cd00fa191c8cf83e30361067e88780e781ce067606480cd0a363852073c0611fd602d47f483eb06a63f9c07386950ce6191c01e8e8b009a01bc046807d1ac60764926828f026e3c0406a8113033a023c06281cb1ea20cb48de419d807a3a2c7f3804d00c23fac05a8fe907d60d4c073864700fa358c09b8f011c2a060c09cc25f034d039e93580611fd60c6c1e440b5807a02d206cc537095502d686783a50956123c2598e0308ad018631383dd1c2a039c7bf803d1d16060c1ec8fe7009a02d406c8d63187e0182073c0e707b202d40a481390c4e30fa09cc03d016a0f6474581391ea205fc0a48d631fce01340304139810e02d401e8e8b02663c0406a8f3d1fde06fc508828f0c4e3fa42c7843319ae031c09c416b848610cc33d86f7163d02d607380b51efe07ec7f7816b0ee23d420b5c0b51efe07ec7f7803d1d16060c7f6819d039a05ac335823c82d71a5c0d740b59fda00f474580b51ac6031c0b58f5102fe06040cf416b816a0f0c0b58f3d1fdd02d6313819f1fd23fb40978f01086200f4745834f07520a9405a91451fe20fcc10e41e1825e3c0205acfe9069e00f4745841100de011404380d50862099c7f781c7054a451425180b5077e37ac2d58903066619cc33d82cf1fb21a1435181e506f2078422942a58822011480886ee84cf3a8c86a852a83f712d47f6416b9ac6031c7f58fed1ac600f4745803f18ca319c1ee83db07b238547f383b700fa01843238179030605fc8cf8f7f1ea21f3c19f8fdf02d618a47f94097812e0e547d882671fbe0a9412d83d903f508ce119810c84bf00f4745804502c3058404d4233807a3a2c02280608437358c7d8821b1fbd069e01e8e8b0306011478080d5034e08cc33580fb0ed6194421f86e31b3214c47818fe8846700f474586550ed5069e01e8e8b0dba3cbc33940d987860f641ee82331fce385432a919f010e03248b280d91ea2189c12f40d9807a3a2c21e80d701b215ac17e81a684bf1dc412f42a18dba3c0212fcfe900de00f47458fef0b1e06d409d924d1bd60a3c78081c9152908f601e8e8b02f6035c7f68855033d08ce01e8e8b07ba06c63b58e14835f00f47458681074206bc7ef86d7047906be0d78194833f0f647f3419d83a200f421e8152832b03445f5417d81aa090a09dc42d0866069c7f641398292358a021c043001904368878d6281c73fcc14b8fde810b165c2c88fdf1fe60a5c8c840618a5a031c3a5403d80c200f409f8f7e807b038c03081431ac6033401e8fe7008604e432f812d1e0206c48678fe9187e01f44c08645086602143718fef096212ac0e584591ea23bc4298817d1fd6039e1ee8e1481c7038c0308c670286358c06680e7033a067c44640e7807a3f9c03081431ac6010c0bc80e31c2a026c32a91bf222e14b47f88c3f0aa2323c72c40e380c204e422b406181c63fbc7f6803d1fce018425a8f7e80c304ec0938d631e020edc2178980807b01849128fe9007a3fb40738fef085a097a073c03d01c712c406f81cd046500f609c845707b200f407185530c1216dc15040e3807a04e40968f010286358c22b922501ce3fa201ed2251fd20f647f5835307c638541f081390286358c071806118ca319c1588fef0c4604340bc8195007a3d42158c13907360d7c1ec82a1895612c40e58b8e81cf154c7f78ff108660ecc4c040e3827215a40708f0101c6039c9128fe900c2319463382a11fda115c0a18d630562039427a8608856318047f883b3130210cc7f784ab07b22e3a150c43104bf26041d890bf1ac504e612f81391fd248946328c67054216dc2e2875882af2a442a48bde8273097c3be8fed02723f9c64982b0827304e47bf825f1fda055c25a81f71fdd05961d8816482af04e412f910f02ad04e612f8fed02720f8c1ec8e151fd604ec0938d631e020ec4218816582ca14b209ccfed1fce324c85e8139024e3fbc7a88f01085e1c64295425f88423f9c0a18d630086103c096813f1e023dfc0d880cd04be0ee461f8ff10c4e147c7f58ff30b2e02341f78fdf052e110a158d0cf1fd20ea44c08431085a3c0486c8fee84bf) (ReplayFast.packedGroup 6 0x122c091843d1115049609180f3081e1012091c0f305de261c188860f0aa626142618541130243fc4a885e7127a0b2c4538489024625fc092863500e62c22092c57b0aee249c24a89888247122426183f908961cbc40284eb082903ce092893d131604e40a9849301e612f41c189870bba17ec3ae875b0d8a048a079c0f30277111c4c040f3827248043b286f112de03cc09d896e82bb15dc17d4153931604e44b7897f089a33b4453802902772614720892709fa257a09cc541000a057c4a88549027104964c5893d024a1504002815f12a201ec09cc54f130a1cec3d3838303fe397464e4125927a262c2ed92010eba1d6c3628125130a00a44538ced12fe124c1c1812392be2e2c0914125931624f4900875d0e7a1cc42ed8e41124e0c7c09c89890aee0bec09241398f9217f4104897f11ee260a092cb41114d048e331882903fe30f2086c4030f6e1e3c0f981931db9040e002920081fb07fc08040fb8926164a073cd7b0c0a3612071c2cd14b1037e249877d0252421c2558403002a28641a2839881a321043cd40cb9d8613fa063c57913c502d609490c106ce1402058c15d04d102b67678ea881570e0c2aa40a9877e1c8204fc1df130d026e68e8783056d025e49b8921040a255a048cfcb0c523f1a042cefb1f91020624587ca80fb10fc091406988e6196a031c15d1916074c299849d09420ce4193826b16d501861fd88c8809b100c0b688e517ba0c5a022c0a71afd010e428830d060501062e084f9085100f624b8323014a06a454f4035819e091402087548063027c144402782be1d42006c22b0b7d00260048f7f001a010c013400d801a433c1b283a5006a3f9c0188d63007a0ee41db8ff11fda088405a4043801a433c011803d1d1600c46b180091efe319463380431d5e14b40678e151fbe0f943a48b21014d010e0308feb07da00d47f383510c8a1b8c24f83c8806b4894006403180123dfc0a4910f00123dfc0f08fed1fce00c48b78fb1027200f474580d500d601847f58351009a023402180350c79010e0308feb06a200f47458411009a010c1bd80d5040203f401a866e80871bac01ac6c1010900c6018803d1d163fb47f3841100c23fac1a8804d1fe20ed48a78e1506ea1b94374867101623a8c3ab8fef1ea211b41f4403180c200247bf8c6518ce125c18383e8801b00c40048f7f001a01847f58fe906a600f4745812f1ac604cc01f8fed02ca0ec470a80ad07c61a147378fe6806300247bf800d038a3fa40188fed085a12c47f7403180123dfc099800d9fd200247bf8f01001a00c421881491fd900c60068f011fd200c47f780091efe00f474581491fda099c06840319fd201847f58f01006a19cc935853108b2467c8a0800d00123dfc0e3803106663f64022804300c61aa47a84063807a3a2c18c8cd31c2a014403980a6808b00247bf81c706663f6401e8e8b01aa05e40228b271ea101160bc80091efe00f47458091031e27cc70a8fdf008a032c04d40319fd201847f5835307d63c04018839f006a19cc93583cb0afe3fca021c0090ec23dfa01acf01007a3cb47454031807a3a2c37990d31e5900367808fe900c23fac01e8e8b1ac600fc01a8031001a39fa018c0350062358c78080611fd63fa41f583b31fe200f474580d500c23fac04683e30086385406381bd19ad00d67808fe900123dfc2198026806300f47458f0101aa01847f58fe907d600247bf8fe7187e05ac013c0df1fdd003637986f721a6193c0548dea8013025c031800900c23fac01e8e8b0102003470a80c90ed61954328849b22ca009c36e806900623c02006c09700c6003400481b500c23fac01e8e8b006a3fa40ce810300fa45940718c3e806b00d4055407d80c600f4745800d1fce013400481b500c23fac0ce8103231646fc03e4081815601847f5800d1fce0d4401e8e8b00120fb407d8e15006a3fa479280e680fb01f473f80811ac500d60308c6518ce00d207dc3510ed6382c1e44035a19e0d9401a83e50c46065c0e140e780c601847f5800907da06d4046806f033a4932055c0611fd600347f38351001200f47458f5108c2095434380ab02cd038e09b813b054102d62a88456812f3fb425a8008810304ec0044063852a3f7c2ca82a31fe5010e2cb859101c500360e8803d001a443c0a7400da21e010c7a8800d08b2149a006c009244a3fa4252910f00863d4400680611fd60d4c05a910f1ac6018c7f880cd00d200241f681b5011a040c926918b24d60e7c1e6857f043900360e480910019018e1d981e28087358c01e8e8b00c23fac00484610e2900c609b8d62801b0a3c06240099fde018c0308feb00120fac7f483ef1fe600347f6803d1d1648947f38411008607341d290cf0a3e183401a80311fe22bdc0028124808700f40e88152801b3fb49128fe7076a0032004c0431fe6018c7f680090102358c04b80d1a21e3f9a04bc0431fe6018c7f6800907520ed47f4800d8a3e3fc2004c0431fe606cc0318fed1fde01847f5808d007a3a2c0048d63007e033400680e70c960a6c34c8333021a072c70a8f5102f606040cf400980863fcc0318fef03a200f40688009012e0a6c19981cd02a500260318fed007a3a2c035800900de3c047f492251fce104407d40d181a2090204bcfef00863fcc0d980611fd6023401e8e8b23fa1bf43608693021a)) (q (ReplayFast.packedGroup 6 0x1c8c36a80ff0e56062207fc11b0e3e1bfc3868813101a20441fe849b0ac203fc09c881a8313046c38f86ff0e1a20fc423883d07f6126c2b080ff109e04e610187e0823702240468b9f213221ca053c11b0272029c19d8c270b6e3d9a053c9c10ba621ac2a887e10c660f4c0c485912362029c2e0801f12b5062604680870116389c32e859116ae386a09cc191011a022c09c8799100e216424485d10f62213c1d788210bce0c44159884700e61f84252877f0fe504e630981890272069423f8489178a0da43c941a5811a022c0d28c9b12910696044808b0ed904e60c48553075e0224045813900221db40cfc331100506264e08615002a10f40c4857912921cac3678c1d1109062630a8015087a1fb439586cf183a1fd208dc61302361eac248881d0312226c42e872b0da21acc638863b112d06260c48897103a021c045885d0e561b44172826f02ce1ffa0c4c11b10e21eaa08dc81d0912022404385d1033e1ffc0d286170a3a1a4435c887b0312046c3f241a58ffe12240bc85790af6226c44b83d303ce2224786886f06da0e0c3f0839d10f5067e0cf816310f5067e04480870a761a2436681558e56217208dc087011609bc1c18896809b1484749404b888e17fc3ad87131ada0a8c2c3816b1d0e0e3c34f4007800e012c03d81030eba1cc400281a502aa15ec02684030236043439988e2823701ec081875d0e620a0412d84e1033d0136025807b0502001c081875d0af6046a003c04b00f600142ed857b045a0134025807b05020694190849302061d7439e85d70902285c46b84810ace001c521404d80960d040d2404b834a06cc0258549000a0a04081875d0eb61cf43bd81b510161204512804d080625241388007145106d646c8548809727942ed85fb0eb61dec3ae873d0af608b472081b3034a1204003832b1012285c50d804d0806012c4a441b382aa02bc14081b1918e0cac46241a5802215ec2fb81a50f462da20d2c0110af60a0463f86fb16d1067e0cd819482ab05e405780050af6390400284890ea22502093d2550519041e81683371f29037e5d68baf0c45015e21580571669005618880148137124c5548424812f17a42f6895880bb0e2c02e828c805b117c85f4015802a25043078553002a06940cf85410bde03cc3da8945072e0494039889f094a26cc222891f091225242bd80df100224fa00ac60f0aa606942a0802d130a005404b899a802b183c2a9802d130a182c2db85b5133612942228015160100b630585b7005a06cc30781a5033e16d487f8127013617441658541020e0554198896282ab03cc26180730d76005449641278c16183c0cf81a50b6e00b40d980f30a82041c039892b136624ca04dc54100e6041c4904097936626aa016c60b21fe183c8878553005a05540928747012e26140d285410b6a165c2c883491d7e049c258830517be0f642b7809b150a26cc549409b86c2087c04d83311599025e039860f21fe06c40d284c309c20db40cf8541012e13c439b86cb049225320d8c2cb034a130c1b6819f0c1e150416e86c90d5613c46b0860b0b6a16cc3078591036219b445f41b1863e0f8444641a786520ffc1db83b11fe9069630785530c1616dc0d381b3034a067c2f7860f0362150408389a8836711fc2118010836317bc03989308353324c00841a78bde069c498860f0aa60db40d2819f0a8217bc87f895913520b2c10287d6834f0c7c30585b30bde43fc0d481a703622f148a48993133a256421f87de836306c40d3910f21fe15a40aa41b18aa6183a0d3c60b0b662d120d2c5ef21fe282c1988a1a833f069c2f78947034a04940d3819f0bde0cc455c80f911e1069630580f50349069e30580f50b6e293c0d341af888a03ca0d3c19f034e16e20d4c62f0685069e0d3894101f2069c09288aa834f03cc2078011088212948b1419fa1fe24dc07a860b0b6e293c0cf41a58b6e293a0cfc60f0aa615042f790ff034a29f453d8011033d069630585b321fe03e443388a0833f063c03989c6833b34c46d884331b49065e2aa8589077904264368a14808b124c3be80550706042464980448277114409d41959292057c4324193897e12ea016c033005a16a42b4418f89861f8a0c6c41701ea1ea40ff8f3483070c3422e41818aee278a0bbc3d301b2309a0b6c4cf0801010e2f891010126010c008816d0656259a0b6c0f31a0209d41958373073a25a2021c5f10b9a004421e8d011a0e03cc2a0816d094a05dc2b2893f132625842618517059a1aec4ca86db131e0fdc0214177894a03cc4d48967128a264428b87c7135603e442888ae82db03cc4b885cf073a25e2049c09319320aca049c5531a0e11542a980930b1a17442f284a5087a004460e870b0cce0fe48bd836d21c613043a982cb01e6458c4ac4093875e0cd42a9843d01e60acc25285e502da251c1cb831108aa1824049893f0b6a2d1c785416d8ba2179425283af056603cc2a9843d062211543048073002216dc2da8c1d21c613fc065870b0e3a0db4927821317264384017899312521dfc4ca81f5002a0f0c84c898e8133125c0d28099196a369a018c323006105ae2ef89ce82cf1f340c64165912a00a20a9cf630e0903ee3e280fa82731f1426c40f392be048c0798125065625ba092c3211bd9048e091896f0656257a091c981114e24f4092897f01f2) (q (ReplayFast.packedGroup 6 0x4c47e740278fa600444c080b3095a009c6d890491fa64094849855b006904c6007874d2105047602485d501060f9c1418622822f03442a9801b803629a2077c10108ad03a6002833d093e28941958a1680c7018c08b40d18f0203a40688db3055a0b1418f87cd0baa0aac13c86250c460f840628d37165e3a42068c0490b2204c410881ff023a270c2a6853f0aa603bc18f87cd0baa188c0398ebd029604f41ed89cb185207441b580e7093e1dcc39487270d8a1dec68e80d081cf269c07389428263047418f85d509d214042dd876e823b13ec1f184e88227453c27440f1855a15b2074c31f058a0a242ea80e881df0c7c25740ed82622844111847c81d70c7c2ea84e901d301243b740e182061d743628005158e245c1148b5d1a1a07fc07a8f5d160903464a3866312d1032e10281608127024c4a040bb81262632059caf713022b6451880b3121101e68ae88b88027004c015835a802733dc1ad8ce7041e133443180790026040c3ae86c50cc63aac2ea85f30e1600142fb82db05c2169416480d10e9e3d4c2a68d3708ae12ac1b6909108262aca03cc35b0026040c3ae86c5099a30e40ff87c50baa17cc107884d00f218646b885c680f3133461c820f0fba07fc00981030eba1b14002884d00f21d0c09d854d1a6e030466d8421048e08c203cc4cd0baa17cc18085c70b8a0b244198428802712f42a680130bee115c3e98005061641aa009c5f708ae1f4c002854d20d617dc22b87d3002213342f981030eca1bc400284ff019609840c98cdb0056083c6b7801305ea45bc17881511982074405d87451b2e12e2026c10318de1d7201fc967000e248a009c5d5110d003e1c68ea500260eb41d8800f1e520e3403c804d034e3a9414f803f01d101361d683b11d4a0e34019804d20fe0fcc1518013001e03a47944013819e3a32007c38d001e0eb40708ebb071a01e40d380eb0372004a075c3ad1d4a00fe1f98e6280270a7c01f81b2801f03b407583ad19663a9400980790066003c17a818481d301e475283ad00de06e40d090d301d206d40db82eb1ff201e475283ad00de06e40d090d301d206d40cf914101a600cc121811320f60b8c77182350c62030c18c811c81d306e4659801301a600cc07880e901de3ca40898b4d05c6003c7fc41b9837206f47b280e91e5106d67b48f65075a3502043c087120506ce0438442834b021c1c941a1810e1bb20cfc0872499064682a89f520bd02f605e8236831303e435782de830f0ad43db417d8ba6154c304807310d616dc2da889521c62e4c24783d91eb105c622a801482c315ec11541559606245407c8648825f24646768b06824717ec3ae86c501ae1e4417040d78bf61d74362866311da035c55a40e7931e33b445640d781f22c6a064c0e71b05029e0fe81c104c63ef204ec087229e38ec85f916f221e014c7e490551d66029c8378f0320be0fc404e86550d2e035c835813702923c843968f9b0f16035421980c9050a1e1c0ea8cd72066096c19a828f058d035e13384b51e4204bc7cd40a7a17e008c06b914f221e42fc00f802300a6048c0539055027241ac0a481a1092e072c885847107d104e61d480f282473acc82a8e3b02f21e2c0bf8149025e071c7b0906b1e4205c413e845920ce433c82f83a908621be2053d0bf0046029c06bd0cf20bd029e85f80531d66443c82a803b003e0074010914f1c760d3c0538f9b0192035c7b081cb02e209f422c906707d60d1c1e440d7a29e38ec85f8021003a443c82a80531d66029c7cd80c90076035c091906b026e0584790412388221a9a053c14920d616a477f409da3164594295906b026e05f4790408d91f6252a045cf590b8215d201ec0f5007902261ec8c8f0309021e05380890eba040c3dc832f010d022604486cf0e561efa044c0870656201a043c087014e02243ea8bab0fa1021e04380a702061f0c043808b0baa21ac05381230f72178462c408b814e1f0c03d87da810f1f0c3ae809d011a1b3c09c8163030e1b3c35a80870116055413787b282731b3c0c38139107e1cac4084139814e01ec367873d18e20624002813910d616bc2d688e3014d04e6053807b02721e4c2458d25061601cc3f641398d9e1a2c04480870e560692046c75d0e7a1b3c053808d030e31c40c4813900f5061e40d872b109d023638e86cf011202340c881870e5606d209cc6111bae17f405380050d9e1ad4043808b063e0554137857b02720bca0c3c71d0d9e20fc3958190813b1efc3ae819f0baa029c3ae86cf0e561d6c389871d0d16172c044808d010e176c3ba881710d61e4c244818703a23af418587ed013a204c4eb8447094a06241aa8176833f1c74367868b0366067c2ea8089011a021c40387751096058c43581a5107d06ce2ea871d0d9e029c2e58089011a067c3f98775109621ac3cc89d710b2133c0d9419f8e56067a0dacb9f10950646044808d032106ce3678089011606cc40182d3100d06ce367872b0d8a1a2c044808710421e6467c853b03fe30e441f41a58a761e620c8c811173e205a0c4c9490e5621620aac7f30e561fb209cc817090a1e4a053c0a70f860cac3df411b9ede3d5c28a8f6a81ff387472a85151c91029e05380ff103a224c044808d0eea1c8c36a815481ff03fc40b801508aa21d4434887f062a1b4c395884a81ff005422a83110236) (ReplayFast.packedGroup 6 0x1ec081875d0e7a1cc400285db002605744d24093804e269c05a807b00260c845aa81030eba1cc400284e105aa21940498194816b268c014801281670c845aa40af86e603ca04ec0f91999004e04e801300873544021899880272554197801312e90276009897515960cac4768f4d03a603cc22882250eca1bc44488abe812727f41408b168027004c3c080928027004c04e89a7012602d4057804d002202cc46740af816a004c05b80b3015d02de4a485791375004e00980b5813a269c05a892d012602744d381030eca1bc43ae86cf000a0a0445e8ac5122a2c3c02682cd16ba2a74223889102f6099418e40b59376001c5204013813a133c073809d134e03cc2288093000a004c4678d971a55004e1c18493013a269c22880930026040c3ad87130eba1b141ab80e117161a7455f40b3813a269c2ed8093000a03f409140af8c2a02744d3812f030215e405780d1117633b44fb40af813a269c0498005158a0b340aa409d81260c340b880f3018e05c44c78093002a10f40b880f3013a00441868373016a005c4b2409d8176027405787c701f202ca057c02f1589022629484cf061603cc1a4810b017e054c614865d0a4a0222049c093016e02bc4d14093812602de05b89a68127250c05b846701a203340af920101261d72066c0b7099e039c1c183570e7607a452840b781e605c418880b7018f28ec51a8011005e380c52088b7148502de01780b701762c3c54587f1122902ee0b8802f160502de0b8898f02e2004418880f3002a10f41b980b50cf20b2c4aa40b592220e747018916816700bc48a409d805e2c3a049c8ad125a275c4d240598aae031a013c0b3012610f405a861f004e01648a780b3051a0274049c02722de009c02c861d0baa187c8a790bf051a014c05d814d028e024c62a8b87016e30da05dc0590c3e0a34013861d0baa329462580df16f2052461580b783563cc2049c027029a024a059d16f004d029e14986a0812705045db40279e76009c1b78b52804f009c049861d0b5e189c06c4027804e03cc1b780ba804f024c30e85af004d024e30e85d50ba6175c2d780a701e602cc1b780b701760db41ec83e308ea1f4c65f8ccb170e0fc41d9835301262f7c548800702061c3c3ae86510e621b8c6b083ca8177138c1db83b1195902de1b780b301e618742ea85d70b5e4894867836308ea3cec6598bdf06e62bf205acf3b18a902ce2e985d706de1f4c66a40a78ba6175c1b787d316a502760798451162901662ca809d01e617542e980590aaa04545ac910f217e32dc011812919860ea43fb8cd880b3165c04e85d50b5a174c68d86270ade3c0c5ac815f00b2085477d8b36813b175c2e980f3016648942cb80a708ae0272059c0f30ba6175c2cb80b319860ec422b8cd88167165c2ea85d3022a165468d40a787760edc65b409d99660ee466c40938baa174c0ab408f828605248a7827e810f125c19180a504da021402c9167024e10640828b72810b0b041ef4079800a214a036c14d0139018e0fe80a704ba38aa02ec2150109013e4a48579123d012668f805c805f01242a98d07056600bc1888d7d002a05f43048011087a16d42ec90e306da0f6474d809f01260dac05d88db09921e34291404981a200be64c8e888037034400d402787b20362007c027005e003c2c58dfa805f009c02485d50b220d64614400f801e009c27b86611621009e0178553001e009c081802b0eca1bc427d820f042204ec027848f079e01e4316916f0022115c5fb85db1d423c3c24c8dd8809f00bc2a685db01a204ec00781ff004e040c3ae86c500561d6c3bd871d09f615040278011009a018c33182db05c2035c2d285a7093e3c542ac846480c7040c3ad877b1292365c0748d1d14560cac50d404f8956083c0ff84e10f8a03ec4268f1b22de0e9407a8d55027e16040a28d97069a36447cc905320ba0334117403586ba28b2017c5530a9a26bc2a0802f15622b444d98ac2805f15342a989af01a215041958ad915e226cc57440278aa6034400d802701a215340884027804e003c06881ff0a8217742fd875d0d8a00bc49d88db05b500be068800f004e154c01581ff0a8217742fd875d02761d9c37087650de213ec0f38f4b0a9a1574189800900da00bc2e486c50e161a2c2e580110cfa00d446a8a4d010227fa01ac6631406230c0318a06805f3ce41928938804f00ac00784fb03ce154c0ff89a7129600bc01382cb01c500be0078f4b0b91009e75c88b50312265a007c0270a160db42698033005e003c08080110056154c2a680d10b2e164405a910f07b20a1c3a080ef0fa6446412580c5013e1fec18982e3024239d444c8a1101da0be454881030eba3d7c3858724804f003c015855301a203bc01380830a021fbc2e084d10c4235fc2cb828704b2030c86284771e8e05bc5a7801f0ff1009e2cb84f5001e20c43bc810b0c420e1c1bf836d0aa604043e980ef0a9a0044015854101a2157c143803904b20f6407980b70186431472f84b108f20c4c7638ea11522365c07a8b311ebd003e2a683e30a02106c08083e3023a045c1f283dd0146023c2808a5501a6170408e914f005601242a980d10baa165c2c8876f04f603bc3e980d908ea009c318811f009e2d6c00780352115013e6968d5f1b3636ac6988db1033a07940278351037e021a01ac0cf001e)))) (q (q (ReplayFast.packedGroup 6 0x35fc019836d0ef207fc2d14019814a0c8c249873101ea1ff40ff8779006e35fc1b68d6112d5002e2a481030eba1c2c0798013089e000c39e8731000a001c55d85770bb605747a989e28007001c2a484e10086000c30181030eba00140ff87fd01ea168c1b6800b097603cc2fb845100f2059c265916f00c2115c284400b810a1a6a001c0430a92040c3b186ad0eba001400385f70032038401d855f09c2124c38e86c505c6022c126824f018a16a4090800307860f4c1e883d900260e042c08b8b001611ac232806502b620b40a6808e8007157c270808b049e16a421e824d018a06b4079825b1e1a15541d2809506da0df41c283e30b460f0401c860701a638cc0018de6812b124c07983e90146453c44082bd0321022e2af849301e6136c1438391032e04a4051914f07ba0f8c0fa8191080e0af201dc00709261844049859504e615cc2b8809507b2170439c8220803302ac0038019010e001c0608611091e0f4c07386b101d2007c04582730125006605580f300861524081875b000a001c2fb85cb22ce157c228801100c2223c0728459079e0f4c07380e90252176c22b801f00762f447ea9089211e256c10084e500320fdc168864081cb02ac060c54902061d7438580f30026113c7af406181e611442a481030eba1c2c27085f70aaa3c3426a83d30026113c030897081571844003831f018213a203dc995053222ca02cd1f112d5010e05580e500f6001c021805901ce03a400f80a312b61e3c07983f70a7a0e1449f40e9891e1d140bb40598a9202ac03d80e5119e004c081875b0e261d7438e8d9700b2135478688c907860ff4084846880b3016407940e7849e0462072c007010e01ea070c46f000d02ae2a48781000d01ee2a481030eba1cf43988007129206540ff80ab00f6068c274823f16fe0f0c012c3e5004a024a03dc54902061d74398819503fe1cf44a48577000e13140028d6106da131c070807b18de10f40d440e182061d7c07280128157152400281030eba1cc44a48d6106da06540ff873d0aee001c26284c7063e04ec03dc7bb0361016600980590656286c2248a1480b328a4224897280872024195880a800f001c02c80e100f6040c3ae86c50086252445f866313b9010e27080e100f6040c3ae86c50b96039c4918043033603a46868e2d0156004c381892a81d3038403d816901c201ec02180e9136e02ac00980f302061d6c389893108922502055c0050bee0f4c08684cb11ca100c78680ab00660b5c2da8edd05862d3c18440e981c2138403d804301ce066c081875d1dae13ac32189b881cf247c070807b02061d743628663124501662ed80590026038403d81030aee1d7c072c5cb16590166070807b000a040c3ae873110ca15dc27080591682066a071c4750025035e2ef848c8173100c8ae87b70a5e02e41b6897d01ae13b2070c0071246001c070832b1369038627080e10d8a198c195892481c31d74081854881bf028410c40d7898207e2066c7b71192004a01ec66323e207fc01e4027804e116a063c02709bd0306013876e817f009c85c40bb804e039205ac02721ad02ce01388e68143009c0f84093804e188a022c8d3143a390c51f403f94b216c46c0402d804e318a00dc0f70089003e01f85f701e6024c22880110052003c0af801b014200b442d40a182be114400880a10102265417489288143057c42d88b30af2227204cc48f0025013e48f89d7113d00b62fb801b009d003e079803f08a217dc267809901a2003c87188dd062600b4860885720bd026601f80990bee00a40f38078813300fc418803f165e0f6474d4093807e02cc04c854d0126133c61c9111025213ec0ff85db0a8217dc01480f303ce45bc00985f5016a3c14110843d07ee17e43ae86c50e3a02dc9288507078602ec41680a08177004c242846508d6365c0ad82e10b4205fc0a589c8816f164473340b5804e2e4c88884cf1e9618447a7845b249e10743ce8e66816700fc04980990a9a17dc014838300aa355c2838d19020217d448d4099804e00fc06085f7012600a426b8ed9172605b404c85c10b7616d422d80548133100401f4093807e17dc00d800f02d901863b286f100c2127c64588a8807f152401f819880b3009c435403f80b2024c198803e812701ec4ab407981e611444e9801280b303cc0138451063e016460587650de22cf202cc8350025010e01380b2805b03cc016854704ad00b62a08bd503fe26bc0028959193a251a009c04312ea0164017801500260c8401681dd06220d2c10a89a305aa0264433814308c500b6009805900f2219c016818280f325d4021c32f00b2010c4aa4059812601e4009805900522bac1978a8a80f3269c2a48059934e02dc0038079016e269c0098059016a14fc1e38010816f004c05b80bf017600ac56240bb802602dc4d381030eba1b1405d80bf016e004c0158a40817f004c05b8079134e040c3ae873d0e6200142ed815c816f2764049832b13cd01e60498079016e1c5c4f340b7934e004c0148007016b024c575832b158901e60098079012611bc576832b159101e605b80b5158a00444d381030eba1c2c3628731000a176c0098a17156a0634113844d00f2169427340b7816e004c4d381030eba1b1405dc6630cb247c205bc0930656289205ac02b0025024e013801306422d5404989a7016a) (ReplayFast.packedGroup 6 0x9425b8035000e012c2bd800300a6153407085e30092009402087270ef618ac2be890f0059014e01a8007009615ec0018049008225740164049801e15e40258045800e00d2020c0410092011400740498af215dc025802b000501163088041008a000c2bd80bf009501160148040805b004c04280b902f200d4003804b0af615e4001800f004a0cc40418045015a03842f180070dce1e14315857d1cce022432e82530dad009625280a48043022c0e98078803b443c012801d009204ac01685910b2e42fc8b7802100a6015c782910f004a0074024812b005a16442cb916f217e008402b8239229e00bc03180f300d60e5c2228fcf1ffe410c0538e4680d726a4498899306e611047124063803a00b401780f30a820044495898d021e266a02bd14f0c0a115411c80f3005e002402b8063135215944c9406381e61ef41cb902d1c6e418414b86a080af2674495898d13360abc1b98515209d01461cb80f2805b00940168e88809318dc0a68e02805b00740128015029a115407990bf22de453c7018011004204ac11c806d005a02a44b4833112b100b621e802f0afa16541288063005a1514497402d883e267200ec01d00e6053400a401d803a0094887802f217e45bc8a780210046014c867802d0b2a19a402884270091014629c806d029a0efc08840498cd214e4024402d8b320564143837701e20fa200ec025221e00bc2a88597217e45bc095914f01d2008400e805302b20a1c1458c85005a015c024c0f3026a215c33387ad033100b685f801f0042181431c808f1dca05bc0618149026e453c8878259005a05bc0478638805b073c3c78174804b17c46838551217e00948b7914f00420c3c153860b026e195a012c05300a200bc10a85f10aa2165c095830f0c1610f409b8149004a030c14784b1005a0bfc1a49119124a018c1958922805b1e847e18e851dee3ddc7e383f101aa10cc0d24025861e17c43058137004208dc32b400d859a0b2c035400781d20c7c068804901d6009427484bb005a0f6c0068f0d0aaa001a006c31f01a20b1401284e9051207fc04d80110006003c2bb8ebd03b60ccc6d98541001900b601680930c2635fa012c31f07ba0092024c09b063e0b14068804900460f8c10640eb8136115a074d16f0225026e0398ebd063e04f40a5809a81cf074c0c54003800626b2022c003008900fe001803e80bb000c02e4035800600d2046c0030119039600182e681c3000c4d740db80063bea06bc00304ad034e0018900819b000c06d40c58006217a060c0031a4d02e6001881e816b000c54440ab80062b0a052c003147d028e0018aa4812b000c45a408b80062302042c0031439020e0018a0e8103000c51c407b800627e203cc00313dd01be00189de80d7000c52c406780062af2032c0031209018600188f480b3000c4b6404f800627ea026c0031341012e00189be8087000c49a40418006234a01ec003129500ee00189128067000c4cb40198682004a007c0031361002e2a280f2800f0b640794003801e000c003896700160cac0dd89768017000c00388af0bb61224079845113d2266a003c0070fba002c00781030eba1b1400c81ff05c203d416d85a509260e0c02a804101990066080800b81e604ec3ee8c0b0eca002c45483151155002e09d80070fba002c11481ff001e302c3ae80f30b9633b41958971003226544eb80eb125100661858c0b0eb61c4c3d385db0aae133c4c6804b094a0d5447180128017001c4518ced12c1001e2fb800b005224e4195893b000e003c081875d00160e0c39d85cb01a2013c4a485fd01060434648801312820f0c0b5400b80062512003c003128a001c3ee889e800f24e40018945127e11340bc85cb18161d7438e84830656004c49d80d1009e252426791b10afa27144a040058f6e004a001c0f300861524081875b0e261d7439e86c50e620014003825b0016123c00c861506e235640ff8207000613146b0836d098e00cc01d87b7030e2e2c09d80f507860b742cf82d1053a01ac037843b108500ee00880188067000c2a481030eba006402180050e6235841b6800b0d8a47c407a87b70021000e021854902061d7400186cf0d8a001c019807b0a92040c3ae86c5008600ec8f880f5000e001439886cf0006006430a80330016019c05c85f30912247201dc0070a92040c3ae86c50d9e010c0018019006612244794033807a25aa00cc00300861524081875d0d9e1b140038019006600ec01e8ac0807700ec0198003116500ee02180330032002c0018549000a001c09d8ac101022bfc0b18037865625ca00cc0f3008600642bb8cdc8033000c021854902061d7436280590a92040c3ae800300861b1400c866312d5006607a80190006001c0ff87a9116500662a481030eba1c2c079887d0016123c3098003000e060400c8abb065602d44b840198a92040c005800303021d94378800700320cac0b1800312f5006600381631546074c628400b81e6010c2a481030eba1b143ad80130016198c00c803701ae139466e40378032000c0c0899e8033010c2a481030eba1b1400586cf000e00f40018615003224342a481030eba1cc400284ed06da010c3ad85db11d100660098485098a22ca005c0430016001c2a4800502061d7400180191e9a25ac019c577009a152200cc4930646029400c852f03ae)) (q (ReplayFast.packedGroup 6 0x3c00e845d150607dc0154001800e0004007800522de00544e8800d025a04cc008805b0242005c00f800a8023003c010916f08ba037c1768e6a800307fc00280150022003c01084e113a2085425d8603025245bc22e80030a8216440068121025a04cc00d80790032086426e8099217602cc00080248033016c00d800509c2003c25d916f002a2744094800d042a00647354025994622ca00cc005026604b40078121000613842cb8015004244640188f130002006200dc00f09c212ec002802122de1174001801513a204a42cb80df00b60034099812d0242005c00f80198036041c01a80af0415005e02d821506461c02006c00f097600848aa916f0006165c22e8603042a00340a780170142037c17f8237223200c4012401780ee003a006c00f13b6008401380170869001600e8005001a0e9401780190b6e0f841ec80d901c600a42548d9101064172014c019004200a2002c00d003216dc00e83a5000a0f841ec80d920d2127c0714035a0560cdc7c94033a0ba18a4830402f805e362c03e904e805f04e40418d888007341c001400b8016022a016c0c9000500ae06e80028053002c09a402580164312011c30f000500862f880028037002c45240198c16000a00bc00303d6017c2ae80bd0be202ea00ac4550005003e744800b80060c4400180170006003c0088013003200544c9802f00e62644494800b031d0056001800f0022006c00a802f0045005600180210bda004c00d8019002a10f438487110e261b2c71c88b1094a0144718402180060094009801b0032005421e800f0042254c4ac88a1012e12940288efd11050086001802f000645f42a0800f0022004c00d8019002a10f401483f900461c243898021094a00ac21b80cb00a226a2015c0030e261dec0098019002a10f40398021094a152c49189310a1a20a2014c003002645f42a08019001e00444c9899100e6063c49440238006006400a843d004500960018017801e006c00c8015087a22ac4c68963002e02bc003899a804745ec44180af115d007600e800280030fa4000806d00d2018c063401f803e008c0b78129000300046fb8085231100862f185e51339006e09280028033000c09280190746000a00cc0030032003c00d802f146d006e0018019005e28f44688a470e6a0144001848b002a10f425291611c610066001800f00220c44701801900e602bc4a08021094a006a010c57b0059006e0018015087a26f42f280a68033003c49f40139c06000a007c1710005003631b8002800f00bc001c00301ad00166c79051010a416a001c005001a026c00384bd000615ec00780db0025003e00680d309020062003c00d0136010a002c0070042001438381ed001e017c76c8b9314aa003401a8401004a02dc00d4025801a008476c800522de2e4c888812923aa03840a2841d025a01340288511004e0bfc2fa4021801e04040064005801a003c7ae8025001a003c01084fb000a0c6c24f84f7172614fc06980e100d63b2c1e18c5f1e0a0fdc21e84650e3e43ac37f80291622003c27b8075222204a40ff853f01c249442c880ff02360b840bf80948053015c0524025801a003c010853f00a90086007879f0019003e08a800f001a026c001857b0085003e007800d0136038400184c301b613bc39b86cb042a155407083a51fa200f40288cf90169004e01e86c700b1003e006809b0616155408a805c801b00a4009832100560094014802100260c2c0068011104e001c007867521d60b6c0ff80db02ca1304054402b808201240494029811a004c0088021001e0c2c0158029001e00fa014c011001e00a4040402b81720292014c43f10010096040800f005a0292010c033009a0fe40098827001e00443e9823b11c20c840464013801e0314010832b12e2004c007897307f2004443c4013802625c4012801312e2209c00780d3019a19fc36c876912e5004e0198013004b02bc0148002804300b40554013802600cc01e8021001e0092010c0e500423334027402581a600ac056401380260cac0334013904e0114069800f0cea1c34195808f0ed202aa007c039004a0b3401b80070026000c2bb800f0c2a031419580af1cc2021c06686f4806f00e400980030aee003c2bd861500f6232c057803b1e1a038426185e3006e1f9c027403b87861ddc03140398026000c2bd806f0026000c2bb800f000e021c03080ab0146019c0e98038806f0b3401240138052004c012803b006e02aa01dc0c5007601841958064807703e43b487c70e16028c39480888027004c0078579000e01bc027807b004a00a407287c68073027401240138066004c01480250fa6133c01c80ab007602c400b806306da3b2c2804039804a02343e38058805703e407340139e9600940158059012a00cc00980b10131004e26788631a1a02c436180630d9a15d411f824f179a056c0298013009600e205ccd81016902b6016803a8153387c06090ae807f034c5b3803e814f0144785408f80c203e4033405780a2161a029c05300ae004a046c08d0129022e477832b11fd022625281af191502161d680f281070ec4079407d876e03ca03cc459081901b622c817280d711640ba401388f6004a031c3d30025015e1ea801280a71024009404b8816004a024c491002501063098012806b00bc014402d890e01f2012c6151b42) (q (ReplayFast.packedGroup 2 0x2c00383e306da165c2c883a50a82000421e809f012200240168d9519e616143504009801240c425390351c5616141fa82b88013003c17180cf00fe1914323864d2286467c3608071008e0a4400491191c45002e0078003001616441d2800703de0214019400b801e007400185911b2a001c3148d90800f) (ReplayFast.packedGroup 0 0x3c0118013000a003c00e8003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33753 : (runProg 6 (evenMask 217) (s33753,get4 s33753 0) p33753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h31 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4254 u90 90),Z7615,(R u1 Z4 1)⟩,⟨Z873,(R Z5314 u90 90),Z873,Z873⟩,⟨(R u57 Z2100 57),Z6248,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3105,Z6938,Z3105,Z3105⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4602 u107 107),Z7817,(R (R Z165 u12 12) u20 20)⟩,⟨Z1116,Z5471,Z1116,Z1116⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6462,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3445,Z7078,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z470 76),Z4986,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1389 u95 95),(R Z5759 u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2611 u118 118),Z6730,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3663,(R Z7217 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z661,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z661,Z661⟩,⟨Z1746,Z6074,Z1746,Z1746⟩,⟨Z2837,Z6833,Z2837,Z2837⟩,⟨Z3883,Z7415,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4315 u93 93),Z7665,(R u65 Z22 65)⟩,⟨Z928,(R Z5342 u90 90),Z928,Z928⟩,⟨Z2177,Z6296,Z2177,Z2177⟩,⟨(R u126 Z3209 126),Z6970,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4906 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1148 7),(R Z5516 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2405 48),(R Z6542 u28 28),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3500,Z7120,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5058 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1542 126),Z5942,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2646,Z6750,Z2646,Z2646⟩,⟨Z3739,(R Z7255 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z699,(R (R (R Z5163 u20 20) u84 84) u107 107),Z699,Z699⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6114,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z6862,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4099,Z7466,Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4384 u93 93),Z7712,(R u1 Z38 1)⟩,⟨Z1032,(R Z5391 u90 90),Z1032,Z1032⟩,⟨Z2244,Z6350,Z2244,Z2244⟩,⟨Z3327,Z7012,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z328 71),Z4935,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R (R Z5555 u93 93) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2507,Z6644,Z2507,Z2507⟩,⟨Z3550,Z7152,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1649,(R Z5990 u28 28),Z1649,Z1649⟩,⟨Z2666,Z6775,Z2666,Z2666⟩,⟨Z3806,(R Z7297 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5208 u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1844 u40 40),Z6168,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),Z7518,(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4431,(R Z7753 u28 28),(R u65 Z70 65)⟩,⟨Z1080,Z5435,Z1080,Z1080⟩,⟨Z2310,Z6404,Z2310,Z2310⟩,⟨Z3386,Z7046,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),Z4960,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5612,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2560,Z6710,Z2560,Z2560⟩,⟨Z3619,Z7181,Z3619,Z3619⟩⟩,⟨⟨Z620,(R (R (R Z5105 u20 20) u84 84) u93 93),Z620,Z620⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z6807,Z2735,Z2735⟩,⟨Z3861,(R Z7360 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z811,(R Z5235 u100 100),Z811,Z811⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6208,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u57 Z3022 57),Z6909,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4171 u20 20) u84 84),Z7580,(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4260 u90 90) u93 93),Z7622,(R u1 Z9 1)⟩,⟨(R Z885 u20 20),(R Z5321 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2126 121),Z6262,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u128 128),Z6947,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4615 u107 107),Z7828,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5479 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6478,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3451,Z7096,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z481 76),(R Z5000 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1393 u95 95),Z5766,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2620,Z6735,Z2620,Z2620⟩,⟨Z3707,(R Z7228 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5134 u20 20) u84 84) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1758,Z6090,Z1758,Z1758⟩,⟨(R u120 Z2852 120),(R Z6840 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R Z3939 u107 107),Z7427,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4330,Z7684,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z5347 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2187,Z6308,Z2187,Z2187⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6978,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4911 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u63 Z2413 63),(R Z6562 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3506,Z7126,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5063 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1556 31),Z5960,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2652,(R Z6754 u28 28),Z2652,Z2652⟩,⟨Z3759,Z7268,Z3759,Z3759⟩⟩,⟨⟨Z703,(R (R Z5178 u20 20) u84 84),Z703,Z703⟩,⟨Z1820,Z6124,Z1820,Z1820⟩,⟨(R u121 Z2949 121),Z6867,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4114,Z7472,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4388 u93 93) u107 107),Z7727,(R u1 Z42 1)⟩,⟨Z1049,(R Z5418 u93 93),Z1049,Z1049⟩,⟨Z2250,Z6358,Z2250,Z2250⟩,⟨Z3353,Z7019,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4940 u90 90) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5562 u93 93),Z1235,Z1235⟩,⟨(R u57 Z2518 57),Z6652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z7157,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1657 u95 95) u128 128),Z6002,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2680,Z6782,Z2680,Z2680⟩,⟨Z3823,Z7308,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z742 71),(R Z5213 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1893 u38 38),Z6176,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2965,Z6893,Z2965,Z2965⟩,⟨(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7529 u28 28),(R (R (R Z4144 u20 20) u84 84) u100 100),(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4483 u100 100),(R Z7763 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1089,Z5441,Z1089,Z1089⟩,⟨(R Z2319 u61 61),Z6418,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3413,Z7055,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4967 u93 93) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5623 u107 107),Z1355,Z1355⟩,⟨Z2576,Z6715,Z2576,Z2576⟩,⟨Z3637,Z7194,Z3637,Z3637⟩⟩,⟨⟨Z626,(R (R (R Z5110 u20 20) u84 84) u93 93),Z626,Z626⟩,⟨(R u65 Z1703 65),Z6038,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2744 u61 61),Z6812,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3866,Z7379,Z3866,Z3866⟩⟩,⟨⟨(R u1 Z825 1),Z5241,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6222,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3032 57),Z6916,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4182 u20 20) u84 84),(R Z7590 u28 28),(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4275 u90 90),Z7630,(R u1 Z14 1)⟩,⟨Z909,(R (R Z5327 u90 90) u93 93),Z909,Z909⟩,⟨Z2151,Z6278,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6957,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4642,Z7849,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5486,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2384 126),Z6492,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z7101,Z3458,Z3458⟩⟩,⟨⟨Z509,(R Z5021 u107 107),Z509,Z509⟩,⟨(R u76 Z1439 76),(R Z5794 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2629,Z6741,Z2629,Z2629⟩,⟨Z3715,Z7241,Z3715,Z3715⟩⟩,⟨⟨Z681,(R (R Z5151 u20 20) u84 84),Z681,Z681⟩,⟨Z1768,Z6098,Z1768,Z1768⟩,⟨(R u120 (R u104 Z2910 104) 120),(R Z6845 u28 28),(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨(R Z4058 u90 90),Z7442,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4340,(R Z7694 u28 28),(R u65 Z30 65)⟩,⟨Z958,(R (R Z5361 u90 90) u100 100),Z958,Z958⟩,⟨Z2198,Z6322,Z2198,Z2198⟩,⟨Z3319,Z6988,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4916 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1177 u95 95),(R (R Z5530 u93 93) u100 100),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6606,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3522,(R Z7131 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5068 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5969,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2658,Z6760,Z2658,Z2658⟩,⟨Z3776,Z7275,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5188 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,Z6138,Z1827,Z1827⟩,⟨(R u121 Z2953 121),Z6878,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7491 u28 28),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4400 u93 93),(R Z7744 u28 28),(R u65 Z62 65)⟩,⟨(R Z1070 u93 93),(R Z5423 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u48 Z2259 48),Z6376,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3372,Z7032,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z342 7),(R Z4946 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R Z5582 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2541 121),Z6668,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z7168,Z3594,Z3594⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1666 1),Z6013,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2697 120),Z6787,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3833,(R Z7322 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z758,(R Z5222 u93 93),Z758,Z758⟩,⟨(R u102 Z1903 102),Z6188,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6898,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),Z7550,(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4554 u107 107),(R Z7767 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5448 u100 100),Z1103,Z1103⟩,⟨Z2336,Z6440,Z2336,Z2336⟩,⟨Z3422,Z7060,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),(R Z4974 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z5648,Z1369,Z1369⟩,⟨Z2584,Z6720,Z2584,Z2584⟩,⟨Z3645,Z7202,Z3645,Z3645⟩⟩,⟨⟨Z647,(R (R Z5117 u20 20) u84 84),Z647,Z647⟩,⟨Z1715,Z6046,Z1715,Z1715⟩,⟨(R Z2767 u118 118),Z6817,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3875,Z7398,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z847 65),(R Z5248 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z6230,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6921,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4197 u93 93),(R Z7595 u28 28),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4284 u90 90),(R Z7648 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2162,Z6286,Z2162,Z2162⟩,⟨(R u126 Z3198 126),Z6964,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z268,Z4702,Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5511 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨Z3472,(R Z7108 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z518 u12 12),Z5032,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u31 Z1461 31),Z5874,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2635,Z6746,Z2635,Z2635⟩,⟨Z3732,(R Z7250 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z689,(R (R (R Z5157 u20 20) u84 84) u107 107),Z689,Z689⟩,⟨Z1787,Z6106,Z1787,Z1787⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6857,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R Z4067 u93 93),(R Z7450 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4371 u93 93),Z7706,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z5380 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2212,Z6340,Z2212,Z2212⟩,⟨Z3323,(R Z6997 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z317 7),(R Z4925 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5546 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6626,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3534,Z7146,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5976,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z6764,Z2662,Z2662⟩,⟨Z3789,Z7288,Z3789,Z3789⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5199 u90 90) u107 107),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1834,Z6158,Z1834,Z1834⟩,⟨(R u121 Z2957 121),Z6884,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4131 u20 20) u84 84),Z7505,(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4407 u93 93),(R Z7748 u28 28),(R u65 Z66 65)⟩,⟨(R Z1075 u93 93),(R Z5429 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2295,Z6392,Z2295,Z2295⟩,⟨Z3378,Z7040,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z398 1),(R Z4954 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R Z5596 u100 100),Z1296,Z1296⟩,⟨(R u121 Z2548 121),Z6694,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z7173,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5097 u20 20) u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1678 1),Z6022,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2722,Z6792,Z2722,Z2722⟩,⟨Z3854,Z7332,Z3854,Z3854⟩⟩,⟨⟨Z787,(R Z5227 u93 93),Z787,Z787⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6196 u28 28),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3018,Z6902,Z3018,Z3018⟩,⟨(R (R Z4166 u20 20) u84 84),(R Z7568 u28 28),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4582,Z7806,Z141⟩,⟨Z1108,Z5465,Z1108,Z1108⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,⟨Z3428,(R Z7072 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z459,Z4981,Z459,Z459⟩,⟨Z1377,(R (R Z5672 u100 100) u107 107),Z1377,Z1377⟩,⟨Z2596,Z6725,Z2596,Z2596⟩,⟨Z3653,Z7207,Z3653,Z3653⟩⟩,⟨⟨Z652,(R (R Z5122 u20 20) u84 84),Z652,Z652⟩,⟨Z1736,(R Z6062 u28 28),Z1736,Z1736⟩,⟨(R u62 Z2781 62),Z6825,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3879,Z7404,Z3879,Z3879⟩⟩,⟨⟨(R u65 Z854 65),Z5275,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2086 57),Z6238,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3092 u64 64),Z6933,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨Z4238,Z7608,Z4238,Z4238⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4255 u90 90),Z7616,(R u1 Z5 1)⟩,⟨Z881,(R Z5317 u90 90),Z881,Z881⟩,⟨(R u121 Z2115 121),Z6252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3107,Z6939,Z3107,Z3107⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4603 u107 107),Z7819,(R (R Z166 u12 12) u20 20)⟩,⟨Z1119,(R Z5473 u107 107),Z1119,Z1119⟩,⟨(R u62 Z2354 62),Z6464,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,Z7081,Z3446,Z3446⟩⟩,⟨⟨Z473,Z4987,Z473,Z473⟩,⟨(R Z1390 u95 95),Z5762,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2612 u118 118),Z6731,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3666,Z7219,Z3666,Z3666⟩⟩,⟨⟨Z663,(R (R (R Z5130 u20 20) u84 84) u100 100),Z663,Z663⟩,⟨(R u102 Z1755 102),Z6076,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u63 Z2839 63),Z6835,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3884,Z7416,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4316 u93 93),Z7669,(R u65 Z23 65)⟩,⟨Z932,(R (R Z5343 u90 90) u107 107),Z932,Z932⟩,⟨Z2183,Z6300,Z2183,Z2183⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6972 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5517 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u48 Z2406 48),(R Z6548 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3501,Z7121,Z3501,Z3501⟩⟩,⟨⟨Z531,(R (R (R Z5059 u20 20) u84 84) u93 93),Z531,Z531⟩,⟨(R u126 Z1546 126),Z5950,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2648,Z6751,Z2648,Z2648⟩,⟨Z3741,(R Z7256 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z700,(R (R Z5166 u20 20) u84 84),Z700,Z700⟩,⟨(R (R Z1814 u100 100) u103 103),Z6118,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2946 57),Z6863,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4102,Z7467,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4385 u93 93) u107 107),Z7714,(R u1 Z39 1)⟩,⟨Z1044,(R Z5392 u90 90),Z1044,Z1044⟩,⟨Z2245,Z6352,Z2245,Z2245⟩,⟨Z3337,Z7014,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z330 71),(R Z4937 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),(R (R Z5557 u93 93) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2509 57),Z6646,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z7154,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5992 u28 28),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2668,Z6779,Z2668,Z2668⟩,⟨Z3809,Z7299,Z3809,Z3809⟩⟩,⟨⟨(R u71 Z733 71),Z5209,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,Z6170,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7524 u28 28),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4434 u107 107),(R Z7755 u28 28),(R u65 Z71 65)⟩,⟨Z1082,Z5437,Z1082,Z1082⟩,⟨Z2313,Z6408,Z2313,Z2313⟩,⟨Z3388,Z7047,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),Z4961,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5615,Z1341,Z1341⟩,⟨Z2564,Z6712,Z2564,Z2564⟩,⟨Z3620,Z7188,Z3620,Z3620⟩⟩,⟨⟨Z621,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z621,Z621⟩,⟨(R u65 Z1698 65),Z6032,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2738,(R Z6808 u28 28),Z2738,Z2738⟩,⟨Z3862,Z7370,Z3862,Z3862⟩⟩,⟨⟨(R u1 Z814 1),Z5237,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6210,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6910,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R Z4172 u20 20) u84 84),Z7581,(R (R Z4172 u20 20) u84 84),(R (R Z4172 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4264 u90 90),Z7627,(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R Z5322 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2128 121),Z6264,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u128 128),Z6948,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4626,Z7829,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),Z5482,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u62 Z2367 62),Z6484,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3452,(R Z7097 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z484,(R Z5012 u107 107),Z484,Z484⟩,⟨(R u76 Z1426 76),Z5777,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2623,Z6737,Z2623,Z2623⟩,⟨Z3708,Z7230,Z3708,Z3708⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5136 u20 20) u84 84) u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1762 u100 100),Z6092,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2855 120),(R Z6841 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R (R Z4050 u20 20) u84 84),Z7436,(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4332,(R Z7689 u28 28),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z5348 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2188,(R Z6310 u28 28),Z2188,Z2188⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6982 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z5524 u93 93) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R Z6568 u28 28),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3517,Z7127,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5962,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2655,Z6756,Z2655,Z2655⟩,⟨Z3760,Z7270,Z3760,Z3760⟩⟩,⟨⟨Z704,(R (R Z5179 u20 20) u84 84),Z704,Z704⟩,⟨Z1821,Z6128,Z1821,Z1821⟩,⟨(R u121 Z2950 121),Z6870,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4115,Z7483,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4391 u93 93),Z7728,(R u1 Z43 1)⟩,⟨Z1050,(R (R Z5419 u93 93) u100 100),Z1050,Z1050⟩,⟨(R u48 Z2253 48),(R Z6362 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3355,Z7020,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z337 7),(R Z4942 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5564 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2521 57),Z6658,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,Z7159,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1658 u128 128),Z6004,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6783 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3824,Z7309,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z746 71),Z5216,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1894 u38 38),Z6178,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6894,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4150 u20 20) u84 84),(R Z7530 u28 28),(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4494 u100 100),(R Z7764 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1092,(R Z5444 u100 100),Z1092,Z1092⟩,⟨(R Z2320 u61 61),Z6422,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3415,Z7056,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z427 65),(R Z4969 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1358 31),Z5626,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2579,Z6716,Z2579,Z2579⟩,⟨Z3639,Z7195,Z3639,Z3639⟩⟩,⟨⟨Z629,(R (R (R Z5111 u20 20) u84 84) u93 93),Z629,Z629⟩,⟨(R u65 Z1704 65),Z6040,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2745 u61 61),Z6814,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3868,Z7380,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),Z5242,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z6224,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6918,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4184 u20 20) u84 84),(R Z7591 u28 28),(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4279 u90 90) u107 107),(R Z7633 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2157,Z6280,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6960,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4643,Z7850,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5495,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6508,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3469,Z7105,Z3469,Z3469⟩⟩,⟨⟨(R Z514 u12 12),(R Z5027 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5802 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2631,Z6742,Z2631,Z2631⟩,⟨Z3716,Z7244,Z3716,Z3716⟩⟩,⟨⟨Z683,(R (R Z5152 u20 20) u84 84),Z683,Z683⟩,⟨Z1770,Z6100,Z1770,Z1770⟩,⟨(R u120 Z2911 120),(R Z6846 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R Z4059 u90 90),(R Z7445 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4348,(R Z7695 u28 28),(R u65 Z31 65)⟩,⟨Z961,(R (R Z5373 u90 90) u107 107),Z961,Z961⟩,⟨Z2207,Z6324,Z2207,Z2207⟩,⟨Z3320,Z6990,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4917 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5542 u93 93) u107 107),Z1182,Z1182⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6614,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3524,(R Z7135 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5069 u20 20) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u31 Z1574 31),Z5970,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2659,Z6761,Z2659,Z2659⟩,⟨Z3778,Z7276,Z3778,Z3778⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5193 u90 90),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1828,Z6144,Z1828,Z1828⟩,⟨(R u121 Z2954 121),Z6879,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),Z7494,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4402 u93 93),(R Z7745 u28 28),(R u65 Z63 65)⟩,⟨Z1072,(R Z5425 u93 93),Z1072,Z1072⟩,⟨(R Z2266 u12 12),Z6378,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3373,Z7033,Z3373,Z3373⟩⟩,⟨⟨Z387,(R Z4950 u90 90),Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5588 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2542 121),Z6672,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z7169,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5092 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1672 1),Z6014,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2703 120),Z6789,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3835,Z7324,Z3835,Z3835⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z5223 u93 93) u100 100),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u102 Z1905 102),Z6190,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6899,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4158 u20 20) u84 84),Z7561,(R (R Z4158 u20 20) u84 84),(R (R Z4158 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4555 u107 107),(R Z7768 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,(R Z5450 u100 100),Z1104,Z1104⟩,⟨Z2339,Z6442,Z2339,Z2339⟩,⟨Z3424,Z7061,Z3424,Z3424⟩⟩,⟨⟨Z436,(R Z4975 u93 93),Z436,Z436⟩,⟨Z1370,(R (R Z5663 u100 100) u107 107),Z1370,Z1370⟩,⟨Z2586,(R Z6721 u28 28),Z2586,Z2586⟩,⟨Z3647,Z7203,Z3647,Z3647⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1726,Z6052,Z1726,Z1726⟩,⟨(R Z2769 u118 118),Z6818,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3876,Z7399,Z3876,Z3876⟩⟩,⟨⟨(R u65 Z849 65),(R Z5256 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z6232,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z6922 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4199 u93 93),(R Z7596 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4291 u90 90),(R Z7649 u28 28),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R (R Z5335 u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2164,Z6288,Z2164,Z2164⟩,⟨(R u126 Z3199 126),Z6965,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4715,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5512 u93 93) u107 107),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u48 Z2402 48),Z6528,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3488,Z7110,Z3488,Z3488⟩⟩,⟨⟨Z519,Z5043,Z519,Z519⟩,⟨Z1464,Z5894,Z1464,Z1464⟩,⟨Z2637,Z6747,Z2637,Z2637⟩,⟨Z3733,(R Z7251 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z692,(R (R (R Z5159 u20 20) u84 84) u107 107),Z692,Z692⟩,⟨Z1788,Z6108,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z6859,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4068 u93 93),(R Z7451 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4374 u93 93) u100 100),Z7708,Z35⟩,⟨(R Z968 u84 84),(R (R Z5382 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2213,Z6342,Z2213,Z2213⟩,⟨Z3324,(R Z6999 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z324 71),Z4929,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R Z5547 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),Z6628,(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3545,Z7148,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1643,Z5980,Z1643,Z1643⟩,⟨Z2663,(R Z6769 u28 28),Z2663,Z2663⟩,⟨Z3799,Z7289,Z3799,Z3799⟩⟩,⟨⟨(R u7 Z720 7),(R Z5200 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1838,Z6160,Z1838,Z1838⟩,⟨(R u121 Z2958 121),Z6885,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4132 u20 20) u84 84),Z7508,(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4408 u93 93),(R Z7750 u28 28),(R u65 Z67 65)⟩,⟨Z1076,(R Z5431 u100 100),Z1076,Z1076⟩,⟨Z2297,Z6394,Z2297,Z2297⟩,⟨Z3382,Z7041,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z402 1),Z4956,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5608 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2550 121),Z6696,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,Z7174,Z3613,Z3613⟩⟩,⟨⟨Z599,(R (R Z5098 u20 20) u84 84),Z599,Z599⟩,⟨(R u65 Z1689 65),Z6024,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2723,Z6795,Z2723,Z2723⟩,⟨Z3858,Z7336,Z3858,Z3858⟩⟩,⟨⟨(R u76 Z790 76),(R Z5230 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6202,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6903,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R (R Z4167 u20 20) u84 84),Z7571,(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4583,Z7812,(R (R Z162 u12 12) u20 20)⟩,⟨Z1110,Z5467,Z1110,Z1110⟩,⟨Z2346,Z6452,Z2346,Z2346⟩,⟨Z3430,Z7074,Z3430,Z3430⟩⟩,⟨⟨(R Z462 u12 12),(R Z4982 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1381,(R (R Z5678 u100 100) u107 107),Z1381,Z1381⟩,⟨Z2602,Z6727,Z2602,Z2602⟩,⟨Z3656,Z7208,Z3656,Z3656⟩⟩,⟨⟨Z653,(R (R Z5123 u20 20) u84 84),Z653,Z653⟩,⟨(R Z1737 u38 38),(R Z6064 u28 28),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u62 Z2790 62),(R Z6829 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3880,Z7409,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z856 65),(R Z5283 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),Z6240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6934,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨Z4240,Z7610,Z4240,Z4240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4256 u90 90),Z7619,(R u1 Z6 1)⟩,⟨Z882,(R (R Z5318 u90 90) u107 107),Z882,Z882⟩,⟨(R u121 Z2117 121),(R Z6254 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3117,Z6940,Z3117,Z3117⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4607 u107 107),Z7821,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1124 u118 118),(R Z5475 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u62 Z2358 62),Z6468,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,(R Z7085 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z477 76),Z4989,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1391,Z5763,Z1391,Z1391⟩,⟨Z2613,Z6732,Z2613,Z2613⟩,⟨Z3668,Z7223,Z3668,Z3668⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u102 Z1756 102),Z6080,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u63 Z2843 63),Z6837,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3885,Z7419,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4319,Z7682,(R u65 Z24 65)⟩,⟨Z935,(R Z5344 u90 90),Z935,Z935⟩,⟨Z2185,Z6302,Z2185,Z2185⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6975,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4908 u20 20) u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1158 71),(R Z5519 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6554 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3503,Z7122,Z3503,Z3503⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5060 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u31 Z1554 31),Z5954,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2649,Z6752,Z2649,Z2649⟩,⟨Z3756,Z7265,Z3756,Z3756⟩⟩,⟨⟨Z701,(R (R Z5168 u20 20) u84 84),Z701,Z701⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6120,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2947 57),Z6865,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4107,Z7468,Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4386 u93 93) u107 107),Z7716,(R u1 Z40 1)⟩,⟨Z1046,(R Z5395 u90 90),Z1046,Z1046⟩,⟨(R u48 Z2247 48),Z6354,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3351,Z7016,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z4938 u90 90) u93 93),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u120 Z1223 120),(R Z5560 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2512 57),Z6648,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7155,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1655 u95 95) u128 128),Z5998,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨Z2669,Z6780,Z2669,Z2669⟩,⟨Z3818,Z7300,Z3818,Z3818⟩⟩,⟨⟨(R u71 Z736 71),(R Z5210 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1885,Z6172,Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4140 u20 20) u84 84),(R Z7527 u28 28),(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z87,Z4462,(R Z7756 u28 28),Z87⟩,⟨Z1083,Z5438,Z1083,Z1083⟩,⟨(R Z2316 u61 61),(R Z6410 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,Z7051,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),Z4962,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 Z1352 31),(R Z5617 u107 107),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2567,Z6713,Z2567,Z2567⟩,⟨Z3632,Z7189,Z3632,Z3632⟩⟩,⟨⟨Z623,(R (R (R Z5107 u20 20) u84 84) u93 93),Z623,Z623⟩,⟨(R u65 Z1700 65),Z6034,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2740 u61 61),Z6810,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3863,Z7373,Z3863,Z3863⟩⟩,⟨⟨(R u1 Z817 1),(R Z5238 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6212,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6913,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4174 u20 20) u84 84),Z7584,(R (R Z4174 u20 20) u84 84),(R (R Z4174 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4267 u90 90) u100 100),Z7628,(R u1 Z12 1)⟩,⟨(R Z888 u20 20),(R Z5323 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2131 u107 107),Z6268,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3121,(R Z6949 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4630,Z7832,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),Z5483,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u126 Z2380 126),Z6486,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7099,Z3454,Z3454⟩⟩,⟨⟨(R Z491 u90 90),Z5013,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1427,Z5784,Z1427,Z1427⟩,⟨Z2625,(R Z6738 u28 28),Z2625,Z2625⟩,⟨Z3710,(R Z7238 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z679,(R (R (R Z5148 u20 20) u84 84) u107 107),Z679,Z679⟩,⟨Z1765,Z6094,Z1765,Z1765⟩,⟨(R u120 Z2858 120),(R Z6842 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7437,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4334 u107 107),(R Z7690 u28 28),(R u65 Z28 65)⟩,⟨Z943,(R Z5350 u90 90),Z943,Z943⟩,⟨Z2194,Z6318,Z2194,Z2194⟩,⟨Z3317,Z6984,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4913 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z5526 u93 93) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6602,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3519,(R Z7129 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5065 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u31 Z1558 31),Z5964,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2656,Z6757,Z2656,Z2656⟩,⟨Z3762,Z7271,Z3762,Z3762⟩⟩,⟨⟨Z705,(R (R Z5181 u20 20) u84 84),Z705,Z705⟩,⟨Z1822,(R Z6130 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2951 121),Z6872,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4122 u20 20) u84 84),Z7485,(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4392 u93 93),Z7729,(R u1 Z44 1)⟩,⟨Z1053,(R Z5421 u93 93),Z1053,Z1053⟩,⟨(R u48 Z2254 48),Z6370,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3357,Z7026,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4943 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5573 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2535 121),Z6664,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7161,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u120 Z2693 120),Z6785,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3825,Z7313,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z749 71),Z5217,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z6184,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6895,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4152 u20 20) u84 84),Z7542,(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4506 u100 100),(R Z7765 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1095,(R (R Z5445 u100 100) u107 107),Z1095,Z1095⟩,⟨Z2325,Z6424,Z2325,Z2325⟩,⟨Z3417,Z7057,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z428 65),(R Z4971 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 Z1360 31),Z5628,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2581,Z6718,Z2581,Z2581⟩,⟨Z3642,Z7198,Z3642,Z3642⟩⟩,⟨⟨Z632,(R (R (R Z5113 u20 20) u84 84) u93 93),Z632,Z632⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,⟨Z2761,Z6815,Z2761,Z2761⟩,⟨Z3873,Z7392,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z843 65),Z5243,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z6226,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z6919,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4191 u90 90),(R Z7593 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4282 u90 90),Z7639,(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5331 u90 90) u93 93) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2159,Z6281,Z2159,Z2159⟩,⟨(R u62 Z3191 62),(R Z6961 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4674,Z7851,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5499,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u126 Z2393 126),Z6512,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z7106,Z3470,Z3470⟩⟩,⟨⟨(R Z515 u12 12),Z5030,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u31 Z1458 31),(R Z5805 u107 107),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2632,Z6744,Z2632,Z2632⟩,⟨Z3719,Z7246,Z3719,Z3719⟩⟩,⟨⟨Z684,(R (R Z5153 u20 20) u84 84),Z684,Z684⟩,⟨Z1771,Z6102,Z1771,Z1771⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6847 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z4062,(R Z7446 u28 28),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4350,(R Z7696 u28 28),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z5374 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2208,Z6328,Z2208,Z2208⟩,⟨Z3321,(R Z6993 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4919 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1184,(R Z5543 u93 93),Z1184,Z1184⟩,⟨(R u48 Z2461 48),Z6620,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3528,(R Z7136 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5071 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1606,Z5972,Z1606,Z1606⟩,⟨Z2660,Z6762,Z2660,Z2660⟩,⟨Z3780,Z7279,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z714 7),(R Z5195 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1832,Z6146,Z1832,Z1832⟩,⟨(R u121 Z2955 121),Z6880,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),Z7497,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4405 u93 93),(R Z7746 u28 28),(R u65 Z64 65)⟩,⟨(R Z1073 u93 93),(R Z5426 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u76 Z2284 76),Z6386,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3375,Z7035,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),(R Z4952 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5589 u100 100) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2544 121),Z6690,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,Z7170,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5094 u20 20) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1674 1),Z6016,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6790,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3837,Z7325,Z3837,Z3837⟩⟩,⟨⟨(R Z779 u12 12),(R Z5225 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1914,Z6192,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6900,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4159 u20 20) u84 84),Z7562,(R (R Z4159 u20 20) u84 84),(R (R Z4159 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4559,Z7799,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5452 u100 100),Z1105,Z1105⟩,⟨Z2342,Z6444,Z2342,Z2342⟩,⟨Z3425,Z7070,Z3425,Z3425⟩⟩,⟨⟨Z440,(R Z4977 u93 93),Z440,Z440⟩,⟨Z1375,(R Z5668 u100 100),Z1375,Z1375⟩,⟨Z2589,Z6723,Z2589,Z2589⟩,⟨Z3649,Z7204,Z3649,Z3649⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5119 u20 20) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1734 u38 38),Z6056,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2770 u118 118),(R Z6819 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3877,Z7400,Z3877,Z3877⟩⟩,⟨⟨(R u65 Z851 65),(R Z5268 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z6234,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6924,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4219 u107 107),Z7605,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4307 u90 90),(R Z7650 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5338 u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2166,Z6292,Z2166,Z2166⟩,⟨(R u126 Z3205 126),Z6968,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4904 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1145 7),(R Z5513 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2403 48),Z6532,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3489,Z7114,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z520 76),Z5047,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5902,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2643,Z6748,Z2643,Z2643⟩,⟨Z3735,(R Z7253 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z695,(R (R (R Z5160 u20 20) u84 84) u107 107),Z695,Z695⟩,⟨Z1789,Z6110,Z1789,Z1789⟩,⟨(R u57 Z2940 57),Z6860,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4086 u107 107),Z7461,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4375 u93 93) u100 100),Z7710,(R u1 Z36 1)⟩,⟨Z969,(R (R Z5384 u90 90) u107 107),Z969,Z969⟩,⟨Z2242,Z6344,Z2242,Z2242⟩,⟨Z3325,(R Z7000 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z325 71),Z4931,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5549 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6632,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3546,Z7150,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1644,Z5984,Z1644,Z1644⟩,⟨Z2664,Z6772,Z2664,Z2664⟩,⟨Z3803,Z7294,Z3803,Z3803⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5203 u90 90),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1839 u40 40),Z6162,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2959 121),Z6886,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z7512 u28 28),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4415 u93 93),(R Z7751 u28 28),(R u65 Z68 65)⟩,⟨Z1077,Z5433,Z1077,Z1077⟩,⟨Z2304,Z6398,Z2304,Z2304⟩,⟨Z3384,(R Z7043 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z404 1),(R Z4957 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5609,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2551 121),Z6704,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3615,Z7176,Z3615,Z3615⟩⟩,⟨⟨Z609,(R (R (R Z5102 u20 20) u84 84) u93 93),Z609,Z609⟩,⟨(R u65 Z1692 65),Z6028,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2729,(R Z6796 u28 28),Z2729,Z2729⟩,⟨Z3859,(R Z7355 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u76 Z796 76),(R Z5231 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6204,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u57 Z3020 57),Z6904,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4168 u20 20) u84 84),Z7577,(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4590 u107 107),Z7813,(R Z163 u12 12)⟩,⟨Z1113,Z5468,Z1113,Z1113⟩,⟨Z2347,(R Z6454 u28 28),Z2347,Z2347⟩,⟨Z3441,Z7075,Z3441,Z3441⟩⟩,⟨⟨(R Z464 u12 12),Z4983,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1387,(R Z5753 u107 107),Z1387,Z1387⟩,⟨(R Z2607 u118 118),Z6728,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3658,Z7211,Z3658,Z3658⟩⟩,⟨⟨Z654,(R (R Z5125 u20 20) u84 84),Z654,Z654⟩,⟨(R u102 Z1743 102),Z6070,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2825,Z6831,Z2825,Z2825⟩,⟨Z3881,Z7412,Z3881,Z3881⟩⟩,⟨⟨Z859,Z5288,Z859,Z859⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6935,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨Z4246,Z7611,Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4259 u90 90) u93 93),Z7621,(R u1 Z7 1)⟩,⟨Z884,(R Z5319 u90 90),Z884,Z884⟩,⟨(R u121 Z2119 121),(R Z6256 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3118 u128 128),Z6944,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4614 u107 107),Z7827,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5477 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6472,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3449,Z7095,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z479 76),(R Z4992 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1392 u95 95),Z5764,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2619,Z6733,Z2619,Z2619⟩,⟨Z3670,Z7225,Z3670,Z3670⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u102 Z1757 102),Z6086,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2848 u56 56),Z6838,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z3903 u20 20) u84 84),Z7421,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4322 u100 100),Z7683,(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z5346 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2186,Z6304,Z2186,Z2186⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6976,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4909 u20 20) u84 84) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1161 71),(R (R Z5522 u93 93) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6560 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3505,Z7124,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u31 Z1555 31),Z5956,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2651,Z6753,Z2651,Z2651⟩,⟨Z3758,Z7266,Z3758,Z3758⟩⟩,⟨⟨Z702,(R (R Z5170 u20 20) u84 84),Z702,Z702⟩,⟨(R (R Z1817 u103 103) u107 107),Z6122,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6866,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4108,Z7470,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4387 u93 93) u107 107),Z7719,(R u1 Z41 1)⟩,⟨Z1047,(R Z5403 u90 90),Z1047,Z1047⟩,⟨(R u48 Z2248 48),Z6356,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,Z7018,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),(R Z4939 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5561 u93 93),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2515 57),Z6650,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,Z7156,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1656 u95 95) u128 128),Z6000,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2674,Z6781,Z2674,Z2674⟩,⟨Z3820,Z7307,Z3820,Z3820⟩⟩,⟨⟨(R u71 Z740 71),Z5212,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1888,Z6174,Z1888,Z1888⟩,⟨(R u121 Z2964 121),(R Z6891 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7528 u28 28),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4478 u100 100) u107 107),(R Z7757 u28 28),Z88⟩,⟨Z1088,Z5439,Z1088,Z1088⟩,⟨(R Z2318 u61 61),(R Z6412 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3412,Z7052,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z422 65),(R Z4966 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 Z1353 31),(R Z5619 u107 107),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2572,Z6714,Z2572,Z2572⟩,⟨Z3633,Z7191,Z3633,Z3633⟩⟩,⟨⟨Z625,(R (R (R Z5109 u20 20) u84 84) u93 93),Z625,Z625⟩,⟨(R u65 Z1701 65),Z6036,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2741 u61 61),Z6811,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3864,Z7377,Z3864,Z3864⟩⟩,⟨⟨(R u1 Z823 1),Z5239,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1968 102),Z6218,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6915,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R (R Z4176 u20 20) u84 84),(R Z7589 u28 28),(R (R Z4176 u20 20) u84 84),(R (R Z4176 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4274 u90 90),Z7629,(R u1 Z13 1)⟩,⟨Z897,(R Z5325 u90 90),Z897,Z897⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R Z3123 u128 128),Z6955,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4636,Z7838,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5484,Z1129,Z1129⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6488,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3456,Z7100,Z3456,Z3456⟩⟩,⟨⟨Z493,Z5016,Z493,Z493⟩,⟨(R u76 Z1430 76),(R Z5790 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2626,Z6740,Z2626,Z2626⟩,⟨Z3713,Z7240,Z3713,Z3713⟩⟩,⟨⟨Z680,(R (R Z5149 u20 20) u84 84),Z680,Z680⟩,⟨Z1767,Z6096,Z1767,Z1767⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6844 u28 28),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z4055,Z7440,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4336 u107 107),(R Z7693 u28 28),(R u65 Z29 65)⟩,⟨Z954,(R (R (R Z5354 u90 90) u100 100) u107 107),Z954,Z954⟩,⟨Z2196,Z6320,Z2196,Z2196⟩,⟨Z3318,Z6985,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4915 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R Z5528 u93 93) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6604,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3521,(R Z7130 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5067 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5968,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2657,Z6758,Z2657,Z2657⟩,⟨Z3763,Z7274,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5185 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1826,(R Z6132 u28 28),Z1826,Z1826⟩,⟨(R u121 Z2952 121),Z6873,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7489,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4399 u93 93),(R Z7741 u28 28),(R u1 Z45 1)⟩,⟨Z1056,(R (R Z5422 u93 93) u107 107),Z1056,Z1056⟩,⟨Z2256,Z6374,Z2256,Z2256⟩,⟨Z3359,Z7031,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z340 7),(R Z4944 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),(R Z5577 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2538 121),Z6666,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z7162,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5089 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1663 1),Z6008,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,Z6786,Z2694,Z2694⟩,⟨Z3830,Z7320,Z3830,Z3830⟩⟩,⟨⟨(R Z754 u95 95),Z5218,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u102 Z1902 102),Z6186,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6897,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),Z7548,(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4507 u100 100),(R Z7766 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5446 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2332,Z6428,Z2332,Z2332⟩,⟨Z3418,(R Z7058 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z430 65),(R Z4973 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,Z5630,Z1361,Z1361⟩,⟨Z2582,Z6719,Z2582,Z2582⟩,⟨Z3644,Z7200,Z3644,Z3644⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1714,Z6044,Z1714,Z1714⟩,⟨(R Z2766 u118 118),Z6816,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3874,Z7396,Z3874,Z3874⟩⟩,⟨⟨(R u65 Z845 65),Z5245,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z6228,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4196,(R Z7594 u28 28),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4283 u90 90),(R Z7644 u28 28),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R Z5332 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2161,Z6284,Z2161,Z2161⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6963,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z247,Z4687,Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5509 u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6520,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3471,Z7107,Z3471,Z3471⟩⟩,⟨⟨(R Z517 u12 12),Z5031,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u31 Z1459 31),Z5824,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2634,Z6745,Z2634,Z2634⟩,⟨Z3722,(R Z7249 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z686,(R (R Z5155 u20 20) u84 84),Z686,Z686⟩,⟨Z1773,Z6104,Z1773,Z1773⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6856,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z4064,(R Z7449 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4356,Z7705,(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5376 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2210,Z6334,Z2210,Z2210⟩,⟨Z3322,(R Z6994 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z316 7),Z4922,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5545 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6622,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3531,Z7145,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u31 Z1614 31),Z5974,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2661,Z6763,Z2661,Z2661⟩,⟨Z3783,Z7287,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z716 7),(R Z5198 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,Z6154,Z1833,Z1833⟩,⟨(R u121 Z2956 121),Z6883,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4130 u20 20) u84 84),(R Z7502 u28 28),(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4406 u93 93),(R Z7747 u28 28),(R u65 Z65 65)⟩,⟨(R Z1074 u93 93),(R Z5427 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6390,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3376,Z7037,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z392 1),Z4953,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5592 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2547 121),Z6692,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,Z7172,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5096 u20 20) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1675 1),Z6020,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2719,Z6791,Z2719,Z2719⟩,⟨Z3840,Z7329,Z3840,Z3840⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5226 u93 93) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1923 u103 103),(R Z6194 u28 28),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6901,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4160 u20 20) u84 84),Z7563,(R (R Z4160 u20 20) u84 84),(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4570,Z7801,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,(R Z5464 u107 107),Z1107,Z1107⟩,⟨Z2344,Z6446,Z2344,Z2344⟩,⟨Z3427,Z7071,Z3427,Z3427⟩⟩,⟨⟨Z446,(R Z4979 u100 100),Z446,Z446⟩,⟨Z1376,(R Z5670 u100 100),Z1376,Z1376⟩,⟨Z2590,Z6724,Z2590,Z2590⟩,⟨Z3651,(R Z7205 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5121 u20 20) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1735 u38 38),Z6060,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 Z2777 62),Z6822,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3878,(R Z7401 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u65 Z853 65),Z5269,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨Z3071,Z6925,Z3071,Z3071⟩,⟨Z4236,Z7606,Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4308 u90 90),Z7663,(R u65 Z21 65)⟩,⟨Z917,(R (R Z5340 u90 90) u100 100),Z917,Z917⟩,⟨Z2171,Z6294,Z2171,Z2171⟩,⟨(R u126 Z3206 126),Z6969,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z290,(R (R (R Z4905 u20 20) u84 84) u90 90),Z290,Z290⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5515 u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6538 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3498,Z7116,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1541 126),Z5906,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2645,Z6749,Z2645,Z2645⟩,⟨Z3737,(R Z7254 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z696,(R (R (R Z5161 u20 20) u84 84) u107 107),Z696,Z696⟩,⟨Z1791,Z6112,Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z6861,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4098,Z7462,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4383 u93 93),Z7711,(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5388 u90 90) u107 107),Z1023,Z1023⟩,⟨(R u48 Z2243 48),Z6348,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3326,Z7009,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z327 71),Z4933,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R (R Z5551 u93 93) u107 107),Z1210,Z1210⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6638,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3547,Z7151,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1646,Z5988,Z1646,Z1646⟩,⟨Z2665,Z6773,Z2665,Z2665⟩,⟨Z3805,Z7295,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z723 7),(R Z5206 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1843 u40 40),Z6166,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2960 121),Z6887,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4135 u20 20) u84 84) u93 93),Z7515,(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4422 u100 100),(R Z7752 u28 28),(R u65 Z69 65)⟩,⟨Z1079,(R Z5434 u107 107),Z1079,Z1079⟩,⟨Z2306,Z6400,Z2306,Z2306⟩,⟨Z3385,Z7045,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z405 1),Z4958,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1312 u28 28),Z5611,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2556,Z6708,Z2556,Z2556⟩,⟨Z3618,Z7180,Z3618,Z3618⟩⟩,⟨⟨Z615,(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),Z615,Z615⟩,⟨(R u65 Z1694 65),Z6029,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,Z6802,Z2731,Z2731⟩,⟨Z3860,(R Z7356 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z5233 u93 93),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u102 Z1957 102),Z6206,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3021 57),(R Z6907 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4170 u20 20) u84 84),(R Z7578 u28 28),(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4591 u107 107),Z7814,(R Z164 u20 20)⟩,⟨Z1114,Z5469,Z1114,Z1114⟩,⟨Z2348,(R Z6456 u28 28),Z2348,Z2348⟩,⟨Z3443,Z7076,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z467 76),Z4985,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1388 u95 95),(R Z5757 u107 107),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2608 u118 118),Z6729,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3661,Z7213,Z3661,Z3661⟩⟩,⟨⟨Z657,(R (R (R Z5128 u20 20) u84 84) u100 100),Z657,Z657⟩,⟨(R u102 Z1744 102),Z6073,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u63 Z2836 63),Z6832,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3882,(R Z7413 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z864,(R (R Z5313 u90 90) u93 93),Z864,Z864⟩,⟨(R u57 Z2097 57),Z6246,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6936 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨Z4247,Z7614,Z4247,Z4247⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33753 ok33753)
