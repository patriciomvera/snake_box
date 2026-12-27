import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s31723 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 92368037134376) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 8486313014205142695976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4765294601) (lf 954868679890862144) (lf 4765294601) (lf 4765294601)) (node (lf 1941677) (lf 7305577262904345001996) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 1080963975456096310) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 8264952087519248678956) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 136347495727190) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 1044926383081701398) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 126450683002891) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 9150449850652492824628) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 134705745002532) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 7969849215037097885734) (lf 3178801) (lf 3178801))) (node (node (lf 14832345229) (lf 819740897981153308) (lf 14832345229) (lf 14832345229)) (node (lf 434205) (lf 8486457137089800208438) (lf 434205) (lf 434205)) (node (lf 15101321425) (lf 7674521149379438624776) (lf 15101321425) (lf 15101321425)) (node (lf 3162479) (lf 1044957172628963398) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597575) (lf 810742500255236140) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 92364748570664) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 8855419045659984740416) (lf 13893214411) (lf 13893214411)) (node (lf 1080995317645164718) (lf 8191048000041778364428) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046286980775231620) (lf 123154362794042) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 1008900880973905964) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 1103458883646619656) (lf 132506252353743) (lf 132506252353743)) (node (lf 210014640652382) (lf 7674737329858134196246) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12147925125) (lf 126450683117579) (lf 12147925125) (lf 12147925125)) (node (lf 134152566751380) (lf 981883680853770292) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232909840411) (lf 1103490772168654896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227975) (lf 1044949473899970598) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 1008892084880883740) (lf 12819095703) (lf 12819095703)) (node (lf 105015575691422) (lf 8855446061760190873654) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848296484) (lf 1044925282630533128) (lf 195719848296484) (lf 195719848296484)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 864790088797028363) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 7822338313941447966760) (lf 2751766537) (lf 2751766537)) (node (lf 1495239061920055308) (lf 9150539935839179931724) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1085498367919390896) (lf 7969849200743446724620) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433739) (lf 1008911878707740736) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 1035922479141126188) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1103463281961631756) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 7969876230037792391194) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 7527028272577902870556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 1080962874132430900) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853197) (lf 1103496271203270726) (lf 14832853197) (lf 14832853197)) (node (lf 3375445) (lf 1044949474571059248) (lf 3375445) (lf 3375445))) (node (node (lf 1008911880251736208) (lf 954848889621086236) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13624729795) (lf 1116998268757737530) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 8781442887394336833544) (lf 131407143526567) (lf 131407143526567)) (lf 756690508365234204))) (node (node (node (lf 1237127) (lf 1116991672695062580) (lf 1237127) (lf 1237127)) (node (lf 1044931881915941000) (lf 8855419032465845207080) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898083468) (lf 1008922871475208276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 7674701299961603538964) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 1117004866834595916) (lf 9731940489) (lf 9731940489)) (node (lf 97318390276241) (lf 954862082686664756) (lf 97318390276241) (lf 97318390276241)) (node (lf 9003002018649834406036) (lf 1103486372377247766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326231) (lf 8191237164420267802660) (lf 3326231) (lf 3326231))) (node (node (lf 87421711769747) (lf 774704904525938716) (lf 87421711769747) (lf 87421711769747)) (node (lf 1405158271735988264) (lf 8043645207327418089526) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 6376054863) (lf 6124949611188743929864) (lf 6376054863) (lf 6376054863)) (node (lf 3375457) (lf 1044957172092092478) (lf 3375457) (lf 3375457))) (node (node (lf 29140078370853) (lf 9150666010240467468316) (lf 29140078370853) (lf 29140078370853)) (node (lf 112163408068740) (lf 136347495612474) (lf 112163408068740) (lf 112163408068740)) (node (lf 1117024664621465768) (lf 8781541966586139164680) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 1008892087766876188)))) (node (node (node (node (lf 286731) (lf 92368037249064) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 7084369471799921393704) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352517) (lf 8486457142587358347328) (lf 5973352517) (lf 5973352517)) (node (lf 1957999) (lf 8191020978444014092300) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 105562176487482) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 9150395803058917769260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 1008926170010091610) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 1044931880639922198) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1008926169741606923) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 8265060178308352278580) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 1103489671985922086) (lf 6510288983) (lf 6510288983)) (node (lf 3522871) (lf 7305793449980110340134) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 819740899860201500) (lf 4228112411) (lf 4228112411)) (node (lf 4362592315) (lf 1008906378532274230) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 8781325793804024987656) (lf 1859683) (lf 1859683)) (node (lf 3375473) (lf 8191327260602071187536) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1035920280117526568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198019) (lf 8855446067257749012544) (lf 13893198019) (lf 13893198019)) (node (lf 202317723713584) (lf 8191102043237306908684) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 253963) (lf 131948912001035) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 864785692227010604) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670284) (lf 1103473177297993736) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3195139) (lf 7674755344256643710998) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 1080990363466727526) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309043) (lf 1080962874132316212) (lf 4228309043) (lf 4228309043)) (node (lf 1558295504352788506) (lf 1103512762401538096) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424585) (lf 7969786166841337839658) (lf 3424585) (lf 3424585))) (node (node (lf 1581215) (lf 1116978477548388380) (lf 1581215) (lf 1581215)) (node (lf 4362592305) (lf 1116992771199893558) (lf 4362592305) (lf 4362592305)) (node (lf 13208400242012121219142) (lf 7305658325498614562824) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 98965106901044) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 8265096200508301541416) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 9150593979034708475980) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 7453376395475658784780) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 1035933476472012864) (lf 1695879) (lf 1695879)) (node (lf 62125695639569) (lf 7084369478396991160372) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972369477) (lf 1103490769752735756) (lf 48933972369477) (lf 48933972369477)) (node (lf 3244303) (lf 1044953871141240858) (lf 3244303) (lf 3244303))) (node (node (lf 1237129) (lf 8264898035527627112476) (lf 1237129) (lf 1237129)) (node (lf 1107986125593821334) (lf 9150666023434607001652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101304989) (lf 1103512763877933126) (lf 15101304989) (lf 15101304989)) (node (lf 3490133) (lf 1044957171152568368) (lf 3490133) (lf 3490133))) (node (node (lf 2886000675) (lf 1008892084881113116) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1080976068271767610) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 7969849198544423469064) (lf 135805189808295) (lf 135805189808295)) (lf 819740903148535836))) (node (node (node (lf 2751602697) (lf 100064886734902) (lf 2751602697) (lf 2751602697)) (node (lf 11745468587) (lf 8855446054063609479208) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 1080980466318475348) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 1044949472692011028) (lf 2007221) (lf 2007221))) (node (node (lf 1187977) (lf 116557293060180) (lf 1187977) (lf 1187977)) (node (lf 132503030833297) (lf 98962757861428) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106587207) (lf 1103500666028621846) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178789) (lf 1044957170347261988) (lf 3178789) (lf 3178789))) (node (node (lf 981871590655615114) (lf 6715425576528734748700) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341811) (lf 8855301946572114755638) (lf 4228341811) (lf 4228341811)) (node (lf 1008928926708908190) (lf 7674476113383164837896) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3514795) (lf 7969930296323065118788) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 774711500656181288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 123152013983802) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 1044949471886704648) (lf 136355549880488) (lf 136355549880488)) (lf 1116978478555529244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080956277062172679) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8043600163634562908200) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477229061658427460) (lf 1008911876090413120) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 13503521126143398363182) (lf 7010438364923710062604) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112711552868493) (lf 112159514787898) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 819749695953223724) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223437) (lf 1035951066443448416) (lf 6510223437) (lf 6510223437)) (node (lf 136905708437720) (lf 7969849206241004863510) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10182836931262867980292) (lf 123154362826848) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 134705745018918) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277113) (lf 1044942876830105638) (lf 3277113) (lf 3277113))) (node (node (lf 6375858207) (lf 8486322014807327686684) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 1116992771199778870) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892579) (lf 7969687068957837836296) (lf 1892579) (lf 1892579)) (node (lf 3482023) (lf 1044957173836922968) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 1035922479140667403) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 7822284270745919422504) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 1116998268758032448) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192074417) (lf 7305676342096147333132) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647215) (lf 136348770959418) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 8855301941074556616748) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 1103489669972656136) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3547567) (lf 1044953870872805398) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856606773254) (lf 1117019160754192486) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309015) (lf 8486484157588052852788) (lf 4228309015) (lf 4228309015)) (node (lf 120410684874907) (lf 1103512763341062206) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293515) (lf 1044953872214982698) (lf 3293515) (lf 3293515))) (node (node (lf 1581213) (lf 864776897073512476) (lf 1581213) (lf 1581213)) (node (lf 1597507) (lf 918839882200645690) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 1044926382142177288) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 1008905279020367883) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 9150539916047970631720) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724033677) (lf 8855473095452583051340) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 8191264172823892541452) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 1116998269764829248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491191824) (lf 8043600170231632674868) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522515988) (lf 1103512759985618956) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195157) (lf 1044926384021225508) (lf 3195157) (lf 3195157))) (node (node (lf 1777813) (lf 6641602571436743295004) (lf 1777813) (lf 1777813)) (node (lf 8120623157) (lf 100061329965110) (lf 8120623157) (lf 8120623157)) (node (lf 8265136760400524181660) (lf 134705745363024) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473751) (lf 1044942878440718398) (lf 3473751) (lf 3473751))) (node (node (lf 15235063971) (lf 1116978477548617756) (lf 15235063971) (lf 15235063971)) (node (lf 6778626117) (lf 116554944118842) (lf 6778626117) (lf 6778626117)) (node (lf 9076843046387410583718) (lf 7969876220142187741192) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 864776899422322716))) (node (node (node (lf 756683911430455428) (lf 954863185621057590) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055131685) (lf 1116985074618499112) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1035947767908483158) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7674584207470803320854) (lf 8121147479) (lf 8121147479))) (node (node (lf 1712273) (lf 1117009264881107028) (lf 1712273) (lf 1712273)) (node (lf 132504104607889) (lf 7527136372163099492404) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 1103500666297057306) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211559) (lf 7305703377987562766374) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 7822230220953321111580) (lf 15944730714125) (lf 15944730714125)) (node (lf 532539) (lf 918834386253217846) (lf 532539) (lf 532539)) (node (lf 122610177917086) (lf 7305577260705321746440) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457381) (lf 1044953873959813188) (lf 3457381) (lf 3457381))) (node (node (lf 99517413531813) (lf 810740295796162600) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 1117019159478976570) (lf 127007486173379) (lf 127007486173379)) (node (lf 15235375275) (lf 5534689831825006821388) (lf 15235375275) (lf 15235375275)) (lf 819747494782369803)))) (node (node (node (node (lf 1335429) (lf 1116985075625295912) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 8855256902879259574312) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1116998268757917760) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 8781325796003048243212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6346382602072256233604) (lf 9060401210) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 9150404810258172526636) (lf 4228259887) (lf 4228259887)) (node (lf 6510223377) (lf 9150666047623862812768) (lf 6510223377) (lf 6510223377)) (node (lf 2007261) (lf 7305793441184017317910) (lf 2007261) (lf 2007261))) (node (node (lf 14295408787) (lf 1080987064931844192) (lf 14295408787) (lf 14295408787)) (node (lf 3557072917) (lf 954862083760619572) (lf 3557072917) (lf 3557072917)) (node (lf 16711885013) (lf 1103496269324222506) (lf 16711885013) (lf 16711885013)) (node (lf 3309887) (lf 1044943976341749798) (lf 3309887) (lf 3309887))) (node (node (lf 1826975) (lf 918820090991296540) (lf 1826975) (lf 1826975)) (node (lf 105565935550638) (lf 8855419040162426601526) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859747) (lf 7305649318299359805448) (lf 1859747) (lf 1859747)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 98965106671668) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 864783494143279144) (lf 26940786663433) (lf 26940786663433)) (node (lf 12248998395249496195084) (lf 954875276960628812) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507057660081) (lf 8781415867995595816972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302673) (lf 105562176667712) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 94564711579692) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1103500665089097736) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 7969786158045244817434) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 6641584557038233780252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730988573316399126) (lf 8486511179185817124916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990912328639266970) (lf 1103500669115629636) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440973) (lf 7969885249331675054128) (lf 3440973) (lf 3440973))) (node (node (lf 1581201) (lf 8265060165114212745244) (lf 1581201) (lf 1581201)) (node (lf 13356277955) (lf 1008911876090232890) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 7674638242969750470664) (lf 131407277777095) (lf 131407277777095)) (lf 3441023))) (node (node (node (lf 188423) (lf 1035926879402246196) (lf 188423) (lf 188423)) (node (lf 792726454291169416) (lf 1035920280117755944) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8117504253868195217548) (lf 116554944135252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 1044953870201716748) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 112159246434380) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 8855256909476329340980) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 1103496267847827476) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211543) (lf 7969849213937586257956) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 4362510377) (lf 1116992771199549494) (lf 4362510377) (lf 4362510377)) (node (lf 53332690001999) (lf 1103512765085892696) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440987) (lf 7969930293024530235454) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 9150593952646429409308) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 123151745466426) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404841) (lf 7674737322161552801800) (lf 132506789404841) (lf 132506789404841)) (lf 85771235803164))) (node (node (node (lf 352267) (lf 100064618643510) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 7084360466799689891884) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1035951066443415638) (lf 14027448523) (lf 14027448523)) (node (lf 974903) (lf 7305658333195195957270) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 123154362794070) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 8265006135112823734324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 1103489671851704356) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 1044931881713664038) (lf 3326247) (lf 3326247))) (node (node (lf 10537361549) (lf 810733701544968220) (lf 10537361549) (lf 10537361549)) (node (lf 532533) (lf 954863182332723254) (lf 532533) (lf 532533)) (node (lf 1585320401457315920) (lf 6493929528659879837704) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424615) (lf 8191291226307494019142) (lf 3424615) (lf 3424615))) (node (node (lf 6641602578041397330052) (lf 810740297675210792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126457663250566) (lf 8043699256020504772672) (lf 126457663250566) (lf 126457663250566)) (node (lf 129757540335786) (lf 6272559594774731063308) (lf 129757540335786) (lf 129757540335786)) (lf 864783491727163403))))) (node (node (node (node (node (lf 155653) (lf 92368305569832) (lf 155653) (lf 155653)) (node (lf 810742502202318980) (lf 8855247895680004816936) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973352519) (lf 8043735284817523802176) (lf 5973352519) (lf 5973352519)) (node (lf 16175177933) (lf 7453151215494289850380) (lf 16175177933) (lf 16175177933))) (node (node (lf 1663115) (lf 1116992772206690358) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 810742497637990444) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1080990361923141718) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 8781397859094644441110) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 131950455947350) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 7822338320538517733428) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1103512761596231716) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211569) (lf 8191210143922015158310) (lf 3211569) (lf 3211569))) (node (node (lf 990878240020267148) (lf 7084369465202851627036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 368669) (lf 8855392018564662329398) (lf 368669) (lf 368669)) (node (lf 123709890961617) (lf 7969669054559328321544) (lf 123709890961617) (lf 123709890961617)) (node (lf 3285391) (lf 8191291228506517274698) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 94561892663307) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 981877083783774248) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 9150566950839874437184) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 8781343810401557757964) (lf 1974385) (lf 1974385))) (node (node (lf 253969) (lf 123154631229498) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 94564711350316) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 1103463281693196296) (lf 132506252353741) (lf 132506252353741)) (node (lf 210014640652350) (lf 7969885235038023893014) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14295408773) (lf 131950455947364) (lf 14295408773) (lf 14295408773)) (node (lf 1098977826827436180) (lf 1008905279020646452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275530) (lf 1103496269726875696) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260743) (lf 8191327237512327004198) (lf 3260743) (lf 3260743))) (node (node (lf 14966579351) (lf 85768618328092) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 864790093830291508) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 918826689671823400) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082885) (lf 1008918473160179788) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085498367650955440) (lf 8191210129628363997196) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1695883) (lf 1008911876090232843) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 1116987273641754668) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 1103472078054785036) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 7969885237237047148570) (lf 3326221) (lf 3326221))) (node (node (lf 1237141) (lf 7822176177757792567324) (lf 1237141) (lf 1237141)) (node (lf 855784546461073558) (lf 1116991671688265780) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853149) (lf 1103500669249847366) (lf 14832853149) (lf 14832853149)) (node (lf 3391829) (lf 8191327243009885143088) (lf 3391829) (lf 3391829))) (node (node (lf 1335331) (lf 8486457122796149047324) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 112155958018106) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 7231979435594699227144) (lf 127008828350631) (lf 127008828350631)) (lf 774704907143184412))) (node (node (node (lf 1368199) (lf 1116991671687872523) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 9150566937645734903848) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 8486511196778003169364) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 7305793440084505690132) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187981) (lf 116557292945492) (lf 1187981) (lf 1187981)) (node (lf 132503030833321) (lf 98961818337332) (lf 132503030833321) (lf 132503030833321)) (node (lf 9002984002601856041108) (lf 1103489670912180246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195163) (lf 7674737337554715590692) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 8486276978811053899804) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058732671028) (lf 8265006136212335362102) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 6376054815) (lf 6493884492663606050824) (lf 6376054815) (lf 6376054815)) (node (lf 3408225) (lf 7674737355146901635140) (lf 3408225) (lf 3408225))) (node (node (lf 55528357437477) (lf 6641602578033813061672) (lf 55528357437477) (lf 55528357437477)) (node (lf 116561454579844) (lf 119853479051322) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957033582760) (lf 7674755336560062316552) (lf 131957033582760) (lf 131957033582760)) (lf 1035913685262712860)))) (node (node (node (node (lf 548875) (lf 92368305684520) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 7527091329569755938856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383241) (lf 8855392024062220468288) (lf 5436383241) (lf 5436383241)) (node (lf 7584211047) (lf 1044916486805815308) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000833945388945089052676) (lf 105557411708939) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 819749694074175532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 8486511200076538052698) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 7231979443291280621590) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7748434236364146507923) (lf 1035947767908483083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 918833286741590068) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 1103490771497566246) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178809) (lf 7674728331454972461094) (lf 3178809) (lf 3178809))) (node (node (lf 6375596059) (lf 8043600157037493141532) (lf 6375596059) (lf 6375596059)) (node (lf 4362592311) (lf 100062269718582) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 6125012661583527231496) (lf 6913040483) (lf 6913040483)) (node (lf 3408241) (lf 1044953874765119568) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597587) (lf 94567060389932) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 1080956277062320168) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14698504387) (lf 9150593972437638709312) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792661942320) (lf 1044926382410612748) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385035) (lf 131950724382778) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 8265006130714777223212) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1103475376321282056) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3252619) (lf 7969930271034297679894) (lf 3252619) (lf 3252619))) (node (node (lf 117110136348821) (lf 1080990361923141643) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405351) (lf 1116991671688151092) (lf 3691405351) (lf 3691405351)) (node (lf 12765570287405265141786) (lf 1103490773108179006) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457353) (lf 7969849217236121141290) (lf 3457353) (lf 3457353))) (node (node (lf 1843359) (lf 7822284264148849655836) (lf 1843359) (lf 1843359)) (node (lf 532529) (lf 8855473083357955145782) (lf 532529) (lf 532529)) (node (lf 13208400242012121219110) (lf 7674593206973476683784) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 981883683873701940) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 954855486690852904) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 1035940071327170636) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 8191246158425383026700) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 1035933474257109003) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 7527091336166825705524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 46734814781461) (lf 1103496267310956556) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260687) (lf 6494001601647080685604) (lf 3260687) (lf 3260687))) (node (node (lf 1777815) (lf 756690506016423964) (lf 1777815) (lf 1777815)) (node (lf 1107989974220062870) (lf 864791188308705334) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832804045) (lf 1103496271471706186) (lf 14832804045) (lf 14832804045)) (node (lf 3359063) (lf 7305793463174249873470) (lf 3359063) (lf 3359063))) (node (node (lf 11208532131) (lf 85768618557468) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1117004865827602490) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1044939576281907208) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 819740903416971292))) (node (node (node (lf 9740061023700435124228) (lf 864791193073483830) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234467) (lf 9150593959243499175976) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 1117009263874310228) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 1044953870738587668) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 1035944471588290644) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 1035926877187293236) (lf 106114751733905) (lf 106114751733905)) (node (lf 48934106587159) (lf 134705744887830) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195173) (lf 1044928583178731558) (lf 3195173) (lf 3195173))) (node (node (lf 981870491076804746) (lf 810733698726395932) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4228341803) (lf 9150449851752004452406) (lf 4228341803) (lf 4228341803)) (node (lf 123160269373598) (lf 7969624018563054534664) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375461) (lf 8191291225207982391364) (lf 3375461) (lf 3375461))) (node (node (lf 95119098552483) (lf 8264916056523206393896) (lf 95119098552483) (lf 95119098552483)) (node (lf 5839052867) (lf 1035951066443415610) (lf 5839052867) (lf 5839052867)) (node (lf 16040878283) (lf 8191327221019652587528) (lf 16040878283) (lf 16040878283)) (lf 774711504212951080)))) (node (node (node (node (lf 1106053) (lf 1080956278606266408) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 8264961092519480180776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477229060987322376) (lf 105559827857472) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16175194343) (lf 7231799293808627335180) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049477) (lf 116557292929082) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 819749696892747820) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 1080987063388242016) (lf 7583965261) (lf 7583965261)) (node (lf 1121531563521933528) (lf 8191210135125922136086) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10182981059645553156100) (lf 123152013983755) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3557187621) (lf 954862082821095476) (lf 3557187621) (lf 3557187621)) (node (lf 8120901717) (lf 1103512761730449446) (lf 8120901717) (lf 8120901717)) (node (lf 3309881) (lf 7674737338654227218470) (lf 3309881) (lf 3309881))) (node (node (lf 1302683) (lf 8855256896282189807644) (lf 1302683) (lf 1302683)) (node (lf 106115691372719) (lf 8265123229802647207990) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 6125057697579801018376) (lf 15504007363) (lf 15504007363)) (node (lf 3506545) (lf 1071984269159415896) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409359877) (lf 1116987274648551468) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 864783493203755048) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 8855473088855513284672) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 7453250294686092181516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 918839882200645643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 9150449846254446313516) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 1103490769484300296) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3178761) (lf 1044926383350136858) (lf 3178761) (lf 3178761))) (node (node (lf 10256777031044682629126) (lf 1117024658043895920) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3691307031) (lf 8855419039062914973748) (lf 3691307031) (lf 3691307031)) (node (lf 999920078253867210) (lf 1103490773510832196) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3342667) (lf 7969849220534656024624) (lf 3342667) (lf 3342667))) (node (node (lf 1843357) (lf 8486367050803601473564) (lf 1843357) (lf 1843357)) (node (lf 4765294659) (lf 954868679756480570) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 7674611221371986198536) (lf 128108608643271) (lf 128108608643271)) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 98965107015732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289445) (lf 981877083784003624) (lf 128104984289445) (lf 128104984289445)) (node (lf 121510062301325) (lf 9150666036628746534988) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 8781559983183671934988) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1116998268757737483) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 8264961099116549947444) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12544182333624451366932) (lf 1103472078591655956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227925) (lf 7969786163542802956324) (lf 3227925) (lf 3227925))) (node (node (lf 14563844233) (lf 6715389547731715719196) (lf 14563844233) (lf 14563844233)) (node (lf 4362526761) (lf 1008906378532044854) (lf 4362526761) (lf 4362526761)) (node (lf 1826911) (lf 1103512764549021776) (lf 1826911) (lf 1826911)) (node (lf 3490135) (lf 7674737351848366751806) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 1008892085149630492) (lf 11476983971) (lf 11476983971)) (node (lf 6778691653) (lf 1035944469373550650) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266164902) (lf 8191237149027105013768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 864776894657298443))) (node (node (node (lf 1138699) (lf 100064618528822) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 8855473075661373751336) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1080983764853276758) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 1044925283570057238) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 1117009263874179083) (lf 14027202705) (lf 14027202705)) (node (lf 7084346957107568115856) (lf 7822284277342989189172) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232641470535) (lf 134705744920602) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227943) (lf 7674638259462424887334) (lf 3227943) (lf 3227943))) (node (node (lf 1946378261) (lf 810733700605444124) (lf 1946378261) (lf 1946378261)) (node (lf 483381) (lf 8486421108292781178934) (lf 483381) (lf 483381)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (node (lf 3506533) (lf 8781623064364780814404) (lf 3506533) (lf 3506533))) (node (node (lf 95119098552453) (lf 7084360464600666636328) (lf 95119098552453) (lf 95119098552453)) (node (lf 113263053914246) (lf 1117024657037197370) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857723248842) (lf 5682263784414951669772) (lf 130857723248842) (lf 130857723248842)) (lf 92368036905000)))) (node (node (node (node (lf 1597573) (lf 1116985074618007563) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 9150404808059149271080) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175202411205714526218) (lf 8265123235300205346880) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507192058031) (lf 6272586616372495335436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7526974222789667537028) (lf 5771837451) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 864785690750566444) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 1080990361923141732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1941725) (lf 7674728322658879438870) (lf 1941725) (lf 1941725))) (node (node (lf 99516339626131) (lf 1117015861950873696) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557072917) (lf 8486457135990288580660) (lf 3557072917) (lf 3557072917)) (node (lf 16711950553) (lf 1103500667370799146) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 8781541983078813581350) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 954848888547131420) (lf 10671579287) (lf 10671579287)) (node (lf 105565935550622) (lf 9150566945342316298294) (lf 105565935550622) (lf 105565935550622)) (node (lf 195719848542276) (lf 7674584199774221926408) (lf 195719848542276) (lf 195719848542276)) (lf 3473779))) (node (node (node (lf 2483134469) (lf 98959939239947) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 8486367057400671240232) (lf 2751782921) (lf 2751782921)) (node (lf 12248998395249496195084) (lf 8265096220299510841420) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789224625) (lf 7674638245168773726220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1433745) (lf 105558888153099) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1116987273641639980) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1103503963624030216) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 7674701303260138422298) (lf 3293449) (lf 3293449))) (node (node (lf 10671546515) (lf 6715371533333206204444) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 8855446060660679245876) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 1103503967650562116) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457357) (lf 1044946176036126768) (lf 3457357) (lf 3457357))) (node (node (lf 1843345) (lf 8486421093999130017820) (lf 1843345) (lf 1843345)) (node (lf 13624713411) (lf 105559827677242) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 7969786148149640167432) (lf 131407277777063) (lf 131407277777063)) (lf 3473791))) (node (node (node (lf 319495) (lf 1035926877187244043) (lf 319495) (lf 319495)) (node (lf 1044931881915957412) (lf 1080956277062549544) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707800064226900869260) (lf 1080980466318360660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 8781650055176219508748) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 112159246549068) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783081) (lf 9150404814656219037748) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311307415701) (lf 1103500665894404116) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 1044939578160955428) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 7822194192156302082076) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120705077) (lf 7527136373262611120182) (lf 8120705077) (lf 8120705077)) (node (lf 6510338135) (lf 134705745477726) (lf 6510338135) (lf 6510338135)) (node (lf 3473755) (lf 8191291221909447508030) (lf 3473755) (lf 3473755))) (node (node (lf 15235113123) (lf 1080949679992897564) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 6711590970) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915945) (lf 7969885227341442498568) (lf 136904835915945) (lf 136904835915945)) (lf 1008892084880637959))) (node (node (node (lf 614411) (lf 100062269456395) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 7527082324569524437036) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 1080987063388209238) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 7674593214670058078230) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 123151745466379) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497287824) (lf 864790091213045812) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 103367511432038939215151174) (lf 1103490771363348516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162411) (lf 7231979452087373643814) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 8486313007608072929308) (lf 86322065875085) (lf 86322065875085)) (node (lf 532525) (lf 8043735279319965663286) (lf 532525) (lf 532525)) (node (lf 193520556769360) (lf 7010438362724686807048) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457383) (lf 1044949476047454278) (lf 3457383) (lf 3457383))) (node (node (lf 810742502202319010) (lf 8043591156435308150824) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035941177349128326) (lf 918839883811356736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857051963562) (lf 6493920523659648335884) (lf 130857051963562) (lf 130857051963562)) (lf 864783496760524840))))) (node (node (node (node (node (lf 286725) (lf 981877086803935272) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9150395800859894513704) (lf 1368103) (lf 1368103)) (node (lf 5436399625) (lf 8265096213702441074752) (lf 5436399625) (lf 5436399625)) (node (lf 16175177901) (lf 7674512144379207122956) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 1116992771199516683) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 8486313016404165951532) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1117019159478976598) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 7010555464011580047382) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 136348502523990) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 918833285802065972) (lf 3959873587) (lf 3959873587)) (node (lf 5973401685) (lf 1103478676869480486) (lf 5973401685) (lf 5973401685)) (node (lf 3244337) (lf 1044939578295173158) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 7527091322972686172188) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 9150539923744552026166) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 8191029983444245594120) (lf 15101272273) (lf 15101272273)) (node (lf 3309935) (lf 1044949476315889738) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 94567328596012) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1008898681950650408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980291) (lf 1008911876358930496) (lf 13758980291) (lf 13758980291)) (node (lf 62129856716849) (lf 7231871351402665394188) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 9328951354) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1116987273641410604) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1103464381204840456) (lf 123709085556881) (lf 123709085556881)) (node (lf 210014640521278) (lf 8191246163922941165590) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14295670933) (lf 136348502524004) (lf 14295670933) (lf 14295670933)) (node (lf 134152566636692) (lf 98962758090804) (lf 134152566636692) (lf 134152566636692)) (node (lf 1558297154224275482) (lf 1103500667773452336) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342663) (lf 1044953871946547238) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 1035913683047759900) (lf 14966841503) (lf 14966841503)) (node (lf 532543) (lf 1035927976699265078) (lf 532543) (lf 532543)) (node (lf 61029808365639) (lf 7010510420318724866056) (lf 61029808365639) (lf 61029808365639)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 918833285130780683) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 9150503887250951602216) (lf 97318121824421) (lf 97318121824421)) (node (lf 121510062301387) (lf 112156897624140) (lf 121510062301387) (lf 121510062301387)) (node (lf 1085497268139327664) (lf 7674728317161321299980) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1302663) (lf 105562176782400) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 1103473177566429196) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 7969930273233320935450) (lf 3162383) (lf 3162383))) (node (node (lf 10134659209) (lf 756690505076899868) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974220161190) (lf 8855473082258443518004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305045) (lf 1103503967784779846) (lf 15101305045) (lf 15101305045)) (node (lf 3424597) (lf 1044953872617635888) (lf 3424597) (lf 3424597))) (node (node (lf 2617548835) (lf 8855392004271011168284) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 981896874993221690) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 7305766411889671651336) (lf 135805726941351) (lf 135805726941351)) (lf 810733703893778460))) (node (node (node (lf 1630343) (lf 1116991672963498036) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 1008898682219397160) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 8855446078252865290324) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7674728321559367811092) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 116554004594699) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 981883680853540916) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 1103490770423824406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244315) (lf 1044949473765752868) (lf 3244315) (lf 3244315))) (node (node (lf 711654513434574986) (lf 8855211860285916020764) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1405189058732671016) (lf 864791190724673590) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123710025195727) (lf 7231754255613330292744) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440993) (lf 7969885260326791331908) (lf 3440993) (lf 3440993))) (node (node (lf 55528894308389) (lf 6715389554328785485864) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284410613892) (lf 1035947767908483130) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355080093864) (lf 7969930263337716285448) (lf 136355080093864) (lf 136355080093864)) (lf 1035913683047514123)))) (node (node (node (node (lf 286739) (lf 1035920282332479528) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 7822239234749645635624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973254153) (lf 9150539929242110165056) (lf 5973254153) (lf 5973254153)) (node (lf 7584211023) (lf 8781316788803793485836) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 112159246352442) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 7084369473998944649260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 8855446081551400173658) (lf 1712209) (lf 1712209)) (node (lf 136905775456473) (lf 7305766419586253045782) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220629) (lf 1117012563415990362) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8486421107193269551156) (lf 12282388643) (lf 12282388643)) (node (lf 8120901719) (lf 1103496269055787046) (lf 8120901719) (lf 8120901719)) (node (lf 3211577) (lf 7969876236634862157862) (lf 3211577) (lf 3211577))) (node (node (lf 4228112407) (lf 8264961085922410414108) (lf 4228112407) (lf 4228112407)) (node (lf 4362592287) (lf 1035927976699150390) (lf 4362592287) (lf 4362592287)) (node (lf 6778806339) (lf 6272586614173472079880) (lf 6778806339) (lf 6778806339)) (node (lf 3441009) (lf 1044957173300052048) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597603) (lf 1008900883591462956) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1116985074618155048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1035933474257403968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317723467824) (lf 7010528436916257636364) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 385055) (lf 136348502523962) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 864785693166534700) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360118928) (lf 1103478674856214536) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3318163) (lf 8191291199919214952470) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957683957892) (lf 1117019160485757030) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405335) (lf 8265123228703135580212) (lf 3691405335) (lf 3691405335)) (node (lf 121510733373595) (lf 1103500668712976446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490121) (lf 8191291210914331230250) (lf 3490121) (lf 3490121))) (node (node (lf 15101075615) (lf 864776896133988380) (lf 15101075615) (lf 15101075615)) (node (lf 12953575601) (lf 9150620988537844842550) (lf 12953575601) (lf 12953575601)) (node (lf 13208400238163494748198) (lf 7969741112153366380552) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 981883680853491723) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289447) (lf 8486457129393218813992) (lf 128104984289447) (lf 128104984289447)) (node (lf 121510062301381) (lf 1080976068271964236) (lf 121510062301381) (lf 121510062301381)) (node (lf 1666396739890462770) (lf 8781541968785162420236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695903) (lf 1080969472745799744) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191848) (lf 7822239241346715402292) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 48933972254741) (lf 1103500665357533196) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 7231871364596804927524) (lf 3293455) (lf 3293455))) (node (node (lf 14563860617) (lf 8855193845887406506012) (lf 14563860617) (lf 14563860617)) (node (lf 4362526773) (lf 918834384642457654) (lf 4362526773) (lf 4362526773)) (node (lf 14832803997) (lf 1103500669920936016) (lf 14832803997) (lf 14832803997)) (node (lf 3408215) (lf 7674728344649111994430) (lf 3408215) (lf 3408215))) (node (node (lf 11476967587) (lf 1035913683047989276) (lf 11476967587) (lf 11476967587)) (node (lf 6778560579) (lf 116554004594746) (lf 6778560579) (lf 6778560579)) (node (lf 9076870068535266394278) (lf 7305793433487435923464) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 85765799510027))) (node (node (node (lf 11342520453) (lf 864791188308672523) (lf 11342520453) (lf 11342520453)) (node (lf 783720904639398026) (lf 1035920280117870632) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 9150666041026793046100) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 7305604289999667413014) (lf 991351) (lf 991351))) (node (node (lf 14026940553) (lf 1035944469373550603) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607913) (lf 1080962874132086836) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232775721031) (lf 1103489671180615706) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260709) (lf 7010555472807673069606) (lf 3260709) (lf 3260709))) (node (node (lf 981871590588432522) (lf 7084360458003596869660) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576050203) (lf 7822338321638029361206) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 6124985639985762959368) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391845) (lf 1044949475913236548) (lf 3391845) (lf 3391845))) (node (node (lf 99517145063587) (lf 9150359772062875484200) (lf 99517145063587) (lf 99517145063587)) (node (lf 6912925767) (lf 1117015860944044090) (lf 6912925767) (lf 6912925767)) (node (lf 16040878251) (lf 1044953869933281288) (lf 16040878251) (lf 16040878251)) (lf 810740301231980584)))) (node (node (node (node (lf 1138821) (lf 1080956277062172683) (lf 1138821) (lf 1138821)) (node (lf 100616656707747) (lf 819747497869492264) (lf 100616656707747) (lf 100616656707747)) (node (lf 1477229061658427400) (lf 1035933474257289280) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 16175194319) (lf 7305586270103599759372) (lf 16175194319) (lf 16175194319))) (node (node (lf 112711552835717) (lf 116553870163979) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 8486322023603420708908) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 1117015860944076896) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905574121688) (lf 1044939577221431318) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10537312403) (lf 1035951068658057312) (lf 10537312403) (lf 10537312403)) (node (lf 434213) (lf 8043735278220454035508) (lf 434213) (lf 434213)) (node (lf 8120967257) (lf 1103489672254357546) (lf 8120967257) (lf 8120967257)) (node (lf 3359035) (lf 7969885243834116915238) (lf 3359035) (lf 3359035))) (node (node (lf 1302679) (lf 9150404801462079504412) (lf 1302679) (lf 1302679)) (node (lf 106115691372703) (lf 981884781036519478) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 6493992579054663139336) (lf 15504007331) (lf 15504007331)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 819754097288069172) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8043645199630836695080) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 9150620994035402981440) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856721) (lf 7674611223571009454092) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187979) (lf 954868683179196480) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 8265096202707324796972) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1103492968507588616) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 7674611231267590848538) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044238822162438) (lf 1117024658312331376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7986405399) (lf 9150566944242804670516) (lf 7986405399) (lf 7986405399)) (node (lf 999920078253867162) (lf 1103492972534120516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375437) (lf 1044939578966261808) (lf 3375437) (lf 3375437))) (node (node (lf 12953297041) (lf 8855301932278463594524) (lf 12953297041) (lf 12953297041)) (node (lf 5033730115) (lf 105558888153146) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 7231916385199915925512) (lf 128108608643239) (lf 128108608643239)) (lf 3383707))) (node (node (node (lf 1105927) (lf 98962757812235) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 1008898681950879784) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 981901273039814740) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 1044949472155140108) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 1116998270033264704) (lf 1140957193) (lf 1140957193)) (node (lf 97318524526761) (lf 819754094939258932) (lf 97318524526761) (lf 97318524526761)) (node (lf 1531270608053633044) (lf 1103489670777962516) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277077) (lf 8191147092427720228900) (lf 3277077) (lf 3277077))) (node (node (lf 1777801) (lf 774704901707366428) (lf 1777801) (lf 1777801)) (node (lf 8120705079) (lf 100062269489206) (lf 8120705079) (lf 8120705079)) (node (lf 53332690034775) (lf 1103503968992739416) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359067) (lf 7969885257028256448574) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 8486511165991677591580) (lf 12013854883) (lf 12013854883)) (node (lf 6778560517) (lf 1080980466318344250) (lf 6778560517) (lf 6778560517)) (node (lf 9076870067985174806694) (lf 1044942874816839688) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954848891969896476))) (node (node (node (lf 106507) (lf 981884783385329718) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 9150620980841263448104) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1117012562409111638) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 6494001593950499291158) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 119855827861590) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320616) (lf 864790090273521716) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52232641470487) (lf 1103473179177041956) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260711) (lf 7969786164642314584102) (lf 3260711) (lf 3260711))) (node (node (lf 1946329101) (lf 8043591149838238384156) (lf 1946329101) (lf 1946329101)) (node (lf 483373) (lf 8855355989767643299894) (lf 483373) (lf 483373)) (node (lf 1585320401457315920) (lf 6124994647185017716744) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359079) (lf 7674755370644922777670) (lf 3359079) (lf 3359079))) (node (node (lf 99517145063557) (lf 7527082322370501181480) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035941177349128326) (lf 7822338327135587500096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723248810) (lf 6051198665889813790732) (lf 130857723248810) (lf 130857723248810)) (lf 92368305340456)))) (node (node (node (node (lf 1204359) (lf 1116985075893731368) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 864783491727310888) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175256455500821782538) (lf 981890278594658368) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911055) (lf 7010456379322219577356) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046280383705464964) (lf 9328836666) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 954857684640153644) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1117019159478976612) (lf 123709085573325) (lf 123709085573325)) (node (lf 16376496348) (lf 7969876227838769135638) (lf 16376496348) (lf 16376496348))) (node (node (lf 12147990677) (lf 1117015860944044043) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 8855392017465150701620) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354476007636) (lf 1103512761998884906) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162439) (lf 7969930279830390702118) (lf 3162439) (lf 3162439))) (node (node (lf 12819095707) (lf 85767678803996) (lf 12819095707) (lf 12819095707)) (node (lf 105565935485086) (lf 1008906378800791606) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848542244) (lf 7969732104954111623176) (lf 195719848542244) (lf 195719848542244)) (lf 3506547))) (node (node (node (lf 2483200005) (lf 98965375107124) (lf 2483200005) (lf 2483200005)) (node (lf 3288670245) (lf 8855301938875533361192) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920104460) (lf 8486457149184428113996) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1085498367919587536) (lf 7305766414088694906892) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1695889) (lf 981890280943468608) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1008900881242652716) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 134705744773128) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 7969849208440028119066) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 756690503197851676) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 9150593965840568942644) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 134705745264708) (lf 15101305051) (lf 15101305051)) (node (lf 3490125) (lf 7969930285327948841008) (lf 3490125) (lf 3490125))) (node (node (lf 1843393) (lf 954848888681562140) (lf 1843393) (lf 1843393)) (node (lf 14161584323) (lf 1035933474257109050) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 8191147077034557440008) (lf 135805324288199) (lf 135805324288199)) (lf 3506559))) (node (node (node (lf 581639) (lf 1080962875676033076) (lf 581639) (lf 581639)) (node (lf 1044928033423917192) (lf 1116985074618384424) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 1117009263874195540) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 7305586274501646270484) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 1035940071326973963) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849705) (lf 864790088797077556) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330671253) (lf 1103472078725873686) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277079) (lf 7305793448880598712356) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 774704903586414620) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120606761) (lf 7822284278442500816950) (lf 8120606761) (lf 8120606761)) (node (lf 53332690001951) (lf 134706148212846) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490139) (lf 1044949475510583358) (lf 3490139) (lf 3490139))) (node (node (lf 8338730055520019054755) (lf 1116978477548732444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924366530) (lf 126450683002938) (lf 116561924366530) (lf 116561924366530)) (node (lf 136905372803241) (lf 8191246156226359771144) (lf 136905372803241) (lf 136905372803241)) (lf 1008892087498440732))) (node (node (node (lf 1155211) (lf 1035927978913873974) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 7822230229749414133804) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 1117015860944044118) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 7969741119849947774998) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 9060515926) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827363070096) (lf 8486367063997741006900) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 103367511432038939215151126) (lf 1103496268921569316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195179) (lf 7305766428382346068006) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230797) (lf 8855247889082935050268) (lf 121506572230797) (lf 121506572230797)) (node (lf 532509) (lf 8265096208204882935862) (lf 532509) (lf 532509)) (node (lf 123710025179345) (lf 7231799291609604079624) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506535) (lf 8191327255104513048646) (lf 3506535) (lf 3506535))) (node (node (lf 774711505958748292) (lf 8264952085320225423400) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436399685) (lf 8486421113790339317824) (lf 5436399685) (lf 5436399685)) (node (lf 1974509) (lf 7010429357724455305228) (lf 1974509) (lf 1974509)) (lf 954855489039663144))))) (node (node (node (node (node (lf 155659) (lf 1008898684568207400) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 819747495050919976) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973270537) (lf 954868680830386240) (lf 5973270537) (lf 5973270537)) (node (lf 15906480301) (lf 7969660049559096819724) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 1116992772475125814) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 8855247897879028072492) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1117024657037197398) (lf 14966972615) (lf 14966972615)) (node (lf 136356019617974) (lf 7305703369191469744150) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013756563) (lf 136347495612427) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 8043699249423435006004) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 1103486373450989606) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309873) (lf 8781505954281794551846) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 7822239228152575868956) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 981884780365398070) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764496) (lf 1044917586049024008) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3342703) (lf 1071984268219891786) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597579) (lf 864785695515344940) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 92365688094760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 8486511185782886891584) (lf 14698520779) (lf 14698520779)) (node (lf 202317723713616) (lf 7453232280287582666764) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 647185) (lf 126450682773515) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 7822284272944942678060) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 1103472077786349576) (lf 132505178579089) (lf 132505178579089)) (node (lf 3187075) (lf 1044943975268007958) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626117) (lf 136348770959460) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 1035926877187522612) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 134705745100848) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408201) (lf 1044957170481479718) (lf 3408201) (lf 3408201))) (node (node (lf 1302685) (lf 1080949679992553500) (lf 1302685) (lf 1302685)) (node (lf 4362592305) (lf 1080963973644058678) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 7231871349203642138632) (lf 61029808136231) (lf 61029808136231)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 954862086109429812) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 954855485751328808) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 1008918473428697164) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 8191237151226128269324) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 105562445217856) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 819754092120686644) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1103489670241091596) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 8191327230915257237530) (lf 3211535) (lf 3211535))) (node (node (lf 14563860629) (lf 8043537106642709839900) (lf 14563860629) (lf 14563860629)) (node (lf 1107989974220161174) (lf 9150620987438333214772) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305037) (lf 134705745281094) (lf 15101305037) (lf 15101305037)) (node (lf 3473749) (lf 8781623053369664536624) (lf 3473749) (lf 3473749))) (node (node (lf 2885984291) (lf 981870486714236956) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1035940071326974010) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 7674701293364533772296) (lf 131407143297191) (lf 131407143297191)) (lf 810733698323546123))) (node (node (node (lf 1122313) (lf 100064618299446) (lf 1122313) (lf 1122313)) (node (lf 10994520702000933650442) (lf 8486511172588747358248) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 9150593983432754987092) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 8191291198819703324692) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 1008922873824018516) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 1008905279020417076) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834291348) (lf 1103496267982045206) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293467) (lf 1044953871812329508) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 9150359765465805717532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1405189058732654632) (lf 8486367065097252634678) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123160269373646) (lf 7305541231908302716936) (lf 123160269373646) (lf 123160269373646)) (node (lf 3490145) (lf 1044943978355015748) (lf 3490145) (lf 3490145))) (node (node (lf 55528894341157) (lf 7084324435803647606824) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561924366468) (lf 1117012562409111610) (lf 116561924366468) (lf 116561924366468)) (node (lf 1117024664621465768) (lf 8191291192222633558024) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 1080949681536499740)))) (node (node (node (node (lf 548883) (lf 1035920282600914984) (lf 548883) (lf 548883)) (node (lf 88859811120682653817520134) (lf 819747496929968168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352457) (lf 981890277923536960) (lf 5973352457) (lf 5973352457)) (node (lf 7584210991) (lf 6272568601973985820684) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136398098442) (lf 112155286781963) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062944631225090188) (lf 7822239236948668891180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223439) (lf 9150593986731289870426) (lf 6510223439) (lf 6510223439)) (node (lf 136905708437736) (lf 7674701301061115166742) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 46732801187861) (lf 1117012562409111563) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 8855355988668131672116) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 1103500667102363686) (lf 6510288981) (lf 6510288981)) (node (lf 3227961) (lf 8191237165519779430438) (lf 3227961) (lf 3227961))) (node (node (lf 6375596055) (lf 819740900799725596) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 1080963973643943990) (lf 4228341815) (lf 4228341815)) (node (lf 6778806307) (lf 7674539163777948139528) (lf 6778806307) (lf 6778806307)) (node (lf 3457393) (lf 8781650092559614853200) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7158066364012550996100) (lf 1035922481355735084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 7527136365566029725736) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1080969471202197568) (lf 1679437) (lf 1679437)) (node (lf 132507192074449) (lf 7231889365801174908940) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 647199) (lf 136347495383051) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 8486367059599694495788) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906966672) (lf 1103486371437723656) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3482023) (lf 8191327228716233981974) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 1117019159478976523) (lf 1237015) (lf 1237015)) (node (lf 4228309031) (lf 981883681524891700) (lf 4228309031) (lf 4228309031)) (node (lf 122610245001371) (lf 134705745215550) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195211) (lf 8191327239711350259754) (lf 3195211) (lf 3195211))) (node (node (lf 1286289) (lf 8265006121918684200988) (lf 1286289) (lf 1286289)) (node (lf 12953567408) (lf 9150666024534118629430) (lf 12953567408) (lf 12953567408)) (node (lf 13208400242012120989734) (lf 8191102041038283653128) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 1008905281637974068) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 8855392010868080934952) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323589) (lf 1117004865827799116) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 7674755338759085572108) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 1080969471201902603) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 819754093999734836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531272257522516036) (lf 134705744805900) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326223) (lf 7674593222366639472676) (lf 3326223) (lf 3326223))) (node (node (lf 1220745) (lf 9150341751067296202780) (lf 1220745) (lf 1220745)) (node (lf 3691421737) (lf 954863182198292534) (lf 3691421737) (lf 3691421737)) (node (lf 14832738461) (lf 1103503968455868496) (lf 14832738461) (lf 14832738461)) (node (lf 3424599) (lf 7969876249829001691198) (lf 3424599) (lf 3424599))) (node (node (lf 12013838499) (lf 1080949679992782876) (lf 12013838499) (lf 12013838499)) (node (lf 5704884293) (lf 1008922871206674490) (lf 5704884293) (lf 5704884293)) (node (lf 8781695141208057757862) (lf 7674728314962298044424) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85771235573788))) (node (node (node (lf 11342585993) (lf 864791193341919286) (lf 11342585993) (lf 11342585993)) (node (lf 1417261) (lf 1080956277062664232) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 119853479051350) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7231862349700968775702) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 1080980467862077524) (lf 1450129) (lf 1450129)) (node (lf 132503030800529) (lf 1116991671687921716) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232775720983) (lf 1103490770692259866) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162407) (lf 7231916401692590342182) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 7527082315773431414812) (lf 1286173) (lf 1286173)) (node (lf 11584834533905444192282) (lf 918834385313693750) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123160269275294) (lf 7231790284410349322248) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424613) (lf 8191327254005001420868) (lf 3424613) (lf 3424613))) (node (node (lf 99517413499043) (lf 6715425583125804515368) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 136347495727162) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040681643) (lf 1044957168468213768) (lf 16040681643) (lf 16040681643)) (lf 819747500218302504)))) (node (node (node (node (lf 1204357) (lf 1080956278874701864) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 8486322021404397453352) (lf 127004935774371) (lf 127004935774371)) (node (lf 1477229061658411016) (lf 1080969471202082880) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16175194287) (lf 7453160222693544607756) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552966797) (lf 116557561364538) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8855256905078282829868) (lf 3288719399) (lf 3288719399)) (node (lf 7584096337) (lf 8855473106447699329120) (lf 7584096337) (lf 7584096337)) (node (lf 2007277) (lf 8781505945485701529622) (lf 2007277) (lf 2007277))) (node (node (lf 12147925139) (lf 1035951066443415563) (lf 12147925139) (lf 12147925139)) (node (lf 434197) (lf 8265096207105371308084) (lf 434197) (lf 434197)) (node (lf 15101272277) (lf 1103490771766001706) (lf 15101272277) (lf 15101272277)) (node (lf 3244351) (lf 8191246172719034187814) (lf 3244351) (lf 3244351))) (node (node (lf 1564831) (lf 864776894657544220) (lf 1564831) (lf 1564831)) (node (lf 864796144030826654) (lf 8486484158687564480566) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859779) (lf 7231862342004387381256) (lf 1859779) (lf 1859779)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 819754091852234763) (lf 4630585349) (lf 4630585349)) (node (lf 3288670247) (lf 8265006128515753967656) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104516) (lf 9150666030031676768320) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507057856689) (lf 8191120057635816423436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187975) (lf 954868679756480523) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1103496267042521096) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 7674638252865355120666) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044239291965446) (lf 6346436651858344083484) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 1008905279289163828) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 1103496271069052996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391821) (lf 7969876242132420296752) (lf 3391821) (lf 3391821))) (node (node (lf 15101075613) (lf 9150449837458353291292) (lf 15101075613) (lf 15101075613)) (node (lf 5033746499) (lf 981890277923356730) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 7305703361494888349704) (lf 135805726957799) (lf 135805726957799)) (lf 3408255))) (node (node (node (lf 73735) (lf 98965375451188) (lf 73735) (lf 73735)) (node (lf 128104984289417) (lf 92365688324136) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132676) (lf 1008922871206690900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 8191327223218675843084) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 954875280248963148) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 8486322028001467220020) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522401300) (lf 1103490770289606676) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162391) (lf 1044931881579446308) (lf 3162391) (lf 3162391))) (node (node (lf 118757323341960) (lf 7084324429206577840156) (lf 118757323341960) (lf 118757323341960)) (node (lf 8120623145) (lf 1035927976698921014) (lf 8120623145) (lf 8120623145)) (node (lf 6510338139) (lf 134705745428568) (lf 6510338139) (lf 6510338139)) (node (lf 3391835) (lf 1044943977952362558) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 8855446047466539712540) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 119852807929914) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 7453376393276635529224) (lf 136905372803303) (lf 136905372803303)) (lf 85770967367708))) (node (node (node (lf 221195) (lf 1008906381149601846) (lf 221195) (lf 221195)) (node (lf 3288703013) (lf 810742494819418156) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 123152013983830) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 7010510428015306260502) (lf 974935) (lf 974935))) (node (node (lf 1543675923) (lf 119852807929867) (lf 1543675923) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 8043645206227906461748) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 47834326425623) (lf 1103478676735262756) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309863) (lf 8191147093527231856678) (lf 3309863) (lf 3309863))) (node (node (lf 10537361557) (lf 8264952078723155656732) (lf 10537361557) (lf 10537361557)) (node (lf 483357) (lf 9150503894947532996662) (lf 483357) (lf 483357)) (node (lf 193520556818520) (lf 6272568599774962565128) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408231) (lf 7969930297422576746566) (lf 3408231) (lf 3408231))) (node (node (lf 99517413499013) (lf 7822230227550390878248) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457193447558) (lf 918839882871832640) (lf 126457193447558) (lf 126457193447558)) (node (lf 130857723052202) (lf 6124985642184786214924) (lf 130857723052202) (lf 130857723052202)) (lf 864783496492089384)))) (node (node (node (node (lf 1335431) (lf 810742494416699403) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 918826688061063208) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175256455500754599946) (lf 8486484164185122619456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 7453178237092054122508) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980976582794) (lf 119852807700491) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 94563771826220) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 1117024657037197412) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449862207) (lf 8191237156723686408214) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295474325) (lf 126452897726564) (lf 14295474325) (lf 14295474325)) (node (lf 134152566751396) (lf 9150539922645040398388) (lf 134152566751396) (lf 134152566751396)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 3211591) (lf 8191291208715307974694) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 981870486714007580) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 8486511180285328752694) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 8191093033839028895752) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 864790093561856052) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 9150449844055423057960) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495237412451287052) (lf 8855392030659290234956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1085498367919587504) (lf 7453340366678639755276) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1302667) (lf 981890277923356683) (lf 1302667) (lf 1302667)) (node (lf 62125695688745) (lf 9150593961442522431532) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916739) (lf 1103512759717183496) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7674728324857902694426) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 7084306414808068325404) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 1035926877187637300) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853205) (lf 1103512763743715396) (lf 14832853205) (lf 14832853205)) (node (lf 3342673) (lf 8191291214212866113584) (lf 3342673) (lf 3342673))) (node (node (lf 15101075601) (lf 8265096193911231774748) (lf 15101075601) (lf 15101075601)) (node (lf 15235326147) (lf 1080969471201902650) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 1044931879700398088) (lf 128108608413863) (lf 128108608413863)) (lf 123154362793995))) (node (node (node (lf 1122439) (lf 1080962874132037643) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957384) (lf 981877084455125032) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854107422429315212) (lf 8265123246295321624660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 1044926382947483668) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1080976068271767563) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766697) (lf 918833285130829876) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002018649834406084) (lf 1103473178237517846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293463) (lf 7674728330355460833316) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 8264916049926136627228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705065) (lf 864791189785149494) (lf 8120705065) (lf 8120705065)) (node (lf 6376087639) (lf 5460866824533992112136) (lf 6376087639) (lf 6376087639)) (node (lf 3318163) (lf 1044953873557159998) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 9150620974244193681436) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 131948912230458) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880550) (lf 1044943974328483848) (lf 136355549880550) (lf 136355549880550)) (lf 1008892084880637963))) (node (node (node (lf 1269899) (lf 1080963975187660854) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 810742496698466348) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 131948912345174) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 8191102048734865047574) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 126452897726550) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8855301945472603127860) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 1103500666968145956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309867) (lf 7674701309857208188966) (lf 3309867) (lf 3309867))) (node (node (lf 10537312397) (lf 9150395794262824747036) (lf 10537312397) (lf 10537312397)) (node (lf 434221) (lf 954863183272247350) (lf 434221) (lf 434221)) (node (lf 15101321433) (lf 7305586267904576503816) (lf 15101321433) (lf 15101321433)) (node (lf 3539303) (lf 1044953874094030918) (lf 3539303) (lf 3539303))) (node (node (lf 810740302977712260) (lf 810740298614734888) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973270597) (lf 9150503900445091135552) (lf 5973270597) (lf 5973270597)) (node (lf 1941709) (lf 7231790286609372577804) (lf 1941709) (lf 1941709)) (lf 954855489308098600))))))
set_option maxRecDepth 524288 in
private def p31723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199c26f44e58cce1392190c66906410c9633483248d1f199434746938cca1a4a0b3c07f02cd059603f816482d701fc0b543f780ca0fda1fcc06507f13f8e1e08fe2a1cf03b47e44fa580c63e9237dc6fb04c943962cb802ea1c717fc34e505781b6415a870c60705151bce19786f2a1bf181c22b41318312016c19b8130a14b00b4100509d8b0a12c21fdc06507f5410611c90a48e331d7c38c46f38546016c0c4909d0de6410238bc3330ded1bce379879f0e2d1cce38d8732a1bb0e2454550db8056005c1f1505f81ee417a86cc0eb00e3017c0384fcb80863f2a86bc373153543560ca80d0a1a704f408550d1839607f2867c0b9017a15c2866c375132d1b2e01f85d900e102ce36580b2a1970d5c5e050c981e611ec06850c781e611f40685071a0e20232862c63b0bc51b563c186d4a18701e483e509180c64242860c3b7083d418683080b2a17f0a7482050bd81e642e285dc71f0e5f1ebc39750b981020aa406850b785d20342831c0b320c604ca85ac06305560342857c18900ee42ba859c47d0afa15b2858c3370ded42be07d90ad866e41f2855c0bd05f542a6018808ca14f038c06846cf8d9e02ca362c6c50165080e101820c8f2f1ec43cb864ca14b036c37b4a078712281a851c63b05f542861c58b50a13f015c11a803500d542761b68390a0a31adc38246f780ae41a43af86f7041600340029050a0d3015c35d86df20d141868308210a0a718ec17b46a984de0bca008c0110166414c35446ff8ebe1bfa392c71b0e4941c683880b28d8f1b1c059509b8d6e1b02098c0fb0261098e1b68262a13312ec2aa8524a063018c8185097833a4256156839c8e7f01e413146c38e7e1c6c361509381ca0a0c17950918b7e0fe2847c2ab044905b603f816ca11b18242ea5031855640c23abc7b10ead1e963d387a48d9b1b340594fed8ea61da43de47438f621d0a37dc6fb1fda0b2a845c197073942262518640a10f19dc2ad86a4a10b06741d0416d832603fc0b6503781c640da3d9c7b50f664082841c47f01a141b6070906ca10307242d38212a0ff1e7c37946b78f3e1ada82bc05b0472415a83ec0590166418c09c47158f6a1c5283dc0cd07411afe3d786bea0f340ec16750779f561daa83ac59d20971934825876aa0d701e402d81c920d6099437886fd8f5e1bf2830d0610de541ce02d906aa0e31b143d686bca0df035c13c82cea0db01f401f80988d931b2405947218f3e1c82835c1c904191c1e1db84f907dd1b6e0a482588d57016438346a780b2036c12180b30d8a1b2435386ab0d661b6c834c06b000604c27e4c0431f91419e35f87af0e054196041847901a11c1e38380b2a0c71b6c830c79f0d911c1e3658fe702611ab63568706a06f01f40bf9036a0bf016418c836102621c2c36bc7ad0dad41760359039816640e4359505b832e0342826c19707411bbe82686eea0b3061c0985057806601aa82ac7ad0ddd1b8e3d786e28e3b1eb438e50538f5e1b1a0b4c07f02d11b7636e87830de94146098806b209f1b5c826c7ad0d651b463d786d0a0971ed43ca50498cea3fea823c05902611ba637481c7208b0c6401e81e8a0871ab437b42038dee02cc35686cc83f707ec00c8202a07f01fc81f50418392082a81fc10102d940f6165903b81661c0481cc7ad0d8940de0238098a06b02e405d83a0a067018c15b9031839608923c7c063056e072c11346af8d5e1e3a817c66d0d463eb67d6868a9f7f01147df502d81d60bda815c07f02d90e6e243858687330e6c06583988e13145424b8ff88d631ac4384502983aa075c33150278a321a42812c6670d39408e337868aa04319b4352501f823a406e334901a8af3125c2bc501d8cf60fb427d501b860e0c8280cc6830d21405e8078576a02b19b434541cf839e00ba809c6790d4940462ba900f8e861ec43b1500d8a821a72348c6650d211e663cc864ca017129c32047458f4e1d12804c47d01e20342803c6650bae1a0434750058e821d563da8754a00713ec800c7410e971ed43a54fff856609b27fec5ff0a82109c22b4ffb8d42189c3d987b50f113fe63458ff78aea12ce3d287a70ec912a625480bd09653fd62828ff3896e133a7f8c04f07cd3f0e1e08fc2863f19a418f4fef8dde3fb63d687009fd7100c6ef43f380ca0fca7f4c7231fcf1e0c36e43f587ea16cc2de86629fcb030c064802e839f073c0e886629fc7019424083f29fc3122c0684fdf8a8e11727eec1990ad13f6e34086929fb300ac1de83bf025a0c743314fd7816e03140e04fd58c0e1a7234ac6650d293f4e2c0847d09613f4617d8fcf819607027e6c5e90bc61a043484fcb80be03ac12880709f93017c12a80709f8f045c0f7802e9f8b0abc3104fc3810612042164fbb81060eec7dd4fc188f615ae03283b907e9159e2b580cd0acd3efe02f80ed00e13ef60cc858108fa15b27ddc44308f210b27dcc47b07e53ede2a7869c9f6b074c1364fb38f461db63d8876c9f63151c34e4faf8b8e3e927d6c7a11f571ed43d94fa99f5231942838c7a9f53142c2888c5a9f4f12fc260802e9f4b074c158822c9f47155425d85229f4314242488f949f3f143428a8c109f373e6c1aa835f1f3b284c2858a0e9f373e6c1ab8b5f0a162d8a7cdca330a1628da7ccc35506be28627cbcc190a1230aa624c493092e31227cac3ed0821) (ReplayFast.packedGroup 6 0x242c2a088dd09220f3c21c918d8e721d148c5cff512011d6e03d80750eb61cec8c5890b0a82237424883cf0871462e3ac87450a1e12e426783d3124145be03b807b00ea4594485916f0a96151446e891722f712448bc875b0e7610f28b7c4e10cb210ec348892e887710ec2868900a2d7155c2bb51658a7e12f4270443b88761e0e3d19014887710ec2fe875700ee01ec3c1891722ce1a74333918b22c91e0e21d85fd0f06458e34e866923191e0e3ab873700ee01ec3c1443b8eae1cdc03b807b0876459c48b8783a2c645ea21dc92112561d5c39b876d231e19b4344807b00ea10ec48b916f11da45ac27284e1079614043c1859b0d1623742c487a90bfe1abc2ef84970c4e18242f9844b088639528b7c9210eae1cdc336807700f614448a8915f0d16242c46e87ab0ece46641e5916f1ff946663a1876d0b36192c267443b924224ac39b918f00f601d48cc88dd087623b41eb843e88771d5c39b807b00ea45ac27283cb092610ea8ccc9210eae1db48c7807700f617fc8cc88ed22d613941e5859b12021624325852b1216109c2fc85f30a660ad42b286208a57157c295519992420f4c4808507232f12dc3a184cea32b12f427248a786ea229a8c9c2ed0c7d463e8c791918fca0ddc453518f823a463642d8373114d462e453853d06e6216c8c4c6690d39232e418838306f61f940db88caa30f13448c2c74923071eac34551818a82109c299517f8e86156c8bec7630ae945ee48591798aae149a8b5c07700f612d425e916aa2ef0acc1ce51758f461a2a8b9c1f1223d04a609484e4a2e3144426783cb08c245be246857aa2db12f429950b785b242da8b5c52912150c8e0958322a2d3047c270516780ee01ec29e854522cb242c8a888eca2c701ec03a854111ba124421e516185ce19028afc07b00ea45628aec12b0649456e16f83aea2b3125421e51578ec615da8aac83122a7180434e436f860a0e3c1b75151897214a2842c2b32109453e03d84710d89429e03e90a683f3005c0fc514d8a8214e288cc0f1223138ee06e80d501b638ea804c19920113fa602c84f90e0e3fa409c514b8cd207fa8a4c5910be5451e01f809aa28b181c22f505384a6414a8a1c331208d450617982f90c62097289fc10702c9449e0758045224d44f60c68337208d44ee07f819302ee059289cc1fb03fa0c24190513782ca05a4084853289b7013c26d50e58b32439289ac54b204944ce2a6869ca263153c04e512f878a0f0c3314131866e04c436e820aa25b0cdc07b90bf22571b74823512988f60fea893c25700e1449625c8522a247071484f86ef0415448624483faa23f0c1c18f411181f20442851c0f32145022e84d808a8303060434e511d8bfe17e21dfc29d039201e402d86c920fe0efa88dc2af0c620bda86ac06121a918e631c869ca23316040e051178c7612c288ac54b0d39444e1d6908aa223181414741d1850a17e432f81d1064207fa887c2ad034a431a7f0c1a51fc14436310910b8b2217e2884c61501a1441e23d83f8a20b00cc0355103808601c2088c03d06320442880c48721e53f8615d8fe0a1ff121c1fc46d38112044436986c0a1fb16442e850fb8666416436e8210a1f317f42fc50e9a1d242fa87bc33320b143d631a869ca1e70ee41f950f1805a0f82877c6650d3943b627c8138877f0efc10544db89b60f8a875c601051543a637a871106c1375e2018dd6a193038c0d88098a1831d4c32650af8dae4162854c0e100e142960738451013942061dc83e2a0e3180414646fb80f209c40e386fa877f0c9c1cf43bd877e0ef4331506b8b0215ba830c06b209e4162229c4530d393fae3b385748d77410c35d806a9fb303c42554fd189720f3c267434b82920d0e1a1865b06951bee14a86fa9f8f006c8524f9780ea41c2101c05b04051ed602d906087eb01941fa47b1809e3f623d7c1211f8d098e03c82628f5b01ec86047a7854642ba3cfc05d21011c1e23787068f3b03bc7e8479b9f3e3e5a365c05f0d951e6603290c88f2301d48544787853a41aa3c2c40f1fd501ae02b806a8417016c105408d80ea0232132c07904c9057e03b815e811301d4044441b80f6106a1f7c05d07dd083e02d820e8427016c109420d80b60832108c05b042104e602c813882670164099413580b204d209bc059026d107603d841c811701d4045408f80ea023a3c1c495086d099e03c8266883f01ec20f47818f4e1e623bcc7a70ef11d3e3d3874e8e531e9c394476f8f4e1dba39bc7b10e6d1c3e3cf870e8da71e7c36946c58f5a1b123b4c7ad0f011d9e3b487668ebb1da43ae47538ed21d4a3a4c7690e911cf63b4873c8e5b1da4396477b8f221dea39dc7910e751cae3c8872a8ee31e443b843918f6a0e423bac7b50ee91c6e38d87868ebf1d7c3c247138ebe1c4a388c7830e211bae3d786ea8c9b1e7432647958f3619321c8c7950c9906261b68189053e0e4285fc05b217d416607d805920b1424623d9090a11f018c8474fff81023ffa7edc6651fb53ee60328fb89fa703c47e9442d810610b2050c07d0141027603e809c864719a41914faf80c63eba112c063044908b6031822c8453018c114422780c6089a115c063045509b6040826c9f6b02047da44e18cce13820a0c0610281026e03e809a813301f404c409f80fa027a273c66709cd138e33384e289bf)) (q (ReplayFast.packedGroup 6 0xca419084d506f20df40d9896a89ab196c194832115ba137426a8bb889bb0dfc54d8381132e1a0c5a58301176a1a0446e866b0c9e156c2a486a10f6e1ef43a187570ece137434e86050c0e2efc5eb8bb08a932ed42ad866b0cae193c304860b177e18142f9869d083215342a18bb3176e12dc2818fa30eb21d3c2d2878089bb15342a7854317662ec45db8431896e140c2678fa3086215d226ac65b06520c8426a8adc865319ac086890b153e13747fd832907020de44cb8bb5177e047c3058bb3233615245dc519b979a156c3a091919f561a822a4ca9f09ba0ca41bc84d5870206cc4cb43299ff60ca454f84dd12160434341866b0c9e2b8c5638aed15ba0e2c305837b06fa1a8c53b896b0f6e047c3a18ae1179a12dc57384d50a921a743038adf07ae2ba27fdc329153e137408686830c9e3fec5718ac715ba0e2c1bd837d14ee25ac302811f0d3a2b842a4892115cd3fee54f84dd12160434341866b0c9e0e041bf8379132e2a6c5a58bb5023e18141808bb30d3a12dc2a18549176e2ee42aa8bcd0a061d047d5874b07221a842d2c5a509f513760d88a9f12160434341866b09ba0e044ce8981037a26842ad89c11336146434a8ffb134e17748c7c34f12793fee30584971ff5137654f8329021a2b8c4b5838314ee137457089c1037a2b9a8c6c51b0d2913761948a9f15c6242c335864f0a3206f4573855b09ba1a748b4c6050c0e2bb45eb8ade89bb2b8c573855b0a7e152c26e856715be2ba428483d11edd2f5e305918c953f0ca448586830cd60ddc1b98375153e2f5c08f895112e625a41c78305037a25dc84387b722d214fc4ba84bb0f2e162c4bc518d892a3fea8b4c64f22a52f5e1948a9f06e60ddc086868317ae25cc4b48971071e24840de8976808301040384bd7865206c454fc37306ee0dc40868683159225b457a838f023e2bcc4908a9d83662be2194c90b0d0619ac32d8901024a0c7c0ef8329153a0dc41bb89ab130626b418284b7125626c254eca9d132e26041bd895503e20d4c49e4a9d83be0df41c18b4b176a2a6c0f88a1d1776081c2c5917b0ed61dd41f685ac9323156c80e436993360df45d943298cb60c7c092890b021a19ac1b4838306ee0ca454e899113822a7a4c8c66b1216049432d831f06d20e0c1bb8329153a15cc0ef810d0d061a040f881ef045245a41d781a922760e141d080c1018e033c3d7856f124219ac32c8bdb22f61dac7d586a50aae26445eb5169821a0af4173918d12422f6c8b4917aa31b04340a1815122d245ec5aa8bdb0a0639f41038a269cfb0cc473e517b8b1616728b4c7730eda1d243c58bcd17be41d63058628979b12dc28184d0953b077c5e68a9d0ab62f442c5859d0ed63eac84386a1070a182c1d782e717a90ca61b48377024a0ca40de8bce865319ac341890b0cb60c7c1b48377070645a483a8329037a2f6283ac1bd16a50ca625b81df021a41d40de8be9065224aa8b4c1bd154141d625b81df03e206f45128be9040e162c2ce876b0ee63eac3ba87490d4a16b427684d0939b162c305859d0b56271e3ba876a924312dc4904369824a196c480890b021a06f489d8369133a266c4d089c1896e140c2ad8987a02e13421b4c65b063e077c09289010d060da44de8987137e0e3c84389c10fb31edc2c5876d0b390da61ba865b063e077c48086830cd619641b487d70fb226244ae87af071e0c144e5858b1256167425c876b138e3eac3528553132310ac29d4369896e077c4c8898d22c6263c1b4892a932312dc0ef838f060a458c4e9892b8b1641d2485c6830d02196c485837106ee24ac4808125132226cc4e689c3071e06f44ea91638a062f962ad8bd3a10e26962bb892f8ece1ef2495c37306ee0dc457e81b112f52486281908709a2245e3a287b892171a0448b8681121604945e948dd92422f4c28c88dc9243242c48bcaeb07020de44d281b11779242e32d832112162f7425b868316ae043426887410e863eac3b1891720260e2c5de81bd0aee2faa48bcbdd0cb2154c2af855b17ca2fac29e913b0a69242e5ee865b119614145e94901823a0c82476c54d22d1237632c84e1114e153457583811349232e0928320914f196c190485b8a8a1a723adc54509bd10ee07f816487cf46441f3875b121610ec497885b0a36245a42dc501087624bc03b807b0aae45e43ac87570e8a1d3c3b185750a3223b448084b91fea19dc1fe84fa906312f426f475b8a8610ec49786650d3a18043ad47e58bfa1a7221cc3c107f50f9e03b807b00ea229c48b83e7087223b42a5853f11ba45ec48543e787ce10ec497885b114e245c3f2883107ce10ec49786650a1e1a74303860511ba12a4490892b07a2124c7b448a79196229c21d892f22ab19948a948a78a8a10e4476485b91da137c32c869087cf0f9c42d88ed114e13743f288310c0e458a42dc3e70fca20c4303843922c51f963f2837f10b51f964538383023a1f927f8c1df063d0f9e45383e709ba10ec49786651fe245528c5c04f07c13fc61c1837f0fca04ac42d43e79fe2229a1eec3dd00360f9a223c447095145be357862ca2cf039c04e444b88960eec1ef48a7a2de23b421c843b125e199434e916f11da01ec03a88a711ba0f3c8c6843e914f181c3adc8a7106110e621c891722ce151c3ac88dd0e8a0f3c8c5443980ee01ec03a875b22a2) (ReplayFast.packedGroup 6 0x15bc77085dd1e1e3c7c6d78f170c763bdc121920e9e1f484474f80c5019215bc77085dd0b46140478791e30c7614649024f0f80ca017c6f38f790476483a770c5a30192031c05b806500c612c43108f1f1ef2169c7c74e9fa4221a3406480c5016e019402f8021002614642b78e9f1dc212c46f38f7907c610047b54ee18042004c00f85dd0bae203443e88eb123e0f8c90b83d303fe21640f28ee09d3f032405b806300c2008400991f90962175c475891f07c60f4c78783331d3d47e6031806123f146468c88760a4231464280921f1e06488c908887ca4473c0c90f80c5019215bc28080c700c601849109225073e3a4c913867d07da488a913c38b1191489606280c90ade488428c85010d1e196c335868124460fb448a88eb0aea1d8c3a181b102a22f343f18321021e2162911c0c5019215bc03188f911fe15d43b08fab0d42169c793522180ca018c0308ea506663c5a7f5c6a51fd61ef290fc6830d1d36fe1188dbea43b150c34e521ba002133a90cc2e703f9485e0318061060e0d2290ac06500c6484e1f68f18a42321dc439920110e1483e1f68800a41b0fb4905c3d31e114826031920904860904765520980c6017c6d1823d1b25481e6d382431ddd4816010801307c6017c90288eb123e20341e98237047636d2902c05f240a169c1f68801046e08ec6e05205a40a20043fe8809096e0f4c80e84110e561d42902c06500be08dc11d8db6a40722448be50c18cf6430480e5201896e40742ba91ff8e961d828fec3ed07a63d8a8fdc06500c6017c01080131e2636ac20083e31e1547e678f83331d59478e06480b723c547de8a5828ea3eb0ea411b82d2a3e70a5c10151f1838a0a9410651ef9fca0fea885c5bf23653bae30e85910b95384e81482248e63106c308875f0e6124d60c380fb027124c602c818f0d9922ae14e8212914719a47ea489d87a2166a44bc1971ff52246287888787a64662265c64b0996167a440c42708bd21a639e87728a47155c29148178c0e025c14647cf8106020488547cb8f861f2c8e591e70bc61a3a3e5c7c3239617843e191cb0f9e1f0c041807d0102205c3e586010bf2202c146828f0bee162415e81df0c1218a440e859c8f9705d41ab87ca903b1dbc3c647cb86ee06c43e54817818200941128175017e020403f8931110e20741038eeb1d660db41d08f048f9f24d44408357102d05d60ba883d03620e043e741758f86472c4558175021a049444b88a5037a228c44e8bcd0e8e1dc4357886903be0f4c2d0486980fa0204144828f057a181c448862c8feb01f404082df03e20a220bac7c310d203040128321064a196c0f882250fea05d48138357116105d63e191cb115622940d887cf10d246ec06180b500fa009c00a8897037a228c1f184b1092e0f4c73281751c251f0e3e1882503620e0c3e751ed829e0c928f5c74b09f947a674b832f1d053c1e1998f06a3cf030c06080830102195c34091d49d9b39bc1998ecc9c4b078c2d04e139c260ccc71251e58926189a3e1c1b10f853c0e340868e9d273a4c1998f02a3c718bc25847c386ea1f0a8f0c4910ae9477e28d8690a3bb3eac35151db87ae166a326c64d23b31d2426751d78a9e11728eac5f90bf617f431051d385da0e841d751d18c2618fa8e7c3d3099d1f0e1bb87c2a39b0f8c22f51cb80fa020417391c49123125444851c9897213428e3c03100d54716302828ca3871dc42cd51c183c645ea8dfc1f1051d46f6258845c8a4b155c29251bb804602fc0a051b98562074c1134a418556072c122822683b7292c1e88a4083b307640ed8662a36f3e8c28585550eae455a8dac079052a1b328d9c1cb0492089a85dc46d076e0fbc85d841ea36315fc2b751af88e20edc2d383eea35b03ec54e51ab80f611bc36251a9846a07140f451a782420c928d2c19d02c9468e33a86a2a34303bc82d519f89120fe28cec63b233711ec256518f855209ec0e6826ca2d345a46df823b1df145a611b82431b611ece3d987a091b70f3c1e988daa0eb03c40718e04a0c7171c1164089a13602227fdc081056603425ebc5ff0be92ec607b80fb1be52a7e083902a953b0164831490b80a200ba2d2c5930d0a198a2a4c295038e09c413244dd819e02f4113801900e1135631282d28873066c08081408863120421c42fd833a0acc1cb42f585fa02ec17a43298cb60ca419084d506ee0dcc21884dd037a06c44bb44dd86e60ddc1b8865b06422a744b644318d060ca432d832109aa0dc41bb837306ea1a04335864f09ba2bf457a896d159229e42ad838f210e1edc3de87430eae1d9c218869d0c0a181c57f8bd715e110c62a6854f0a862bcc578843115ed13761bb8373036225cc4b4855b071e152226ac4d509ba169226ac32909aa06f432d832109ba2b9a2d2c4d5070206c40de89a089bb135426e838106fe16940d889548b4b13741c084d50d0606c44ce855b121616941d7490b93020b7c8c748dd89163f1226ec4d50d020ca446e865b064219ac571855b036225ac1c18a770f020ebc17384dd15da1e2430591908f03156c2d2c3850a93421c3de87670a1215da26ec2bd05ce41d457644d58d020ca446e865b06421a0c335864f09aa0dec1be837914ee25ac5718ac707161374573855b210e1edc3de87430eae1d9c8b4869d0a9a153c2a18ae115be10c457244dd8cb6))) (q (q (ReplayFast.packedGroup 6 0xdf41b8896aa47325fc91bc37715dd1cc62388730a3ef1a5c8fb52338cea48da8fac29923e91c5e11d871689ab037c26a4fe9831e3fa2896c18d225904c61518130a0830a5c8205229891a48a2918c03b247146c602d923ca35348c491948818a8222028d0c03523514676079919ca2870ab48d05119833246c2829c0f320a542a60c691428a5712ec2954263853e098a831c46d0f591e7e150879e8e0f01743834fb580a249ba2b6c19f0ad935be2a78d6e90bf0ae4831485183324462365c0e10d951e4606a8790908b16d492c481f807e42a239ec2b11f691ce624584cb856a034221ec4950ae906de0db860106e60dfc411431b89ae133c18d84ca836f06dc2ff8844836f180440f85fd10be06dc42a83d100f601d4249843d0e721dbc13bc2770b4110fe33b86a0836f06dc2fe885e836f17fc422885507a2180440f807507061f1c1bd88410bfe211403d843f0e7a1e4c3168495036e2142946c58b11394a2e2ed8f02a5130aac1154f198052005c0ff4f11881e10342038f211e223f0478c5287839608a293ec33324f94a161a18882a507197c2e85281866608ec07b80332502411c05680a30d771aec1085281806608ec36f8fe720861ae410880a500d540c61229030a4ff039c04f527d838a08cc10548ab839222aa93dc04d02590da61b4837106ee26aa93cc37106ee26b293bc38107062a2293ac54509c148a62029240a01b03ac17d4785a01a37a43c28deca01b48a4806408980620222939c81d0c5149c60e282a30415451e0709146a4df094c13d926d839a07f2935c4bd0a6949a60cf843aa4cf165401752658cda3eb4350526387723ee2930c5b92241022606a808900d514c60848531205515b6241852f0ad9497e2ff8597084a17ca92ec03301b601aa92dc1cb0459496632b86510cba093481482ab044d03ee0258098802301dc07d81870021495e92b88e70a16238a92bc5110a0e23e2898c0b7002644c404c523b80c248ec20084051d3549562a584e4a4a712e426752518ec615ea474c1c511d11126010801308920f82927c7a30e863fd2926c57d0a3e15a2925c6670a39160e2c1869ca4930c9c17e5247831e491627c8132a4870d0c43b52419ece102c7bd44d980ca351a1efc0210026150426c83dea2970194009801f229633ea91fc06500be377c6ea83fd1bd148f603a829701ae1b3a91dc06100be35f46c0c3fd1b0148e613c808ca46f182c2d4523581b608e414b86c5153a1acc001806aa4673d9c2068f7ea46310042038f70a45f3504916c40b1a6548a620384051f1548960e48202a0e70a748395123846a448a910c6eb0e05484613c9078a40b377c1ff8dd4a3e7003c1f751ad8c0a1a72474c23123e5236e33383e291af236c46b83d111d140367bd840f1efd36fe6df8db0a00319a47db4f8f8c6e17a22e9c2a32161173e2e986570b9d398e33686a09b5f109c2f94d6f8c0e025c2304923830e46b2477c0c5003a3edc0b3485383ce1682423cf8f240a14046d788530bb61774423885d0a3223bc24b88e711f2244490d891491df008400983e300ca018c03088ef124624a448183d307da3a641998f0890bb489443b4847a40a14647c788530bb61a34280806300c20d2442382ff10ba239c47c8911122a12dc916485da40a14646d78f8f10a617742ed8501092e23bc4918929244240041e9858b0ee60c642cf4853a40a3e3c6b78daf00ca0084009801f245214649088853118221ac45a88b9092e445c46685d707c623140ff900d11920f4c1f68edc90a7481491485191f1e36bc032806300be00840098359108e21dc4388873092e21fc2eb887d10f20f8c1f683d31cc63732423d2050a323e3c34685011b5e018c03091170692213c423884905fe125c25b885d0bae214c42c922d8b164302914d2050a323e3c6b78daf00ca018c010801324220d4c46088b5092e233445c85d711920f8c46283ed040e482a908cf8f240a14046d788070ffa48444048801101a486e1e984b724364072910c7670aed35be90285191add3e3e6d78f8f244135be6b78151240935c62c5859a9adf35c46d7802100260f8c6b75001923224a448184b7203a40045e64d71874636bc6b892291b5e0194031922b880a102c9118f08a45300cc06e868900ca01840108013047601ac35c871106ca0ccc1f1840508163a62731c23b1e1135c66b880c9018a017c01080130ade0f8c6e94ddd8a8246226b8cdaf01920314032805f07fa15bc6ee4d6f80ca35bc202840b1cc535be032805f1ae20ff46b75227920617742eb8ee0a423176c2eb9210a44b125c43f52238042004c1f1522180ca017c7c084051bdd48169028daf00ca017c7c78deb080a3df2908c497102548166d78f8f0d221a0c902840f1b0948164398403244147e60ab811d1fad445e3419216a01b20fc0f288c49def143c28288f89dc32004439820711fd3a7e43b8915040e201a6c2c06500c2017c6f58d8509e237726d7ce9f00ca018c030805f1f1e3b846f58d851b5e377419984f1203221ca770ce9f0d223a7c7c780c9016e1a0434186951dee40342ee84b11dc247e443e500d90021fbc40683ed24413bde06480b700c608ec1218f1f222e3bda7c7c0c9018a15ba7bcc2130dba04e278bc0c9016e12ac8068f0f819202dc258860309553a7e74f921101920314032806300be) (ReplayFast.packedGroup 6 0xd345bc540da25e0feaa05c3d724a6502697985a0a80f043428084d0a80b124c21b54038572384aa00c67f09f94ffe05e856ea7fb4fcc2ba53fb819a12ba9fcc78d0c514fde287917fa2fe3fd2808c3cf0922143c8089252a7eb156c97153f38ece1e4a9f8d12f0ba14fbe3ba8788a7db19c48c28ff4a7d70f3c7fa537b869a3062292c4b90a494dde9bd937716014cee9f5835526754fae4f7835f15914fa62878ba2a7cf2e141a78a50a7cb0d741a88a0ca7c70d4450953e18a2a30129efd3db27bb2cf42878b1ea7b714542898b16a7b3144c5be53d7a7aa4f169e2834d069e28fa9eac35b06ba0d4450453d386b60d7451853cd890615ba8dec07d010602d406191bc98fb31f42878515279931f69e9851318f94f4e62b850d18cd4f461f985cea79f018402f815698fb141463e53cd8a1231728bec05f00c6097a84cd0990aaa45f2966ca7f06f62bd2293c575259a149a9e5c55b0aae2c8270ece1d16014f264f9837b13c54f1e03f807d03054f1650d835916d54de61bc9378a74b15349d253c38aaa45f47d153c1892214542ba53bf8d02409a9dec55b181d10fe2af843ea777157c73153b98c16189a9dbd34506a20d6c5b153b58ba217349d9c48907e54ec62ad850b24c914a60ac8528a74b14649d253af8bb63f6a9d6c7450f19148e25c85229ce339bc738840b07fa3662738ce7109f23b8a737cedd09f239ba9d5c3ed24654ea62c5917b0ed61dc47d587750f524b8c91984ed20454e9e27d874f0eb14e9608f84e6a747180c87753a18a32459216ec2dd04b14e7e1bf8aae98df155c637539d8716421a4f5c1e703ca27aa9cdc6850b2a198a9a2d34518554e662af855718f938867108c22a72f2a141c1897aa72b0d7c4fc539395fa0dec542534787024d1a9c8c35106ba28529c7c54d023e13929c6c5150b3a3ece7d9868aa717157c63b496386fe258a8c5c53f097a137c8b283bb23154e2629f84bd00a2013427253878bba0bb412d51618c0a45827fbcff720294e161a68b7ca7070dec53e51d9a3b21dca9c0c1e703ca279a992d3250d15473e28791cea6f70de49bd5375a6ea2be29bfc3d723314df64ff835715a94dee1bf8ab2a6f30dfc555537786f62a229bac37b15014dce1bc8c2aa6e30de4618536f86b628e29b6c64f0ca2172a3c1c3d30a261e0a9aac54726a94dae27c8e0892e329f41c18970a67f4cfc3b953698032423a9b3c38312f14d962ad86a0a6c70c0433e8390a6c3081c768535f85da0eba96cc7670ea61d2433b84b70ab64b629aec68506914d6e3a5833109f94d661768640a6af1a0c9a753558946161a9a9c4a30c790bbe17782dd01a14d36342934ca6a30d6c4d8534f8bba1a3a9a6c5d70d1d4d2e1bf895aa6930de41bf8aa6a68f0dfc4b05329890a0342984c04901354bfe97f8b1f2652303297fd30925fd4d161a68ba2a6870d7451b4e2386b6388a975d34325d625fa9a1c37d07022c029a0c0e701354cfe3a484d68f0746643c1533d869a2dda99dc35713e54ce6130914705214cde1ac8a4497fb0d6c5fe4a2f86ba28ba99ac35f13e94b2e23c92caa6670e141d7533186b62fea997c2e30c894cb664a850319014cae1eb8ff2a6530d345c24e2386b229aa710c34d17353876502835315b520ee70e8e230d3e38823e3c7c707020dcc3e647c78f8e0ddc41d53278a1a1a2a992c7a30eae3e8a991c47909614c8634085d4a63f190417185e4a63b11e42c3531b819a0e7a259c57709661a2a637c55b18dd04a62a583db02514c661a88ba6a58b146426f5259a4b24b1498bc8d106a221aa98ac9190ab6240a5dfc373177d4c4e0ce839ca2fb1d5c8be530d86f24c32988cae706e22be2987c35f13ed4c361b98bc0a617006c0ff530986b60d445ae530786f2302a94ec35b25394c161a88b60a60712dc607530186aa2bf297fcaf306aa2b32956d2ad15f54bb69768af8a5fb0d5456852fb834e034297cc55f16454bde323868aa2e3153c3d187ab0e861d9c8b8497586ee25d297ac2330b554bce3a48772a5e3182c81752ef81e212c2976c35515a54bae1bc89b6874f0e9c31452e989724ade95b84d0a5cf1e2c31352e5892e189a971c6750c161a82970c1510d214b7e12f827b04b94b7634085ca94334b741ac834d14314b7651e834f16d131562ab855b18a94b6e06680bd03814b6626784fb07fa15d296bc50f0a0a2c8a802c35715a5148e2919005099d4b562af8c78a5a70f4c8cc87a2a5a301441f152cf8702260a966c7550ec14b2e2428640a59330bc1ac8a6ea58f27c41ab8ac6a58b0d6c1a6888295c32b841b9837917652b86570837115e54b0e286902ea583156c2bb52bf87122fba95ec10f17994aee1e98ff4a573143c59152b78e921eac80a52b587e61752959c12f09f94ac62808690a55f0d6c60952ad86aa2b52955c35b193d4aa61a68baa93c327840878c6ca347182c8d152a786b6309291ec97d06ee2bb24b6d23d12d94a96952838106f226aa952c97106fa2bca951c4970c594a86950883f06fa1f12950c38106f21f4294fc50918b14a761a88b64a5370b9c1d7529995fe2b641aa8b48a52f4a4c94ac38106e62682949cae706ee25da948c84f07021f724cdc3730702266a947c97106ee2b824cbc37307020de44cb496d92da0ddc56e526f95d20ddc4bc5259907e21841aa8834a47b)) (q (ReplayFast.packedGroup 6 0x239c03280630042004c48883e324151e5642385b7100e018c0308e6f1d3221dc3419357243e0d2448c85db05fe2454488858b11f219ec1f684f50f2a1dec9194e99866639be74f85b7100e3a6490f887700c6017c12f80c9018e031405b8061065e39bc25882ed073e3a52737ce9900ca017c01080130f0a39bc91d4e9f9d3201940308ea69d3316dc40380c9016e0194030805f0042004c2ee8d8909623a846bf840b081e3a647518e6f8a320f8a6c4c5b7100e176c48a83ed11f116de6c4891b045e01940318e6f10ee0d3c42788f90b6e196c34088cb122a3a7c47383ed242a3bdc3468f148b6f362448d8e6f11f216dc117806500c60084009868f204e175c47383e3122a3a7c90689109cdf362448d8847045e019403080210026007c88b9019109e07fc48881e50a3223e447383e307a639ba6c4cd89122a19bc1ae8357109e21dc18388cb0642239c08688f91d07495c25b91869ce31814173863e9b130d741ab9217109d16de2db884f1d063624117806500c2017c0108013003e0d7448d88470d023c0c813891103fe23e40f291e307c639c22dbce830b6e3c0c48d8357242f21dc78dc685242d16de6c48e830b6e2444032806300c2017c0108013242e21dc1ab891b108e409c8f183e311f2239c1e98d7d066613e47844e839b12032406386209bc30af41d74d899232018c0308d8912360d741ab884f10ee0c1c4658343242e495c1c2868525e224526c4c06500c636242c893209b13211c032806300c224543058d891d06533478d4d89908e0194030805f047636246f094cd89f223e2a65c6850ba9532692b88f10a06246aa63c5c728dd531680d81fe939b19d44e644d585361352820c333208152862fe94a0a28b025c8a254178a9a505a918c0d7246122062ff8880a7ab150c9ea48318a7e20c28a0c68323bd116e157914083a309ec0e8445988b61a6c22c54c3865e49c2a60c06b000a08320e7c043039d52fe17282d701a152f63b685a0a97707c418f54b982820c2c19054b781e2420a3d9c7b3202952d62ab9012a96701f4041845ea96346a46f654af827a0d22a56c6590cb6042aa53c685043a4ed2070c0e1013949668529258a76f529c60652eda76e4bb29f4c65f0cae0d1a0eec21503b932163368c848b8b171433153d9834a0e72255c47909554e669ec93e8991f153408f93c698bf4e6462f8c8ea95702dc06484aaa9532c5c9298b2ca94f141460c5337a66e2c42517ca2f15e1169618385a4a94b0dc453b4e9b8a263a6aa51c51513f9528630985f49edf3dbc7a754958106525286ec38b21b9527e29b8f7388fa15ba179c0b501820bca7b7cf6f0d3e3dcaa4ecfe30b9d4f560b193d4a93715bc29b549985520abc2fa5497855209b20fcc02903f152561dd802ea9270dfc1b98aa0a923033c136548f81ee04caa46c2e70521522e3308320a7b314549ec4c858cee32129e6d3cd0a71248e27c8922a9132d842ab8b62a8f31914a3c863ea90f29442878a6aa8d71a14a3b8662a8b7516ca355471a8f62402504c3b928f5281ea388a071411516625e9458a90b29741ac8c18a9074e5457a93d386ba28ca987d3d3261e2bcaa40cf331db209c4795547f817602e41ce547d8bf2185c136411b823600baa3dc309061600baa3bc30d28ed429603180c728a12afe02590a4956f2afc2878ab6a8f311fc2555477861e00baa3ac47d095551ce6db84f91af151c61c5838f143951be15c8226a8db3cc47af836d1d9148d602d9234a72b0d6c9ca546b97820e3c5b54c75892215ea62fc55b18e9315662a8c5ea8ab12ac3204e239c465152a34c50f0a122c4aa33c4bb0abe4072a2fd3df06b6517aa32c183034e40aa8ebc09723ad518e08e8324a1430e248505461a7be517c1ad834d27d34fa45c2545fa7c230342878c2aa7c3144c9f04c5f98ae157c62f545d8c0248725d9cbb3071e2d72a2dc38b07122d62a1cc66d28714bee0d792faa28b153c8a254598a8614caa2bc49727ed4d0e1ab8a249c47388c9a18c2aa8ab2cf44fe835f15f14f1624893c4a8a7155c808545180c20314a27c39d06854f5626285349c3b4cec70e53c5879e143c7b44e1da78a387299dd3d52675503ea078b129d3714346004d7d9d3635f42028e98990b19d4642544d817602e41cf544b83ce07944f654498bd2172aa23c65b0d2151161dc83f6a5a74b4c3455443855a0e7aa20d425063d4c0e25c9302a87f0d345c14ac5958a079c5a4543d8c321902a1dc3d1160550e633b8679172150de3bd8750a86b129424e80d0a55b0d44597529da53a4ab2a0fd41f202950ce1989012a4cf164c93342178b2a085c2e85431a73600baa17c50d164550b61ec84e4a85700b40fe54299fda13f2a13c12f068547ae8f587a0a84b07b40fa802ea84728d41aa8a10a84328c41aa8a0ca67b4cf45ff52a7a54e2cda9a2c35b16314c169a28b3ca5fb4c141ad92fca60b4c1457b533da67a2c42710ce211669507e9bf87a2a6f30d6453251dda3ba1e229bad37926e92cc68038b30a407143c901541d8e5a1dcaa0dc9a50d4950662a793a2a5cb1abc9724ab195622bfa8c8d1910aed31ce2ab855b18e52ab65568afb06f62a0aa0bc11f0a321382558c37f15614ef62ab93bc955b0de41bf8aaca82b052c1a45413869a2e62a08c81d0c59480e24b9202a5cf125c44892e6a81f) (ReplayFast.packedGroup 6 0xbb42ee93870c7e081430485b111430fb44e44899885614ca3ecc7d9234521de06f84692079212e028949490932eb461a834d168d20e6040807d05121faa2b5c5bf0ad520b60e582248f8b020415880d08f7f063c876479585c60802352c53f24d516be10385ae89ef1d0c39341678c0644520adc4f702ce056c28080c9018a15bc02a86a50ce20154280806300c21e541a1838500aa14045f2479586a21efc25946a58ab62302350c55b0f6513de0b3815b089221243448501019203142b7806300c214741ad8351117221cc1a183491b120e1433087b31232213a0b3c4f702ce212227bc15b0a020324062856f00aa018c030817710ee15dc3b08fab210e0e143ca928482ef1a8402a415b80c2017c0ad815682cf0de41c088b903621f5a0adc0c9018a15bc02a801d0026056c09681670ab6361442394c900c23abc0318f2304760ccc0bb817f1d8e395c06a803120c1059e00e801302b604b402a8449109213dc0b388d689ef211c482816786b606c445c415b82b6047c44c83770fad056e47a884f108e0324062856f02b620b40ad8d850cee0154062806500c6018400e850b1efa3c8c75788a109ee1a943e2816f02ce3b1c82c86df20860d7487d820f014a001483047c58cee015428580631e46018475780651efa13dc35288a102b6361406380c5003a007c08f87c902ce3b1c0c390590dbe410c4558f2f06ba410413694510f820b7c7a1415b908e0154430850b02b6047c3e2415b9096031400e816f02ce3b1c0ad883891eb0324062856f097a14fc29a88ed018a02dc6c481c091af1a4443b444991ae211c02a86830f7e112434488e70ab623d246bc4491fae235c47c86590a0223b492b48f988923f5c46b8659120a140447694c891af235c224884724b1235e22488d711ce015448d89050d061efc47ac34d1091239e02a88d111ea211a46bc44911ce235c02a88f58ab622e2473c35b11ae01542ad884891af1124031806111ae0d6c1aa88f891af018c030883f06a223d44354687883217ca224ce5d122a235c224835d06a20324062856f0d1219ac47386870fde38543d948e791ce269272ec0550a2a112270ac06500c638542e7860924c9385606480b700c6018402f85d90d1621fc258885d0f523ab478f8de70d5e0634820862c9b13031400e81b102c9269603180610685245648a891b8ab6015248ac84f0aa6235c224865900c2017c00e801306a221cc1ae8801122a055c0d8913b025a246629f8534922b018c0308343070a1a1447f84490d12193c02f8013003e1404978890305da096428e82010a7e46b2488c4b709f523e641a88f58686239e1c287b291af0154424855b019203142b784490a16230603180610f660e143ca8343106922862d392648d4b1e5481083332851112602a844910c22124350c55b108d13d61988efc8893015422484f510ee0324062856f120a5324032806300c222847918eaf1efa269433586a50d420cdc2d388830d0a24b2450c4490a3a13d642384f50d1a213c327806511421a747879223247e490491484011ed92286327806507be150478b923f11ae48a47b6484f80aa156c2ab88f489eb018402f801d002613d23eec06500c6018474b8e770b4e3a32224c65900aa0324062856f0fba1a6c42788770ab6155c47a853308924b1243bc55b1209213e423882c8fbb1f74416c3731159201e29f869c8fbb0154423855b0aae23d429f90ee8f7f156c439479580c601842dbc331065e39fa2b1c10f09ad015602a88f889eb055c0d8812c89e70544190405580aa13cc0318061070a0cc492144f389ea213c279891512221e5448d850d0ce21a2c3d1876d0b6e015403280630ac6175432d868510ee1ecc19984f9119624622dbc5890cbe3fc42ce45638f2a246c2b0c609205d13d627989150f2a246c032806300c2158443b8685068613d41c285d50c124b0a2b0c79506a2246a27ac06300c2197c32b834889e713cc42784f5114113ce27988770f2a246c88f81df1222162c2ce87710f52143481144f589e621dc031806106860e1402a8795123619c418189110a1a162c81187b30f4613d43cb44f389e61e5448d85b7100e018c02f825906a20d5442788c128c60b7c3ee8383105913ce0ef80550f2a246c33883331222162c2ce876b0ee21dd43d485ad09e2408a1c8c9c70b5901563ca891b00c6018402a8561109e0d4443b8343070a228418188e70a0236243ca891b0ce20194031868b0f6640bc3d084f30c12169c1c889150b12532a2b0c05511ce14046c48795123619c42db8807019202dc0a8901b10ee0d5419788c1064a24440ef856107da24542ec84b10d1648ec3d183cb297915862db880700c6018402f825f075a3a5202ac8e70f2a246c02a835106aa213c46085b7100e031405b806500c2007400981510362397419287dd02ca07c4736809902e2385202ac06500c2017c6bf8d890f2a246c3df80c9018a018c02a8877068639bc72e901b109e0d6c46083ad0ade3a1c75280db052e415c2b08563207139be0a888e78f2a246c338806100be055c0868e6f1d06239a737c06100be055c092811f25213626030806500c639e402f8d750b6e201c06480b7080a0fb47408e7b122a176425847958f2a39bc47c47958f2a019403180611cf236247404e6f8f2a211c032806309f213bc78a85191233)))) (q (q (q (ReplayFast.packedGroup 6 0x195432783470cca199c6708b9119be0d3c1268a5c99c30d441ad8b7916be043c0d8898899bf337c683833319c14cb631885e8a64310146a14cdf86620cbc66f531d8cca199c334931d27ce2c7a98ec66727ca199c33492f1959a0d5c4fb500586ba401295cc6670cd24ae458952c581ba036c691520d8a2a292262eccfd0c7633da55ec1c5046a083a528cc6b03ca2942266c4cd241927ae33286691c3921a64fe8b3703c62a020f0c9eb157a07845324441888221a42d04a478cca199c3348a4718ba0d7458952c386ba283295bc669008607fc0e681fb0d2e207c7e5828ca52b18ec2f452918cce19a46308a4903ca2c5a942cd3d00a2461a939ccfb080a33f2935c6650cce49a60de8c7ca4b310342078d369a530a9414b8d28a4af071414b820ca487101c69952418d6601aa91fc45107b948866598403196d485e1168258a42b0634a4749d1a41606f490586650cd227443338e9b0cd20d6c2898b12a41b199c334943b163127460d98b2b0cca199c62e810f13a1482e332866718f92ade33486650cce4f7c55b81e7265a31aa8f1c0452101461e333908098af199c33489c91646043c62b4e5781be395a899c6010b2217d288ac2e1052143c67f19320a1db199c899504d8baa413419d866283ab08940ea831ea09b0adc7095049a29a49a4299503da33245d281dc01921e140e6184831ea043090412194110b4136fe8108dbf1b4140868108239046a3b5a810ced1047e3be20f4c0db052a071c01a8271047e0b2c91081e89cff39dc11f8e7e900f199c4034ff98ce215547fc5003896e19dc843855b0a0650a2070c69b051900fe01f80e09fe3013c26f4fd79fe63ece25b90029e5f1644a504f238a9a139277ec60b20913b1e30991489d5f0cbc7574ebd81020ad4a5b4eaf854608425decbbd071e2d9a756c2b704493a9e7538233047a3be2753ced7046e3b42752c5dd0d293a7e87e86209d3337fc1ff8e009d2f00ac0a04a0594e228140f389ec9d0f07840f18b429cef00d473b4e83804e0f820ecc1d904d939fe82882ca9cef08fc03546398d3a113c31c8e6f81e612b2736c0b9019a12b272ec19f02c9386e03c80771c35395e14d903b09a91bee6fd8df50df637e270ac5a3038a083227ac33309e92be61a9834f15f137860e982b1044936260fd90d11b0b0c1c026832093b3181414549d7884e45324eac2b9045515962b2931d0a65274e4e98b5b06b62b2a4e9c35506a22bc24dcc5550aed257e15c925a840301441004915a8f600bc08b8320914312dc28392b6903b150c87747db890610b22d2c6690b491e262ff90ee84ef189c40e859a843325244d782190fb609dc3c489d9122a22844eb491585da177434a88d782aa0982450c8a10bfe26e2450c9d511420af430589d30b1618a43c5876d113922861d7838523461eec46b89d28f1309dc4ea8949135e08643ed89d30b1617f44eb860b1142245430085ff0eda257c4dc859b03ce0f5c4bb89bf0c1f04941924277929208643ed89af04ee0bb42ec935f04b6065c10d821d074109de4a48219251617fc4dc860112be27644eb89d30cda0f44249860f0c5a1e2434587a30eda09da3c4d28b0f122762307c78d0f4a183a48cc65b063d2456336878b0f6e18a447a86a28fb726bc3ed929512ed1f6e0ef89d3122a276494589d51232275c3ed87d904a64cca48cc5dd09e71a3c34a865b09e524563c489d303be40543d1876d0bfe16841e889b8914317f44eb82dd8fb223d43ef42199292086494a897703e20b7243bcfff075d1f867d985a08fbf182c939917a8fb74a2c90f89d5131a1b6e4e6832f0fb1183e3c4868a8b6316442e644e98b2213268a48fe30ba908664d7894904320b7c16ec95f06ea268210cc9af13a625242d889d909d20b744eb82190992096430786db1319183e4d083730c1d13264ec866d135e1f7c4a487db040a132410e89d50b16182c4e685ab0ef61de43dd878d25c6468c9dc862903220a6443b81e70c1f447c4bb44c993b21f7c3f08055131a0d444bb831f064a0c2409289a1045a0e3c826814f035206e489d814302a2098406885bf08c631f475e8dc9205e1ecc7998e911eaa036c3078922843316c44ec82dd13ae19b445082050432086c4c689d506a2162c30589770b560c7c19287770ef60bfc092876d0f2e1ea44df859b0992408a450c259114226341c9834a914316c44ec86db86a247b44bb42dd85da1b6c4bb911f064a0ebc0cb83a1056e053c16e46db85da16c44ec87e100aa0d444c681a90db60964037834b0726185406846db85da06a43f08055043218540dc80d08c2b4b2c30a85f289d326bc4a485b113b2197c32b831f12ee0d444c688a10692268418184e913ae0bb436d44e98cbe272432b8345070a1624274859113a913a633691a325e21edc3dc87970ef213a491948a1929226bc2d889d90cbe0c7c4bb8351131a08744ea82050b1219b43c490150f521dec45085ac91f31dec3dd48f5870a37823c4c50d139116c64e9928b13aa19d42c5878913ae0bb42ee86450b621a54130848d0efa1404033872d13920fb420a4789a51627542c586750c1623d415e82df0c52257c3c5878d0f121db43bc8fab22f616ac8d181e7065e25dc88f898c91eb4a2c4ea88d70f764ccc8d148d78c16162c3b8877b11831abc2cd923307fa189a2d8d28b13aa) (ReplayFast.packedGroup 6 0x1814a698abd24e600d412083e30906102ca6f448399da418467142fd85c6193c32a813b01fa0b9c33486651c3a0d1c08a8d2d0056005c00e802305d2181406e80d50d32199c8a1819702a20704250858719960f8c2418457013504c60e281308277195432982fd0276064c0854abda98e1ba62df863c85fb19a4171866505ce535c17186691e3234b4948801d004642dca6e802b002e0bf467e866707c6102c67c42fd8caa194c08582e705c603d43348f191a5a4a4400e8023216e5374374802b002e199c6a583e309b2199431885e529c20bf4359909f15790bf633285e50b460bf455ecabd0b7e485255ec40524590bf682a86d7046a44f455e91f120e60c9c69882fd1a3953862058ce29a9734b417382e301ea19a478c9291003a008c85b94dd0dd200ac00b8ce729c21acc02b86650cce0f8c69b8d510c6217946a984011a82120424385bf1a96353c686818f054a46aaa70cd2d0056005c332866705c6427c26c8d0d07c617942df8d3729bf10046a046e98cca19a413780a301ba035466c8ccb029609f46738d191c3a0c9c82386d719fa090437454dd8cca199c250851ca52334b403382e305ce4a42a68c6650cce128463e52918cd21994a6b81569a5b0b8c00b82e900e25342528c6650cce19a45288d2d0a06142c58f4d2d94a219943348d2d252129463328a512522141c64a81e514d5294633286670a06142c52854db8c9e19541a454d7827a3872a68d4d1196e534e31d84d8a9a30b9c171801713d604f4015864f0caa199433394d107c6179465883fd196616fc1a44d2d8a0e2cf2679c04500e133ae8dc8a41051d136626c94d10ca2199c3028d3d1aa20f7431984430be5136669694d11aa210046a3847b05ce0b8c4f584d90c9e195416c8cf3068e33ac03e914299e711ec09f83f3004e1e62675cd2d199e035417382e313d60c9ca688d510802351c23d84d9006e193c32a82e919d60d1c67994d71f7133ce13d90b91a020674120906119e534b6a6886510c9e195417182e70c0a354465e89eb0c664adc40f94d30b960a3c6a391b907fe34b2a6cc12d1945535e016801b23ed534ea6882e305d201c400d8fb91aa1534617182e90c0a123431e94d107fa102c6a38cbd00e2006c9d954d185c6534440f94d31a7a53560259186a9a7123407b54d18c0a123431e86990cce34f41ee94d108ba17bc14754d18d32199c1ee805108ba533e1dd83e28b63184c2d84e939da209046d845b78b6e3a4a4f9c9f3270228e248bc91724a5533620283fd1ba9532e28d8566a97b006401683e2907b236424888fd07a23db2412c35b0fd92086412883d06ea2082a5bc11d278d47168888795238943e6041808121f1528624a857aa93712dc28384d0a37f01f404091be904b0dcc1bf8824a22301f404091108f2b0054012879503fd4f9606080bf07424f92a47c07d010241c2a42c0c3017e020c03f949aa8a318043e74fb78c0e3eda3fac7f50f8550ee32d865f0b9550a610e825ea38b01f404091c4a507196c94154118d2a054c453c8a70d1d4f9e0a98320a3ab030c0608083010247529f2d15b0f854f4e10e85d10cbe0d129cac1f128c54a1630290ee9cbb00ac261914d1cba14ca8d0c1f1051534b66968348a137194432786650bd2177c12685d481ef32f407b8d509a5b05346ab4561a1361e42044c0890cca19a418b8b2a811319a42b0831715ea0c5c04489d10cd20d5494286231a5a46845675251892e492e4489250a34319942f485df2496052c6a68d2501be4682696c0890cd24e544e88d2ca50b0d7c18b808913a21a5c33492850c8a280c696cd5702aa34b40ef8260a50b0d5418b808913a21a5c3349395159e2c9459486410bb21824593858b25094e1e2028cfaa497193c32a924b06914a16337864f0caa405481787a9070a1dec1a282050b55492e33285e9043a177a90ac40b1a11315e34b808100fa0a343e14a478baa177a2b0c089075e0e144e88697224635346928a4718ae15843204ce1a3961f0a62bc6650bd2177c06f912313a2199c33481bd0362315c8d08ce1092e2ca28d0c5a3045e193c32a8327043a343c1a482970422052482a8cb90d664412523ca47224719943339093837a1472696cd511a0232f466fc40508164a146a340f7880a351a044c08913a2193c32a86650cd20c5c59580f713f24e541ab8af51aae2b3c1d6814b068d03de11786650cd20c5c5958089148e052c0aa8d5119d632f407b803301ba01ac35986d7026a48541aa8d2f075a2bd2523c9d11aad116e332924a8113199466f83ad0112116c5238d07a90a0d6c9e94a478632193c32a86650cce094c1268cdd069233d467083331721116e32786550cca19a45958af5272a0d541268349159d022666f83ad01de27443328669029605246a68cb901ba00cc0448b2b15ea4e541af835504a609340358cff1a1e1ad489186eb054a46846ac826f08b5022615689d10cca19a418c8cff04a6424c52381fb1c3a3334087826f067e022411d8d0e99bf274432786550cd2337c0a58149032a353465c8d07063233fc1298f1902820d14155910b2641341e696864f0caa19a46838acf068a093415589f9048233fc88581cb03fe350c0289333880234e2683c6650cd22cac1ab832f13f209346874cdf8c9e19543328669068e341c5958acf06ae337c12689f89a0f)) (q (ReplayFast.packedGroup 6 0xea40aa8d5f01b61c5c1218df720d21ab416582d304de188c39e8df900f21a9c231860d1c1a0ae42e386208d8f09bc166436b81d23f246fa822f29861bd47f386f10dfa095c6fd832f0546071409a8e0d06d637e404082b50e7e03340c981950d8e444c6f9473f80be3af468e436b81d23f246fa827106d61cfa2a4c05f01d2225c6fc8fc91bea3a6412b8dfb053a0714117820516ae082c37886fd0a913a66074815519e601c4703801b07e63a6226ecfef1bee093c2df84dc9fdf120423d8e05090e118c02f80e9032e3fbc70692b921ae37ea95cc2a501d23f24701807b1c12381411b80df1bea0714102814916ae37c4105904312613fbe15d92610912009c0684b579bee0ccc5ab400d831a016419b8f790d9241f483f800d04253de600380091ef108c631280df05260adc1598df71bf22eec5de8df520e63fbc118529185260aac1568df71bfa072419b893584261b7449a523f881e357a916cdf1067e37f2912c4031c0d071e0e3829d046a0832910c33b0682503290ac4051c0947ce705824f23d710146af4d3189f234c28d0c38d20e9452e09b8df0a27b16ec7055113926a37c286ec7171bed435e89381551bfe102470350bd8b7e13741fd4cc380be03ac0684abd880a101c702857d1c0d1aee2029074853f01e414f86c8814f05246af80a71c0e1aec2038e008d77118c1fc81491abe2af47068471217a380a053c1491abe118c0538e0508ce380419ed0f30163102c6ff40a78292357c05380b108c604fc19e8e0108e6330c704433d864e3304879910707e637fc2d18685225e00dc19e8df704761aea85eccdd2163052c2038e06a0b30a5c14e8dfb217a37e26e8cfe31c05242e1de890a9a9705347034d3589da37c40a58e069a6305046f84d2d8b7e382a68ec38d1c0927a61278e0a859f0af409a8e0d057216ec12791b9236605546fc8df50512381c0a482711be208f427889e8826b0b3c0a48df10e0637ec09a8df7049e341e0aa8e0701d233cc1ff8dfe826b0a6c23a8bbd0b4e0ccc10886f50df23f9c39291f302691c0e8938dff02aa0ffc70342cf96ae13c416746c781d2017c86a80d11be206649b5438d880a100c6af82cf82aa381a118c27104620b3a168c29500f2152413886fd0e061b1c1c682d099e3092c9b4807099d71e446fe4cdd9fc63802669d0591be5334603c9224998715f42b747b584221ed482a800124812f468738e0a977b08c411c8e0b1bea357c5dd90e71c092eee70584051abe03a47e44b57829237c255ec5b91c1529468208df0948342c46f849eb99821a723c8c69f1c111bb634f8dfc8767169c1d9847507dd1ba63748dd1080a3da2374c3fd0802379236ac60505c6468226cc0fd06ea0dec56e4433a57e30c21cdcc0707122f42174c2e916ca0e3c5dd42e987160e245aa42d9977a0e2c1c48b5682f34374546838f15350446088822a8277162c2d64111a4b6098207ec37906fe435a020c2e705c6044402089eb0c9e19540bc8cb901fa0d2403081950276534426c86310d32194432786650cce179463e839b0ba903f6020811101fa18ec65e40fd82f2044402082e705c627ac07e82e905b2181436a8221157a10ca36accb90d321944333866919d646e4520807d1986329c0ab8a5121aa161c24585f4886701040888179244232e20bcc04102220b9c17189eb0c9e1954332860502a2052c6518349099a02240bc8433196505e636a81790d7b179431e4433994a19943338432899b161422d443389f214742bf8cba8083199433482e305ce38740a481550dd20b8c020805f0d321944327865505d218141a483470866065c09d881f19e6137430985cb0c76118437686bd06321e4467184cd19d11af666c86bd19ad1e4604483190f2234e46a183fd1a991e4627884cd1a651bb667f8cdd19f61e4466946e982920b8c17480710036006440f864f0caa18141a494c719d63ee4374404185c60ba402046d584422af235ec3fd19a910ce0218432894347ac80a4179891205e2219c669039607fa0bcd4c70b8e00b41fd41118cd2199c07e8433198609f403e86bd05c60ba416c82e704de0904668814b21aa0654250816f02f206cc5288d1b19b633c40e3904502221b5437644a18d3207042508587090e340c20784071a81340e9908d4c99a319a43328e1d0c9e19548898346998705fc6764a518cca294468392b898bb4dbc4ff479189e22742219c6bd006a199433382e304de136431d86310bca168c2198ccb1aa6035462e8d0d0b7e35042008d3707ba10bc3c886c10d6e334262ec0d518b910ce33282e309b2179431886bd01ba10146618433006a3346120806a88671014205866704de1ad435f8791085e10cc1ee8d351fc634ca661c5a319a233242df8cc518bb08d484f86ef23e11af635e827b0cca0b8c26c87959e5e179235ec7951986035403a8605051e015c34c86650cce0b8c17482bd04de13642f2863b0c623174681840b080a11ac67c8cfb22960f742df842f08ba33d43c88481054a1af485c81850d891e5614187951a3a102ca6a8cf89a3b1e54141938699db011c096444b8096199c225479585060af462e84d88907199c91f42fd809e04b209dc66905d2181485b90b900fa1e5414740fd85fa0b6401482e30c9e195409d80fd05ce19a43328e1d0692089c19380ff1a5a3c6401580170cce) (ReplayFast.packedGroup 6 0x1b146fa86b31ced1b7601486dd19a6423a36ec07700b637c40c380a502b21aec15b86cd0542380436e8e0508ce03d419386aa8dbb056435d82b70d9a01dc1508e0100b637c4052801d004601a4079910f01a2382423189228d9b168c1508e0100b637c407a801d004600a403480d3029a04cc15180d11c0a37ec1b5847d08f209348478e091c060c9c7f446bb80b60564a5680291c161aec0998dfb049a423c18783468d7737f470585bb1c1a082c2f6c2a11c0211d42e4c05b1be201dc0c380f5014a1aaa290c18700ee016405280f501663f9c105904686d752b4a1d85cb0cba042a160c05b066637c2150c2a100b637c41b582c0883f0ab41598dfb1bf204cc11c8cd086d734b41b543f580b637c400e802300d20fd21b5c02b06d60fea1fad10f01e637f485a83371bed0dae150832700b637c401480cf045a0b061998df685433fbc2438e0900b637c4231818f08f638140a680f5014a1204701807b0d55098e36e88aa8417016c1b541898dce1c6437f86e520fe072419b826304160b040c441058266169c4748df517762f44702405b80b6033c0828103005604d46af82a121623802150ccc107ea382a02dc02b00b60a841f98e008543008c00e806900b6468406841018476357a02dc05b029a381423d8e01026a42c46af405b820237cc02d818b1c12121c23e85c480b7016c24084791c02381420284031a96357a02dc1011be601dc0528463054237dc02d86cf0e6617247018e0d08c601dc052805b0d9e1ccc366875f083e1484704848708fa380470285a7076e1844249841a883f118c0158017083e10741da842f07c237fa2e4c4630912122c2428e011c12380c29087ac8ae341d406842a3803a008c03480d3029a034423f8e04854304f408281030052330411682a11c02170c2e48662854304140818029045a08940808df3014a0a844f48d5f0ae20a8c0c58e0908fa48522b8c0db0a910a8e660857113d2357c706847500ba08bc03b82a2854300a411282a113d2357a151d05d006a382c1248df48543008c00e80690d760342052c2930542383401482a3014a44f411640a585423834151913d061e0c9c1508e0d0546029414980291982089c1178cd31bf60a5414c8df91bfa17b419f83410cc637c40848df32226418401a8df52366382a150c2a3052600a430482a1053637e46fd884519d6410e669822699d74524300826c908b0a6c6fd82a3052600a467582a11bf217c41538dfd108a38041518cc1061e0d0433184c5222610046ff8fbb242921164228e0309023fbe01583f2908b0a8c01484191fde37f48218e0d05420a6c6fc8dfb1ffe18042f988451c15410e01587029fdf0a8c01582a70e063832675ccd30449171670285c1871a38022b8c5c10b890b962b88e08854737dc14b8dfb00d2008c1498ceb054637f400e80d1053a37e40148fff05ca45da675cdf7054a38342448e01003a34741528e0d00d211fc82c4bb1805a0fda49ac2a509f2169c49a4b5788d60a9c364429f80b6053411d832f217e41fc14f818d0f4f37c40a5840f1c0d1e46154879084e30abc84142659bf2070c0ccc2a104c9064e82188aa80d3444c1388e0500d23804066833c829b0374889406984e238148f580691be2053413892251c0901a61388e0508ce01a46fb8135032606640cb8d5f1be638246fe80dd09f21e9a138d1131fde09c40ca8df084e301a46fb833704e201a46fb86df208608ec0348df7066e382c0c280cb0ba649c485f80db1bea37e46fd879184f6414a0d0c633096101a667586d700d206846fe41a5819a02e425841a1832a0dac138413381b6444a034cceb0dae01a40c281a1033a06946f88bb11c021e440998e0d16ae217a889c1351abd06960c281a1033a06946f88bb1248a3822675c6b32226357c4f48ceaa22733ac705824d049237ec6fa90d781b639da034cceb00d242f61248e0a80d333ac6fa80690a91334e1268e0a84e306540c98cd280d304d46af8035064e01a406d806b0d661b5c85e82711bf942f60d0819d19a7334c6f8427181b60ea414c8e7f04de09c439e8df8a1530fe47004ebd8b7e089a675c1971bfa06647048ceb1d7a0b3a675c1971bfa064c6f98069019a032c06280bf03a637e41b692fb035224f41be8a1c80d308bc09a80cb1abe382c03491b30d5901a670585bb1c1a01a46f881a1034633aa034ce0b0b7638342df8e0108ea357c854806903323822854cd5f019608940e586ac80d3380427c8e0d0b46061419381370dc21c941f780690016003c35582a71fdf065c6fe4ebd819644f41134791832e1e4274cc6b30dae42a23c8cdfd03321e42683c27b05ed080e10186c5000a49025abd13d005a448470084f909e23824703848b22311c0e2e391208deb06840a046ad848237d2306c4051c011526705824d1bf51376382870f062a0d821b5c3311be10b3e34f8e0c826b382c1b58e01026a37f416787031bf50dae074836b1bee093c85e801b00e10dae0748fc91bea0dac11784dd1bfa530c37a87111fce095c6fd83a9065e05246f8860d1c0e37f40c683650a1a04da1b5c0e902aa33cc0388e071bfe006c2048fb91c090b3e1678df706d6341a09ac1351c1a1ab46fb85490e7f11fc68e46ad81d21ab44f480708d5b27a400c82b7044e382c2df85bb1c0204d470644dd89ba1522306c18d0532))) (q (q (ReplayFast.packedGroup 6 0x427a07acdfb04ca382c09a8d5f198218ec23d80f509621614703840d020d0fd625680f51fa90ece2008dfe86d7110c25642658b8a3804705863b04ca0b9609a8d5f080e12c42c28e0684ff0aa468342659c020a8470581351abe033c172826504fe428c90a427f84fe0b9c1c68e05026a357c2008dff089a12a42a283dc84ff0a8417280cf1c1604d46af82f70c764852080c135020109961508e0105ca033c70581351abe099413f82f70c6e462412081fb1be909fe09a8d5f13d60a1435642659c0204d46af921505420b9423180cf0192030c705806902be18ec86384791c1a0bdc7048e0304de18ec1328df704fe37d43c887871bf109961db836b07de1c7c39186fd1fce099419382630166452a132d08f1bc209921b5c4f91a6909fe13791f1038a1bc437e85e9033243bc13f8df885cb033c06480c31c1604d46af8069045e094c1268df51bee0b9470691f10df21c942028e05218e11e47048e030e0e34d48d742e5826a0dac6af42a1826a357c1508df705ca38042d38e0d06d7057c90a42e58b460b948838e0485cb04d46af85a3081651146ff42cf831e052c6f842c18c620abc17d42a380ca034401383fa8543168c705824d0542431470242a18b461704155823084e340a41134263831e064491642319c1609345d88ebc841737c40c68a40832716e42ef4189a34a37ca085c0f10215057e705848d20ea042c70381351abe10342038dff1c0204e61dc9260821718bc23f909c821329446af41078c7237fa07ac4ad0a8e12c2059c33f0dd9029605284011c0102961558ebd1c15028e8158df280b703cc138400d8016009400a80270106380c705846d1c0216e48f7400b854238040598df3001611cc23684671c12380c702852f1f79002e1508e0100163824006801d0046057a006c10b020e37dc1508e0100b637c405281090146062470685a7001a37f415682b31bf637e45de823120e6381437c8725235e0ecc7018fbb1bfd028e067810b020e37dc0058e090542380402d8df101ea028c0a681331c0a37ec1fa82af055204e47068df90dbe169c0c941898216041c6fb805b1be2029407a82bb056a37f46fc818d066e430a084c10b020e37dc0058e09016637cc02d8df1014a03d42978e0300f604240c48e0d057637f40c690ac831302cc6f9800b1c1214bc701851f0216041c6fb82a11c02169c85d4109819e042c0058e0900b637c407a80a3029a04cc7028dfb07ea04e436c872f0211042e1508e0100b637c42788e070016382400e80230216057e8048d1c8217033c88c4109816637cc1508e010a3e14bc8318e02820f04241588df900f202941558dfb0266016c6f88059056e37f40c686cf0e66033c0058e09016637cc1508e01020e13c4703857f0ada3f74701851f20c5041e08482ab1bf604cc02d8df1056e37f40c682b11bf201e408341098216357c0598df3021200ac00b801d004600a466089e9044a089ca3585b51c15042e1508e01080a002c704801d00464024702400b8052057c6fb8189056e002c1938225021604cc2a4410b816637cc0c4800b064e42146fc807900b637c40c782a11c0213e4083c0a501ea2a72005c15f1bee062415b805b1be2063c1508e0109f202cc6f98109020e029407a802919821efc3708725021641f403c807b001637e470183ef0b4608b42f883410cc5042e01481330216098c6fd418982be37dc0148dfd041606240998dfb0556042c131c5a3208506266fe82a11c0203d402d8df10416063c27c80a520fa0624167415f8582057c6fd82a11c020a8c70685a704c6016c6f8818f09f2029407a810b1ef241f2131c2a11c02016c6f880f505520ab46fc8dfd066e098c3df42a382be37ec02d8df1031e0a8470084f9014a03d415782a3153a062603c807b1bf217bc701415fa22604cc02d8df1014a063c38b415988e6248a059c0b302b1041623390748167041470680b31bee016c6f88187014a008c03482af0546057c66187171abd057e0828e0d05421cfc700415980b637c40598df7066637ec0ac82a11c020074011806902be37ec09985c882bf118c233857082b304cc0828e0d016637dc02d8df1030e0a8470080a501ea01a406782bb056a37f46fc833706da06242e4815f08e6147c1724105816637dc02d8df1030e01dc1508e01014a169c23a815906d637ec09981050bda357c19b841f1bf90dae0ac80cf054238040598df70b4e016c6f8818701ea01a415482ad1bf237f40e4929106da0cdc49a84f10f3e17b47048e070de205343718e05249a057a0acc2a11c0202cc6fb85a700b637c40ac83330215056602d8df1016637dc19985ec82170a84700805b1be203d400e802300d2034c0a680d11c0a11f423c8e091fd2380a059c02906d602cc0998dfb0556410a059c15906d61aec02d8df101660adc2908dfc816701dc02d8df1030e029402c815906d61aec0598fe70542380407a802900d208b41138327061e47cc83e87bf021638142788e09098a42cc70346bb8542380402d801d004600a4034846308ea11cc7068e09057208b4068830f02161314867436b82b20a84700805b003a008c01480690d760adc366836b044a0c9c187810b098a1724231847301a2433c704436b8dba37ec0ac86bb056e1b3402d8df1030e01dc1508e0100b2029489e8e0d06d627a423a82491abe) (ReplayFast.packedGroup 6 0x3615d905a80170abc31982f8800b0ed420d40038bfe4522000c00d20ea04d46af80ef1bf6183400082991bfa0a546fc829b1c1a0a5c6fb800d017a33042e392211f5d00060518df1001a034c09a8d5f000202bc83a90dd00063804234846b1c1238342e390fe800704140064001801a02dc05a81351abe002c66080b1000237dc001822f000a0cec1a08243048237ec6fa81cb01ea02946ff4005845e003405d81351abe08ac8198df5047e37ec70580f30b7e18347024003816602c40008df7000a028c6f8800d01a604d46af805720ba000c01a86ab1bea0c9c0534005801601a4660807900f601dc6fc8e031be6074c7ff902b0c0214b434e40018162041c00081090d650006080800d01a604d46af806b0166000400241098dae028c6f8800d001606d487b8188820f04040588107000a02ce00680a31be241d40c78e09026a357c2058dff071a44047004005816637ec08080a31be2003406980bd026a357c02b86c920ba48d483f8005041a0fb42d190a8820f028c6f8800d01a604d46af807900ee02a46fc8df324921bda058c00d016203bc6fd40b1816204d46af8107047e08e40998df5039637da083c00d01a604d46af80a31be237f40c681070ba637da083c0b1026a357c08380351bea029e0e5800d0176029a083c0a31be237f40c681351abe015c00680d320ba02c46fe80a31be201e400080071bf2041c6fa81cd02663a640844133801a02ec09a8d5f045e08e41128df682130034069813500d6357a083cdfd026a357c00380a31be2063400680d3066204ca058cdfd016237dc08381091bfe002c03c8df903a601ec701800d016e212c6fa8007064e028c6f8818d01a604d46af80b31bf604ce823904f1ced04260069075026a102c6af4107814637c40c681351abe0c9c05986a71bf503d60e5890a816703bc00640b1814608141a140a7a17a0892051c14b001a41d47038135247d003609a8d5f020e38040518e05001a029c2438e09031e1e9a053c0a31c0a041c7008135067a357a006c0a31c0a04d46af80b1020e38041dc81071c020fcc09a8d5f00ae03d409980b31bee0a5c0838e010902380c11c84871c1246ac38080a31c0a1224706862505a60e8c0068df900d2029c8bb8dfc814f03d40598df7052e04cc09a8d5f00ae041c70084811c06121c70491ab0e02028c70284891c1a18948fa400d8146381400681071c0203d40598df7052e04d46af82390266015c0348079039233448da85a30dfe102c6ff83b922420fec70680cf1cae099c1d18389077e37f2051c15f020e380405185a3220d028e0538e031c1a041c700847b00d201940a681091ff637e40598df70392003407a8297026a357c11c800b20e61bc437c86fd0e5e1c6c13386110c4612b4217841d0a3e0574051414d814e380c03d814d01ea02cc6fb82970266029c701807b026a357c02b800d020e380411c85a31f8237fc01b905c829b003407a80b31bee0a5c09a8d5f047204cc02b8202821337f423d8069032241ac70440a7820e3372006c1071c02003470684711ba100360848e0901ea02cc6fb8297026604d46af8239014e082c6fe81071c0201940068fe0821303d40598df7052e04cc09a8d5f0472029c1058dfd020e3804032806908d211dc2378e051c1a380c15d9064814f002c03480a6820f002c0348109015e041c053c0a7028104261c68e05026a357c08484071c0e052c6f8818f1c1211f488c4109816637dc1c68e05021203d414b81351abe08e4099800b00d2041c0a083270f6904262d3815f1c19041e07a80b31bee04d408440b3826a357c0838e050c1a041c70280b3019e04d46af8e0b0ad602c2083ce0b020e4244700410781660adc6fe82b101ea04cc15e8107045e09241d486fa820f02cc1588df9057238340a6810708ea0adc6fe80cf01ea04cc09a8d5f00ae06646fa82d10c460b920ccc1cb00a25314943414d826a0ecc6af410781660ae415880cf026a357c2da81071c060ecc797836a820f10642fd40b380c601a40838e0520ca380c0a680b31c0105360838e0500c601a423d80d1004e382c2df91288167041c702806300d210640598e0908fa1f140a6847d026a357c55e84b0829b057c70586350bed02ce0838e0501ea04d46af84071c16057c7038e0d059e0a6c1db846d00f604cc09a8d5f00ae002c03486c90e42053438383ef1be202cc698414d853604cc09a8d5f00ae453c35985a3236639dc6fa41079c16170407a8133026a357c02b85bf221643fc6fa8e09006a08fc23481071c1a2ec414d822d04c610c4701807b20b9041e2df806909120a8a07acdfb1c16099407a8df7055616fc11840f5826a357c11d80f51c0a37ec1328065054204d46af8069020e37d40e38df920e61bc437e8199029a380c04180d1055e0ab47068dfd08d60a7a0a6c1071bea071c6fc8dfb054241cc37886fd0332053407a8e0504ca019470581351abe01a420c8465053e37f415680d1101e16cc20fc5b90bf506660e4814d01ea38146fd8265026a357c067846309120a7c7068dfd03320eb435441c781ea38146fd8e0b026a357c7da80b0820f03d47028dfb04ca019415081351abe01a4083414d81ea38146fd826500ca0a8470581351abe01a41178253049a37d46fb8107820e1acc82a81c723e237e470684892171041e09a8d5f029a)) (q (ReplayFast.packedGroup 6 0x37d633987e09be714543f0867315160e0c4c049a1824a406c465865b204e0c940ef866116a62fb46f9867307962fa46fa87e1154214044768383134137d609288cb2036196c8138bed1bea2d4a6f9c8cb024a406c5a9865b204e2fb46f98df599d64d0a6f9c1251196198479189a107062a82434c309119508d62c5823481d303a40aa8cf309cd07860f088689be32c641e78b0a965b4f2c97c8b2c8e7b199c63e8d568b87171c2e18fe30bf61cf4300914889373dc47bf83fd1f150236046849a848f091c4ab4dd980ea01ec70f40058e5e001205fc0bf073937461aa89e48d8730642af8c22811b1b0c046415980ee05626e7cdcf1ba230641ab8a329ba30d541a98a5c9b9f283c5c8835f16bd37363428daf860e0d1a6c2c4bb1805131633184c3898a130c0174a1d86fa0ddc5a590cb143928e651c8ba9142a0d7c5b24a39947229c41a98c3094730d5c1aa8a38929f253c6c2898306ae26da6c2c35306be26524a7c93b129e0d5449f40f981ae00e601c80f89a970f1c2d24d35a66e2ffa696c5070a2229524dac35716d126ce07783ad05f126be34192b1228226bc4d68d31135634b44d99007136a125c69a93f69a5b26b469889ab0cf60fb46a589b526ae24fc4d88d2d07a6357e2c58747046b1dc4395877b0b3e104c11a85ac9a9745044d789ad1a6226ac1f68497148234d61e989b09a631a0c8134d2d93564aec4d64d1d86ee0dcc4bf4c879f523264643850318d9341e7d2825899e3324c2ad8c7e8b3318042cc826b0be933ae0f883248e73020439c4c4b833a44fa61ecc3d07a6312a66ecb9f07da2e22669c3af03720032668c58b03ca167a660c5970b321c6a646c07101760892645c3331d2925561b9895498e30cfc2784c3f876631325e8c69b0bf11b4e01c80d704e603e607c81710da52ef6192832103e2440c05c81af227d2eee07984b0976301e403a8e30957b0f5c99f91da953b117407d845694a3176431f4a418a0a3fd427b8410945f4a342c5904a83bb09ac2cc81dc9413142425d8555218127ae18790d293d30d3c5ae49d98bb247424eac4950c59269e918906720dd255e0749102926b0054741492385760e72096c02b003604b247cc051210122ae0f581f3005d211606b82ca901f03548e34807a6622c2a3e2ca7118620d645a147bf945e0d6c99a47b5894619123d6c5f10cc51e9e4e9933c8f3f15ec80785628f2330bc9558b408f0f2d0498c8c9e8ebf48f41b98381134d1cfe28a8ad2859f0b3c29c44fb897613ea392c38f210d1c8e1c790128e432b8c1bb89728e3b3f8c1f980cf2766197c32d86610cce1c7227dc55f09f5059e33381668e3f19c425d855509f61d4c8c1471d8be618040ec85fa8e370464091802e8b8b03c42e247198a0a4b6238bc67726c9108e2118e5c827719bc09d45658a7a159230ac5fd0c2904de07981368e0f181c6ee42a385560a8a380c0eb19e1136613784d8801703cc00546ff8a9650b237ec2e713b11bee11994c28df31814a4646f78a7e45b2071c17f01c51bb62fe8ec68dd301d470d419b833640fa0e7c05f039d1b9e2fe947c8dcb1a0495a401180b20042186c30d27351b8e73086e31d1d0f0e1dc83c309c91b8e9408efe8dc33f8c931845c899717cc2fc848909951b7e97e8e208dbb035c90846d9833a3fea083c1070dd2101c20183ff1b9d041e08386d9081a10246ec46d99ec6103c6e64107820e3d92367c2b704551b361eb851120791b2628a91e10ec61d943b687a525ee2272362c4b722e11aee15e848d0c591ab6a0e8fa08d57156c7f546a98c0a43b2353c67f07da162c10385ac8c73154c259463787a63f5a31ac3ed0ab63f5a306c4b5256604222d7c67f07da16ba2e0c5c1257517b67f190de8ba719dc99345c98a263f422e2c47f00191706979859a8b671a0434844738d0a4f4a1f7c513283d041e0838f7684130f741f1804b1fbd068694c81a116d20d6c5d741a1869a0d4461b413788fe0682007c0d5006201ac35986d70e3a01d402b818f08e6491c27c905d001e04dc10483ee8ae308bc31f91690c2646e22b6c58b25c623e4919456b8bf217cc15a86208a93477431341058c160412296c54b09bd09c61a38349056e09c2290c25909e30adc1164475a88e0c7a237c58b23b511a61828796877f406c88f812121a10ed61c4908687670f4c1e88c3e871b0fb47c0436b897a109c82484e4868316ec4ea433d867a255c1b88954867b0dec866433b87060ddc55242e580ca2822167c16502d6067c299400588e200120edc2cf03b6290a168d12f07e5076e1e781da859f0f4c0ed42b18bb6487a151c24b044d0a8605a80bf03810a7e7c58f71081637b214ec3070b4a50c213bc605100d011e023934081c7038c04dc0470135099e8508b5e84cb4bb498242638aae464211cce93047608cc6d042318bfe36ba106c02d04da0ad492f420b8052005c0fe4203892a189a0e6c54b274507263018fb0838f12fca5341b58c0a0b9c32241998c2e44220c6c3db24a906266c2911e82bf0134021815682bb181c148414d8106018c15c9328826b31c42ad8c8a826731cc64641098cb219841a341078dd2102c6ed41058b1609da080c29d19a103d6283932a81670dd457340b18cb62402057c603084e3b1a053c427223902960178fa707b23c8a051c60723ad01a632f86570689) (q (ReplayFast.packedGroup 6 0x21f41c585190a3623ac8b18054871b032403287d1109621cc88c838d0a36246a3e8c0650e3a3d5c1f688728657031c062832b0fa2487c435839f10961c72195c32b0fa31f4441f90a5262d0cae3fb85db214a21ac464832b119a032406380c500ca018c030839f0c4222e430583ed09ea47a23fbc7d1107e1fdc1ae834f11a221ac8a0815a8fa30cac46680c9018e02dc032806300c2017c3e887f705f6223444488cb11ce21ac1ab88d10a3622e402a84b1108e125ca398959846e36aa473d1171e36179a465c8890fa2031c19580b705f61fdc03280630476090c7788405116a3bca444c7d11111231602f9209046622f611b8d949113223419585e9104f16cc2f147d18fa207c44138375111122d606480b721391f46444946306ee1f42446c32b018e02dc031805f0fee0bec8b448698c0a4622425c06300c21f2e198832f1d011c7603180610893322c782432b818e0314032806100be0cac46490a510d622241cb838f08923a546bd8e8d0fba18bc2028e8e88930cac46490a510d60314063839700ca018c38e84f48657031c062806300c20caca27886a86570cac3e5806500c60d5c3fb85d921f90cae3e580c900c6008419588c90d0a21ac1ab87f70bb2184c9e8432b8cb60cac22480c5016e24040e0432b91721f2c327806300c214341958343070a1ecc2af88bd0fe714f43f2432b87da1f2c286866b00ca018c030886b06563c5473c8517065a1fca195c7cb07da1434032806106660cac75185170fe7231445a858b07a612dc32647cb818e0314032806300c2234445c87cb0d021a0c1cf88c910d60fb43f3c4f51d1a0cbc73c47cb91a2477c473471d87da22e2272c2310cba4602271d34726ce2a0a265c96507022a1a17fc1cf05cb06f40ad41cf8cce232c192808703b20b9480d8ceb0cc2196c32f830b0a02145c28c82ff284a073c38e81b100aa03e406380c50996474c27144cb8f961a2c03186230996423427247cb8ce219cc43944e5a5ca1ea2265c0630bbe097c15e84cb09c70ddc3f344cb8996408c345867111fd132e3d486af25450bfe67581b103b2146404380f919d606c480d82ff0ce219cc548838313110bfe1928ceb1196198437f81b103b2140404381df05fe0dd41bb895907a2258217fc37506ee1f844b042bb8576232c3308125064a132c17f84e489970aec09288cb010e196c813901b0a9a0dd41bb895312ce0d5c49b42ff80a244e216bc55b09650aee17288cb061621a4092832503ee00bc15d83c307821a6c32f81b90352132a15dc125064a232c32f82bb05ae0a148c785f485af232c1728125064a0aec185886903ee06e41d7802f0cbe18042f985f50852225a15dc2bb024a406c1928ceb0cce232c330865b0cbe409c17284e303ee0bfc33387cb250e196c94d8e9f090a07441d742bb85ae0aec1d747cb8cbe196c33085d1280650ea271c5e90bca4a6c0dc8df520990b96465865b204e197c33081252036199c01380c10fea1f0c38e8e130f96472c2f485d083b3049480d8325279e076405a87f52376440c0ab41d9824a0c94465866109c6138434d830b203621a4333884b03b233ac17241d98cbe196c33081d88e3f092452342ff83520e820ecc5f30bf20ad40ec42e58d36014432f81fd0be607442fc8cd3075e0acc83d4175819e0e820b5c2bb074103e61bb837512cd02862f486ed0bc9021e0de88cb0cb6409c3308125064a268407c84e51e46495429f816b19d607d4050817517de2f2c4d48be117ce2a941e884910aaa021c7228fbd1c8d05d6092832502d6232c07c89a1203605d40ef8661024a4954271850109ca14fc17f830b0e3e22345e182e528491c7e2488a1e85ff2f8c5e284910fe50b96338868b0f461d5c32f86610e3e3e8c1f48419079105ae4658661024a03e4272853f09c6140492a89a10cb6409c19281df05fe406c172816b091a287c5f78b5917962f845f383d10cfe12ec2d08a2f0ed62fc43aa86ed08323e8a50fc7f317c63fe45ed47f38fe62d445e1867308811fce3388ff9178a11061e887e082d7232c330812501f23c8c18584e50a7e05ac92a89a10cb6409c19281df08820494271850124aa406c3f98b5506ae289a3f9c125203637cc3f983d106ae287a220cbef179626a424883d108823afc0b88e648ae315c491494cd1bbd15c66f48f6d08023dea172d01b095217a417285711eda1fcc1ab8a2707a2287a3f9cb4d07a22d522b8c491092e2f22172cbef17960f442488f6c81f32684092901b02ea232c32d9027064a077c185865f0cc221a41888667079601441728aa304de33ac3f980210dfe37dc5f78a2d1796124422085a1010a1db43c585711bf22fcc2f490211cd218b46f4823701f232345de8eb29bf306d48b086130bc915c62548fbf05ce4a6c302828d0b8a15c482685e49bef2684092832520362a8c67583cb03be14546f9cdf30a2a2d543f0867116a137ce33983570fc2289a3f9c02f10ce1fcc4564aa39be62a8a3f9c3570fe52a8e0d88aa30706268a6f9c125064a01441e589a1203605d4465865b204e077c185866110d237cc55288ad005e1bfc0d88bcb1352124404384409be70494192901b02ea232c185866110d237ca6fac619001937ce02883cb03be14546fa884b005e1bfc6fb84910d9237cc22085530a9a516404294649beb37d44334df7969a) (ReplayFast.packedGroup 6 0x2de00990e480cb004ca204063a7e6080a030c54121c5017e1ec852c80ab004c093811a803b03bc15482fa8027136c00e815b0026008623a801f82a20c92009c4db02b6007426d884700aa199488b80610a3201944398021016e0314009884f1e2e0e1c2a083df1079004e471801d018e018c02f8013003e488c2ee88fd03fa20041e982e7240d0316311801d222e031c9138ee105da45f205bc055019202dc48184b1092e47ec199922305fd021e2008f0a8043007403080650a32238c88b887309b6015433280c9016e018c0108013003e4a2c78181fd07c623f42eb83f505fe0f4c4818333092e3c2a032c4db02ee0072030c01d09b6211c02a855b018e00742d988ff03b2238c9e7810d09b6211c427806103be23f42c58abd11b215041c382dd26290186063801d0a02136c02a884702b607642ad8ef711c5007617284db00aa007403288010a1619c434587a30e86018408681710a91018626d801d00c2017c043816480cb136c03280c504a61d6c38e87a502e21a943ea475b818a019412980c705be136c172871d00aa144480a87a30e861d6c08687a5864a056a3adcbcd10560e0c3eb46a586ee224a350c3d31d99019603282e5818a031c00e881905be20cc38e83830fd10196063806500be008400986a105ca076426d80550a2a0f8ca5846a185ca031c0de801d0a3a049404340c5818a0b9617280c6818b031c0de80c50d423c3c89a94aa8d43015435080c5091a1a9449288f10dc7143c92546a5a2fa015424680c9016e12c42ec85150af61d943d287630e86408c345891f11d619248e746a1818a123400e881909b6015478794ab0a2a44d46ee87fd100a12e42bd87630e86473c40444f58bfe151c8c443878bfa4622062c4db01890bfe032806100be48ec6be86a51d4103161c380c5003a021e06381b102b6021c17f83770f810bfe17f80c6870f03140b8c12502b50316032805f018a054402f806109b6059628e8156818b488c083401d80ca017c00e84db00aa03140b8838702ca1244470854b244614740834387803a031434c84db00aa1234a558f170a96243447884b90a1e15ec3b18743239e24920b8c22f070e05c431d86e282e3031426d8055003a019403184f5092223842a58171047648aa0b8c4db00aa007406284f5092223842a588f10a1e153c3f4869b0a821a6447780c7070e0b9c898806300be1a846d68d8b1ac205c40a88d6c8d43136c02a801d018a13d424888e10a9623c4287805f04661a8428e8d9c8d43031c1c382e7045e004c00f81fc89eb031c1c382e7045e018c02f8013003e13d46d5823303fa366a27ac22f00c6004c00f8241047607f4767438789b6015400e822f019202dc03184b11266125c1c3823b0bd23c821c3c01d1266136c02a8497045e02dc06484b100be17a46f441658eb6018c02f8ef3047636e2062c22f00c6017c06291690f9220342f440c5845e018c02f8013003e03148c48f8f0fee08e2062c01d045e018c02f88610fba0d3c11c88831f1e1f4200ec0c7037a007406294c90a3a19c402a8357279e04340b291851799059643889a5070a1a82062c01d018e018c28e84f506ae1fbc4398243047626941d68ef4803b007426d815b06ae049480d8872803b136c02a850b0ce2031c062801d02b60d5c0d8812502ca406c25985530aaa0e1a191c12b06461984270480d8026007c3ee886903f91fde14281fc8fdf017c0318dad00c2360c0638237066636ec43983ad13491f8e30085f48fa31f4434e47dd8026007c0ff47d180c60184a6d47c9918a08ec904475b80c6017c12189588e3b06c406346e3818e018c02f8013003e45a490c82388d4b102c6bf45c187a6162c2e044db837a031a1cbc53f23290e362f08dbe82bb025c0ae43878d4a21d2195c58b23850b16095948b1e45031e19590a5018e0d5443383710655031e19582c5214a0e3406380c511060d4c40c8397115a0e1c3ee87d10802101438e875b09b60fb448244db80c60184010892d0bb2136c45a86e28eb7018c03088351d151526400949b0ff90e36852838c89eb144c28688e2871b0e340d9832b09ea0d541be87c889eb0b14195837d0fd10e361c6806100be47e21c6c15b03664a82162d0a50656031c062838d073e1d6c16285d70bba0e2c3ee8353241e2032162c0c7018a0e7c3ad832b07161f7433c838d058a0d4c3e885db0d02101440984f50c1215223eec06500c601843fb44f580ca018c2c885d4858b031c062839f0eb60cac1c5838d019201940318621058a24a43ee84f507da240a162c5e306560e2c1a6806300c2017c3f788590fc609640f8882f058a3a141998eec8fc7178c195825328c60df43f147ef80c61fba41ac3331df51fbe3058f070fb91d6e41a838d0656008400988790eb60f8c43883d30fde20fc2d9887c906b146c0bb88728fdf0cac1c685dd0fde0d6441a88790eb621c41e9802100260f8c06380c5073e0194030805f02ae041c08e862f10a221cc2828f6e907f21e4032805f10fe20fc082848d020d1d6e030805f0a32055c439812502b620d41ac86910fde196434085dd0eb621f443f83cb1097162c1f6859b138e48ca41fc879019202dc03280210026146428d887307c621c4258885d23f91fde27a8e8c8fa3018c030805f1b4a0ccc6bd438d8656031c062839f0d2a1a3c340838d11fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6e6b28d6907fa359a5ead019060e1a0ca0a4aab84be13c41d7444fa516441c0de81f5155612a49778691018611e432c86570052113c1e44bcb8816100475045218a420eba5e1cbc30d721c441b346d39b72363c6d986d31ae52aae0dc8bcb034a0ebc0a8901b15552f2e129801e92630ff42338d7d1262374a5e4c255178b055423a4ab1892e2ac25e1ce3b0003203c8828000977f46a49024bbd9f263d143128f8a826731cc0994b518eea1d025a6c49118a5113e227844d21dd04ce63d855f02652af6067907a95634ff43164aab82ea12c2551c3d328124aea520c4a9220e11141e449b5879e2902283cc070a0e304a4d5c66f0ce2305216bc50b0ce20b5a4c4c37d1311260e4da89aa92a7254c4c14a8d8a160b5a402c1251009287628381d8926f4724929810d126d0a3e040807d051d10ee89f843a929f0f2c546486b943a253a093c12706e221aa550c5130a1a2c4a260c5150a1a31e2074c54501d213024b5d30312d5130628b927502ae13040d581409537125c2bd4a8d83be1aea093c12715552a2e5fb937f180114f629e886894ef1e9418f4a2f82ba00740644a2989222c3a051cd6f0f5e028a4f9d38113e6078c53c46bb8d76057250fc497188d271e155822c92b70df41bd895a8207040c19049b586fa0dc44c0495386fa0dec4a942f18c060bc2172c51105c913ee33b84fa91d70dd447543238a9a0c8a4d9c2ad1365108e2a08422934b01dc6ec46ff897e1bfa485c05720b90a76334829c86d715041b5484981b639fa2c6c90b10910f361e6858d0b35222693c88891349260e4c18383151926ae5a583771305269693c8bb493432a9c1c189aa933b053c12c49978c0e024488a4993879219642e843a18bb20e824bec3d316d91b7603a86dc817f030405f496d9e6243a4792496b9b0a3002014c7a50051259e58e837317a925969e4837f06f2279a455c8ab273e4e4a4b0d34914fa0dec579495996520de460b495186f22b5249fcb2506f2304a49bc3cb030524ce9838b1c925b24b45df8afe925b0dc41bc8aec925330941bc8b3680cb0fa448840298f9200a403249259f3226d451e41f583ea469a47ec8fd12a20dd44b5491f821e526a48dc38113252456534850b14b514e66378538921b265c4b641118222097a09ac1350aae4b52477c8ef127e0dec49b490b92160d44980490b96ce0d6c56b4905920a0e041bf8936920b24e41c189e292070bb4130825f24b60adc1d7443b88760c82093c3751771015609381f503da0152093c31f064a049c3d240558f4a015419044d989b20dec1b88a8a89b32d2c1ba8a8c81fb03f426c94a514f123fe1ad8b5e91fb0e0c1bb8a76916b22d414540ff81fe4592478c60722692336558837b06f22a1a265c4cb119a0e0c4be48ef87060df44f348eb87060dfc4b543a187424d7a473c3cf18990e861cc81bd03520e84067861b1079238e3f485cc91c302f417c48d9855e097a468c09108b909c632f8270919b0c441bf84ca919728041b98a2891930d745a248c59a5a4832257c0f1095d22e61a191b928de17d243aca3706f227f21cac39510e906760ce8922916b4c2414648ad92ae055a0dace71036a171494d449f894e127c06848ab86f24e4a44cc35b164d219e29e869c867b0cf4433837707062a6a44bc02d003607f229cd38b191103fe25e853f059e03fc29c4893a7d2172a446c0b927fd22261be899c9107199c25e866290ff199c26d87d690fb465c3db48798a661a643314875827e0d0a439cc551cc521ae1bd8aa089cf1a5c32244df8a96139c27084df07b21c6a273c54b097e136c38d83db09cd16562ca886a90e315bc0cf853890d719742c9871b09c1204e14588130519219e1be833c90c3180c9a9485d9fe21382052c11f01490c3e18794ae90b34abc5924851a6a225e2427c37d07022bea294c307203614a418f4847985a0d6c59f483fa7be0d449cc483d85da464c32186031fb120d630991928f6b180c3da47fd8c0637721f0c3e1012e1ff20c1c54f030520ce1ee83c8905f151c451482b8c3a187c06848198c3a3bac2409148902701240ff42f185e2402a15dc05109b5073e09281cf05752036092901a85ab0b5417080d0901306343ad48058c1e0c840fb81ef0cc21bfc3e4480181763f3a3fec54d22ca1384260946487c315348b284e109ce130425f83e08e730bec14446bb8d7635ba052c12901490f0e1e1928287c30f840259464838f19740e3409f81ca027a009c0130e71131600984c48987004c26147f78026330215dc01305751fbe00988aa8e37004c38d45c58026171236cc0130db10bbe00982ee8fd3004c933429d80260a720ccc01303311f76009890a80b7004c02d400d80260032052c01301491f5e009946a8fab004ca5f47d1802651c23e4c01312291f0600992fa8f5f004ca4a47a5802651ea3c4c01328691d6e00994768e3b004c44b46cd80263fea352c0132285192600990b68baf004c853454980263f82294c0130f5d034600980d0805f004c01744db80263e9a1fad27f013e039432043dfa26e14da1c3c2431b4d0bfe30390ee85cb0f5c36686470c9247642cd41d9a6fe45d20c1c097228a060c20c852882ef190402081c882e3153c3c4416582a233aa0add019280e406a08dc38522b503263038097051d031e33387e4818b004c2618899005d) (ReplayFast.packedGroup 6 0x396402184a907ba3e2c7b8843507fa3dfc8cf8bbd187d010e12a816b12da3f2c0de8c7d0a3a01bc0f881ed008606240c583e30056165c43b815883173e2c7b8845907fa3f8c7bf41898962030c23f925f005104c67e5825500de07c40f6824700861fd4014818907ba062c098949c831716444c983f1075e3ffc00685fa8313497c098c1a91055007e6d483ff1b4d003e010800f223e0c7c184801f05da0e84290401f8042003c88f87f5063e0c2400f826104b204c40dc81a90bbe086c0688abd075d04c69458520803f00840fa800f223e1fd418f87a506120c2c32f832505be0b6ca4b8159003e09741168151037a04c40838fe30b8e17ea00fc02103ea003c18f865f06160c2416f949702b21fd43d281890bbe007c0de8131020e3f8c20f4189801e11d400fc00f003d05661ee87af2239003e010866903da003c2fe87e505da06f40dc844502b212ac8c994790c8a06240a8919f089a062a0acc1a9037206f417685fd03ea177428e843b022e1fd40148199016e4d6492f86151fb1003e01081ed03ea003c0ac81bd04be062428e8c7d0d6e1fd40dc81a900520ebc2cb82b709e2034441583f10852172c92f86591065062690f928b15550566007802103ea05640c481bd035231f43fa802902620bac3c285cf288a09fa0c5cc7d296106260ac909282db467c2fd4159801e13ca098c4a9026e497a007c02103da07d40de800f0bbe147409881b9035210ec16887f5005220ac92f83dd020d04c601081bd001e177c0fa84a9034a17fc3e781b9005220ac92f400f8042094c0de824903e207b40fa822f07460c44344844f25162f540dc83af03521fd404c802900560ec42cb86f5026210ec0c488f907ba533c21785ff1bba15ac2b3816d08c605645f183670e1a1cbc20d800f081e375a007cf831bc6393c754800f1ee905665e281fd031636446ed8d6b1b76360c6f580d7052e05620c5c4051d863a8c7be8f39031641020fecf3d1bca3aac7bb8ec51f120a5c71d81588313165c0838fe3233e3ffc2fd415f82be36ac2068f0a82bf103c2048da6826300840fa825304922f543fa80290b2e07c40dc809903520ebc945844f0d1206f40f68151064219846258bf31ffe04c41ee94cf223904c601083af03da07c47ff802b0dea165c3fa822f07460c441e4842b084a10a42b4800d01a20a4c374808717860d9c0c48bf117b61c4c19986d301ae24c46bf4021977600846378131004212ac08b81210bfa06e40d481b502be066401281fc8bef37bc11d8f26804319a409887e50bfa008418f83250cbe0c240908ce10f9206e40de81a9033217cc92f842b0aa1008601086690fca06e40de81a9212610ec02681170bee1794222c5fd0c26111437645f78bfa0b9c318815e804300840de86690fca17f40dc81a90c860544348865723ce17da222c4450c81190e33487e50bfa0c84670865f0bef06642f985f5088a463c320415fa4da0742098c15f223e0c4418f8325061217dc09885e90bef057c010417592fa2dc20afc17509e6057a0e8c5f50bee020c05b41758bd219a47e681750bc616441d781b902a2406c1908abd0dca1c7430081f7116a523c2fc84250f4905d68c785e901de06a40ba8151104d05d680d83212062197c0ba911b0bf643c42f141758c0207dc0e885f50bc6020c30e87d4809f013c1f1416b9f96255c0a781bd075e406c0d487f502ea05ac32141758b8a05d441e4c6f863e0c24255911f0cb61a3c188813089570c8432d868f18dd06d68e581b4888b1114255443ba03610ea63cc333031131be80d81bd0a3a06a421d4c539b5a3c342058f1c86c308ec87483610e221ae44078e2f081638d25f9cabd07f12fc66da8db91b6e37046b184350b4e30f25f1cbe31b56100c6d44be3880e103c7894187830e36b25e4cbc906660cbc7484bc99cfa3c025e2cdad1e2a101478e42d385a641440354bbb92ae47b24b6cbc51792504235bc1f1045e0e8c188832720360d8438886b9206e2fc2043c08717c510eea5c8156863b50ac1f142d18cd20c7408b82d0855740c481983ae84ff3dc46f694b10816441c7c5420b80a20f741f1882f285507a62058fb91f15061e78684011e2904c61d181bd02a244ec0a18c7d1d923ac46f68ee7030e09040988f4503d241047988de11e4904c61d6908f1ebe04c4792418986c243a43858d77215e36320afc1bd0a3a31f46f681a907460c4413f8f4504860aac10581890282057c75890d124da2fca0c4c3a306220c9c0c48d8924da25b2155cf4501b6090c0de81a907460c4413781ef055610ec792829705961c1435b870f220a0d84735833302863ac221dd0331bc2089421d80cf057251b49778bbd14551bce06d829705961c1435b907f29810aae06d824307460c44193901b06c2050c38787131d621c1483480ad059509fe0de851d18fa37b40dc81a907460eb413f8f5f1e6210ec7648bbb05ee0aac792823b0de52eee28e866903ee0a145dd869d07c60f7422683b90f092fce792833312d9173e16d824501a20fc42e781370f092fc66f6880f1cb12eee63e851d1ee237b42058f8b235216f623d8bba85a316f48978fe505a12f164ab8bc497df090c120823b1d952f9e6cc8d9b07fa365a5f1cdab1b4e0ff46d446e5a06644e43e1801b157a00343724be18476021e043840b080a3c22043c0871e25)) (q (ReplayFast.packedGroup 6 0x2b2a261c1bf0331128622a8976893725c41c0934a889f113c4b7445587060e04540444f87060e0453d441fa27e107a06cc515285d023606c808c888b158440744359d360d6c550442d835606ec0cc442b82ae06540a04429830a46c2211d42106be0d5c5ae43fb81724fea15dc2bb0c5e041a1f8c349028e406a1e4c67109410a76261829c878f020403e80b501821ce21e2c51d0bce3d121e0c117024200ba1c8c35317590d8633e820707224702191c02904524a1c81c42f79ba2279a031c06329410b8617089b706ee2f02014c2f7203e00a2184c493143d0bde01491730b890b861be8371135109b621685f88437005410d413b87da04ea133c1990be9086e01383e3296507d63448c7c83e3162c2d541d1891a3ff20c9c5ff226905b68c580fe82cb154c30484e482b3033c116411188f639ba021c043022104c68cf91070c7904ae28c8ea4824f04ac093844e82573d2c6e184071e9d049e20683ff1b8902c6991845e80870dd41bd8bc0805300a40d9804280ab033c98d4043805202c402a8081002a008c02194b70d360742088caa506e22aca058c0b1008600a49ca801b005600b492f85fd03260744214826d292e02eca2a40b18162010c92f40b18052010c058815902220f1401685f30c0205b2088c3c507e2006c0158027005a17cc21a869b0c0209b405d80cb022102c600d802b004e00b402180290b2e02c42f984350d36180413680bb0196033c088c09d022215bc06240b1826204ac01481270a0202c43494127826200a41dd82c5085610649ca84a9001e0e640938f570a423d72093c2e90c8a05e41e9837506f6049c2918bb6826304c4014825528c504c61dd812b0952010c2cb813100520b14007839903fa0ba432281530b820b62098c5db25b904ae1dd8043005204ac16284a90bbe1474098412b8776165c16281650256172a0b2c2c502561c7ca31412b8cb60c7c28e812a808700a4021815902ca0154a5b80810182122434d910d0dda0fea0b2c029272a010c1e2802d02da009c24481f082b3020c1e08054808700a4021854f0cd2438a088c11d28c9010e0888043005207d4480811d0cc2197ca0b83dd07921f440408bd1278d0446021802912024e5432f8309099200a4a318111025712a409581588223099c007802928c64e54480804302ca24d40aa81112506086c30e87c082cb197c33083c902ca475402a42678052518c9ca89010bbe059449a861d03e3187c3e04165801e0b140b241938b2e13220c5c2af05f1044608882b911b1044631088e10221010e014818b023a229c0c58029272a240432d934f001e518c08e808300aa17bc1dd83c7003600ac24285eb0732176c12a82490c4202ec065842b013a0504a32902b008612a40078311045e05e41bd82f6831700a4a31808300aa0eec242818b1fb205620c5c029010601541dd82c50a3906261e9836082cb12a40b28569064505961cc85bb04aa07f4043832f09b1056608382550261054e133838f21422ed2098c49b02623db42018f66826310241ff8f7a808f062c0434043948207f2014c5c503e200a423a81650b8900a62e28043105e1714a5d830903e200a417186050daa4ce414882690bb2451c90b4029801e17140f8860f19d6043426b83dd008652ec184839903ea18048df802902a6011c300810d09ae0f741cc82e1026245241e0842902b212b40fe41538bbe053c22240478522451c02383a103f904c617081ab1055010e2e2815300861b540f882e303ea52ec1848ceb026209a4376822d1339010e00785c503e2183c675810d03ea054c26b94bb1146181c8df80290612108c4cb865f0cc20e64098843b24be062430481932102115414884f311ba177c7b08c7d008513ce08684d70732056463e851d09e511668cc878a83270f2422c81931f5e09f412d44d785d2516c32286b707a6135c3a387490ee21eac34586470b35173e2e7864318d5054e2e281f10c02054c17186d526720a442ec91471a0d054e0fa85c50c0246fc01481f10c1e52ec32f8601001e46242a8842b0bf217cc675866107320f741e481931f5e4b7c0a9814518fa2f244c146d38a363a9235bd45b0a2619165d9838907162d3a222c261138e0972211c4450846008c3e44643879e0f4c62745cf87a20f4c62045c5801e0cf22b5c95b134115a612392828a430ff47a844f39eb237242028f5489e30f440ba44e1a88e0c82264c5fd0dce17ca255c02b0a7e10ac167444f9b9210047aa416d87f252440b6444588461504a42802e8877109488e44358b2e17ea20fd3cd0a690ec64738c6886770f441e98c3a81f303e419d89a8874309842df825886c319b43f0432387ba15c218ec4011dc50bde043816b06660d8463c415f82be314a175c0cf017a0bda168c05106390aee5df94b083fb0aec0fe840108163d4a15dcf4d1b8610147a5429f853e0aec20684091bd10aee6ea840f1ed904ae16883dd126a40ec09583230576138216dc3d327ed0b462a6854f07b909fe2e283ae801f06c400741e99ee252c40f48dec83fb37141fe8dc6801f073c007416d9fc605b20f6c5fd0c2613220d2c5e50369062e199816b9afa2f2c6c08d7e80432f845f3400f801e00848f6415984ae092c9414043a05e317a010c00f004207c483680428263020c212802880873f2c0de896d18fa147412a816b0262) (ReplayFast.packedGroup 6 0xf6c02943d98a9610ec1ec84250502117a3c1c78306b62cec59486c516391e0e6148c0b0d8a305a343c7a90d5e1e8c3b68c090d0e302a38ec7770f6e1efa37bcb1d16361a1e8bd894f1ae103d62f585e70d161eac3b387a11f561e8c3a1868701ea1bdc0ec8b0527ea2c3237bc68729422c0a264c0290bd6179c34587a30e860d6c54584c9062e526a264cc090992302a31cc3150a4915e659c92c1164d154e34587a30eda45ec4bd837715d514963a1876d22f616743258381062e13444e1452189664a5a27ac2a70c21058e32e80b702c6275a03fc54327aa01fa265c1b100c1132680a87a90d5e1dec3d1876d0cda162c6b893b90c160ff42d44455918a0d749ed41bfa666350a0b9c02d261503d65918b1701ea2c2207fc42701fd01863448061099601844864165837a0362030c4c90326115403081bf09e9018622a81bf001e40543d187570e8601840b284e50a420d5c1a8893902e627ea290c7570e8614841ae8ad112d205ce8e481730a4914863c289ee89eb003c0b2851109c911560df84c909ea1e0c0b241bf80521a240df883f005240543d1845506a21f020dfc029099217142a393e50bfe1a748ad81bf0ca22af4006871d17ad0f7e11b89cc82cb14841a892f080c3018434484cb121a0186007816506a20d5c03092c706ee24e20b2c00f08a901862648061104e0d440de8029084e0f7c07f86f70a02154c80a81650f560e3c3b38aed0af22b9a1efc4c9104e0d440de80290d124f7c21380290a8219b494b81a90c720f7a413c02908a91f5601485c480c3132403087d5104e1c1c99d482780c21ff6014890c8fab13243fe85c480c3338426487fd00c217120b2d02f02ca1eca30bc4a3263e21820bbc4a30bfe184c0bb45338b164d8a030c6070a82109c03086530ca214cc8a68231033e185c0cc849f11a1130e8e584a30986458235ed3590d7913ce304800288ab13cc22a44c98d12132401487d510d520964dd8377178d130e0d684c28fab003c264c4c90faa0d441c0898489931f544e987d5037a209c2d18acb099219cc4128b090e12156c5824827961a162c5848acb0ce606940ef938c840340ec10047d58faa24323ebc5d903691f560de81a503be145494b47d18ab63fda28ac66d07a214543f047939142292a250c84f06f225e20d2c1a5223e1282394c67114391b96372835b17ea18f45fb46e5960618f458246c98b221f5a0d2c1a50d121284265c02910d512860d2890c889f113c1a888fe889f2bd41aa8ace886f17f44ec41a5834a10dc88f84be886f113c0d2800f0e7d069622787d5223e069421b835d0dc910de4fa83811281080e2ad86c8834b1f540de81a50fa2447c1ae84a109961d7c24a843706ee209c1018aea886f1f5488f87d106ba06f40d284a109961d7c24a882712f6080e101878b0f1a1e4c39b87290ece10da101c75f092a080c4ea8609057a08f4121860122920a4422391471b35209e33693b90c1620ca265d11f252d128626584a1092a1cf42ad850b1fed1f463ea844f0daa447c41341a58faa447c22781bd0d120694482835d0cda1cf454684a0834b1f440d2483593fa20be1c089488fab003c3ea882e9067191c3c6482f889e1e14413c93906ee27c23eac35d06ae11523e8c2e723961dbe94d81b9032e0e4c06886b78b221852323c58b0ede1de497a917a899313241ae835114151156563837712d1113e2278029097d113e227851508aa06f411783a303a70e0410c40e38df2451c37e82ed253606d412c80e30bb2074c638815688ab113c0de802901b1113e227838106e626640de822f0746113c1c08219202a1eac3b387a90e561e8c39b876d0c8d113e01486e5089e40543d58767005206f43e894a1252d113e80a87ab0ece1adc01481bd08aa1f542274455a02a1eac3b387a90e561e8c39b876d0d6e00a40de83a326be0e143d9845504ee2cb222ac029045e191c22a482580522c3c586880f8bfa176441a47d5961209dc8b58b068dcf0b7c30093388d6f1b9c3ea86b68feb0f4461e47d5837a1b9c11783a306e60e0410c899b05ca2662373c1bd00521a249ef86e7166e2c2c80a84910f561d9c2bd46e7837a00a4373928e8fa300a43af47cf86ba1b523e0c887251d18f61e9863c8f7f4b8c27692328f4b162c9d5478587020d4449d473fa7224df2264c4c913e91cf653f838312e512fe35b926e8167524c05943618b160d82255c4bd095510ee2cb843a80bf12fc02f471f8e3e17a2062d3c70f8101fe03f80c48e73199439e47138f7e34d2355c6770d55115622a82188dcf1b9417292968d0f1a1c58746e592de0ddc56f46d587020dcc49e46b787020dcc4d146618cce19821c6d1b907191a1e59d82e516391986300885a8c8f4a3421b46438c16479221bc51523c212441e885570ab610dc85d84108a6f35c47128a8480ff01fc04185368c7b144c9f6462181de0bea30fd1e5280a1824343461d9f3e0d6c06c460f8c1e0d7c412460f90860d743fd45eb8ce219bc44c89aa8bcf1a24a2f453fa7c20d7c46242718cba09c220fc4bd0a7e107c44145c591fa23ac1c089548b5715bc7b9848b0c81166e58e8b1327ea2c5a2b4cfd9037206643204561962e2c241e794a8816702cc5404521a5862b32279c38106e62602272d00527c627f226bc4d706ba0d447ce44d7a9460d5c39f44c986ae))) (q (q (ReplayFast.packedGroup 6 0x1bca08ac6d501b103d601181b1014a077c336804d004606d407a87cf0aa503d606c84c101ea0d741c093a91289029601182df009a0294a14821d00de1a140d480e0814b013401181150d1206d416f822f074609bc193866d18fa14743458f450f521eac3bd8767014a057412d8ee7040a04bc0f8829b09ba0b320aec0a5009a008c08a81b503be1a243368c7d0d161eac3b387a30eda45ec09740a5809a008c0528607022a1a243368c7d0d161eac3b387a90ef61e8c28e82df1aae060c0ef825b05220574102818d03e218242298bbc831b18e42bc4183809a008c344866d022a31f40d8868b0f4614942a94115836a0294303854b237a19b416f808309be140434587a30eda0452097cc972582320a08ac2df0106137c46b82df0106137c0ef81f30b42136c1e5815124a902960d8866d036a06940ef80a501ea1a2c3d1876d22f6110462840f581b20e0428689ce814b06940ef866d05be029434587a30eda45ec2208824814b13044e687d9040a0e141a5825e810708540f5825a804702940118689290603d408a812f261e1ca4041412f8cce15143f24115814a1a2430780f500460134a4186711c46142c2ad868b24ca1ecc3d08609070a1d2c3068115261e20f428a41158ce21a2c3d0874b0d0a12dc48883c907d204bc44940f5814a520c3078023009a03d408a863d0a8e1a1428b805f027b16549da822109bd045628686710d121c4c22081df0366069207ac0a5290618f405294830ce21a24711850b01ea0454517890c822b0294307876f004503d634587ab0ece1a2463a8712814b008c052804d0d0a08742d840a5814a06cc3fe40a580461a1410e830f009a1a243fe80f50c0e153c04b91bd014a147439c8fb6814b153c34281c7271e0294370821681eb1a243fe861d0046013425480f50a3a0f747c58f7109260eca07ac685043a0c3c0e38c8f023e15349c7903b01ea076412e40f58cce1fbc1e187dc8047008c0d9890c811f0f2c3f0405383e6014a011c5eb011e00940408015004601f4307890d191e47142f380f50d16181c05188170f521e0c24682bd22dd023e04781150c0a243409e82e5012e1b1209ec1150d12023c71194830a1617ac34587a10e963eac101860502790456344808f1c46520c28585eb022a181c486854f012e4094362413d8e2e421c2ad8609070a166492f860d0e360634017813d27d222e208ac6890e261a2c3d486af0f461cdc3b68601113a0f441a4928d0b12187c063c3151689023e0268435121a045406382e3102e025c217816f0bce08bc137868904d2422c28e8f451cb23d7c06b83a905320b2c833808e818f10d42f3804d0d1214741ee80c71ee1045648684350bce17ac34587a30f521db43ab86af01ea181c04b8783098a46641e58d6f0d7612340ef862d22f616741d5864b228a025c44084250fde04540c18c1e898b1ea435787a30eda1a1c1ad86f681eb132407a4435921a0fbe2a6866722a50d2634587a30eda45ec220834880a701b4029434997fa2c320bbc7bf051d020e0bb8712809b209ca2887d7104e01342948d4b0dd9013602681bd009a020c3448349261e209c3eb817707de1c4a1a4c083009a199c2a287e50f810d163c78348809b1adc80d8125203e04343eb804d23960da2026c6b72036045c0928307063e07bc026810d0cd21f5c0418529104e1a143f4800f098a0d14336853e868b407c80d8125060e0c7c0f786690d0a013408b87e9098a1a2428e83dd0aa243d421a8dcd068a05141118ebd020d10d63348307063e43d480d8117009a1fa400784350c0a065c84a8640886b16e42dd84348a7f14fc34587a30f421d0c7d5883310e6182492f4833a392526c529835f181d1ade04187d71066181441f86b7104e210c173929b03520e4c0dc849f287a0342421d4830c7b18f498746b781061f5c419868905ca0b9c94d81a9072606e406886b70bc920fe04187d7104e23c428a483d8b22166492f887f0e3606323b7c1730d12520c711861d0ce21a2c2ad92650f421ecc30485910b321d2c1c2887f0e3618340c645158a2a06940d882038d121c4ca4182031c45145641981df0a2a0b9c3b745158d121c4c28a8e229067472c30748278d12020c2f247d781061f0634485e88d8b115434494831c464c3c33886c50d15148622a83150e422cb433885208f7f009400a81fe86d30da44508888886b1a149ae83450baa04fc49142e58d121c4c71182e5261d02de0d881a503e6025612480b68107020c0d88689012a020c3728029086a06cc12ac6e504aa025c217822f04de14747db8ccd088a32e212ac25704aa0572372c6070a9e409204ac08303620252249c4930dc90f6e1e983d117e9031e1e886e4812b031c10e8685010606bc04a80e083b3047c0aa83e0818f031c01485eb086a1b940ec8ae0818f020c34485df0a9a031a070c60128a220ac27440838ffa0b7c1ed86070f7e1f04041821d0d0a06a407047c18ffa0f6c3df821d0d0a0c3c3eb8607035206f42a591bd07b3181c274882b132e0f643f747bf8c0e06a434485df26be472c0dc8393093e06649ac478598fa40ba1edc7fd034a092434481f3016e177c300868503525144070c4e9037220aa05bc2df03524d7c8e581b90726034430a8657061e02da04ac13f032e0d0a041c081002a009c03e808301c24732029c0950246) (ReplayFast.packedGroup 6 0x2a92097c4970d55038624b857527e6189a069c4a907ba034a04ac023005200bc04a935701c24ddc171851d18fa067c0978747065605a20b3c87d0e2d04fe0ec8ff2825f08bc2d18685043a1764a14830f00da01bc09787e90c32186c2e880d1210204fc7868f371d3a0d0c14b90fb26263b0209dc54f012e09540e38f7e82330f4c4b040e187a6059a04ac02f01c20f2c04a83d30052258495291451ade11e497741058fde070a070c02f01c200a40f882b1023204ec2c58d710ee61db43a4810503e61c747f941f398220de459141f1805224b20f5c4b70cf619320f4c50f03bb19d431a41d98e861d8c96041c79fc61b8422f41c384b6097403687e911c64ed42e88137077217b2071cd710ed61db47d5878b0c16038a0c6d3f520ee35c2070c02f0052008c0708167024606320cfc18d02ce067c9ee8ff31655067e18b8379179a30620c6d373167905a661a8379168d059e6068379163d038661b83791691025601780e102ce0ecc158809482cf038401780c7818e0ac40148119027635c42e0876d0f1604143218c42827700a40918c2706f22ce2091c4970dc5046608c8d710ed63eac3ba859b0f4a0de4600411998120de458d40c7856200a449980c712b1044e24893f6818f14147f987470ee22a8c6b880c681f3143c25b899081c70e9c8d140e1895200bc1ee802301a7173c0ee851d18fa3da204ac7f507a60f4419d8c390107125c2ad8efc80a73b7476f840517cd00be01781bd004600bc8a08029007b06cc975402f8276067c0178123007a1f540da815111e20254071403d805e067c69880230276034c16f803d00a6177c041815109bd014e0d481190d0a08741ec403d85be06a469883a303b212ac62f8567007a12a40ee85df1f1900f6137822f0b461a1410e80e1095207740378de71e3e1bcc79f402f833e34c4011813b005200bc176880f0bfa06a43ea929b04ee059c2b4838518be05a430a865d0b2e27ac3f780e30a02063494b402f833e34c4011822f064e0e8c1b2870f0e0a1c34397813b0cce00f421786ff01a60b7c02981a90eb6071c01784db13d61b240b485df0a3e46042138f730ade118c245841d1f0e3cec26a8f8481a7008c09d8d3101f100f60cf813b007a0b7c1378d31004608bc19383a306ca1c4435c870f0e0a12a40ee80d30bbe39a43738f4124ba37a412391471e42395414b884481a706a4698822f064e0e8c1b287110d721a1410e8591083e317c07085671cce034c03791051bcd00f60cf8d31027612a401181dd007a044c2ef8c5f0ace3e32089c22f064e0e8c1b2870b20aa168c10e8c5f0ace3c7c75790bf041e3d6c79681c31ffd00f601181dd095208bc19383a306ca1c3436884c700520e5c10081e90bbe39a47729277062e00f408941e98d0a08742c88395083d07766248b4d1931076608c81230e361fbc3ad81dc838f07ac0ee419f827600a40118d3125d50636642941a8307460411880a713ae22340cf801282bb14649d7411f823e14641f0413b87de06c409d413d96020dc4577413b8052008c9bb8519274a4ebc75283cb26ea23344558105892e0412034c21d26b9008e034800f004617140d88068825f1a1410e85d911c5042601483be814b1db43a1831a80d301a4052866d203e04bc74d8108825f008c0348029203e0d7c47741098d161e8c01188870ad503f61e98d7081eb20ac5eb40a5901a01a203fc5fd04cd01a607e80238046003c011901b024a407c0868368809b09ac03f4023804606f401181b1014a013434480f508aa01a40d286070a3a1ce40848ee6822b090422241098d3a15042904069814a03d422a8069004601343448f1902e649ec28e92d1115a04241d78fcb03d10426342804d067e16449da40f581ea23c40d240f5809a01a405281730f7e04540978685004606a408481b901e904260a8814b021220241a340f5809a01a405287bf01ea008a097c54b0d0a04f208ac0a502e601a43428667009a0454142827b025e12f49c4830d03fd04be2c8881904d903d634280f4822b008c0dc80230352029403483af0f7e008c342804d01eb0e4c0688601103103661e98a4e80d3008c0d880690d1231f4026851d01ea3b9c0528023036a0e8c0d286070cda1a2c3d187a90e861dec0ae82bd01b204bc08a835d046604ec594415d98fa1474773826f078a0a44145881f237237b47928297109104564a68a0314b6247c52740d98cda115434587a90d5e18a4305866d08aa1a2c3d58767031a1e8a034c023036203d40528023009a06d40d2866d00d20af408a80d90d161ea43d0877b1f561d2c097858b02ba0d7459483ed28ce08d459983cb06d5057652d8a6907da421c2ad85ad070a13fc1029426825f232453940d981b20d7448a41158cda045434587a90d5e18a4305815d06ba29640978a6682bb2c9c59c812f8ab62ac208ac66d0a020364260860b0fbe162c31483130f161e5c3b684b51ae20f2c2964069804603d40d2866d014a01340da86070d120a44145881f23720e3408a868b0f423eac3a5812f14e6296c53494670e2e421c5308609070a01a4118412f84de013401183a301ea02940d286070522207c14591b90d1206d41c6866d022a1a2c3d1876d025e008c0d2866d0d161e847d58689009a06d43038291103e0a2c1c688cb062a20d49fa8720825f3b5c6d08ed122f6)) (q (ReplayFast.packedGroup 6 0x6c44948327036204ec08282b10bb64ebc280806485630c9c0d8813b068509566498c7f189a0ec40898c6880cb19dc010855b06121aac2ba83850eca11cc3a78065073504ee0108d31064e04ec0d8879082770c9c698802103620cfc170833a817f142405f4105827606cc082421da6e22d0a09dc021020a06f48a0811fa5d6213c4284105853a008419381b1020a324c63f8791023e0ac41958c68820b008414e83270362181c2a78097038e0d1419d833f0a1209541a3851d02761a1410e85d1061e164c082413b80420cfc19d85090c0e04ec1f68349908e32721a3c6e505390d161938021036224fc0108345166e0dcc5f44345853a0c9c0d8811f05620d0e01080ad092e1aac1d2821485c3125c28486770ab61aac38482e0867f2164640433ba54e3252195c25d19350c9e01084be8627156c06cc49701b10b860108432859f30741ad8b2e859b150421382ce85974ba460e42c798ba0d7c1ae8afa853b008455680210362138a138c7190f7a0ed205fc0bf28cd09a69a28c0684cf2c641ac8c0684bb143c10742279632083c59f4215985a301c107c55b01f21d3c3b2857683c34b245a04177966e4de4612413d8ab6036208ccb2518260d6452b40d98aea24bc97140bf8e9e1d9496040ad8a1e4a7a043c20f048208f46de402f8f5e1172011c2371e910086017901f0042021c01182e0810f003c017c023004200bc043813c814b06c491c4087804200bc011930c805f06c401080230385008634186910042029400786832036051c05f8dae8043029406080b5002a009401787bf0042021c056900700e2089c102911105e502b60178021014a1efc1e38d312282078408c4087814a008401787fb06f21fb2010cd31005e02943df80c3018202d40138015004a487c03883f307c603640569007044e081431d8087004102b68a080ac81b31fb43ff880307a64aec3a3877110a61fac3008176814b450401780a52036447c09f80d9223e003c0ef880d203e08541338aa306fa272210acc0506fa26fa09fc683200e1a440a3813e81b31a0c3488215014a447c294802d2036048408b810d0d0600bc0a38daf027e0e1414e8501001e203480f802f04ba036463985a5096a261c5e98c5a81b309c413480d884e331541be8943058e2ac212ed3bd04ba0b2c605425da40604bc60041f1827e051c2f18692827f0c1c1a28dae814b0854341802f1a6204fc80386910a0202940f8825d04e20f4c1668b2316724aec1f6867b1abd0b361e98359184e304466892f3257509c653385c114a909761668a4883e31a0c34890070cca0972052c32704e2029409f86830d22140410a81f1061a2bd41b88ae283e30f4c34186910a0218148038359062630542c5867519a207c43b98c0f0e92158c40e89ae864f09c46988ae084e31a0c09f8691042a401c332802f04bb0b9c94d81a9072606e40a580d104e218520b3c37317b9029610a8d31027e401c34186910a0209740b3802f07a602944fc81e9140102961e980a50e9a0de451d80f91465097634186910a0200bc94d81b1070a1b545f289f8827f34c401780ad027e21d412e81e5262104fe09f8ae10a1e080c1868c1706b22ca2186c1d92575080e2878268827f00bc0b380d98a1e048c06c813f14b5059e01789f706f228c2056c2030b4634c401780ad02ce0bbc1868c7b16760c6e0f28aa2861b40642808215061a2c8c95d83d3110e1d1c94b878b0c0216440b8873b0c3e2c22186c1e515460dcc5ec42ef962e0dcc5e74167944a0dcc4fe40ada03214040118327015a0bbc18683a306362ca41b183d305b61c643858167091e1ef43b484f5210d0c6e189837317bd0c4e2ad83d3014a455a186d0190a0209a2177d0190a02259c18682ef16250c361c082ef036226f2177c49705cb156c35588f5156102b61d1802f00460c9c1b2870b0e1e1da41728a03149e036440a881114b602949fb81670f6e12642478611210e02b45ab42e5805e048c4fb83810362250a166cb1706b23012165c921182d09b633a860b0c8e1e34314823d07bd09ae8ff84fc842f19d4305821705b909a61e98891092e1c9c8108416842f191c11e93f8842b085434182170d21096e1f682359abe4aea10bc3070d0604241f84215842a085c698802f12ca096c11a896115460dfc57a4119805e046412ec25d04d20d645918aa3162d09a660282679546304212eca491546295208cc9650232096e1ac837b14fe2a8c53e41198232302c5518c16823308d408c896106fe515c9664235954e2a8c5544217842a34c40f0c02f03c227cc1bc8961074a458c96640b1816212a210ac1b1001e1712107ced50486367a043c233010d08161028bef117a364a102c23d046609046d14203a43e00bc2f1420186e20dcc58041ff8bfe02f4210849d153907ce1e98b0283e312e4326925306261d1c3b8859e818f0f4c0f4403d87a21ab4946402f8052008c017803d037a06c40638683204e07c2063cd1d116100f6014802f1042471406180b5004e0054011890d0366323c570803d09620f8c6b783d3018d00f646a837910c900be01781bd004600a40179141007902562ec88610f6a18640d582ee805f00bc04a81f183e240642809357005206c43af929724a2266c94741f1804600a40d881c39a3a2bbc1c089a882d305a40cfca8906ea2bba0b4c37f06e6) (q (ReplayFast.packedGroup 6 0x1a041a085990451089607a8a0682f3278c4f2834d13cd026e17780499bc2026c4169287057244cc07a8de10732281c04d90311e663cac17b82731c820124868409b9c3a518c07a8de10732281c120948102f2089405d82f70512438404d832485ef0bdc4f64179907200640bc40f58766387407a836da062090681c908e82f300b453b40f587660e6407a9287077e090411e836c81eb37841d9839901ea0db411e83bf048e05e43ca8dec877f38741df8a3882f337841d98399105a091c15c8dc928b6249489982c302f10efea318ed900c2516a1b6ce1d073236ec799824728b6518c19dc061147103d66f083b30732090c1208f451e523ccc76983410b6a516c4168f4706be0d5c06080bb01961a7c5a580f50bf644cc7a1836d112e0cec75c43b3876a0ecc121824105de3b4a1dac5b325110ece1d985b3045208ac00c80bb00e10ece6dd823d1b3a0bbe2d99286846b141411a421780420bbc5be83bf042d0bbe1da8c04842f29241d982ef180a4a2c1e18ab5053a085c63042ef949200a41778b1687870dd45e743b398ce00845be835106ae0eca150d28b05410efe007834f162d0ed65be834d06a60ece58b802914910bbe0109384842f319463182ef042e2922177c02905dd04fe59e813f14d50ec62c09474874f21c42b3439b84f211121cbc02109961cfa1cac0210995024e1a689f6809b180414890eb012601321c9c505067d0e464f08b4886d70e44010858d06d600a453a436b87220dac61a4391801e2d1c0d8838113bd0e3648b94b486d700841c84369804228e2001c00303cf252c1bb8a268007299452b850914ca295c00187611f56289c39280211429000e5378a6514ae156c33b8369087a29c4521836b0e2e4fd43048a6d0006106421381e714bd0dae5388a570cee3eb21b4ca6f14ca295c2ad81711486142421e430980522eea084c30902110d9601092fe86c726540878b84869706f412a434980424a721a3c35d159d0d161a7835716550d0e52e835113f10cfe010844f16564dec5c8433b8a5e1f6a195c85f005a1c0a193c0210f0d0c3e3e584488613103c2038f52860f2f8c5e242e3975e132c5d342e18bfe2a7216bc1fb1a020b3e50282cf1d0e512c54442cf94e23a1c56142cb89fa0cc484342c78a36477c34a86810bc50ac6010839885433a942ee815512050a762ee81b4850b18048998de109d109a6588834f16ed099e010933a84ab008470e422780420502111c9f9069a283a110d0e71f96190210acc5f099614e2100cefb0476370a0f8c0210b19079e2859324828f051c0f38994828f17fc800814715b5079e1bb8b5883c70df45b541e1801e2b6a0d7c37116d505de7f19107288a115a0b6c1e703c62b6c0148a1a828f0dcc5ac413f869e2e8a090c5b9233d02e606580b905f5046614282f4821337142018dc68163033c85540658f321752010c065016200a408481212282008408c412182120194058901f0541046640588c706be249a084c00f01630194010885706e62292032c11900ca0c1c0d780b10442050c9ae40b18042019401480b1023204249a68125203e043409f81e10782447c0b68896821301940d78117023204843f48685060e00a433481090a52051c0bb85e927e105de0328029203e06bc09280b1021a051c010813f02320424294911f0d0a0c1c3348223048e07c431085e902ee44bc3d88bbe83e3447c1238029203e049408681e10d0a0c1c33485e9225e1ec42b886010b05051e08c81af0d0a4b82084c02100ca00a40d78125021a051c09f80b105ea046418385e9021207c49ae414780ca06bc08c8685060e08040a3935c84030424032411980ca407c08c41f1828a45a20c9cc0d185630d40f48c18828f051c348416d8a7a064c1af816d0596301a0f0c02103e207846408c6b138232520f8ca5714ca270452541afa036019208cc065023202c4014802120360434092813f035e07861af8c131142301a0d7c021032727741be8c3082ef3d141218dec82db0d7c283413f94ae1e4c538411980ca0464014901b027e447a08cc0650d0600a480d81f1223d02c60078065804202c48a0806502320b1c3e24119837a02c6100832700ca0a740108193058e05dc08c87c5200e34c40b680b1042a044e1e78112816305dc0f084970c0e025c2a793f7079635bc0d780b0842b2fec521835916150806032802103260b1c0bb81190f8a1424698816d042a089c1ac825d14d9064e0d8832682db099c525413b8a820bfa05bd16b201e472204ac84f094226c2032c29d00ca02dc09d93570042064c19f8095100e143430282e3202a1e8c3d087431f561d2c9f582690a2e06cc0b682cf2776519c3048a51069102560329357053a02dc3028095085a185a0c9c1bd016f04ec010806526ae02dc19f82d7067502de09d8065053a064c05b81b48327019414e929b07260e140cb813b26ae127c8b0860903261e1209dc06526ae00845a19371037a01949ab802116860a746409357004232549b8811f8f024a6a082c55b0a12506a069c201261a2bba032c065228206f40d98021023d0196010813b00ca034c6498c9f190e19b467884b281a7019409d8105004212a463e80d30a3a09541ee8c7718b24f146224255a02a1e8c3a18255188e4fac630425586121f42032c105004204ec12a8021064e06c449f8021064e) (ReplayFast.packedGroup 6 0x1ba4153909720e10a9e02682b3054d069e159815b009a01d42f781a70d061a041cc83e708623e9403b81cf03360dba0d3c15b0bde19940d3917700ee2a7c29887ac80ef0acc026807700ea20ea1b7c2cd05e305f403a869f1c9a13e470c42cd80ea390c71e8e1109f223ec2ab88f68567056c2b342a780ea01e471c8e370d3e38b213ece5304631a7c728417d91760e2444d415b8cca5172026c04d0c0a2074354809707b20b343a082f100ee01ec8bc85570eba1ef40be888b116e0dcc39184b91082056c436417d86e2223ca298894809b025c02682a707b201ec03a82cd0e6a4564118404d82fa025c2a183d907d609f446788df092201341c488a8809b025c2a183eb00ee01e4026427d812e01dc03c836f0752125c026ceb51d760a0413e82b327b201321d4c097075212541c4888e875301dc03c8eb504fa0ea475b43eb888e0feca4f436f80ee01e4459888b22be0dcc39a88410e2a407c1b7886c87b3230c07ec37101f90b3616682f1917e0dc444f42cd8eaa01dc03d9178858b00847d242a7919e0dc4454423191660dc4447417d82fa45520e7ce291cb6169c725418983120a9c0dbc51b065106260db8231058a241c11881b7058a073c03d8077121e062447991510eb21d3c3a285031fe6149c1fe84fa839f06dc11882c50aae243a0c4c1b704620b140e78188858b003c162884d06e6227a162c3290a320b143ab87630a0245aa162c07700f645447d188e4846306dc48e890911f60ca403b807b0a561d643a28519042e4aec48941b7836e0a9a00bc2f10462026432e8017059906de0db800f0f8d06de332921d001e06da153c00f031306244314225804222120c4c373115d04a658d80291499023e01084cb02521a24336808f06ca0f6428892d28253023c01084cb0052108c289802100c2518c0ef808f099600a40c48422811f0084265866d00c204a4014915d058a10b40ef808e82530084030854d0d12132c1ec833f0a16156c9d890150c121eac3b384d52782107c09482a7053a521411242a78a1640543d587670ab64f043d0874b27621ecc153866d09f646dca33870907d61cc226ac50b202a1eac3b38689097a45ac14e431d8c06422210ec3490439025697580610129014e0298be708160c72264c04109cd131e55d84cb15710a1e33d867f142d06061438180898b131420684091bcd13167b5840f1ba513061c0894482130cbc08442dd941e2e2c0f282dc862b0e044c74187862a1b6a00fc187003e10342038f0882b30fdc1fc802d02b112fe1d781bd070a458c059432986521a42259c6cf25120eba255cad5021e263a250c0290841127e39e837f07022572249c2df1581123e1e9838688f311e411b823b1af111e66ba82431ce911d60108a12870f0e1c6da823b1ddd0e1e11b838688e700841a78b7288ab18142ee932e88a70dac01084cb03e1113e1c0898c88930dcc07e44419526132c54c443d869a00845ca412f8a1204ba1a3c021068e2e421f7c3ef234510d601089e88867054c09343b18866280c1d8838112990ec62198a0303620ec2219c00f147a0dc4515442d80423e6a0f0c35903c1026e010809a83ff151c0ff407fa1f201fa211c021084510860108dce883f00844e943b1804228621cbc0f10761099e1cb8266883b00849eb427384e62d221f8c02126390a7601086de84b70084a3041cd9b9608ec78240ff883e02ce98883e1167602cc14e89fd07e22ce433a8b23166e096c07f81cd1611105e9438fa50df90fc61f0900716750f861f88ad30cf20f8459c841f0d024a2c20b87bb016603f41c786a30c120a121f8c0b3083e199420b87470c024064280929702e20fc21f0c3e1166d105e98884170839107e988841d967a00842658b36882f105c0b89292882f2cdc58480b30c021abc39d8771113a0f442c4861e87e343b490e856082f31d0c3ab817887df162c30587b70f721eec3b687791181096e10b83d316464b5c12d40ff8b1622743b5877501fe1a9c10b8d3115a50996010826487c30f8459e8b2307da0fbc28c884b0ada0f2c4188b2c87df170410b43e18d120f6459b43df804213921ecc021099609921e4c875078f008457c8b6306b22b4a1e2c021069e2eba1e1d3ad0c5103f61e380fd078a2fb207ec0fd078e2b9c01083c2878b00841e243c7805228940078021077d03f619480fc878b2b9c1a88b5287872d4c1a68bb881fb03f434843bf97720d4c5a940fd97b214641e18217077e0f145f587470ee203f45f443c397b2146410b800f15ce487c7818b5317d60f1c3a083c2878f2f6410b84b726c6162c5f443c5842e0f0e95d8be8877f003c5738217077e176c51243bf86362fa21daccbd0767351c2008d3c82c7182c3d293ef0c4d03fe95d92f32519017e2a5805f07ee3df42b384bd030621740b180fe873f0794a0543959bc240cc1454363869e2cd21a0c0210de909a61348a4486770d8c56d41e380421e9a0f0c353035f00840d7899503c600840f041af80422d640d881ae85ef2b3c0148a0e85df2d9c0f48b5e851300848478ead075d09ce5a08241872a1a240d0c021034108960b1823082f312e449b40f586120e646e4804906420c2c033842a81371a2419d4049873201240a18bc9023a260a024c049056e065c1cf40498092026c23a809b00920ed407a8de1044a52040bc86910d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x14245ad8b4b0606430425a84b7030610d43fb93a0826b04d41ac8021069e0dcc5a5413f8a0a18da09ac3290a360d3c01081b1089d02961a78021045e066c20e40118a320ca2004c00900220d3c1ab81b1065225fc008835700120ca41a7923680230024194822f00f60024194822f0042099c0088509037a04fa008c22f00120ca413381af037a0024194822f04ce0324010813f0aaa00442b38f9080230024194822f0269002606485010022029428c851b0d1a00240bc844901fd05e611780210312178c0bc8b8b034f2e3c1018b7882f315540d381cf16fe2e9c24b901106fe15d45b88a930ec61d0c0bc84ab2391073e2aa822f039e2e0c070c0e106fe18241428a8e839f1554901839f16ea05c448d41a7959a2b649018ad48313008480381890aaa069c5668ad724362b520d3c021200e06240d38b8116fe162c5048303169d069e010900703120c6c0cec25d174906265c58b8d159e2de40f283d30b1612e48ec859e8013029428d85190a0203241a78189200e00245928b2716260f4c2c5867d097219341828ae28013401c1a780ff0cfe155425d834f034e067459f820707da002480e8fd708321d441e7877b161616bc2d686030c1216242f9419d8cfe06720d3cb1916361a9ca1b901c8313029428d834f01fe1464008868d0a02032411780210bc605f42aa8189163a0384558860905860a1453e4189814a14641a7851b01fe05f433f80c90aaa12ec2808189168206768e787411f561d2c16541898cfe155425d84970aea1d943a784fd066204ba0becb29164a080c58940a780422e0c12e8baa814b08bc05280a70022140409ac5e900420d3c064822f031201ec2aa837f08824a6c1c294392835029e11780a506ba0d3c0108517170a01ec18d8ba8814b08bc13380a4810f0ddc0d8897e804719fc07f8feb0aea0cc41354011845e099c00881b500460b3c0538b43010e145c0d38b1e814f08bc1338011036a008c1678021069e2ea40e780230022021e010822f04ce04fc0da82cf03f6032403d85550ace3ba2011c0c90042146c78194cb02fa008a008c0c90022146c78194cb004614e4099826d0269008e117802100464a1c9448155010d004611782670a020084053819d069e2d0c0de813f092e2cac25d85550cfe42649e18575156203843b18765047a0afc16484710eda1d3c1e6859d0b4213f42c783d50021073e28b8b85034f2a8c03d419d845e099c01081af03370e040d88994831300841ef8ba282fb2cb41a781618aae157c5c440239e4e08cc0118ee8819305f41a780c9165e003c0b040c982fa0d5c1a78161001e032419485190a362cb45908b1501fe480c1e98b3303d22cc20bec161004205f45cd8329172a003c56881e50a322e1c5518b7a82fb00840b0835d001e2b420b0c02103122d841af81e102c22e4c0be91de82c300840c48b6106be07840cd900702c20d64568819d0cb62e1c190810d024a27045bd419d80422e548138b7b07a607a45c3419b831200845ca8b6106be07845cc826d172e1a048ef90271726080c5bd418986a606246108357184608bc60e82c704da306c60f82030d02409c601418986a606241a78af71232066a0c4c35706a6308c0c491df204e300c60d819b1842080c60e419b86ae0d4c61191df204e300c60d900702c230740638c0e83130d4c60e835706a6308c34081610b16196c0ef817d06a60d3c6078af70d4e1ddc3b6859f06420f4c0928c0282fb196c0108b6106b22b44480837d1315008e2fb8f271f96008a0b0c021183e0d4c5cb415b816a030417d40cd8042504a041c02106ba0d445084003819a45a40018db10b463c447928ef90746054472f925d0d721c4418b83668007008412f9169036a0ec40de80031426020c507400384be45a40da83b1037a0cbc1f78002819b003c12f9169036a06f401084d707be19bc1d8868b0f561d9c54d40c980420d8c5cd40ab80422d64577834f145902a60108268814f09cc1e283b080f701ec1a2834280f700841a38a0e80f3181440e88b480ef08741e9836480eb00a42ec85dd05da07c2026c591014d001e0108075009a001c1ad835f106e00a43f84075800e0d5402640738d120d92026c04d001e008400384cb10f60d4442a404d800e0084026886d10820d5c01487f8809b001c010835110d900262aa8fa3097619ec1f68509274d001e0c4800700121f4c1bb888a80130df400381890f9a0dc43e94007800e08940c4800711a60024431802903c2206a004c189000e0d344694007831206cc003800910520dc4411400986ea0dec445400780ee013403989a500ea01ec03c8e33000e38fca3f86d8800f01ec0398075009a001c0648e52800f013403a807b00e626940ce8e3f02b6066c70b82b31ca205f427c8e49233e01d403d8009000e02a405585a30b8e389c19b912b04250326159823080ef056c0268073056601d403d80cf134a066c70b8e51262638fc03b848907b2392203bc07b00ea09f2039c2b302b60134332807500e6033c066848509020e74153807703362a7c29885f10cc61a0c34082cd07ce3e9417881ce80e70acc0ad804d034e0a9c374836f00ea01e4039819d1c5a0fac064881705aa05841d443eb80f201d4374819b1c1e38dc7e18bb107b313e40be43a9a83210943f780b885ab0b54324862086df0abc83842a7809a) (ReplayFast.packedGroup 6 0xc8c0e483db07ba041c31d8386803f01fc3468017004208bc32d832100920044803809b06a60c8c18f801f2206051405e944d111a0fe42db87e709da30042878c10803f005c03f865b063e008480383230d1a08bc19080491202004404d82b125b60fe4056801f10d20b42056c01f07ba1134056401f803e0cbc09340ad82122f8a052c09b06a601fc60980170022301c32d822f00421414052851b0159029604d835318260084612855b0e321ef4174901280ff0044803809b06a6477c348850100fe301c6098c25185a044c0f480f90ab62fec1e5874f24021d942468ffd1372032203fc6910a0200448ef900701360d4c03f8c27182a30242ad87190cf212dc95d87bd0e824d6c809407f8d22140400891df01360d4c03f8c01182202cc9de80a501360d4c00b8c0107a6081c80380210bfa20744d6838315521c1c19183dd07323bea059c09b06a6005c1e9867d014a404c7f5838d0f6e1244064876d17ee1c1c8e08aa8814b00840a9407f813619f4348850123be004403f82170d4e0fb42ad877d0ef61d4c3dd943309fd01fe04d80798d4e2d4495d40178136017c1ab83530042005c57d8b01200e19e457e8af5040e162c1f686a706c21ddc3bf8a790eda1d0c3588605251a2bc495d8af30a32152c0bb839915ba0c141c78469067213ac7aa401780fe017c1178009014a179433283290022140428d80ff00f202cc00b85fd243a031c3b88536818f1d449cb849b01f2127a00bc05f00fe0024052822f0bca004419485010a3603fc0598079079602fca0c8016817f0f440f9401791023ff4317801681672cfc58c8b250ab607a408992010796074458540798136017c03f822f014a179400883290a360024010929b05ce181409d8417016606a40dc8957029601e42d583dd03be0e1c23c90850d9a0cb419a92cb0a7612d405f8b19097e2c9205fc92b0fe9029604d805f00120d5c1178021200e2d0c052817303f609dc17382ab163e4b444ab848e814b401c05280b3845e008494d82e70c0a1be41ca881f0409029602f809b06ae067a03fc09b00be0d5c117807f200e09540da819e80ff08bc01080a51bc208ac11480bb0196075c03f40a58bfa0292053c2391d4e026c1d68149061d029604d805f06ae0d4c11780a5036a07ec05382cf26c20daa053c22f036a07ec11c81550651029657e820715ea04c4909405f86ba017a04dc0a7036e026c1178021014a099c56d409b814e08bc18880b3035e06cc007809a8167029c007822f0042477c28d80110d0202cc5c68b810a0a0b6407a40b3845e029c18491df0cb6004428d800f004202cc1f483ed073210cc105831e8167029c8ef865b1202003c01080b313122d7a059c0a70612477c34080210646029c8ef86810cb6196428d800f045e008405983f921fe5114883856506420324024855f098902ce053851b231a08bc059824304760c1c778863b058d02ce05380110a36003c0108ddb0a0a0e643228dc4815b012419040a781c2029c0108011015a2e8410b9007173e19d45ce83d31712337411a40ad81c2004405980a7004202b45b48b5d16ca401c1e982ee815b03840638011017e02cc0538021015a2e0c5d3813f171d02b60088021200e02b45d28b8d170204fe284830c815b0044010813f015a2dfc1078b8a827f004409f89530e0e058401e898882c32db45b7817503d104fe2a1928509b102fe06480e1014e008400880bf1742085c8038021173e19d45ce8b8919ba058409f40bf81c2004406480a70042155c05f8b830a1e12e45d39017239d02fe06480e1200e155c0088021017e2e2c5bc850f07a612e480b84ce817f008428484bb017e2e945c081d9239d031e05980e10d12017c0538021078e2b648038ad7018e2b3c05f80c8818f00848038ad715922b54567850907da00f456585fd0a8205dc1cc8ac7071209c47aa8519159902ce070868900be029c010800f065202cc56c8519200e2b3c5668ad7018e2b52070c22f014a06bc06c822f014a038206cc00f04cd02961ae80a4814f08bc01080d9001e099c02f8adb0022029a06cc22f01b21074070c369011e06ba06cc02101c2004406c40a7814e03fa070c011004203842878b5d026b0dc45a740e18042038206cc0d901c32d8c1b883be81b3008406c8b6517162dfc1388b5481b3125c010820316f22d741d286aa814f0084566820315a9017e05281350022029c803834f0042017c5c5819d16fd017e09a805f00220c4400480a7200e0d3c01080d901c20dfc54a40e180420dfc548825d151d03660089007065208bc01082e7082e04ec0aa83dd09e20e1a053c13500be00441888009065214041a7802101c205e42ad80a706fe036454a8b810276044c239417980be0d3c1178021171a0b745c740e1826a0c4402f800900220d3c010817901c2156c0d34179974e2e2c5bf849706fe044c9fb8a93027605d2070c05f0d0204d4188800900220ca4280834f004203845c78b8306fe044c54b813b16e903861a7822f0042080c070405f826a0d3c1ac802116ca017c5b4826d04062d9c9df843480bf00841a78359026a15cc0bc8b65291221bc8038b6716be14241f6825d007a10d45ad851900bd05e609a834f06b200845b2817916d2080c21a8519097a23b4967417980420d3c1ac813516ca21bc2b9900716ce2d7c2c5803d0ab6)) (q (ReplayFast.packedGroup 6 0x32aa013ccfb04ea345a00ac0150cd22082012ccf904ea345200ac0c3004e0fcc00a86670d2e1a6410d80b500820a3c256825304a203da00ac0150102009403e91f70f860bca024cd0d009247c46a940a5859e33fa04dc66904cd021e198940080ff199410a407b8cca4a5203cc6650cd205a2039c267059e33f2032c6990cce1a5c07980650186086c25640658ca2193c02d806480bf199433482d680ab099c167404d881634f2024cd0d1aa6169c6a04043995232cc2d38cbe807b00f40b38b26807b00a40048a58807300846038039001228c40148365181600f460493af0a36300410b8645025d00f601c8c0b001228c40148af3030e2d7201ccc070086085c01c8c090b1600845ae808f181a002451880291d4a4d3c57985010cb2195c1808c010ab6430401e896b03062fd2021c043181a00243698a30808701cc0148422807300e40148009146100e68038364804719445234007800e242a00fc00711d100760039078802f16440f640098012003c04d8357003e005c1178021003a378400482b9064644cc021401f801200741178021105a075200bc01d00420024191821f019e032c05d80c10d020e6433480170136477c258801f06420c7c08b83c1048e0ef489781410045007e004830b002e008400e83230d02477c06780bb0962004410f80cb07321a3c2df8141003e1a6c01c8009003a026c117802100f2228c64683dd0045007e0108009003a0c8c34091df045e378400f866900720a2c1468181100100e606780cb0042007400483230d02477c18581410d1e16fc00b8011017612c41cc803928c60cf201cc01d013608bc12382d1004707f4198816a803f002400e822f00420db2004c22f01360d5c02f800900720952004c011004608bc010801d0966008c02f8009002e08bc010801d1bc2007c1398b1d0652146c59480ff02260134587401f804606f400b802300be03fc24b801f06521404172817c803f026c1ab805f003d008e04d805f06ae0d4c580802300be005c04d83530091008e34091df010d007e58f82031685007600b822f003e007400885e8803b01540de80ab00461504056801d002e0084213807b02e240d455e84b105c1008e03f805f01fe008c054801700be01fc194850101fe00741c280ae8047017c07f801701360d5c1178273014a008a057c6ab02f901ee02f807f01fe00741c2822f00f64f7c5f240ad8156017c03f80ff003a0e1400f8017045e17a4a34817d027602a435540ab80aa01fc00440a9802e017c053c497145101fe00780558562007602a805f00fe007404d835706a62c0428c851b010d015604d835700be01fc1a9801d160216cc03f809b06a6017c00e801700932bfc57e826d15f5007602480a709c2012403f822f003e005c0a7805505ea007407782c1023a1e748ef86570fc5029e0a8822f00fe005c0aa80550c420c84192865f02325262043c01701360d4c02f8aff15e62bec10180fe80ff021c024405580fe026c23c833306620152052c4950151021e02f800f0652026c28d80ff002e0044004850100fe08bc0d48155010e2c74594855b17ca044c2db8331161e15bc23c813b05d5021e04d805f001e06a400b83290a3603fc008807f092e05f4097855b065e0cc42db8f731cf501fe024822f003e005c2f1868102961a4203cc1f7234d01566d282431dd9012600f8017045e17a201cc0870155007e00b809b003e08dc119832f0072012402a81cd1f963cd202ac017003e08cc04d832f007201241998237045e01548b48e89028a01e408181f880f3015400f823701360ccc1a08e8880ab005c01c89b2809308bc75382391db60ab481640398136007c1998233007208e40a48e728073026c00f8333046e00e413d916902923a2201cc09b003e0ccc197820706a6017c11780390092095457e918d1fb62bd407f851920062bca024c03900420e6401c809b003e0cbc11b8017045e0c3c0e68f35028a403419082af0cbe1f8a01cc09b003e0ccc11d823700723a247e58d86807300e40a4916880730eb404d801f065e0c3c0a481cc803f026c02f80210092019c749916900aa0c3c0a18e5f003e09bc1418e2b01aa00e421c8eb2803f0124033822f1d2607ec007801e80ab007c0248067075a45a200fc04900ce45a400b822f004202e4a21804900ce026c1ab8021039a516c024806701360c3c1179169002e02c405c82f502b63a4c1a9805f231a007c57a856f01fe156c79340499b620524024809b00420e641874049837208bc6d89103014d008e117807b01360d5c02f80ff0ab62c7c9ef84b70045007e01081ef03ee3a5c3e44017802e003c00f8017045e0124092805501360d5c1a98c2b17820084a2d88d5045e10843cd855b210e1ef43b391e117fe20141ba8ab280ab0084074404981360d5c1a9801f1862005c334822f181a10849db80490fe630341e98c2b0226064c0578bfe809308bc00f842101360d5c1a98c3107a60324361925300f21d041b587550dda1064892401f802e01fc32d801f0d2a4f9c803801f002e0044052802100920c8c8b4404980420e64010822f2512026c0e6815305b201e4322401f814a01fc00b8011200e026c1a980210d1a007c184804907f243fca22910702b201549aa815f07b60cbc1004049802e007c184807f0d1a02940089007002e19a404d83530042) (ReplayFast.packedGroup 6 0x5412982570bb2329c6548021002e0b7c220832f075a32ba00bc021004e182401282bd0cca199c33481a1043a0d9419f84b707a61414658924f21b6174c00b8adb06320f0c269401780420094199832f194a1bd465740158036009c1578025002a194432786650cce19a42e893b5197a12241dc8cc31a7a005c01782df00ed00be0128cbd01d6009c0d4818a802f193c00b401b804a1944327802f007e4ed465e801b21b100fe0138665265900be01380250cca467c2f28d47197a207c017863308fe3f12013c0250cca19a401f80270bca32f46ae80eb00e2006400d82a307ee34446a385a704ce0daa013c0250082093401340418ca21a5c0208fe30be501060208257007e001433286691a8e357468885a703e2114c2494041807e009432886650d2e17cc7f18043197a01d42ef403f8c9e1a5c01f8041049a13a2020c64f0d2e13a401f86650bd20104023804980421c02023c66903f600943328080807f194432785cd0b864db2013c24b1979009601286990d2e00fc0e394d51fc6011c8a28669004e0b7c4864047804a1a5c7f18699007e071ca6a8457010a011c013403f804a3f8c3288697015a199c1ee80250092044401f4049804a3f8c34b86ed0261009e012802700f6199433392630131009e0128fe30d321a5c01380a9038d009e013866707ba00fe0268d50804f00947f186650141009600286650cce19a40138025007e3504917840f07ba351c6a1842f0bd2147431180410c6215cc0fd8d4919f601cc2358035011900fe0128027000a19943338669080a10046a88d370bd20f74020842f03f601cc08a8cfc804b009c03d80090049009e00a822f004a009c31d909b00b606ac09b4027845e0094129802719f6093468581c50cd2008401a80050cca199c34b8d41245e103c06e83dd21b6350c035842f0a3a1acc35a84450dae41543758cc90df641142258d2b19ae082437a812d02f6339487b8cee804f08bc012824d0cca199c3348405080e10040138d371a1a353486d80210a3a06ac0a08ce70666448c0a881b3043a3364030833a804f10042038405045e00940028015057a199433386690c76426c304805b1cda10bc222802705be08740d0836508b218aa012c067000a199c1d983dd085e03dc2288445199d002e228844519910016328864f0cce19a413780051f8e07ec7e592d104a609149da83f7076900161378025009208bc01f800b004e3ee47f19263220e006c2d180471942329c6588cb522ce10bc65e824d024232a465f91f1000a1bc2023c02724c619943338047013302c4029c40d1a79011e7dc801b01e61a6434b863b233a16f40e381b30131009e0058015008a18ec013909a808b333c55f83b48017095c00586650cce333c6a38abf0165002e12582570ca2193c88385cd0156002a01fc049007e011412b8d50808b00fc0128049008a09bc04d8cb71a82101c6a88d4d049a011a01fc02500920114137803f013603dc024826f004a011401f809b049a0274023c6670cca1474024826f004a011404d80e50cd200840d980fb00a606f410e814b00c2011c0b6409d81ca199c08390db01f600840bf842a8137039434c86971fc6535422b809d013e006c1fb83f3019e199433381b30a3a0a7c0d885d905f100fe34c869720da00fc04d8fe30153535422b409b84ae351c12b86650cce100c05a8d5680cb0fb40f840458d32199c34b8ccb00ca331c1ee81c708ba33241dd840507c6011465040658816333c12b8ca08093009402480650136449c40f8cc7199610240aa8ccc813709bc012804900e61994334808180aa329a039c0650d32199c34b8073199610142058cc9198e071c1ee40738cca17a4318866900e6199433484050816103c040805519f5020634c86650cce1a5c7f194d508ae34e405a83f480cb3544667881f01ee32f402fd4d500990126137807b0091009601286650cce017c13780250cca199c334809b059e33fc934825480bf1474332866906950126334826700bd0096012826f0092021405480af1a8e02041e58064815f0aa400a86990d2e071c7f18799220e1bb4736406585521a643328697049a18ec2ef80651cda071c22f85ef213502a602480850d32199c34b80a91aa2351c0e383dd1a7a102c2048cbd02aa355a054c049010a1a6433286670d2e093412b80a908c202bc65b8cb10812173c65c81a5016b06cc28e40af8ca21a5c9178fe3015b04842f940a9810a005434c86650cce1a5c1ee81c71966350467d8d0b01aa103c84f8d430d66147482a81b30df607fc3528d2a809308bc04286990cce1a5c1f480a900ce03542008405010203dc69b8cfd049a0f74686845d213e1acc82a85ef0091020615480f3015a020469e40a987d202143328667015202bc04080b39a7a0ffc058cd570b0a1472057c0f3055202b631d82f9213602ae0de813681530fa434c86670d2e00bc12b8cb707fa32c41ee845d0776013c651808907da17bc03a909a805f1a6433386971aa232f41fe8d3d07ba436ca5e8045005d020600a86510cce1a5c1ee84430be6009e02d800b035a04da012c027004901e61c98364804f009c1378078804f008434c86970cce0f7413786510cd252642fa843b0bf2121402780c500c2138a012c0250ca21a5c04080271fc617e2040c3ff0802020413a8cff02aa329a040cd1b02aa))) (q (q (ReplayFast.packedGroup 6 0x19a401684051a9a353c01fc51d09f200ee0de833e805b008400286650cce1a5c6a28d431a42063c28e9041035606ec68582b9045a05340168208805f34cc69b84051961009e002800109ce1a5c32081210cca199c33483cb057614740de8076802b000400284e70cca179400286970c261902005c005258a037c65640038d3214042c3920a80030054005800504b2199c013802f1962436c1ee8001000632dc06f800b1952005411786990cca1a5c33492d100a200b41dc83bb1f8e32cc22e80a30502119c2018ced195632e465e8ca30bbe168c01080890202061428e81410afe329427c8cba805f000c0138cb700021994333866907fa32cc65e85df0b7232fc312802103420c9c0d883d300c231b2013c001002a08bc00580030cca00bc6868297004e49646a68d510bbe168c69b8037000a4b1403586b320aa0844199814b19cd009e001800b005e343400292c5002a08bc34c86650cce1a5c33483dd21b635442ef85a3004e4b44028802d07763f1c22e80a305020bf468c8cd920e61bbc882402f80020054117800b0cce102c202802f1a22342468583dd29aa23e409c842f198a33d4689829b0c4a269a017c405081e102c0008015045e000c33286670cd2009c66f85df0b4600bc9178d39004216e469f862503420c9c0d8806102a20e4466a402f8d32199c34b866907ba436c968805111f200b41dd8fc708ba028c140812d1a2e335c83986ef20ad009e00a800b0075000600a822f0016000c00286650cce348c6568d05258a000435990550816101468f8d211a4e23e409c85df19ee34a470a4001800a102c68f8667080a34841dc94d5009e000200ac66500060054013802f0bd23542017c6650bd2337a013c665004d00563328015004f17a465e40158cca000c02085e91aa2017c013400b800a199434b8669005e00542f091b90016340414580548017001434b86690396002a00ac005007e00bc00a8260807f008401786510d2e3e944af85f4805f000c00286650cce1a5c334802f007e010c0228cbd196e16fc2dd8249196632fc1488ca707fa189465882730342436c025831903625362022c04304de00fc0178003008a16fc2dd824924e6011c6a9829b07562122023c6650cd210146a4829b0c4a21241d181a0808b000c01f802f1aa201146ae85c701ed011611786510c9e182402385ca808700fc117802f0006011402185bf0b8e35446ae8047808e337c68040478c4a0a6c333840b1a7a0f74a6a842f134e333a021c003008a00fc01780f70b76092493980431a9210146a940438ca2199c34b80431a82100469b90d707ba1ad421786bf2462332c22585f2808719943348042808b00fc01780030cca19a465e8cb70b76092465f8ca70087189419382411589010600186650bd203da01fc041005e000c2df85c71aa200fc6ae4041800601042dd80f6808319443278665289100fe312803180120ec2017c003000a349c6918cad0b7e101469040279a02001433286970cd20a4402a4003804e000c0028665099a00bc2ef85e90b4608bc0188cb9007e32c41ff83a1196500fe6538cb9000a32b434c86670d2e0f74228842f04360a44650803f2462127425286c1035641fc0689257056e32a2018c6650006133401785e9000a177c1d0822f000a199c01880411a4a010c6a1402f997a34046ab802f008100ee0028258804f13340138003000a199c018803b197234946a1823f0087100469c83dd08a210bc1cd8ccc807700143338041195a32bc659829900ba0ffc65883dd088611442178cb5194211b401d80d704f23e5c0c88fd3197501060028667081a101c6998d2107ba114411f842f07363322018cca719f6101c67f4027800a009c00180310cca0e842f4403f8cce07d455b4031997a355c017c47b21e6014a013c027002a32f42c28d57080e014c7e08d46804f12a400180050cca1a5c013829101ce114425885df08f60ed2013d2ef085e3f4c00180050cca118c23d85df008a32f46938d011a5e356c01880d704f2015c14c81911f2d005633285de8017204c0fd400383be123400a80031962002c1f4847b004a19943338669043a0d942d087730e5a0e4c208400b8ca2193c33283b31a661c7c203810b1a71000e333866900a2461c0018cb3005e3f1c13783dd001210bc0054003807e01440138cb5076e11b40028cad230e000c34c86510c9e199433386970cd20f74968842f043611447e3828d194232f4124871f1952182400b82b5034208741b292e704ca106c3c48733085100fe33383dd0cd200bc7e3826f00a2461c00486510c9e19942178451088a101c6678ccd02161c7a017c05111b5009e33383bb08860f9200ac015000719a40fd87bf000a194432786650042002412a82670556005c53885e90006173422940158cca199c3348077000a0ebc0cb80f1002a008462b80270492072c15b822d26da11ec0684027800a0054328864f0cca097c012847b0e3d00960de92ee802b0f2c34c869708fe005400d94b3002d006e33286670cd201da00bc00504fd005600a81bd095d005633286670cd208741b283d703c500160138665000a0054126932c802b001401280491979001601380050cca19a400d8015233e005c6a38021005e0b7c26383ed08a62b02017c6650cd2019419f4017804e199431885de802b006c01280050cca) (ReplayFast.packedGroup 6 0x3c001c00306e625d2001c99f07022b92000c0010cca199c334807924d6000600181490001000e00b8d570032005c67480051a4a002c6ac80150002195433285e90026177c12780690006121c6878d390666006c01282e30c4a353200cc00b002e35640028d25053633a400086970c4618fc320822101da33fc00c822f049e343c93e806d20fe1c148378ccd090634e400d83a30d8e4322009c00b0025005600e8001002a439c011801f02aa33fa011c14f0001007e000801501da439c00c824f045e007c241815519d2355469c8cdb1a1e0ccc0c7801b0746417a00fc00102aa0054000866501da439c00c801f0bbe188c117800b000a35646928ce91aaa333414d847700b2063c36e40198002207c0388cf300321a5c00282910cca19a4010800904ce09541f88a1b14e20b3c14486a0803f000400a80ed001619443278655049e01a42ec85d507d211ec001919b004a00040338015091a105439587a90cca006c6848ce3202a0ccc0a34015802e005400580050d2e190432786990ca219543298d591a4a161c6aa8d4d1a8618940998fe310f1005600a801d9aae005e0aa8000802b0fa400580050d2e1904009c0010c9e19942f4824f004500360d980608017002c0d986690cca002c0de80210129002e33386650a3a19943338c7d0002002c03780050cca19a4009808f043a315c00640138002002c03786090cca19a4009807d001a00549bb400d800200141d780170a92053c0a4800d1aaa336c6748489011213e46a140158002002c03686650cce19a400d8265043a0d9469c92e707ba0f8ca6a81a1012e11446a1812d0992336c365808907da0daa009c0050002002c0378697199a00540098290802b001469280010cca19a400a8cff04f22a2418c814f19b5005600080139f92355a005c0090002001433286670d2e19a440f92b704ce0a44a4380a48007000433391e2800300ac009800b0006101c206840f0002009c2518d408027482c00540038016000400980030946482a001c00b0006000433383dd19620ffc659802d21fd004e0058001000a1a5c2738641196e100c2048cb3027232c2005c0030cca199c00a8cb9005e32cc0058cb107fa00cc65b400b802a000c33390db001632940d182268017199c1ee8015197200bc659805d000a32b40008697003e00dc01d803f08a2012c2258641196e0f8c005804100260a5c14a8ca9058a32aa009ccb508ca001465686510d2e004c10685f8802708bc00180010c46001434b826f132e0a2c00e818500250106333804b07c60004002869707ba11443208037045e1a6410d90db000619a47e382490122025c1408ca90a920bf46558caf225a328a01fc03b002a007c01b822f0cce0f7465c80050002199401f831d0a3900fe650866707ba10bc0028cad0002188c34c86970c5e11741dd92d1194e269c14a85ef195500ee00a8cbc806f19942f28cbc803f005400f8009006d007e2d1866707ba0014656800300021a5c33484510096112c2738641196e0f8c65a85d90916186c2dd800b08ca05cc6548ca7003e06142eb40378cce0f74217801500020014334803725a210dc0b940379942001465680010c46329c4d3829b0c2632fa017c0030002001434b845b0afa00ba00ac015005700dc01580010006128c34c84870ca63f8c1d340378002001434b802f89ce0484320402b872e000a00ac003002a009c2058401072e3502013c66707ba000c1cb802e802b009c00a80050802348400083b3081635043178d490536188c00480050802348401b802b0746006a00ac0150cce000c332802f006715f428e4027804e350c33386650a3a15fc001402780061014013857f0cce101401386650a39009e00180010d32194c6a6847d0946110c1d34015837e10349214003804e005400180010c4600140108009237600ec1d181bd0286005c0a5803f0066482c6ac8d25053600aa01fc6650cce31f466d403b8cca19a433383650002000c00a8027007600fc1ee814b028634e466a850513a100fe0008003000a199433386690946096c01f851d1a4900fe33386650cd2000c00084a304b6129c00a80270076002406d842f029606540a18d3919b60704228803324ba05bc0458ccc8077006c01b80212376002431183a30372005c0a5803b00560a4c14d90d529a2356201dc005081a3492015c0db05a5009e00a80030002009c0158d550076351433286670a3a100425183dd1a7500ee23d83f9005b3f8c376402b804e005400184071a8a498c2068d3a804f0054001802d004e00ac2038ce48057498c2068ce2804f00b400a800300021994333802719d200ac28e840109460f74671402d802a000c00080050d2e063c01384ef09f200840158d251a864104687832b212218fa015c6650cce147424686650cce19a425181bd03c626d41b24027804e1a6433286670cd2194c010833f00fe147429a913b02ad009e0de86650cd20cfa00ac6650cce19a465d8015194a009c65c84ef007631f2013c4cd000500560018cbb002a050c6514015829632e4010810d13a210ac276802b1f7232ca001c0150006000400286970c82139c0908027194a052c65c40279a06052c673840519c900560028001002a139c34b86410242009c01780030cca199c334802d197632e401f8cb2805b001427386970c8204842ec86650cce)) (q (ReplayFast.packedGroup 6 0xc503404980060ba2023c00325990116340800a8087000c61340158006005201cc003007101060018c2e807f000c612403b80062bf201bc00315f500d60018c2c8067000c61940318bb6002a017c003155d00ae0018b62805314640054027962651a435540258012008411140178012008400b40198d1e002a00bc0931419004e5c0834d02510046a1f8b1c801b000ca078038800700740038003001a085c1c0802a801b009c0d88003001a00441c089ce8023002c00680270362000c1948501096e00442ad85770ec61d0c7f992bd07a6276a008c00b00420044003822f0032000c19485010026324c5d08c9709a214cc3a0400d8022001c11781b100060e8c00680290246074a006c011000e08bc0d880030746074c0058019007a182c00b800f06521404012812304c6018c0068c44802f002c19480070362000c280801d079e0f4c0148c77188a005c01780b7001900a60058011000e0064194850100523244017811b17c900a600583290a020c4c01440258016000c1948501092e1e7c012402f83624d1c001402b8016009c00e801903620ca428089c513860c4c4de40258362001424b849f001600640d880030652140401289628053000c0d883a30022001c11781d2804f002c01082a10021003600682fe802306c400180090982002400e81b1000600a40178009036200440058741096e00bc01383290a021d2c7d5855b005500be0058027001200740db801900060ca42808a670026085c25b84d10e8214cc5324027801600240db84750016009c00480190362000c1948501003a00845068a1712760a1c2ad83ed1f664af2008c00b00060ca42808010804f00240108a0e8033002c94590070062002c94581b1000600740048019004e048c014c3811285009e0058009251606c400181b7105d0066005928b036200240f34013837a06c4001801d0746085c087821880233fcc95e83d31295003e33a86770079000e0058005003a06dc07f8013001e000c5898b2902462c92001c00b000a06dc07f80030026003c053928b003a0ca4280801100322c0c0128b0c801f003c0054019801600140db80ff0022004c945801d0652140400c8b1d03ba2d1200cc00b036e001407f8491001600140db80ff0022004c945801d065214042ad813d0aea009c58d40138012002c008801d00060ca4280800513ea27e44fb89ff1fe61d1c3b88013200e11bc50040138016007400289f7036e03fc09183b08023000c002801d017e37c2001c1b1000600149374007836e002a001c00b0006001c007d3570541001e005800722aa00142e24007801600140db80ff000e0f4c0068005001227e400585550652140492987410e9612e40028021001227bc043802c800f002c0018005000e06dc07f4007803a0014589811f0935000e0058005036e03fc00181230016001400e8b13092e0ca428082e48007002c00281b701fe0074194850116522c7425b83d3099e1d1c3a087711f56003c00385db076238945439155001a10fc00184f2800f002c00281b701fe007458e83d3001e0ca42808b29096e133c3a3877b0e561dc42f18b45045e19ec1f6858b1fae104420985a90b5a167c2ac855d093200d41528006801f002c00e8005163a2ca419485011e061a3c5a2866b0c690016014800f0012001400a8371144100160028019005200240078011146e03f4008c00500160c2400791df0d02146c01083990012004401482c700260f740ed8f4f1b86101c2078f4b220e3d32002c00f004200a4002401d8022002a00dc3290015006633b81048017002c007801c8017002c014800900320dc400d402d8a1e0e32001c4190a46000a015c087210d009e8078ff2804b3fcc27b8f948007109c00140238a86000a00ec01d0362002a00fc38b0d55002e00580d2803b002c0e1401b801628b200cc00b147d005e4e5810f18b1002e010800a802b005c60b8009146600a457a802116be005401e8187182500560048a332516005200bc02116be0024519802915ea0c0400a9007269e3a940958c13007a19ac28080390b160f4c326837f12d62aa43028381103a26b200ac4a1067d000600091ac802700040e4400d8a82000a005c00b001a023a005c00b0d120d240148368801706c4265800b06a20c52005c00f001606f42658b4115aa19cc0b2868b0f561d9c54d83e08017003c265800b15060dd4574400b81b2003c265885702ca203c59f90230f461eac3a18767001603fc40786050d1206e40d4857b0332123435e400b8002181443380030996130c3308b0b0b922c62002c009140d000e00280150026000c00581b31836125c610849128322fe2005c0150026307400b8c21002600540058005002a004c369812b1836303c16d8038802f00540098c1d181e005c60f8019000a005400985db02ba463401c82db1835006600980150015005e00a801302c6303a00ac1b10005004e004801306e2288a009c01300520dc45724013869a000c0d9802100262dec21e8b93027e2e1a009c02100122844002843d00064e940d9815d02562e1c1e58b93172e06340664005800a0084009801509962e5200ac0150052008426592ac802b0024041800f13f5004e0048021000a0a740149422800b000c00281b10539002e0048a34800b00a40048a62800700140048003005228d41be8946800b) (q (ReplayFast.packedGroup 4 0xf4c01e4003800e00040068009001e0014001800b06f203fa005c003003614042ad800b06260fb47eb891107a61d4c5d387bd2739002e00d85010016326c5d28497003d002e00d8501000a0f4c8bf849725520132001c01b0a02000c0058033006a0f4c8bf400b8ab60c4c1f686370081000e02185c1007d000600680090036003c00380030a02000400a80110016010c01f802b0b160f4c18081ea8017156c00583d3006a0fb448887530f7a0124843400b8ab645fc7eb848d06fe0fb4005802e8023006c280800501fe00ec01b855b07da18da000c003001a00240078007045e001400883d306f203fc00982f7071600b4023837d0002008c4b9401380361404002855b22fe3f5c246837b07da002c5424011800a254400680090036003c0038501000a0d3407f8b3f164a0fb42ad939d1fda2442006c007003a000c10b800d002204d401c4011807200141c58017004e12340059382801b00740038039042e002400d8005000608bc280800d00260c4c0084017869a00e2004c045000600c400c4003800e001400d80250052005c00180090096458a00bc0170071004e0098038806700cc24b8042809b03fc24b8b44807b005401e804d01c6013e00a8b8b069a2c92026c015171e0d345944025804a0052005c4550015000e00183c88097) (ReplayFast.packedGroup 0 0x84004800d0002000c002804f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31723 : (runProg 6 (evenMask 217) (s31723,get4 s31723 0) p31723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31723 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4154 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u114 114),Z5083,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1822 36),(R Z5608 u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6894,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4360,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5201,Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R (R Z5805 u107 107) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R Z7225 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4603 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5350,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z6394 u52 52),Z2242,Z2242⟩,⟨Z3545,Z7601,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z693 80),(R Z4952 u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5468,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u80 Z2489 80),Z6759,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3818,(R Z7830 u52 52),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4192,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R Z5106 u93 93) u107 107),Z958,Z958⟩,⟨(R u117 Z1900 117),Z5629,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2876 u127 127),Z6929,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z298,(R Z4394 u93 93),Z298,Z298⟩,⟨(R u7 Z1145 7),(R Z5228 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5954,Z2064,Z2064⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7273,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4675 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5382 u107 107),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2310,Z6506,Z2310,Z2310⟩,⟨Z3645,(R Z7625 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),(R Z4972 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5491,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6804 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4263,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z984 28),Z5138,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5715,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2928 u128 128),Z7005,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4442,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R Z5298 u114 114),Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z6030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7373,Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),Z4910,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1385,(R Z5405 u114 114),Z1385,Z1385⟩,⟨(R u126 Z2382 126),Z6634,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3707,(R Z7725 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R u80 Z808 80),(R Z5015 u114 114),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1698 65),(R Z5519 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6838,Z2652,Z2652⟩,Z4050⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4306,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1022 u92 92),Z5169,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1976,(R Z5768 u114 114),Z1976,Z1976⟩,⟨(R u121 Z2963 121),Z7140,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4546,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1220,(R Z5330 u93 93),Z1220,Z1220⟩,⟨Z2185,Z6198,Z2185,Z2185⟩,⟨Z3430,Z7543,Z3430,Z3430⟩⟩,⟨⟨Z626,(R Z4931 u114 114),Z626,Z626⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5435,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u63 Z2418 63),Z6718,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3758,(R Z7794 u52 52),Z3758,Z3758⟩⟩,⟨⟨Z875,Z5054,Z875,Z875⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5557 u93 93) u107 107),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2714 u114 114),Z6868,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4166 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,Z5089,Z935,Z935⟩,⟨(R u36 Z1829 36),Z5612,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2825,Z6898,Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4370 u93 93),Z268,Z268⟩,⟨(R Z1123 u94 94),Z5206,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5817 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R Z7246 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4623,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5366,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2247 36),Z6418,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3579,Z7605,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R Z4957 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1557 63),(R Z5474 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,Z6763,Z2507,Z2507⟩,⟨Z3826,Z7843,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R Z5110 u93 93),Z967,Z967⟩,⟨(R u117 Z1909 117),Z5635,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6968,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4411 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R Z5238 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u100 100),Z5978,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3319,Z7278,Z3319,Z3319⟩⟩,⟨⟨Z484,Z4698,Z484,Z484⟩,⟨(R u28 Z1342 28),(R Z5387 u107 107),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6530,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3654,Z7639,Z3654,Z3654⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4977 u93 93),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u28 Z1611 28),(R Z5497 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2634 u52 52),Z6811,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4278 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,Z5150,Z1000,Z1000⟩,⟨Z1956,Z5736,Z1956,Z1956⟩,⟨(R u57 Z2940 57),Z7016,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4450,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1201,Z5314,Z1201,Z1201⟩,⟨Z2138,Z6074,Z2138,Z2138⟩,⟨Z3385,(R Z7393 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4914,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1391 u92 92),Z5415,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2390 126),Z6650,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3713,(R Z7730 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z823 1),(R Z5022 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z5539 u93 93),Z1706,Z1706⟩,⟨Z2659,Z6852,Z2659,Z2659⟩,Z4062⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4316 u93 93),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u117 Z1053 117),Z5175,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1986 7),(R Z5776 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7165 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4566 u114 114),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1224,(R (R Z5334 u93 93) u114 114),Z1224,Z1224⟩,⟨Z2191,Z6218,Z2191,Z2191⟩,⟨Z3488,(R Z7564 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R Z649 u93 93),Z4937,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u30 Z1448 30),Z5440,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R Z2449 u107 107),Z6726,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3763,Z7808,Z3763,Z3763⟩⟩,⟨⟨Z885,(R Z5064 u107 107),Z885,Z885⟩,⟨Z1765,(R (R Z5566 u93 93) u114 114),Z1765,Z1765⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6876 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4177,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,Z5094,Z942,Z942⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5618 u107 107),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2848 u53 53),Z6908,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z289,(R Z4380 u93 93),Z289,Z289⟩,⟨(R Z1128 u94 94),(R Z5213 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2041 36),(R Z5838 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7261,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4650 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨Z2254,(R Z6442 u52 52),Z2254,Z2254⟩,⟨Z3585,(R Z7610 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u7 Z725 7),Z4961,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R Z5479 u107 107),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6775,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3830,(R Z7849 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4235,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z5117,Z971,Z971⟩,⟨Z1925,(R Z5641 u114 114),Z1925,Z1925⟩,⟨Z2911,Z6975,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z316 7),(R Z4416 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5244,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),Z5998,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3339,(R Z7288 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z514 u12 12),Z4704,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1347 28),Z5392,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2339,Z6598,Z2339,Z2339⟩,⟨Z3668,(R Z7683 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4985 u114 114),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1659,(R Z5510 u93 93),Z1659,Z1659⟩,⟨Z2639,(R Z6816 u52 52),Z2639,Z2639⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4287,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,Z5155,Z1008,Z1008⟩,⟨Z1963,Z5744,Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z7024,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4462,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1206,Z5319,Z1206,Z1206⟩,⟨(R (R Z2159 u46 46) u58 58),Z6098,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3413,(R Z7499 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4921,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u28 Z1398 28),(R (R Z5422 u93 93) u107 107),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2396,(R Z6682 u52 52),Z2396,Z2396⟩,⟨Z3721,(R Z7774 u52 52),Z3721,Z3721⟩⟩,⟨⟨(R u65 Z847 65),(R Z5027 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1724 36),(R (R Z5545 u93 93) u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2663,Z6859,Z2663,Z2663⟩,Z4070⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4330,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1077,(R Z5181 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z5791 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z7210,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4582,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1228,Z5341,Z1228,Z1228⟩,⟨Z2198,Z6278,Z2198,Z2198⟩,⟨Z3500,Z7581,Z3500,Z3500⟩⟩,⟨⟨Z657,Z4942,Z657,Z657⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5458 u114 114),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6741,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3780,(R Z7813 u52 52),Z3780,Z3780⟩⟩,⟨⟨Z901,(R Z5074 u93 93),Z901,Z901⟩,⟨Z1803,(R Z5579 u93 93),Z1803,Z1803⟩,⟨(R u117 Z2764 117),Z6884,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4182,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,Z5099,Z948,Z948⟩,⟨Z1871,(R Z5623 u107 107),Z1871,Z1871⟩,⟨Z2857,Z6916,Z2857,Z2857⟩⟩,⟨⟨Z294,(R (R Z4386 u93 93) u107 107),Z294,Z294⟩,⟨(R u7 Z1137 7),Z5220,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2048 36),Z5850,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 Z3205 126),Z7265,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4662,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1302 28),(R Z5376 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2284 76),Z6474,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3611,(R Z7616 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4968 u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5485,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6799,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4258 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5121 u114 114),Z976,Z976⟩,⟨(R Z1946 u46 46),(R Z5708 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2920,Z6981,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z320 71),(R Z4434 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5279 u107 107) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6014,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z7349,Z3355,Z3355⟩⟩,⟨⟨Z519,Z4905,Z519,Z519⟩,⟨Z1367,Z5398,Z1367,Z1367⟩,⟨(R Z2346 u125 125),Z6614,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3674,Z7714,Z3674,Z3674⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5005,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u65 Z1689 65),(R Z5514 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z6834,Z2645,Z2645⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4294,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5160 u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1972,(R (R Z5755 u107 107) u114 114),Z1972,Z1972⟩,⟨(R u121 Z2956 121),(R Z7032 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4518 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,Z5324,Z1212,Z1212⟩,⟨Z2173,Z6150,Z2173,Z2173⟩,⟨Z3424,Z7535,Z3424,Z3424⟩⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨(R u28 Z1405 28),(R Z5429 u93 93),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2406,Z6698,Z2406,Z2406⟩,⟨Z3737,Z7787,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),Z5040,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R (R Z5552 u93 93) u107 107),Z1743,Z1743⟩,⟨Z2699,Z6864,Z2699,Z2699⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4346 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5195,Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z5797 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7220,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4594 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,Z5345,Z1232,Z1232⟩,⟨Z2207,Z6370,Z2207,Z2207⟩,⟨Z3506,(R Z7586 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z680 80),(R Z4946 u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5464 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6753,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3787,Z7824,Z3787,Z3787⟩⟩,⟨⟨Z911,(R Z5079 u107 107),Z911,Z911⟩,⟨(R (R Z1816 u100 100) u107 107),Z5600,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6889,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4156 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z916 u114 114),Z5085,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1823 36),Z5609,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2812 126),Z6895,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4362,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5202 u114 114),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z5808 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z7226,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4610 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5363,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6398,Z2243,Z2243⟩,⟨Z3546,Z7602,Z3546,Z3546⟩⟩,⟨⟨(R Z703 u94 94),Z4953,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5470,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2491,Z6760,Z2491,Z2491⟩,⟨Z3823,Z7834,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4199 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R Z5107 u93 93),Z961,Z961⟩,⟨Z1902,Z5630,Z1902,Z1902⟩,⟨Z2878,Z6931,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z304 7),(R Z4396 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z5229 u93 93) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z5958,Z2070,Z2070⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7274,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4682 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1339 u94 94),(R Z5383 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6514,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3647,Z7627,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4973 u93 93) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨Z2613,Z6807,Z2613,Z2613⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4264,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z987 28),(R Z5142 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1951,(R Z5718 u107 107),Z1951,Z1951⟩,⟨(R Z2929 u128 128),Z7006,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4443,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,(R Z5301 u114 114),Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,Z7379,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4911,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1388 u92 92),(R Z5406 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2384 126),Z6638,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3708,Z7727,Z3708,Z3708⟩⟩,⟨⟨Z811,Z5016,Z811,Z811⟩,⟨(R u65 Z1700 65),(R (R Z5533 u93 93) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6848,Z2655,Z2655⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4307,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5170,Z1044,Z1044⟩,⟨Z1977,Z5769,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),Z7145,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4554 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1221,(R (R Z5331 u93 93) u107 107),Z1221,Z1221⟩,⟨Z2186,Z6202,Z2186,Z2186⟩,⟨Z3443,Z7547,Z3443,Z3443⟩⟩,⟨⟨Z632,Z4932,Z632,Z632⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5436,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u63 Z2420 63),Z6720,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3759,Z7798,Z3759,Z3759⟩⟩,⟨⟨Z877,Z5057,Z877,Z877⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5560 u93 93) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6869,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4168 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,Z5091,Z938,Z938⟩,⟨(R u36 Z1831 36),Z5614,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2830 63),(R Z6899 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z269,(R Z4371 u93 93),Z269,Z269⟩,⟨(R Z1124 u94 94),(R Z5208 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),Z5818,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7257,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4631,Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z5367 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6422,Z2248,Z2248⟩,⟨Z3581,Z7607,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z720 7),Z4958,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1560 63),(R (R Z5475 u107 107) u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),Z6766,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3827,(R Z7844 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4218 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z968,(R Z5112 u93 93),Z968,Z968⟩,⟨(R u117 Z1914 117),Z5636,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6969 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4412 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z5240,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),Z5982,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3322,Z7283,Z3322,Z3322⟩⟩,⟨⟨Z485,Z4699,Z485,Z485⟩,⟨(R u28 Z1343 28),(R Z5388 u107 107),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2321 u61 61),Z6574,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3656,Z7656,Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4981,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u30 (R u28 Z1617 28) 30),Z5500,(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨(R Z2635 u52 52),Z6813,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4282,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,(R Z5151 u114 114),Z1002,Z1002⟩,⟨Z1957,(R Z5738 u114 114),Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z7019,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4451,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,Z5316,Z1203,Z1203⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨Z3386,Z7490,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4915 u114 114),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1392 u92 92),(R Z5418 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2391 126),Z6654,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3716,Z7769,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5023 u107 107) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5540 u93 93),Z1712,Z1712⟩,⟨Z2660,(R Z6854 u52 52),Z2660,Z2660⟩,Z4064⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4318,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u117 Z1056 117),Z5176,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),(R Z5777 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z7168 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4570,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1225,(R Z5335 u93 93),Z1225,Z1225⟩,⟨Z2193,(R Z6226 u52 52),Z2193,Z2193⟩,⟨Z3489,(R Z7576 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R Z650 u93 93),(R Z4938 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u30 Z1449 30),Z5441,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6727,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3775,Z7809,Z3775,Z3775⟩⟩,⟨⟨Z891,Z5066,Z891,Z891⟩,⟨(R u36 Z1767 36),(R Z5567 u93 93),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u117 Z2757 117),Z6878,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4178,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z5095,Z943,Z943⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R Z5619 u107 107) u114 114),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u117 Z2852 117),Z6909,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z290,(R Z4382 u93 93),Z290,Z290⟩,⟨Z1129,(R Z5216 u114 114),Z1129,Z1129⟩,⟨(R u36 Z2042 36),(R Z5840 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3121 u92 92),Z7262,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4651 u114 114),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u28 Z1290 28),(R Z5373 u107 107),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2256 36),Z6446,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3586,Z7613,Z3586,Z3586⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4963,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1584,Z5481,Z1584,Z1584⟩,⟨(R u121 Z2547 121),Z6793,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3831,(R Z7851 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4246,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z972 28),(R Z5118 u107 107),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,Z5644,Z1928,Z1928⟩,⟨Z2914,Z6976,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),Z4427,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5245,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u100 100),Z6002,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3351,(R Z7330 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z515 u12 12),Z4722,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1349 28),Z5394,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2342 u125 125),Z6602,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3670,Z7701,Z3670,Z3670⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4986,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5511 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,Z6824,Z2642,Z2642⟩,Z3880⟩⟩,⟨⟨⟨Z87,(R Z4290 u114 114),Z87,Z87⟩,⟨Z1009,(R Z5157 u107 107),Z1009,Z1009⟩,⟨Z1965,Z5750,Z1965,Z1965⟩,⟨(R u121 Z2952 121),Z7026,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,Z4463,Z334,Z334⟩,⟨Z1207,Z5320,Z1207,Z1207⟩,⟨(R Z2160 u58 58),Z6114,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3415,Z7518,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z587 76),Z4922,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1399 28),(R Z5424 u93 93),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2401,Z6686,Z2401,Z2401⟩,⟨Z3722,Z7777,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),(R Z5036 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1726 36),(R Z5546 u93 93),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2664,Z6860,Z2664,Z2664⟩,Z4071⟩⟩,⟨⟨⟨Z194,(R Z4334 u107 107),Z194,Z194⟩,⟨Z1079,Z5184,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5793 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z7213 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4583,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1229,Z5342,Z1229,Z1229⟩,⟨Z2200,(R Z6286 u52 52),Z2200,Z2200⟩,⟨Z3501,Z7583,Z3501,Z3501⟩⟩,⟨⟨(R u30 Z658 30),(R Z4943 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5459,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2454,Z6743,Z2454,Z2454⟩,⟨Z3782,Z7814,Z3782,Z3782⟩⟩,⟨⟨Z902,Z5075,Z902,Z902⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5584 u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6885,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4134 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4183,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z5100,Z950,Z950⟩,⟨(R Z1894 u53 53),Z5625,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2858,Z6920,Z2858,Z2858⟩⟩,⟨⟨Z295,(R (R Z4387 u93 93) u107 107),Z295,Z295⟩,⟨(R u7 Z1139 7),(R Z5222 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R Z5854 u114 114),Z2054,Z2054⟩,⟨(R u126 Z3207 126),Z7267,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z472,Z4666,Z472,Z472⟩,⟨(R u30 Z1305 30),Z5377,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2287 76),Z6478,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3613,Z7617,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z4969 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5486,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6801,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4259 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z978 28),Z5122,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1947 u54 54),Z5710,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2923,Z6987,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z321 71),(R Z4435 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5283 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z6018,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,Z7365,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z520 76),Z4906,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1378,Z5400,Z1378,Z1378⟩,⟨(R Z2347 u125 125),Z6618,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3675,(R Z7721 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5007,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5515 u93 93) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6835,Z2646,Z2646⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4295,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5162 u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1973,(R Z5758 u107 107),Z1973,Z1973⟩,⟨(R u121 Z2957 121),Z7035,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4530 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1213,Z5325,Z1213,Z1213⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨Z3425,(R Z7537 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z609,Z4927,Z609,Z609⟩,⟨(R u28 Z1407 28),Z5432,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u63 Z2407 63),(R Z6702 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3738,Z7788,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z856 65),(R Z5044 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,(R (R (R Z5553 u93 93) u107 107) u114 114),Z1756,Z1756⟩,⟨Z2701,Z6865,Z2701,Z2701⟩,Z4093⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4347 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5197,Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z5799 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),Z7222,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4595 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1233,(R Z5346 u114 114),Z1233,Z1233⟩,⟨Z2210,Z6374,Z2210,Z2210⟩,⟨Z3517,Z7597,Z3517,Z3517⟩⟩,⟨⟨Z683,Z4947,Z683,Z683⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5465,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6755,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3789,(R Z7825 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R Z912 u114 114),Z5080,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1817 u107 107),(R Z5602 u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6890,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4158,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5086,Z917,Z917⟩,⟨(R u36 Z1825 36),Z5610,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2813 126),Z6896,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z247,Z4363,Z247,Z247⟩,⟨Z1115,Z5203,Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R Z5809 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z7239,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4614 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5364 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2244 36),Z6406,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3547,(R Z7603 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z705,Z4955,Z705,Z705⟩,⟨Z1553,Z5471,Z1553,Z1553⟩,⟨(R u80 Z2498 80),Z6761,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3824,(R Z7835 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4200 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z964,(R Z5108 u93 93),Z964,Z964⟩,⟨(R u117 Z1903 117),(R Z5632 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2888,Z6963,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4400 u93 93) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5233 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z5962,Z2071,Z2071⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7275,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4686 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5384 u107 107) u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6518,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3651,(R Z7628 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),(R Z4974 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u30 (R u28 Z1607 28) 30),(R Z5494 u114 114),(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2625,Z6809,Z2625,Z2625⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4271,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,Z5146,Z997,Z997⟩,⟨Z1952,(R (R Z5719 u107 107) u114 114),Z1952,Z1952⟩,⟨(R Z2930 u128 128),Z7011,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4446 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z6050,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z7388,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z574 76),(R Z4912 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1389 u92 92),Z5409,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2386 126),Z6642,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3710,(R Z7728 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z814 1),Z5018,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5534 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z6849,Z2657,Z2657⟩,Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4308,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5172 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),Z5771,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7147,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4555 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5332 u93 93),Z1222,Z1222⟩,⟨Z2187,Z6206,Z2187,Z2187⟩,⟨Z3445,(R Z7559 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z646 u93 93),Z4934,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5437 u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2429,Z6723,Z2429,Z2429⟩,⟨Z3760,Z7799,Z3760,Z3760⟩⟩,⟨⟨Z879,Z5058,Z879,Z879⟩,⟨(R Z1763 u114 114),(R Z5561 u93 93),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6874,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4170,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,Z5092,Z940,Z940⟩,⟨(R u36 Z1833 36),Z5615,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2833 63),Z6900,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z270,(R Z4378 u93 93),Z270,Z270⟩,⟨(R Z1126 u94 94),Z5209,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2030,Z5820,Z2030,Z2030⟩,⟨Z3105,Z7258,Z3105,Z3105⟩⟩,⟨⟨Z440,Z4642,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5368,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2250 36),Z6430,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3582,Z7608,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z722 7),Z4959,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1563 63),(R Z5476 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2515 57),Z6767,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3828,(R Z7846 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4226,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R Z5113 u93 93),Z969,Z969⟩,⟨Z1919,(R Z5638 u114 114),Z1919,Z1919⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6973,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4414 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5241 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u100 100),Z5986,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3326,Z7284,Z3326,Z3326⟩⟩,⟨⟨Z491,Z4702,Z491,Z491⟩,⟨(R u28 Z1344 28),Z5390,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2330,Z6586,Z2330,Z2330⟩,⟨Z3658,Z7679,Z3658,Z3658⟩⟩,⟨⟨(R u80 Z794 80),(R Z4982 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1640 80),Z5501,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2637 u52 52),Z6814,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4283,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z5152,Z1003,Z1003⟩,⟨Z1961,(R Z5740 u114 114),Z1961,Z1961⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7021,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4458,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1204,Z5317,Z1204,Z1204⟩,⟨Z2151,Z6086,Z2151,Z2151⟩,⟨Z3388,Z7493,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z581 76),Z4918,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1395 28),(R Z5420 u93 93),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2393 126),Z6674,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3718,Z7771,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z843 65),(R Z5024 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1715 36),(R (R Z5542 u93 93) u107 107),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2661,Z6856,Z2661,Z2661⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4319,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1070 u93 93),(R Z5178 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z5786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7181,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4571,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1226,(R Z5337 u93 93),Z1226,Z1226⟩,⟨Z2194,Z6262,Z2194,Z2194⟩,⟨Z3493,Z7579,Z3493,Z3493⟩⟩,⟨⟨(R Z651 u93 93),Z4939,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1461,Z5454,Z1461,Z1461⟩,⟨(R Z2451 u127 127),Z6735,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3776,(R Z7810 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z892,Z5071,Z892,Z892⟩,⟨(R u36 Z1773 36),(R Z5570 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u117 Z2758 117),(R Z6879 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4179,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z945,(R Z5096 u114 114),Z945,Z945⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5620 u107 107),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u117 Z2854 117),Z6910,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z292,(R Z4383 u93 93),Z292,Z292⟩,⟨(R u7 Z1132 7),Z5217,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,(R Z5841 u114 114),Z2044,Z2044⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7263 u52 52),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z4654,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u30 (R u28 Z1299 28) 30),Z5374,(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u36 Z2259 36),Z6462,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3589,Z7614,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4964,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1585,(R Z5482 u114 114),Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z6795,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4254,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,Z5119,Z973,Z973⟩,⟨Z1937,Z5645,Z1937,Z1937⟩,⟨Z2916,Z6977,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z318 71),Z4430,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5270,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨Z3352,Z7338,Z3352,Z3352⟩⟩,⟨⟨(R Z517 u12 12),Z4724,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1351 28),Z5395,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2344 u125 125),Z6606,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3671,(R Z7703 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R u80 Z798 80),Z4988,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1666 1),(R (R Z5512 u93 93) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,Z6831,Z2643,Z2643⟩,Z3881⟩⟩,⟨⟨⟨Z88,(R Z4291 u114 114),Z88,Z88⟩,⟨Z1012,(R Z5158 u107 107),Z1012,Z1012⟩,⟨Z1968,(R Z5753 u107 107),Z1968,Z1968⟩,⟨(R u121 Z2953 121),(R Z7029 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4464,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1209,(R Z5321 u114 114),Z1209,Z1209⟩,⟨(R (R Z2161 u46 46) u58 58),Z6138,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3417,Z7519,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4923 u93 93),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u28 Z1401 28),(R (R Z5425 u93 93) u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2402,Z6690,Z2402,Z2402⟩,⟨Z3733,Z7778,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),Z5037,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1728 36),(R Z5548 u93 93),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2665,(R Z6861 u52 52),Z2665,Z2665⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4338,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5185,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5794 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7216,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z387,(R Z4590 u107 107),Z387,Z387⟩,⟨Z1230,(R Z5343 u107 107),Z1230,Z1230⟩,⟨Z2202,Z6350,Z2202,Z2202⟩,⟨Z3503,Z7584,Z3503,Z3503⟩⟩,⟨⟨(R u30 Z669 30),Z4944,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5461,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6751,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3784,Z7818,Z3784,Z3784⟩⟩,⟨⟨Z904,Z5077,Z904,Z904⟩,⟨(R Z1814 u100 100),Z5598,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6887,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z4136 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4184,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z5102 u93 93),Z952,Z952⟩,⟨(R Z1895 u53 53),(R Z5626 u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2863 117),Z6923,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z296,(R (R Z4388 u93 93) u107 107),Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5225 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5855 u114 114),Z2058,Z2058⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7268,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),Z4667,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1322,Z5379,Z1322,Z1322⟩,⟨(R (R Z2289 u100 100) u107 107),Z6490,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3642,Z7623,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4970 u93 93) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5488 u114 114),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6802,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4260 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z981 28),Z5124,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5712,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2925 u128 128),Z7002,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4438,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5292 u114 114),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z6022 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z7366,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z522 76),(R Z4907 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1381,Z5401,Z1381,Z1381⟩,⟨(R u126 Z2377 126),(R Z6622 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3677,Z7723,Z3677,Z3677⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5012 u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5516 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z6836,Z2647,Z2647⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4302,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5163 u107 107),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1974,(R Z5759 u107 107),Z1974,Z1974⟩,⟨(R u121 Z2961 121),Z7046,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4535,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1215,(R Z5327 u93 93),Z1215,Z1215⟩,⟨Z2180,Z6178,Z2180,Z2180⟩,⟨Z3427,Z7539,Z3427,Z3427⟩⟩,⟨⟨Z615,(R Z4928 u107 107),Z615,Z615⟩,⟨(R u28 Z1409 28),Z5433,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2408,(R Z6710 u52 52),Z2408,Z2408⟩,⟨Z3739,(R Z7789 u52 52),Z3739,Z3739⟩⟩,⟨⟨Z859,(R Z5045 u114 114),Z859,Z859⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5554 u93 93) u107 107),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2710,Z6866,Z2710,Z2710⟩,Z4094⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4350,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5198,Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R Z5800 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z7223,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4598 u107 107) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1234,Z5347,Z1234,Z1234⟩,⟨Z2212,Z6382,Z2212,Z2212⟩,⟨Z3519,Z7598,Z3519,Z3519⟩⟩,⟨⟨Z687,Z4949,Z687,Z687⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5466,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2485,Z6756,Z2485,Z2485⟩,⟨Z3791,Z7827,Z3791,Z3791⟩⟩,⟨⟨(R Z913 u114 114),Z5081,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1819 36),Z5603,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6892,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4162,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5088 u93 93),Z926,Z926⟩,⟨(R u36 Z1827 36),(R Z5611 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2818 126),Z6897,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,Z4364,Z267,Z267⟩,⟨Z1121,Z5205,Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R Z5814 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7241,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4615 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z5365,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z6414,Z2245,Z2245⟩,⟨Z3550,Z7604,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),Z4956,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R Z5473 u107 107),Z1554,Z1554⟩,⟨(R Z2501 u128 128),(R Z6762 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3825,(R Z7842 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,(R (R Z5109 u93 93) u114 114),Z966,Z966⟩,⟨(R u117 Z1905 117),Z5633,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6965,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4403 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z5237,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,Z5974,Z2072,Z2072⟩,⟨Z3318,(R Z7276 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z483,(R Z4688 u114 114),Z483,Z483⟩,⟨Z1341,(R Z5385 u107 107),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6526 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3653,(R Z7630 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4976 u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u30 Z1608 30),(R Z5496 u114 114),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2632,Z6810,Z2632,Z2632⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4274,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R Z5148 u107 107),Z999,Z999⟩,⟨Z1954,(R Z5732 u114 114),Z1954,Z1954⟩,⟨(R u57 Z2939 57),Z7013,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4448 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1200,(R Z5313 u93 93),Z1200,Z1200⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨Z3384,Z7392,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z576 76),Z4913,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1390 u92 92),Z5410,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2388 126),(R Z6646 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3712,Z7729,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z817 1),(R Z5021 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5537 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6851,Z2658,Z2658⟩,Z4059⟩⟩,⟨⟨⟨Z141,(R Z4314 u93 93),Z141,Z141⟩,⟨(R Z1049 u53 53),Z5173,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),Z5772,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7164,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4562,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,(R Z5333 u93 93),Z1223,Z1223⟩,⟨Z2188,Z6214,Z2188,Z2188⟩,⟨Z3447,(R Z7562 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z647,Z4935,Z647,Z647⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5438,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6724,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3762,(R Z7801 u52 52),Z3762,Z3762⟩⟩,⟨⟨Z882,Z5060,Z882,Z882⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5564 u93 93),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2717 u100 100),Z6875,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4172,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,(R Z5093 u107 107),Z941,Z941⟩,⟨(R u36 Z1836 36),(R Z5617 u107 107),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2834 63),Z6905,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z271,(R Z4379 u93 93),Z271,Z271⟩,⟨(R Z1127 u94 94),Z5212,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2035 36),Z5821,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7260,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z459,Z4643,Z459,Z459⟩,⟨(R u121 Z1277 121),Z5370,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2253 36),Z6434,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3583,Z7609,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z723 7),(R Z4960 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1566 63),(R Z5478 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2516 57),Z6774,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3829,Z7847,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4234,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,Z5116,Z970,Z970⟩,⟨Z1924,(R Z5640 u114 114),Z1924,Z1924⟩,⟨Z2910,Z6974,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z315 7),(R Z4415 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5242,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2080,Z5994,Z2080,Z2080⟩,⟨Z3335,Z7287,Z3335,Z3335⟩⟩,⟨⟨Z493,Z4703,Z493,Z493⟩,⟨(R u28 Z1346 28),(R Z5391 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2336,(R Z6594 u52 52),Z2336,Z2336⟩,⟨Z3663,Z7682,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4984,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5506,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2638 u52 52),Z6815,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4286,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,Z5154,Z1006,Z1006⟩,⟨Z1962,(R Z5741 u114 114),Z1962,Z1962⟩,⟨(R u121 Z2949 121),Z7022,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4459,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,(R Z5318 u107 107),Z1205,Z1205⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6094 u52 52),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3390,Z7496,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4919,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u28 Z1396 28),(R Z5421 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2394 126),Z6678,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3719,Z7772,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z845 65),(R Z5026 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1723 36),(R Z5544 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2662,Z6858,Z2662,Z2662⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4320,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1076,(R Z5180 u114 114),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R Z5790 u107 107) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7207,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4578,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1227,(R Z5338 u93 93),Z1227,Z1227⟩,⟨Z2196,Z6266,Z2196,Z2196⟩,⟨Z3498,Z7580,Z3498,Z3498⟩⟩,⟨⟨Z652,Z4941,Z652,Z652⟩,⟨(R Z1473 u61 61),(R Z5455 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6740,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3778,Z7812,Z3778,Z3778⟩⟩,⟨⟨Z895,Z5073,Z895,Z895⟩,⟨Z1791,(R (R Z5575 u93 93) u114 114),Z1791,Z1791⟩,⟨(R u117 Z2761 117),(R Z6881 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4180,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,Z5097,Z947,Z947⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5622 u107 107),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u117 Z2855 117),Z6911,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z293,(R Z4384 u93 93),Z293,Z293⟩,⟨(R u7 Z1135 7),Z5219,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2047 36),Z5844,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z3204 126),Z7264,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4655,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5375,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u76 Z2281 76),Z6466,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3609,Z7615,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4966 u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1600 u93 93),Z5483,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6798,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4255,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z975 28),Z5120,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5650,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2917,Z6979,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z319 71),Z4431,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z6010,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z7348,Z3353,Z3353⟩⟩,⟨⟨(R Z518 u12 12),Z4904,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z5397 u114 114),Z1358,Z1358⟩,⟨(R Z2345 u125 125),Z6610,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3672,Z7708,Z3672,Z3672⟩⟩,⟨⟨(R u80 Z800 80),Z4989,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1672 1),(R Z5513 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z6832,Z2644,Z2644⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4292 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1015,(R (R Z5159 u107 107) u114 114),Z1015,Z1015⟩,⟨Z1971,(R Z5754 u107 107),Z1971,Z1971⟩,⟨(R u121 Z2955 121),Z7031,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4514,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z5322,Z1210,Z1210⟩,⟨(R (R Z2162 u46 46) u58 58),Z6142,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3422,(R Z7520 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4924,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1403 28),(R Z5426 u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u63 Z2404 63),(R Z6694 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3735,(R Z7780 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),Z5039,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R (R Z5551 u93 93) u107 107),Z1729,Z1729⟩,⟨Z2697,Z6863,Z2697,Z2697⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4342,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5194 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1997 7),(R (R Z5796 u107 107) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7218,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4591 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1231,Z5344,Z1231,Z1231⟩,⟨Z2204,Z6358,Z2204,Z2204⟩,⟨Z3505,Z7585,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z679 80),Z4945,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5462,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6752,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3786,Z7823,Z3786,Z3786⟩⟩,⟨⟨Z907,Z5078,Z907,Z907⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5599 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6888,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4191,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,(R Z5104 u93 93),Z956,Z956⟩,⟨(R Z1897 u53 53),Z5627,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2864 117),Z6926,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z297,(R Z4391 u93 93),Z297,Z297⟩,⟨(R u7 Z1143 7),(R (R Z5226 u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,(R Z5860 u114 114),Z2059,Z2059⟩,⟨(R u63 Z3231 63),Z7269,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4674 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5380,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3644,Z7624,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R Z4971 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),Z5489,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6803,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4262,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z5125,Z982,Z982⟩,⟨(R (R Z1949 u46 46) u54 54),Z5714,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2926 u128 128),Z7003,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4439,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1189,Z5296,Z1189,Z1189⟩,⟨(R u121 Z2117 121),Z6026,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7372,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z525 76),Z4908,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1384,(R Z5403 u114 114),Z1384,Z1384⟩,⟨(R u126 Z2380 126),Z6626,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3696,Z7724,Z3696,Z3696⟩⟩,⟨⟨(R u80 Z804 80),Z5014,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1695 65),(R Z5518 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,(R Z6837 u52 52),Z2649,Z2649⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4303,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5166 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1975,Z5761,Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z7105 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4543,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1219,(R Z5329 u93 93),Z1219,Z1219⟩,⟨Z2183,Z6182,Z2183,Z2183⟩,⟨Z3428,Z7541,Z3428,Z3428⟩⟩,⟨⟨Z625,Z4930,Z625,Z625⟩,⟨(R u28 Z1412 28),(R Z5434 u107 107),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u63 Z2413 63),Z6713,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3756,(R Z7792 u52 52),Z3756,Z3756⟩⟩,⟨⟨Z864,Z5049,Z864,Z864⟩,⟨(R Z1760 u100 100),(R (R Z5556 u93 93) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6867 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z4095⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4358,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R Z5199 u107 107),Z1106,Z1106⟩,⟨(R u71 Z2013 71),(R (R Z5804 u107 107) u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z7224,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4602 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5349,Z1235,Z1235⟩,⟨Z2214,Z6386,Z2214,Z2214⟩,⟨Z3524,Z7600,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z689 80),Z4950,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5467 u114 114),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u80 Z2487 80),Z6757,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3792,(R Z7828 u52 52),Z3792,Z3792⟩⟩,⟨⟨(R Z914 u114 114),(R Z5082 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1820 36),Z5606,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6893,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4152⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31723 ok31723)
