import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s33761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473779) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 972867688592605192) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093896) (lf 855785095276511268) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9740205152083120300038) (lf 327691) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 1103512759717183496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 828743704692031500) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 891817192172601406) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1053952273028038728) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 1103473179177041956) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 738671708118220820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211535)) (node (node (lf 12416458889) (lf 9150539909450900865052) (lf 12416458889) (lf 12416458889)) (node (lf 12819341483) (lf 134705074339934) (lf 12819341483) (lf 12819341483)) (node (lf 122610177917086) (lf 999917874599149590) (lf 122610177917086) (lf 122610177917086)) (lf 3375425))) (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 10805813393) (lf 126456722931776) (lf 10805813393) (lf 10805813393)) (node (lf 47833655337027) (lf 8191120055436793167880) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857655943338) (lf 828759099599880230) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9887652990688889487364) (lf 105562176487476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10994466657705893576714) (lf 1103512759985618956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13557596300) (lf 7305604284502109274124) (lf 13557596300) (lf 13557596300)) (node (lf 1693419988264583272) (lf 122060287705182) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 126452897726550) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 134702523793446) (lf 11879702701) (lf 11879702701)) (node (lf 136354006204616) (lf 999900282278887444) (lf 136354006204616) (lf 136354006204616)) (lf 3195163)) (node (node (lf 10537361555) (lf 100061329932328) (lf 10537361555) (lf 10537361555)) (node (lf 12953559213) (lf 8190984947447971807240) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 8191246166121964421146) (lf 15504007331) (lf 15504007331)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 1105931) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 128657088397396) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 972881982243979272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411994831) (lf 972885282792177702) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385031) (lf 900819990092513334) (lf 385031) (lf 385031)) (node (lf 59926672416781) (lf 1103472078725873686) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714443) (lf 828759097855049740) (lf 16040714443) (lf 16040714443)) (node (lf 16376365244) (lf 118760544010310) (lf 16376365244) (lf 16376365244))) (node (node (lf 10537312389) (lf 15704612970) (lf 10537312389) (lf 10537312389)) (node (lf 1466515) (lf 1103490772168654896) (lf 1466515) (lf 1466515)) (node (lf 999920078253867162) (lf 1071938082557263892) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227943)) (node (node (lf 88521223397525) (lf 1116987273641361452) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 7453160220494521352200) (lf 12819292319) (lf 12819292319)) (node (lf 108203214782563847118569510) (lf 792721500716531744) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3424599))) (node (node (node (lf 1105927) (lf 10469212171) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 1103464381204840456) (lf 30239321546787) (lf 30239321546787)) (node (lf 128106595147973) (lf 118756383260680) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007267) (lf 999900283755282474) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 12885426187) (lf 1433759) (lf 1433759)) (node (lf 846771849111306380) (lf 1103490770692259866) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 7010456383720266088468) (lf 14698586323) (lf 14698586323)) (lf 3514795)) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 1103490773510832196) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810589) (lf 828753600967917590) (lf 1810589) (lf 1810589)) (lf 3309873)) (node (node (lf 1302559) (lf 954868679756480564) (lf 1302559) (lf 1302559)) (node (lf 869299194305118368) (lf 6272613635771236352008) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805189808295) (lf 118757993873440) (lf 135805189808295) (lf 135805189808295)) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 119858981978166) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 828753600028393480) (lf 1613893) (lf 1613893)) (node (lf 59930564976683) (lf 118759605174308) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 106507) (lf 128652189450280) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 1103469879031496716) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 7453151215494289850380) (lf 14698537163) (lf 14698537163)) (node (lf 8121147447) (lf 891820490707484740) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 981901276059746388) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 1103486373316771876) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 747678907372978196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326223)) (node (node (lf 828750302433935496) (lf 8634058096983858167836) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12684976283) (lf 5460866824533992112136) (lf 12684976283) (lf 12684976283)) (node (lf 6376005665) (lf 828752501724708890) (lf 6376005665) (lf 6376005665)) (lf 3506497))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 981894675970048072) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 972874285662470152) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 855785095410728998) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 9060401204) (lf 11611021453) (lf 11611021453)) (node (lf 11611234467) (lf 1103475377126588436) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 828750301761896460) (lf 5436465227) (lf 5436465227)) (node (lf 136905775456441) (lf 972886383914434622) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 136348770959446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 1103503965637296166) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 882786896194338836) (lf 50033349713947) (lf 50033349713947)) (lf 3326235)) (node (node (lf 14698111123) (lf 13422362664) (lf 14698111123) (lf 14698111123)) (node (lf 35738356211759) (lf 7231790284410349322248) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 738678305187987488) (lf 1892455) (lf 1892455)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 774704906874748956) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 15435874390) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7453367386077380771848) (lf 1646665) (lf 1646665)) (node (lf 15973810352) (lf 8191246172719034187814) (lf 15973810352) (lf 15973810352))) (node (node (lf 81605370723245044590002182) (lf 981884780365135883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 1103486372377247766) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071978770998051014) (lf 972885281047347212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 210014640521278) (lf 8560289158177139441734) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 954848892909928580) (lf 16644137080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 1103503966308384816) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 7305604289999667413014) (lf 1810525) (lf 1810525)) (lf 3457321)) (node (node (lf 121506572230805) (lf 109962706092076) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028272) (lf 5903651732698609958920) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726957799) (lf 101165807829024) (lf 135805726957799) (lf 135805726957799)) (lf 3440987))) (node (node (node (lf 581639) (lf 1116978478555529244) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 1103473177297993736) (lf 30239724199971) (lf 30239724199971)) (node (lf 128106595147913) (lf 999917873659625480) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023635) (lf 118759605272624) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1116998269764829248) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 1103472079396962336) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 6125039689778361270292) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 14563860629) (lf 981870486713958428) (lf 14563860629) (lf 14563860629)) (node (lf 135801968320663) (lf 134703462613062) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054863) (lf 792716003158392854) (lf 6376054863) (lf 6376054863)) (lf 3424565)) (node (node (lf 6375612447) (lf 13422362676) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 7231844327605877866504) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 828753601907441700) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 2214846493) (lf 9150620988537844842550) (lf 2214846493) (lf 2214846493)) (node (lf 117111478853827) (lf 747672310303211528) (lf 117111478853827) (lf 117111478853827)) (node (lf 13355938164705535475786) (lf 891802891542118436) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1155211) (lf 981879285827190828) (lf 1155211) (lf 1155211)) (node (lf 57727112241161) (lf 134702523580428) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772377291) (lf 8559955859918876213260) (lf 15772377291) (lf 15772377291)) (node (lf 7986798679) (lf 108863999836230) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 1035944471588290644) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 134701180911652) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426780905495) (lf 8191120062033862934548) (lf 65426780905495) (lf 65426780905495)) (lf 3277077)) (node (node (lf 972878685320429704) (lf 9150638988642703196188) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 104466222563498) (lf 6124949611188743929864) (lf 104466222563498) (lf 104466222563498)) (node (lf 193520355377184) (lf 8191120065332397817882) (lf 193520355377184) (lf 193520355377184)) (lf 3227973))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 126457259802696) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 891813890416492552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 101166210482214) (lf 7449927759) (lf 7449927759))) (node (node (lf 6346382602072256233604) (lf 1105972) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15771984035) (lf 1103490770289606676) (lf 15771984035) (lf 15771984035)) (node (lf 5302214727) (lf 828752500785184780) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521933496) (lf 891820483728162884) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 29139004465157) (lf 1035947770123173978) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 1103490771766001706) (lf 3691421747) (lf 3691421747)) (node (lf 12765561280206010400794) (lf 891794095449096212) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3490077)) (node (node (lf 18143888236557) (lf 1053958868151468072) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309023) (lf 8191020976244990836744) (lf 4228309023) (lf 4228309023)) (node (lf 57731273252903) (lf 747685504442744864) (lf 57731273252903) (lf 57731273252903)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 864776894657298443) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 126458467762266) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874311) (lf 8560172030501967134728) (lf 57729796874311) (lf 57729796874311)) (node (lf 974947) (lf 999890383050244134) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 1116992772475125814) (lf 1433745) (lf 1433745)) (node (lf 103915460059277) (lf 134704671146006) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 118756651696140) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 1044957173837004894) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 1117021359509012586) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 134703731900490) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761941) (lf 7305631311597431685142) (lf 761941) (lf 761941)) (lf 3260715)) (node (node (lf 103914654638229) (lf 11543429164) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421857) (lf 7010456377123196321800) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805324288167) (lf 972881983854592032) (lf 135805324288167) (lf 135805324288167)) (lf 3318163))) (node (node (node (lf 1630343) (lf 100059182333963) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 1103486371437723656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906121) (lf 8781650052977196253192) (lf 128107668906121) (lf 128107668906121)) (node (lf 1728691) (lf 882802289357127728) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 109960223178824) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 1103486373048336416) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879316) (lf 7231844334202947633172) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3326217)) (node (node (lf 12416376969) (lf 7822239228152575868956) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 1103512763877933126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778271) (lf 118759605059606) (lf 778271) (lf 778271)) (lf 3359031)) (node (node (lf 4228112407) (lf 136347495612468) (lf 4228112407) (lf 4228112407)) (node (lf 6644342851) (lf 972865489569316872) (lf 6644342851) (lf 6644342851)) (node (lf 66527500755017) (lf 828755800930730020) (lf 66527500755017) (lf 66527500755017)) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 4362346513) (lf 8634031095177303195712) (lf 4362346513) (lf 4362346513)) (node (lf 117111478853765) (lf 8781397851398063046664) (lf 117111478853765) (lf 117111478853765)) (node (lf 13355938164155175485482) (lf 1044925280483409956) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155085) (lf 11543863340) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 134699570298892) (lf 57727649128457) (lf 57727649128457)) (node (lf 13624713357) (lf 972859992279531532) (lf 13624713357) (lf 13624713357)) (node (lf 16712130743) (lf 111063023091786) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 119855827861590) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 1103512761596231716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762026697) (lf 855785094202769428) (lf 136903762026697) (lf 136903762026697)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 105557411659816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465551409306) (lf 7231754255613330292744) (lf 104465551409306) (lf 104465551409306)) (node (lf 6913024035) (lf 8191210137324945391642) (lf 6913024035) (lf 6913024035)) (lf 3260743))) (node (node (node (lf 872488965) (lf 9060122635) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 14227783764) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 999900281473581064) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040943823) (lf 1071957877524906022) (lf 16040943823) (lf 16040943823))) (node (node (lf 647185) (lf 136348502523956) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 1103503964429336596) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 828753600296828940) (lf 7449731143) (lf 7449731143)) (node (lf 208914994790492) (lf 118760409792580) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10182981046450943836164) (lf 1117012562409111563) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499315) (lf 1103503965905731626) (lf 1499315) (lf 1499315)) (node (lf 122610245066907) (lf 909808493958610964) (lf 122610245066907) (lf 122610245066907)) (lf 3277089)) (node (node (lf 10478164982626875818004) (lf 15435874344) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575583) (lf 828744803935240200) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 828755800662294560) (lf 61029808136231) (lf 61029808136231)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 85770967367708) (lf 13221601413) (lf 13221601413)) (node (lf 94569074278532) (lf 136354877866086) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 8191246156226359771144) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 7305703380186586021930) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 105562176667712) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 1103473178505953306) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 7305586274501646270484) (lf 6107619411) (lf 6107619411)) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 10469310492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 134705745166440) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810651) (lf 828752501456273430) (lf 1810651) (lf 1810651)) (lf 3457325)) (node (node (lf 8117414157133615939732) (lf 136350985551916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 972862191034384392) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008828350631) (lf 891800692518862880) (lf 127008828350631) (lf 127008828350631)) (lf 3490145))) (node (node (node (lf 9740061023700435124228) (lf 9060401192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 134699301863432) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044953874296258696) (lf 6051198665889813790732) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 958549) (lf 8191246178216592326704) (lf 958549) (lf 958549))) (node (node (lf 3288604689) (lf 13422878792) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 134704671227936) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 8191075026037589147668) (lf 119311307530389) (lf 119311307530389)) (lf 3260685)) (node (node (lf 14563942549) (lf 109961632350236) (lf 14563942549) (lf 14563942549)) (node (lf 136902151184567) (lf 134705073340496) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054815) (lf 891795194960723990) (lf 6376054815) (lf 6376054815)) (lf 3244351)) (node (node (lf 10805829783) (lf 15704342580) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 6493992579054663139336) (lf 13624713411) (lf 13624713411)) (node (lf 1621353597059530792) (lf 792723699739787300) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 12214517814) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 8560027915313891016712) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 882806693040783396) (lf 1925227) (lf 1925227))) (node (node (lf 13490069641) (lf 1138728) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981531652230) (lf 1103463281961631756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175328519692063694858) (lf 7010429357724455305228) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 991351) (lf 104465953325118) (lf 991351) (lf 991351))) (node (node (lf 11879456909) (lf 1117002667811340360) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1103475378200330276) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 972867689397911572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244303)) (node (node (lf 14563942537) (lf 10469687324) (lf 14563942537) (lf 14563942537)) (node (lf 12819341467) (lf 134705745428584) (lf 12819341467) (lf 12819341467)) (node (lf 14966964382) (lf 828750302701420570) (lf 14966964382) (lf 14966964382)) (lf 3408193))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 12953329821) (lf 128655746220096) (lf 12953329821) (lf 12953329821)) (node (lf 56629748359235) (lf 828759097586614280) (lf 56629748359235) (lf 56629748359235)) (node (lf 129207784521898) (lf 792724799251415078) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9731940485) (lf 105557411659787) (lf 9731940485) (lf 9731940485)) (node (lf 90068884478223274941366282) (lf 1103469879568367636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14765605004) (lf 693631313797922828) (lf 14765605004) (lf 14765605004)) (node (lf 1693419988264583272) (lf 7305793463174249873470) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161207443) (lf 128651921014870) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 1103490771497566246) (lf 12953460911) (lf 12953460911)) (node (lf 1794139) (lf 7305766418486741418004) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 14698127515) (lf 12214255656) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 5534689829625983565832) (lf 12953559197) (lf 12953559197)) (node (lf 15772442819) (lf 999917874867585050) (lf 15772442819) (lf 15772442819)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 136348502523915) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 8191210127429340741640) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1076488969238724782) (lf 8191237165519779430438) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385055) (lf 954863185621057590) (lf 385055) (lf 385055)) (node (lf 59926403915789) (lf 1103473178237517846) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 891813890684928012) (lf 14966972615) (lf 14966972615)) (node (lf 7449862207) (lf 1044943972181082182) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295474325) (lf 16643981319) (lf 14295474325) (lf 14295474325)) (node (lf 1387172460461703204) (lf 1103492971191943216) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253801626) (lf 999917874464931860) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260711)) (node (node (lf 88521223397517) (lf 100067101294636) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 675614716265152520) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407277777123) (lf 972874287273082912) (lf 131407277777123) (lf 131407277777123)) (lf 3490135))) (node (node (node (lf 73735) (lf 1035913685262712860) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 1103466580228128776) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 999873890375827464) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007251) (lf 891806190077001770) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 12886040640) (lf 1695903) (lf 1695903)) (node (lf 846773498580074636) (lf 134700509823002) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916739) (lf 7305604288900155785236) (lf 14295916739) (lf 14295916739)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 819740897712701468) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 134703328395332) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 747680006884605974) (lf 1826911) (lf 1826911)) (lf 3326257)) (node (node (lf 2214846491) (lf 105558888153140) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 6493974564656153624584) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076870068535266394310) (lf 999917875270238240) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3228009)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953868501719538221060) (lf 7231871349203642138632) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61030076801099) (lf 999900283352629284) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 221195) (lf 136348502523944) (lf 221195) (lf 221195)) (node (lf 57727112241189) (lf 1103472078054785036) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 666609716033650700) (lf 15772278987) (lf 15772278987)) (node (lf 974951) (lf 107764488208452) (lf 974951) (lf 974951))) (node (node (lf 792721505079361672) (lf 981901273039798283) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452263) (lf 1103489671851704356) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470487) (lf 972868788909555732) (lf 52232641470487) (lf 52232641470487)) (lf 3178773)) (node (node (lf 972865490509791368) (lf 126454307012636) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819259563) (lf 5534653800828964536328) (lf 12819259563) (lf 12819259563)) (node (lf 193520355475536) (lf 7305649328194964455450) (lf 193520355475536) (lf 193520355475536)) (lf 3522881))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 13422477384) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 8560081958509419560968) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449960551) (lf 882806693175001126) (lf 7449960551) (lf 7449960551))) (node (node (lf 10537246853) (lf 119855827861556) (lf 10537246853) (lf 10537246853)) (node (lf 129204227498147) (lf 134702523645972) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 7010483400919983849484) (lf 5436465223) (lf 5436465223)) (node (lf 136905775325369) (lf 8191246185913173721150) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 1103512761730449446) (lf 12953460881) (lf 12953460881)) (node (lf 12765570287955625001034) (lf 972885281584218132) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3375389)) (node (node (lf 8043492070650799079562) (lf 1035937872303685672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592311) (lf 7305577260705321746440) (lf 4362592311) (lf 4362592311)) (node (lf 57731273482311) (lf 972867690203217952) (lf 57731273482311) (lf 57731273482311)) (lf 3178833))) (node (node (node (lf 4630814725) (lf 85770967089180) (lf 4630814725) (lf 4630814725)) (node (lf 29139809902627) (lf 15704342614) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535120453701) (lf 882780299124572168) (lf 44535120453701) (lf 44535120453701)) (node (lf 1949872) (lf 8560181054193896308774) (lf 1949872) (lf 1949872))) (node (node (lf 1187979) (lf 12214951990) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 1103489670912180246) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 891789697402585100) (lf 5436465225) (lf 5436465225)) (node (lf 210014103650366) (lf 122060286967888) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1237015) (lf 1053968765970890854) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 134702926594110) (lf 34638307680279) (lf 34638307680279)) (node (lf 761947) (lf 693636811356061718) (lf 761947) (lf 761947)) (lf 3162411)) (node (node (lf 103914386186381) (lf 8043735273822407524396) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 6125012661583527231496) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 118759605141536) (lf 131407277777095) (lf 131407277777095)) (lf 3473755))) (node (node (node (lf 1122439) (lf 1116978477548142603) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 1103475376321282056) (lf 56628540137507) (lf 56628540137507)) (node (lf 128107668906181) (lf 1044953869933412360) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023603) (lf 999900284157935664) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1116998268757737483) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 1103473178908606496) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 6493974571253223391252) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227913)) (node (node (lf 10805764233) (lf 10469408796) (lf 10805764233) (lf 10805764233)) (node (lf 7010591510958326464662) (lf 134704671539270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 972874286601994262) (lf 778327) (lf 778327)) (lf 3473717)) (node (node (lf 2080595991) (lf 14227767348) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 7305631303900850290696) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 747687703466000420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3539321) (lf 548899) (lf 548899)) (node (lf 4362346527) (lf 109964048269376) (lf 4362346527) (lf 4362346527)) (node (lf 14295802051) (lf 972868788104249352) (lf 14295802051) (lf 14295802051)) (node (lf 13355938164705535475754) (lf 972886382169604132) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1269899) (lf 11543085063) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 1103486371706159116) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8781316788803793485836) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798647) (lf 118760544862278) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1117009264881107028) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 134704671260708) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672326) (lf 7305703368091958116372) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162391)) (node (node (lf 972878685320413320) (lf 900814488306286632) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 104466222563482) (lf 6272523563778688778248) (lf 104466222563482) (lf 104466222563482)) (node (lf 193520221159456) (lf 7305703371390492999706) (lf 193520221159456) (lf 193520221159456)) (lf 3162439))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 128656283091016) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821732469624815622) (lf 909828288926007304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 118759605190694) (lf 7449927727) (lf 7449927727))) (node (node (lf 139275) (lf 425995) (lf 139275) (lf 139275)) (node (lf 8633859947400709554314) (lf 1103492969312894996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 7305649320498383061004) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521802424) (lf 972886384317087812) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801187861) (lf 1053962168632688730) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 1103492970789290026) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350171) (lf 972886381095862292) (lf 122610379350171) (lf 122610379350171)) (lf 3522845)) (node (node (lf 15944730714125) (lf 1117009263874179112) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 5682272789415183171592) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808365639) (lf 972868789714862112) (lf 61029808365639) (lf 61029808365639)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 900805696441352220) (lf 13221568645) (lf 13221568645)) (node (lf 10773096719422698307588) (lf 128657491050586) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453641) (lf 8781532959386884407304) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 1044926379995037734) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 900825487650652224) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 1103509462121775126) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 999876089399083020) (lf 5839167571) (lf 5839167571)) (lf 3227907)) (node (node (lf 10256632915856606773254) (lf 1117021359777448042) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 16443179088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761885) (lf 720658409120333846) (lf 761885) (lf 761885)) (lf 3309867)) (node (node (lf 103914654638221) (lf 119858310889516) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 7231817306008113594376) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 7305793446681575456800) (lf 128108608413863) (lf 128108608413863)) (lf 3375457))) (node (node (node (lf 1122313) (lf 100064886702120) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 1103489669972656136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874296258756) (lf 5534689831825006821388) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1108019663920054450) (lf 972885283463266352) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214731785) (lf 981894678989979720) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 1103489671583268896) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 7305631310497920057364) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178765)) (node (node (lf 14563860617) (lf 100066027552796) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651826838) (lf 134703731048522) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087639) (lf 999900282413105174) (lf 6376087639) (lf 6376087639)) (lf 3408183)) (node (node (lf 6375596055) (lf 14630469684) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 8191075019440519381000) (lf 5033746499) (lf 5033746499)) (node (lf 66527500754985) (lf 7305676355290286866468) (lf 66527500754985) (lf 66527500754985)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 10625612834976808796176) (lf 12885606464) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295801989) (lf 7305676339897124077576) (lf 14295801989) (lf 14295801989)) (node (lf 131407411765419) (lf 999917875538673700) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 24740957921293) (lf 1053936877918584839) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920940892388331929636) (lf 134704671064076) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14832722061) (lf 828747003226963980) (lf 14832722061) (lf 14832722061)) (node (lf 16577781943) (lf 14497022032) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 119852807929867) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 1103475378334548006) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368585) (lf 882806691967041556) (lf 14564368585) (lf 14564368585)) (lf 3293463)) (node (node (lf 10404368998033204142090) (lf 5771788328) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1581245) (lf 7305541231908302716936) (lf 1581245) (lf 1581245)) (node (lf 7181459523) (lf 7305793443383040573466) (lf 7181459523) (lf 7181459523)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 100064618266635) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 1035944469373567060) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 1044936277747367944) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943791) (lf 972881984257245222) (lf 16040943791) (lf 16040943791))) (node (node (lf 253963) (lf 136347495333899) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 1103509461987557396) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 747674509326467084) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 1044942872669454404) (lf 2007261) (lf 2007261))) (node (node (lf 10537312403) (lf 1117012563684425818) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 1103509463463952426) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 8191264177221939052564) (lf 122610245001371) (lf 122610245001371)) (lf 3195173)) (node (node (lf 10478164982626875817996) (lf 15704342568) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691372719) (lf 7010438362724686807048) (lf 106115691372719) (lf 106115691372719)) (node (lf 108203214782563847118798918) (lf 7305676353091263610912) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 85767678558219) (lf 11074183301) (lf 11074183301)) (node (lf 11074289796) (lf 136355146301546) (lf 11074289796) (lf 11074289796)) (node (lf 57729259970569) (lf 8560181037701221892104) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 891813892698193962) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 981890280943468608) (lf 1302663) (lf 1302663)) (node (lf 846773498580123812) (lf 1103478676064174106) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839151171) (lf 675621313334919188) (lf 5839151171) (lf 5839151171)) (lf 3318163)) (node (node (lf 10671546515) (lf 1035913683047612444) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 134706147819630) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 7305649325995941199894) (lf 14832853149) (lf 14832853149)) (lf 3178801)) (node (node (lf 8117414157133615939724) (lf 864791188308672564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 8191047997842755108872) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726941383) (lf 972886381901168672) (lf 135805726941383) (lf 135805726941383)) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 119855827861544) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 134704671031304) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296242312) (lf 6124985642184786214924) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 958517) (lf 909823887121399856) (lf 958517) (lf 958517))) (node (node (lf 5436088337) (lf 13422362635) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 1103503965234642976) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 8781370836397368541204) (lf 117112149942421) (lf 117112149942421)) (lf 3293453)) (node (node (lf 12416360585) (lf 954848888681562140) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 134705744511056) (lf 16711622839) (lf 16711622839)) (node (lf 14967062734) (lf 972886381230080022) (lf 14967062734) (lf 14967062734)) (lf 3277119)) (node (node (lf 12819112095) (lf 16643981364) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 828752500516749320) (lf 14161584323) (lf 14161584323)) (node (lf 16712016103) (lf 972874287541518372) (lf 16712016103) (lf 16712016103)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 1053942375477067830) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 6272640657369000624136) (lf 14161633475) (lf 14161633475)) (node (lf 61030211084363) (lf 891813892295540772) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 900799099506311300) (lf 126452897726504) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 1103464381473275916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 7231790286609372577804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 118760007991358) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 116557292945492) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 1103478676735262756) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 828753600833699860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260687)) (node (node (lf 14564139169) (lf 1035913683047989276) (lf 14564139169) (lf 14564139169)) (node (lf 12685041835) (lf 134706148081774) (lf 12685041835) (lf 12685041835)) (node (lf 122610177917086) (lf 7010483408616565243930) (lf 122610177917086) (lf 122610177917086)) (lf 3440961))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 136352327729216) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834058006599) (lf 7231916385199915925512) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071985919098699946) (lf 972874287675736102) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293082253) (lf 109960223064116) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994736874783047434250) (lf 1103472078591655956) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14765555852) (lf 972862191302819852) (lf 14765555852) (lf 14765555852)) (node (lf 206716307161204) (lf 972885284402790462) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013756563) (lf 136348502523990) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 134701315129382) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398212635) (lf 855765298430066708) (lf 51133398212635) (lf 51133398212635)) (lf 3277083)) (node (node (lf 10671579283) (lf 1035927976698888232) (lf 10671579283) (lf 10671579283)) (node (lf 12684992669) (lf 5903624711100845686792) (lf 12684992669) (lf 12684992669)) (node (lf 15772442787) (lf 828752502127362080) (lf 15772442787) (lf 15772442787)) (lf 3260747))) (node (node (node (lf 4630618117) (lf 85770966990876) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 14630469718) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 8560145008904202862600) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040927409) (lf 891803991053746214) (lf 16040927409) (lf 16040927409))) (node (node (lf 647199) (lf 100064618528822) (lf 647199) (lf 647199)) (node (lf 11068532859376786292748) (lf 1103475377260806166) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714439) (lf 101164465651724) (lf 16040714439) (lf 16040714439)) (node (lf 210014640652382) (lf 999917877820375110) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14295408773) (lf 16644104312) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461703188) (lf 134701986218032) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 990912328639266970) (lf 8560289130689348747284) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309863)) (node (node (lf 121506840682651) (lf 864785692227010604) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 972859992011096072) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 855785095008075808) (lf 128108608643271) (lf 128108608643271)) (lf 3359067))) (node (node (node (lf 188423) (lf 1053928083772227612) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 1103469878763061256) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107668906183) (lf 1044909887320621064) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007219) (lf 891813893100847152) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 1035933476472012864) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 134704671178778) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 693635711844433940) (lf 14295916691) (lf 14295916691)) (lf 3383707)) (node (node (lf 10805764245) (lf 954848888547082268) (lf 10805764245) (lf 10805764245)) (node (lf 100617327796375) (lf 134704671522884) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087639) (lf 8191102048734865047574) (lf 6376087639) (lf 6376087639)) (lf 3375413)) (node (node (lf 2214846487) (lf 12885426228) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 828750301493461000) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266394278) (lf 8781650066171335786528) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 128655075131446) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 7305658325498614562824) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61030076604459) (lf 1044936279626416164) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 136348770959400) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 1103473177566429196) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 972858892767887372) (lf 14698504387) (lf 14698504387)) (node (lf 974935) (lf 118760410644548) (lf 974935) (lf 974935))) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1103490771363348516) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 8191102047635353419796) (lf 47834326425623) (lf 47834326425623)) (lf 3195157)) (node (node (lf 972878685320429716) (lf 128653330300956) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819194011) (lf 5682227753418909384712) (lf 12819194011) (lf 12819194011)) (node (lf 193520355475488) (lf 828753601236353050) (lf 193520355475488) (lf 193520355475488)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1035937872303800392) (lf 2885984291) (lf 2885984291)) (node (lf 56630687948871) (lf 855785093397463048) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960527) (lf 891813892429758502) (lf 7449960527) (lf 7449960527))) (node (node (lf 11610988677) (lf 119852807651339) (lf 11610988677) (lf 11610988677)) (node (lf 15772000427) (lf 1103486372243030036) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 7305631306099873546252) (lf 6376005711) (lf 6376005711)) (node (lf 136904835801273) (lf 118760007139390) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29139004465171) (lf 14630469643) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912544912) (lf 1103478677137915946) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625000986) (lf 8191237155624174780436) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3391773)) (node (node (lf 1286173) (lf 116554004594728) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 666607517010395144) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 828753601639006240) (lf 61029942616135) (lf 61029942616135)) (lf 3211601))) (node (node (node (lf 9463472261) (lf 819740903148535836) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338083) (lf 16643981398) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259987013) (lf 972885280778911752) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973810352) (lf 909818389563260966) (lf 15973810352) (lf 15973810352))) (node (node (lf 1187975) (lf 1035927978913873974) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 1103490770423824406) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436416017) (lf 972886380558991372) (lf 5436416017) (lf 5436416017)) (node (lf 3162371) (lf 127557845188688) (lf 3162371) (lf 3162371))) (node (node (lf 47830836371475) (lf 1117019160485757030) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 134703329247300) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 8191048005539336503318) (lf 6241869909) (lf 6241869909)) (lf 3195179)) (node (node (lf 121506572230797) (lf 116559775957036) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 6272586614173472079880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777063) (lf 999900283084193824) (lf 131407277777063) (lf 131407277777063)) (lf 3490139))) (node (node (node (lf 1237127) (lf 1116978478823964700) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 1103478674856214536) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502109321) (lf 1071975467697684488) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859795) (lf 1044936280431722544) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1116998270033264704) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 1103475377931894816) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 828750302298767380) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 12416458903) (lf 1035913683047710748) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 1103503967784779846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054815) (lf 891813891356016662) (lf 6376054815) (lf 6376054815)) (lf 3506485)) (node (node (lf 4228112411) (lf 704564) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7453205256490795139080) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 972868789983297572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 8043735284817523802176) (lf 2214830097) (lf 2214830097)) (node (lf 14295834821) (lf 8191102041038283653128) (lf 14295834821) (lf 14295834821)) (node (lf 13355938164705535279146) (lf 8191246171619522560036) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1400971) (lf 11543830572) (lf 1400971) (lf 1400971)) (node (lf 57727649128485) (lf 1103489670241091596) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 5682272791614206427148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 999907981276201030) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 1117009263874179083) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 1103503965503078436) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672278) (lf 792714903646765076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211543)) (node (node (lf 1269787) (lf 11543085096) (lf 1269787) (lf 1269787)) (node (lf 104466222497946) (lf 828739306377019400) (lf 104466222497946) (lf 104466222497946)) (node (lf 1859683) (lf 891813891624452122) (lf 1859683) (lf 1859683)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 85770966892555) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 136352864600136) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 101164197216264) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503516619794991923246) (lf 999900283486847014) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 1138740) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 134700107169812) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 738667310071709708) (lf 7449731147) (lf 7449731147)) (node (lf 1121530463204868280) (lf 8191246189211708604484) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 46732801122309) (lf 1053962166686400523) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 134701583564842) (lf 3557187603) (lf 3557187603)) (node (lf 121510733373595) (lf 8191246162823429537812) (lf 121510733373595) (lf 121510733373595)) (lf 3178785)) (node (node (lf 18143888187405) (lf 704552) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 5903633718300100444168) (lf 12953575607) (lf 12953575607)) (node (lf 61029808365607) (lf 8191102054232423186464) (lf 61029808365607) (lf 61029808365607)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 954848891969896476) (lf 10000375941) (lf 10000375941)) (node (lf 94569074278532) (lf 136354072559706) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 891787498379329544) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 999917875672891430) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 954868683179196480) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 1103512760656707606) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 999917873928060940) (lf 6107603027) (lf 6107603027)) (lf 3252619)) (node (node (lf 10256777031044682629126) (lf 819740897712603164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512780695877238806) (lf 16443441336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 972865490508840982) (lf 6241820701) (lf 6241820701)) (lf 3326251)) (node (node (lf 6936696433977169445004) (lf 126455380754476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 7453178234893030866952) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 882793493264105504) (lf 131407143526599) (lf 131407143526599)) (lf 3408225))) (node (node (node (lf 40134925950981) (lf 105562444922920) (lf 40134925950981) (lf 40134925950981)) (node (lf 88859811120685952419553286) (lf 1103490769484300296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972888033719779464) (lf 5682263784414951669772) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007157) (lf 891809488611885104) (lf 2007157) (lf 2007157))) (node (node (lf 3288473609) (lf 981894675969933323) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 1103490771094913056) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509764628) (lf 720657309608706068) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195149)) (node (node (lf 14564139159) (lf 105563585773596) (lf 14564139159) (lf 14564139159)) (node (lf 9076653868811560468630) (lf 134704671572042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087631) (lf 8191210135125922136086) (lf 6376087631) (lf 6376087631)) (lf 3424567)) (node (node (lf 6375858207) (lf 1117012562409111604) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 8560009900915381501960) (lf 6644359235) (lf 6644359235)) (node (lf 57731273269289) (lf 828759099465662500) (lf 57731273269289) (lf 57731273269289)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 1053947873035206720) (lf 10805829789) (lf 10805829789)) (node (lf 954873085387358340) (lf 7453250292487068925960) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130857656139978) (lf 8560289139485441769508) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 80999653353768227677749252) (lf 1116987274648551468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920940892388331913224) (lf 1103503963892465676) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14832672909) (lf 7010456379322219577356) (lf 14832672909) (lf 14832672909)) (node (lf 136356019617974) (lf 122058139484240) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14161191059) (lf 119856096297046) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681310224) (lf 1103478676869480486) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711885013) (lf 891813891221798932) (lf 16711885013) (lf 16711885013)) (lf 3326231)) (node (node (lf 10404368998033136959498) (lf 426024) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548461) (lf 630578719991365640) (lf 1548461) (lf 1548461)) (node (lf 15772475619) (lf 7453376403172240179226) (lf 15772475619) (lf 15772475619)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 105562176487435) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 7453340364479616499720) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911055) (lf 8191210143922015158310) (lf 16040911055) (lf 16040911055))) (node (node (lf 385035) (lf 136348770959412) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 1103512760522489876) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 972868788372684812) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 999917877686157380) (lf 2007229) (lf 2007229))) (node (node (lf 14295408787) (lf 15435874315) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 1103512761998884906) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 118757188567060) (lf 120410684874907) (lf 120410684874907)) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 16643981352) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372703) (lf 7231799291609604079624) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214782563847118798886) (lf 828759099197227040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 981870486713761803) (lf 13221666949) (lf 13221666949)) (node (lf 94569074278532) (lf 1103458883646619656) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874249) (lf 909801896888844296) (lf 57729796874249) (lf 57729796874249)) (node (lf 13651122103079349665842) (lf 101166478917674) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433735) (lf 981890277923356683) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 134702523695130) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 972859992816402452) (lf 5839151123) (lf 5839151123)) (lf 3350935)) (node (node (lf 12282159251) (lf 774704903586414620) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 134702925742142) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810645) (lf 738672807629848598) (lf 1810645) (lf 1810645)) (lf 3211569)) (node (node (lf 8117414155484147122316) (lf 100061329932340) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 6051252706886319079432) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941351) (lf 8191246169420499304480) (lf 135805726941351) (lf 135805726941351)) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 327687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 1103503963624030216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 6272559594774731063308) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 118759067615280) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 13422911560) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 1103509462792863776) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 828752501322055700) (lf 121510599237829) (lf 121510599237829)) (lf 3326221)) (node (node (lf 14563844233) (lf 8043735265026314502172) (lf 14563844233) (lf 14563844233)) (node (lf 16711688377) (lf 134706147213392) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 8191246163922941165590) (lf 122610177917086) (lf 122610177917086)) (lf 3309887)) (node (node (lf 14966595743) (lf 105565330604086) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 7305649318299359805448) (lf 15235326147) (lf 15235326147)) (node (lf 15638257865) (lf 8191147092427720228900) (lf 15638257865) (lf 15638257865)) (lf 3391859))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 1116992771199778870) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 6494001586253917896712) (lf 15235375299) (lf 15235375299)) (node (lf 59930565173323) (lf 101166076264484) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1138699) (lf 126453166161960) (lf 1138699) (lf 1138699)) (node (lf 26940786663461) (lf 1103466580496564236) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198019) (lf 7305577262904345001996) (lf 13893198019) (lf 13893198019)) (node (lf 8121147479) (lf 999903583229689918) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 116554004594699) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 134702523777060) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 7305658332095684329492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 14564139145) (lf 119857237147676) (lf 14564139145) (lf 14564139145)) (node (lf 12685041819) (lf 1103509466953613406) (lf 12685041819) (lf 12685041819)) (node (lf 6376103969) (lf 7305631313796454940698) (lf 6376103969) (lf 6376103969)) (lf 3473729))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 864779649745649808) (lf 116561655005256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630151028807) (lf 792708306576998408) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742765) (lf 8560081975002093977638) (lf 7315742765) (lf 7315742765))) (node (node (lf 10537279629) (lf 116557292929076) (lf 10537279629) (lf 10537279629)) (node (lf 11745468587) (lf 1103473178103300116) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 8191048000041778364428) (lf 1695823) (lf 1695823)) (node (lf 136905775456473) (lf 891817185193279550) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161240211) (lf 136347495612427) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 134704671277094) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 7305793440084505690132) (lf 52232909840411) (lf 52232909840411)) (lf 3293467)) (node (node (lf 14698143899) (lf 12885426216) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 828743704423596040) (lf 1564735) (lf 1564735)) (node (lf 1053968771877191842) (lf 7305649331493499338784) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3293515))) (node (node (node (lf 2483200005) (lf 85771235426332) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 1035947767908483158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 7305793433487435923464) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1949928) (lf 972886382303821862) (lf 1949928) (lf 1949928))) (node (node (lf 647215) (lf 981884783385329718) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 134702523662358) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 118759604977676) (lf 16040845519) (lf 16040845519)) (node (lf 210014640652350) (lf 1044953874094161990) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108525670533) (lf 16643981323) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461588500) (lf 134704671359024) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999919527894007962) (lf 7010456384819777716246) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326247)) (node (node (lf 86322065875085) (lf 105564659515436) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 8191029983444245594120) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 891813892027105312) (lf 128108608643239) (lf 128108608643239)) (lf 3391835))) (node (node (node (lf 319495) (lf 1053928081825431563) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 1103472077786349576) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125705) (lf 1071931485487497224) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023651) (lf 101166881570864) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 1053947874981527616) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 1103509462390210586) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 6051252713483388846100) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 12416376981) (lf 85767678754844) (lf 12416376981) (lf 12416376981)) (node (lf 105015642742935) (lf 1103509465208782916) (lf 105015642742935) (lf 105015642742935)) (node (lf 778331) (lf 8560036930209727168534) (lf 778331) (lf 778331)) (lf 3391797)) (node (node (lf 4228128799) (lf 1035933474257109044) (lf 4228128799) (lf 4228128799)) (node (lf 869298094524989600) (lf 7010483398720960593928) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 8781695141208057757862) (lf 6494001601647080685604) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 35736342749213) (lf 136351656640566) (lf 35736342749213) (lf 35736342749213)) (node (lf 13490495683) (lf 7453232278088559411208) (lf 13490495683) (lf 13490495683)) (node (lf 58830516477995) (lf 7305766427282834440228) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 614411) (lf 864785695515344940) (lf 614411) (lf 614411)) (node (lf 57727649128487) (lf 1103475376589717516) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772246211) (lf 8191020978444014092300) (lf 15772246211) (lf 15772246211)) (node (lf 974903) (lf 909835988728627270) (lf 974903) (lf 974903))) (node (node (lf 1543675923) (lf 14227767307) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1103492970386636836) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 8560036929110215540756) (lf 52232641372183) (lf 52232641372183)) (lf 3227925)) (node (node (lf 972878684649324680) (lf 136349911810076) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12013887643) (lf 5903588682303826657288) (lf 12013887643) (lf 12013887643)) (node (lf 1585318752055590944) (lf 7305658335394219212826) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 119860189937736) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 882806691161735176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960495) (lf 909828290939273254) (lf 7449960495) (lf 7449960495))) (node (node (lf 11611119757) (lf 425991) (lf 11611119757) (lf 11611119757)) (node (lf 15772016811) (lf 1103489670777962516) (lf 15772016811) (lf 15772016811)) (node (lf 7449747535) (lf 720652911562194956) (lf 7449747535) (lf 7449747535)) (node (lf 1121531563521933528) (lf 1044953873557291070) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46732801122323) (lf 14630871130) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 134702523826218) (lf 1466419) (lf 1466419)) (node (lf 12765570287955624935450) (lf 7453376399873705295892) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3440925)) (node (node (lf 18143888236565) (lf 14227767336) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592287) (lf 972858892499451912) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616103) (lf 7305658338692754096160) (lf 61029942616103) (lf 61029942616103)) (lf 3244369))) (node (node (node (lf 10000343173) (lf 819740897712504843) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 1117019159478976598) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 8191237149027105013768) (lf 40136939708425) (lf 40136939708425)) (node (lf 1900720) (lf 118758396526630) (lf 1900720) (lf 1900720))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 134700241387542) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252492816) (lf 8191246158425383026700) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3187075) (lf 130856380121168) (lf 3187075) (lf 3187075))) (node (node (lf 47832446984211) (lf 1117019160754192486) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 134703463465030) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 828750302432985110) (lf 6241869853) (lf 6241869853)) (lf 3244331)) (node (node (lf 88521223348365) (lf 981879282807259180) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 828747002958528520) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288199) (lf 7305766425083811184672) (lf 135805324288199) (lf 135805324288199)) (lf 3539291))) (node (node (node (lf 1368199) (lf 9328558120) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 134702523547656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 8560289124092278980616) (lf 128106595131529) (lf 128106595131529)) (node (lf 1859763) (lf 7305766433879904206896) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 954873081225707592) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 134702523744288) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262509879364) (lf 7010483405318030360596) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3293449)) (node (node (lf 14563942551) (lf 1116978477548339228) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651925142) (lf 1103509465343000646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 101165136740374) (lf 778319) (lf 778319)) (lf 3522869)) (node (node (lf 6375596059) (lf 126450683002932) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 720650712538939400) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 4362346525) (lf 116561118134336) (lf 4362346525) (lf 4362346525)) (node (lf 13490495621) (lf 8560036922513145774088) (lf 13490495621) (lf 13490495621)) (node (lf 13355929156955920744490) (lf 118758262308900) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1663115) (lf 11543085067) (lf 1663115) (lf 1663115)) (node (lf 57727112224777) (lf 1103490769752735756) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832722117) (lf 675616915288408076) (lf 14832722117) (lf 14832722117)) (node (lf 16712130791) (lf 1071965575314260038) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1117009265149542484) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 1103509463061299236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104419007622332438) (lf 972874286467776532) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227927)) (node (node (lf 10404098780955983101962) (lf 100059182432296) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 103366039781530) (lf 7010393326728413020168) (lf 103366039781530) (lf 103366039781530)) (node (lf 7181492323) (lf 101165405175834) (lf 7181492323) (lf 7181492323)) (lf 3227975))) (node (node (node (lf 1089541) (lf 9060024331) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 981901273039814740) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 118759604944904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943847) (lf 1044936279760633894) (lf 16040943847) (lf 16040943847))) (node (node (lf 385041) (lf 126452897726516) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 134704671129620) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 972867688861040652) (lf 6375989319) (lf 6375989319)) (node (lf 893021) (lf 8560181070686570725444) (lf 893021) (lf 893021))) (node (node (lf 10182836931262867980292) (lf 1117012563415990362) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405347) (lf 134704671309866) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066955) (lf 8781541973183208931348) (lf 122610245066955) (lf 122610245066955)) (lf 3244321)) (node (node (lf 51129505521685) (lf 14630469672) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575599) (lf 6272568599774962565128) (lf 12953575599) (lf 12953575599)) (node (lf 56631493189671) (lf 8560036935707285307424) (lf 56631493189671) (lf 56631493189671)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 954848892238331932) (lf 11074117765) (lf 11074117765)) (node (lf 11544076450) (lf 128658296356966) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874309) (lf 972886380290555912) (lf 57729796874309) (lf 57729796874309)) (node (lf 811091) (lf 8560289140584953397286) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 954868679756480523) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 1103472078994309146) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933443) (lf 828744804740546580) (lf 5704933443) (lf 5704933443)) (lf 3260675)) (node (node (lf 10256777044239291965446) (lf 954848888546983964) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 134705074077790) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 8191075027137100775446) (lf 14832853205) (lf 14832853205)) (lf 3440941)) (node (node (lf 8117288054694580748428) (lf 128654404042796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 693629114774667272) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 972885282389524512) (lf 131407143526567) (lf 131407143526567)) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 109960223064104) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 1103492968507588616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044945627757707400) (lf 5903624713299868942348) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 991349) (lf 972886382974910512) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 13422362631) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 134700912476192) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 972865490374623252) (lf 119311307530437) (lf 119311307530437)) (lf 3244301)) (node (node (lf 12416458901) (lf 8486367050803601473564) (lf 12416458901) (lf 12416458901)) (node (lf 12953526455) (lf 16443441232) (lf 12953526455) (lf 12953526455)) (node (lf 6376054863) (lf 882787995705966614) (lf 6376054863) (lf 6376054863)) (lf 3522871)) (node (node (lf 10805829787) (lf 15435874356) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 6125057697579801018376) (lf 13356277955) (lf 13356277955)) (node (lf 66527500509225) (lf 7305703376888051138596) (lf 66527500509225) (lf 66527500509225)) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 12953329823) (lf 119859653066816) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 765686708812726280) (lf 1630279) (lf 1630279)) (node (lf 130857656139946) (lf 828755801064947750) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 9887580933094851559428) (lf 100064618266676) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 1103509461450686476) (lf 1400875) (lf 1400875)) (node (lf 14765605060) (lf 7231817308207136849932) (lf 14765605060) (lf 14765605060)) (node (lf 2039929) (lf 130854232637520) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 1106006) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 101166210785318) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885001) (lf 101165002522644) (lf 16711885001) (lf 16711885001)) (lf 3162395)) (node (node (lf 10671595675) (lf 954863182198259752) (lf 10671595675) (lf 10671595675)) (node (lf 1548445) (lf 972854494452875272) (lf 1548445) (lf 1548445)) (node (lf 15504007363) (lf 891797393983979546) (lf 15504007363) (lf 15504007363)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 9060401163) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 855758701360300040) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911023) (lf 882796791798988838) (lf 16040911023) (lf 16040911023))) (node (node (lf 647179) (lf 864791193073483830) (lf 647179) (lf 647179)) (node (lf 59926672416805) (lf 1103469879702585366) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972619) (lf 8191120057635816423436) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 1044953873959944260) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670547) (lf 15436177510) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 1103489672657010736) (lf 1466531) (lf 1466531)) (node (lf 999920078253867210) (lf 1044916484390387732) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211559)) (node (node (lf 10478164982626875768844) (lf 11543150636) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819292335) (lf 7305586267904576503816) (lf 12819292335) (lf 12819292335)) (node (lf 108203214755541699262988326) (lf 7305703374689027883040) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 13221798021) (lf 13221798021)) (node (lf 11544076420) (lf 1103463281693196296) (lf 11544076420) (lf 11544076420)) (node (lf 119310502125765) (lf 8191264170624869285896) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023669) (lf 118759605223466) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 12886007872) (lf 1695879) (lf 1695879)) (node (lf 846773498580123788) (lf 1103489671180615706) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107586627) (lf 828747003763834900) (lf 6107586627) (lf 6107586627)) (lf 3449251)) (node (node (lf 12282224791) (lf 8043555121041219354652) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 134704671473726) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 972867689532129302) (lf 14832803997) (lf 14832803997)) (lf 3244337)) (node (node (lf 8117414157133615890572) (lf 12214255668) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118384) (lf 6125039683181291503624) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 909815091028377632) (lf 131407143297191) (lf 131407143297191)) (lf 3424615))) (node (node (node (lf 9740205152082650513412) (lf 1105960) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1035923583015338118) (lf 1103509461182251016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 6493920523659648335884) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007253) (lf 999917876343980080) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 1035937874518523976) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 1103512761327796256) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 7305649324896429572116) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 14564139157) (lf 116558702215196) (lf 14564139157) (lf 14564139157)) (node (lf 136352328261814) (lf 122060287156318) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967062686) (lf 118757322784790) (lf 14967062686) (lf 14967062686)) (lf 3350935)) (node (node (lf 10671579287) (lf 109963377180726) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 738665111048454152) (lf 13624729795) (lf 13624729795)) (node (lf 16712016073) (lf 8560081973902582349860) (lf 16712016073) (lf 16712016073)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p33761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e543d0c8170f41417604a82fb01cd1bfe03180c90dfe2054373807d000a40ca82dc32901cd416603190589f8303247e081548f2f032437f8703102a2014373879720b301ec003842e892b025c24a50578132128a82ac06f05fa039a828c1ed0116414281fc063207d414e1a78744a0a3044c1a78fdea087410c24a504f80720282826c37502da0db2825c2fd0c954126375874ea08b12a403183f32089411e031904588a610c27bac0c91eea1bfa820d0410191410e01380e6a0831c0c375807ca07f001c03d47098e12032281ec06302a940ee3068484a0730d2413e47939eea1e4a81bc6eb0f5d1b5603186d4a06b1bfc064503384be09c23fec81d0ffa1972818c063051200f403c502f864e0f8a816c6eb0ebd40ae7dc8080a05303cc14682e90e893e9e1e3831c8e8b018c7e387d10e8a09bc00780051f4d3f1e03186ef0e363f1a3bdc7f30ef5409e15a832ca04b3f0c3914fad802a03247d686d08ea71f443a950238602190a3c8c8050f21408612b825b203f08dc16f479d8efe1e7239ec73d0191407602b82cf203708dc12a47018e02032280cc3010c8d405e7fc83cea02b040c19650139fc2086a808c32705bd3ede11a8fb6a01f018c075809d00f6403637586f6a017044c0a950098a96401e26c85650a593e4e0378f92854302341504ff38cee3fca802c63d0c8d400e18983cea003018c07981e50436054c7e187368ea31fcc3a84fff8f621dfc37e4ffd8ea61f4437d4ffb82060b541964fd98122040c16a8fd89ff3202c3c24ff785fa09f2351c6a31feb1ae4404881d10351d263fc87489f3303247cc807a82cb059c0b283e08dc31b843dc4f9385fa3e4a798cf310b193fce34186a29fe30c343254fef90561f1e40e87c69fdb0ddc1b7480b901a202a383c70701913fae3e187db10611ed640e87b49fd31a342b586c8904f20a44138f789fcf0c3c32746dd81fe1b727f2c30f0c951d360648fad0e991d2e40a874a9fc708bc2dc82768e8320143a04fe18e6e1bae40286ea9fbb019c1468fdc9fbf01940648fc102b11d763a6875d06313f7601d80788deb205c37a4f9b9f360c62773c65d0d723b9c3fd46e58dca1b227edc6770dca3de27ecc05701613f360468067045e3f341518fd78e7e3f5640b874c9f7f019c7e6473d8dfe205437946dd8122013405846db8f3a032436e87088d9f1cf43a286cf0db61b9c3cd8fbe9fa71c0c06446d581921bfc38186cf0daa1b9c3cb8fbf9f7e01f27e8c0c908621c0c7e7c8050f2d3f3611782709f970fcc28784369f93044c36c4fc780f2000c0a9475d902e1d727e2cfc101911b6636c80c89f87201438b4fc18e2e201438146d98db21c123b0c6db0ec13efe00384308e2720543894fbd80ca00f40798fbb80f23ee60648f999f321b9a7dbc30900de0d6413e4fb58fe61c9238ccfaf0e691b6636c871902a53e8e7d1873c9f6707ac0a94fb1902a1cf2390c8170e413ebe40a87929f5b205c3804fab819e0cb27d4c7190fe61d0a7d3c15300f23e963898fa3902a1b9a386c8170e193c2e04b8f0a9f431b6c3a24f9f90561fa640e87e884bf1d1406486db0e0d095e12b801d04bd3e76117826e9f3703243ad8f99902a1bfa7cbc5ef0c913e5603783091f2708d413e4f918d061b1c7c7cedf0d413e3603883f708853e2e00f803304a93e2634586c70dcb209c372881990321ae27c3c5ef0c8d1dde33f84150aba1402371c6e30eed3e1611f82410ce53e0e33e837d0d651b8637088109f0319fc3604f7f881212927bec6850be21a827bdc12b03153de634186c89eef20243b3c81d0ecd1b7e40586df0f0a0f227bac6cf1ee71eac2674f718d2210a42894f6f8cfa0dec3594f6d8d3219f41bc86b29e8f19f47a34f6b8d1e1b223c0c7810ee320a43b84f6981ca160a7b3c39f1dd93d9628f8f429ec70e7c7b0c67d1dd93d7e2ff86469ebb156c3604f5b8f6a20743ea4f59842e0f2a7abc14303b11da63b483cb0dbe1e127aac82710521d927a9c3451e231ae478887688d4b19dc3524f518ab21b023ffc7ff0cb93d3e39787b7901a1eda3e2c7c510521caa7a6c7b31e9720a43e24f498f8a20a44034f478bf61aba7a2c10906593d0e33e85ff0d5d3d0628987b30f7b20a43de4f3f87260e5419f82b29e7b1cbc79dc80d0ed13ce6195832301cd3cde01780310b4d3cd618182b29e67162c798c80b101a1f5a797c68f07560d42796c67909a613ba795c239046e0e5a794c393072e025411b830505653c9e04b84bd07fe1252792cc6108a2315a791c39d072d3c8606780d30af93c7e26182070af93c761d086c0887f01c421f4f1b8f323c663f987189e2f110478ac5c50b9e19ca789c0d901be00d2788c80d103d3c3e11c823b0ce53c3603884bd087d3c2e25f84949e1301c43578697088d3c1e323864f06023c1626380e69e0704742754f0183fa15f22c7c5670b1d3bfe06680db044d1ad633e86b49dfb03841134efb80d6041c042457f80d611bc042457b8afe038c2bd4ef98d720f2440d881d0f053bde3318ef58ac23bce1d286c09de3198c777c3a31ddb15843604eeb8a563ba635c87c51dcf20a440c4ee58bbe3b5a771c11d024e0762770c6c71dbf201c76ec829104d3b6e09381aa9db319dc34486a489cb138c27280349daf08f418182849dab152c2b28ed389b214aa350c6770d41) (ReplayFast.packedGroup 6 0x44de7e9800b04e144d604784b50fb544ce048810101cd44c635f849ea25f15642a2512d87ee117c21f47fb8b7a1f843fd4d9980b6096a6a3cd471a9b07ac8964d479a9a351c0f98d989a9b07c40f681f51a9944b60f781ed1ae944ae37a8794a2530fcc22a912788624496831807ca2470194287881d1e360562890c04100ca03b488e8815223f1c4c379511d836a027288dc2eb078e0eca88cc03f01ea0a6422d807ca22f167430e5115807e113c2189113a0c601ea29cc5391db544462d68634a21f041c2bfc0530afd44360f8834f02a5011607880450141442e028847101094426373807ca20f00f403e50878b4a421a882c5230af9176e018811b023a111c2eac5d50bb619ca201c403080219ca881cfa304e144061a7900b1f5209ba87fc3d7044d43f626a852aa1f73cac12d50f9845640c487bcfa304dd43d62308440a1e712b43ed50f180da081407350ef87a60cb2876c3d90d81438e01c845921c543ae01c81b1013d435e1e1839f21ad43a62a58800a1cf0c0419650e5895e3dd283cc06d20f1438e7f1807aa1c31d4c37d87f6a1bf044c0cb50dd83da065a86dc2d70d8143661e190d786720e5a86ac3b901cd3c161048f04a1a70fac21750d18c72039a867c3fd08393c161868f04a19b130c22250cb8e1e1bda864c70d0271431e261843ea18b1bdc04f50c3807201e2860c55d0a0542fe019825a8e171c2c39a8137043642f61a187670f060f2285dc461087d42e62e58446a16f3ea413b50b582aa42ce78c801485b30b6436050b187ee10fa857c34906fd42b63ed87090dce1e7403e8007085d42ae33e86c0a153143c0ac50a7841215f2852c3f7088d428e0128254a1431d8418e509f8b52111a84ec55d0d81426e375807c9f9b3f343a7509987d610c284bc4c501cd425612a823b0c45424e1fb84610839074e0e980b0a1230c341e1507b8a261f0c32e5051827213b4290504f87ee1072823c6f501410ff61fe83fb0ce540f60f787daa07701e481ccfa51f6540d625784cea0670d0c1a890298ee21d923aec2e7056e08b43ae82a2a01f207c3ec858a9fc71ba437a809e9f9b1d047ce4fcb83a61b027decfd505490dce7ce87431e323eca1b5c36b0cd60dca381c06f0e0515d60fa85748e2f022438b4fa780ce40ca78bc0711e2d1b6e25886da8d9f01a43674f0983ca3ef2414c2eb1f4d2096047903a90470bd4828482180d23f8a40ec4b31f95206e044900e902f19f4784481583ca41ea382c06b0e0920360389038900b079481e47ff83ca40a23fcc4ab208d1fde044904e8feb0bbc7e6407d80c601f203cc06300f101fe031807e80f7018c03d408180c602020cbc08b032d09be033826e8143022405042a3811a0a8a0ccc08b03310676045819c886701a4219443180d210c204ec089013912060478480885f01a4217443780d210da21ac0690869066e045819a84e7019c139427780ce09da138c06704e109d6033827482b301940ac415580ca05520abc06502ad054e032815288ff023c23f4483811e120a04fc089013d0d1633d8344868f19ec1a344f58cf213d2279c67909e513c633c84f0868719ec1a142a5811a0a92242c08f090913be33c84ee8fe720343ff47df901a1f7a3e0c80d0f811dd640687748fdf207440d472d903a1cb2369c8050da51f8e40287e28e1f201438747db902a40d2366c8150d991e7e40a87ee8f1b20543cf478b8f1a1e2a3b7c78d0edd1cce3c687328fb31f6c3ec47cd8fb61f323e1c7db0f851ee63ed87b88e631f6c39847ed8ff21fb23f0c7f90fc11b5e41486d68fcf20a43f3477f8efe1fda3d8c77f0f611f463e887f48fcb1f443f247398fe61ce2368c8170da11e3e40b878e8e77205c39d46b9904a1ae240fc8230d71206e40d86b89007208435c4801903e1ae232ec8030cb91fee400865c8daf1fec32e40158dae0052369c6d300291b4636880148d9b1b3400a508d81e6018c846508f83da0bc41d94f9d80ce3e727d9c11300ca3eca844c1e321113fde0378ff69e6b025479a4ee580de3b9213ec06f04f90a160378284850301bc140427f80de09fa141c06f05050ace04a82b28d5f19f435745038cfe140a220c0710881058e03681628163024405845098cfe1422282c67f0a09140633f85008a0f19fc283408580d60212358c67d0d611ace33e86b29db7024c76d41ab812606aa221c0710885111603884449e8f1a5c7a34f0d87fe3c3277dc0511df53b5e0378ed6a11b404c03c508b856a0952844c08b022206bc0cb50878b4600d23acc7f90eb13f7607a8fdc83af0e8416d41d583ae1afc0ea508585d603e41e38316a1070a1c18c500b83da019c1a7900a8aeb15cc2ba8fde888f01c422350819f861de283fc1fd0b051d461ce83948e4b1d44392477d8fa21df283ec6bf07bd273e2b589ce8f531dfc3d4471f902a1c7a83dc10f02a541e60fc80e6a0ef08d412d4fd188a23f4283ac3070c853b9e0358051010914a629485251dcd1c162fe808481931c14064507382e20dd2838c107004a007481cc46901091c5e39e80a08e231fcc388470380c603240318703100a1c5c81c8152a0df0ad418c506d878e086a835c08d1fbd41a62e98646a0cf0d3c36c4a478ad6291a832c0e7020604240ef50639f5e1b9a36dc063011e1b6c82250618e421e5281dc3f320753e761778f9ca0bf)) (q (ReplayFast.packedGroup 6 0x248448285510b161f4c76e86c50b7216b472b517781b6037c2c183a722ed4aae0388e94a2ef1a0433486c910621f642c585490aa2152c2a9890922ee2152954c6990d613116198868f1ed620ac41687670eea0d0c1a8828905163112953c3ab1ed64a961e492a38f1620ca615c28718554a861d280af05c546ce1d291b2a53f156c0d181d89c971d9c1a24db7858e0cb26b3c55b2449343e19c837491ff0a341448df4842701bc035821311fe244449088cd0aa2134c34a858b0faa1f5c3da87c109de144c226844f182d084e038806f00da4a7c478883f120a231446c88a90bea154434983311b6e359c7258d0f0b160864109810f084e1f5c7e0877507520d4294fd2a111de154494f858aa54301c403785f50852392a94fc4d30fae1f047b888f8a52b2304462929511854a7648888cd11ca22dc2a883310b161f543eb87dd0ece1f043c58343050e0f2449084d30d2a0d3c28a529b80e201ac618828d1cc94a6600b9297804a096a94ac55109a63dc42c587bd0fa5487635e921ca0b31bb43cc845320b1446e0f3911aa5270ba47d346cf8d9e09c2948c66d0ce2091a947c2b3251b0ce4945c39d07254a26115928785ee09c284dd09b0f5d1e463c887a2a50b131422052838ba64802940c6410b3a178a93fc0d301a2190a87fc10921fd49f608881b3033149ee7c2827c9ffb120431a87d10f4d1be615c86f9032e000c0078ffc8df31c9c7da87530df20a84002809ca4f3149c0ce5277811a022c60f838d17ad3ff61738ffca4eb01940f98706a4e7101c339527185de09da937c2fd059608f4159526d83e20562935c0ff01091d5615187550efe18d2916d22d0c6946de1cd91b6a4d301bc13f802b01cd499e29687c5037548961cd86c08a3314643bb46558ca61954912526583f6476a8d3c551234d498e2a585670a5549861d280af05bd497e1d583caa4bb387c717860d1c71496e01c8716a4b3200479d8342a207440c03e52578cee154c8a552558f7a145291fc097012a48fa929c097012249462ae84a2a49f22f4099886ca49b099c3fd491d8ace2472925c0970126156c2a152498d2e1ac2923c3f31f594916015827ca3bb47742c65243a166205232ec65d0f7213ba920c561094548fe3338622a47b18a436351858fde461291dc2c3101148e63f788091fe548de6768cdf0362320291ac34524671dbc40986a4a463024400c809500564872655c3a1195548be1988344a45b1f44383522b910617cc49f5229916a093c441522789aa13c2910c0970126155c910522589e20d14911c76f0f7548862708544a43f035401481628b87170c339521d84b60b82894c4b1225148461709011803200ac12d4cab8122025480841658d7e059264eccab19393616344921c9957484467781b31955327664e8d8499c31dbc670521d86a6486e35286e3102548662b3852ca42f00e403d900d0fed485611183e08dc31b8427852138fe620b28b3d1671001338640986a0993b33840da8c9ca42306bc0d88c82a41f0c0c11e827ea41b116c14b89a8a4173e940a9520985fa4802161c67b0ece1fbc16183469f13189c3158f88a40f090c1228672a40b3b542b287c70faa1632901c08d05ce1c1a900c23504fd47fe033822b0d9943d61fb90f4a3fb04241ee832ca3f716e421a51f982263f02259c08f09661f6a8fbc2991c6d47d617a81f51fa547ce07a80f71bf147c634586c6a3df04240fd80e6a3db04248f5c1fd01cd47a62628444904f209c40351e78cee3fd67fa8ed8a227444c21751e59fde14b28f1c101191544962558453224a10d23aec60d0eb93ff615c8ffca3c308bc7fec09d1ffa0a8286fc1eb21bd40de81b84cea3bf1e2c3e751dd8fb2207a8edc095060a039a8ecc61f1e4d475e087811318e9475636886e89f8301947e05049a0920a828e9c2b923a308bc15051cf80be096a8e6c05f0069472e11682bb054147262cf869b0ce5471e19283a1238b02a416f51c3897216b421851c181ca034c13f801d010946fe0ff811f02c5467625e919c9f8b07947e28156a37b0e9c14f8390a377194436251b99e761e128dbc3b506720e428daced91dbe1b228d9c561015e077a8d8cedd0d8944f61d3913ca35f134c27851a789a6469a8d6c56b1fd246ae2c691a98fb220c28d3cfe909e21edc41651a58e5a1f528d1c4e10eed468618283c2a33f1384280519d87fe1102779c67d1de5466e33e839f0d8146662b391978a9616328cac55709c2140a7c0c39d1f01464e0d1912ea3231384283518f815e12928c6c559015e068c0ee518b8ad616328c4c33107560d4a8c3c8030fda185a8c2c80922c9460e1568f22a2db45b42785181874e0e4a8bfc559092214fa8bec55b22ed45ee398881ea2f3202c8b25177834615028bac6830d4a201c76e91738d8a45c63148646a2df159c297516d8f722044352516b8a6245a626a87c922cf1edc27851658d061a928b1c40d0f1e1eb28b0c8090d49457e0a38506a28b154c8a24f7f9efe13ba82dc32120b545761ce86c08a631534298515b9ff20f2a8acc1430a05455e09981bca2ab0ab430f515382fe07628a8c2ad0721453e193864aa29b08dc159514b9fea1a928a4d13b0e5d451e10683e2a28b022c0449143842e06ea8a0d009227f44ec3e4513d841a0f8289dc80b0d4914c626a8530a273019c3cd8fcf1f42) (ReplayFast.packedGroup 6 0x35fc17487ff04e20d247674d138bd601d4109806f004a36644458d079c2e33661448e4e988b17ac6678075188a05fc0388ec0988b333c2f5817f08aa037c6228ed08bd733642f584551f523512671c767068d17ae06f80db00e2160c69a45e78bd6199c2f34cd980ea01c46988ccf00ea336494c8d0099b301bc684806d19b617bc109828919b2345441b888b1fe619144088d410fb212e417b8f090b2133660378d09051200f469e806d19b6084c66c83c511163fcc40887d90b22162c0f28553211933660378d0905d203d4115828900da336c06d818519ea07943ff903120a60d243738d251f62424413885b91a81333e03a8d1f199e05e403a8e9a999f01b403581910892084c29084ff00e201d4661ce910e23113c74540758892084c038806b111e01d461892ab1d261c4468e84ff0a411c4603a8071111e01ac6188e93255601b46b6806f1c5a132c26684490426036c095803b021e1c4437386e90dde1c4c37a870d0ec244347408ccf198633640c490ff035a414266cc06d00e235b4035812b00de38b40668061002e399494d82e906320ad405884991d1e023c3ed81eb0312070c6ca4ccf80d601c4618803b01b6027c3fb81ad036a06cc6e38d95071a43fc72d82b91cc91c460358071186201bc71690312532381203ac88f00e201b4954807519b24ad46be40758892084c266888f18de4aa47118521030a132c06f80db00e21c445d48d3519e613f42be8523199e01d400880030226338c29d8d2f08fe1e8c3d486eb0dfa344c04f8c8680eb01c467981e500de341c0308017004a36846438d232062344c67f807504b246cc4224d238a46079403780711a0e036c03086e70dda1c4c38f8739221a054c0cc821b1a460d2467183c5212214ec69b8d2f05ee44d2689c06f00e2341c00b802500f240c41468cff1a26385616a82589b43022401c809f0dee1bcc3758fc30fb601e41318152999f19fc03881ad199e321c0d88ce30a76128a667c0cd002e457405847118892084c266888f18de4aa4711852109da061422c80db00e2008c01d810f256a377475a81e509ee13f45d58ccf0e2206b40d78da1093214fc0d5471180de01c4724803b01ba04e438787110e6e1bb410d90311fba0f1470a8ffb1cf12eae0da8baaa56b31bc2248213111e4aa471185210cfe061406f80db0afa155c3608557019a005c1cf92b525730e7405852b580e2128c29d885f1b0f4ad46c381b319594ad60da81af1941388e22c844901be036c0388027002e388c759857d232a1072954c17718de117444784cd042601c40bf8ddb00e201bc0bf8e4700da35ec95488091fe62512954c1e502561d9c4588347068a40c419883352415491e24e90daa47720dc3ed51f98d061b12865c4910c39419e16b832ca0bf0d3c17a8fc498df223c035807125512f9e1098520911f223c6374be1a0be11fa447c44b08a6084c06f80db00d6223c6268c2f189e2f842be84e10aae05fc2834be180d6112c2298c4d089214825c9c3f308fd223e2248213111e14845c94b9783d647e2447c88f17273ea4711488f89fa114c33f84cb099a1b041cf888e972320243b38342911f17bc27e92ad0cfe1b0442f80db019a089c27f8213073a033400b80b101b601bc036806b00c2008c44790cb07060e240d58be117222e2c5c98b8f172e043c04682f103ca419a5f0c06f00da01ac0308089008206d45f98bdf176a2f845f3853b021e0bc411781f1248e2fb2447c55300d62e945c4821711d2223c450923b1fe54ab633f9224a197432c5c781b31791432e0da81af17192eae04f90cb027121de41f8fc08427084c43b92b90d5a4ad428e844900e201ac013801717564ab46184bab889201ac013801708a6112c5d552bfa55630c295ec7b50faa4aee2a8858ca24f004c0029126a573084c95a8c6f9f5231ba95bc20d03114ad643b92b38a3e23e2958c027002e107294fc39f253d4abe1d0832707cd4ab62298459083a3a225d5c41d185d2ea60388ba908a611646934ba980e201ac5d5844b17514aae22984591d113b2634c83790d6131be038806b18de3b2422e8c5898df114c2288c6e9c4701c40358c6908a63b1243bcfa9042601c4037806b002e00946348e551d8a114c43b828904b6386a43bc07100d6388c43b52a99f52316288ac3eb2229388e2ff84789bd701bc0358c111bd60a4c71142139f52084a94ec287051230a2767c0db00e201b46bf8ec1069e16e475690911d9d084e1098ecaa52b01ac63450bd86f621e446288a9051a0a241a7834d869a42f28bbc3ab1c793ea606f8c4581b6160a355c2771f520562109c21301b6037c2c186ad1d39084e06e80db00e201bc28f851d22ee0df4355837b02fe061443f83c3252a4aa410985eb0c521a3c6224213a53a084a622c06b0d8a20c43ec858b0aa2235445383ab18894aa6038806f1186231446685510d1a17ac2c58629236346c43e952958b52084c1339294a2ef147428f92a9249245dc94a88cca2ef492495480db01be160c28e851f01ba4aac8bb83c31d0e4abc958869308524ab2958c3ab11a54abe1d588e4a2ef036c06f85832556147435886810d2e45dc95692af085224442a8858b07361f541f087b5044646bc4318133116d4abe28e851f11de15442c5839b0faa0f843da8223235e214c09988a4a55b036c06f858300de))) (q (q (ReplayFast.packedGroup 6 0x348e119807100da1c2c6a8810f00de36bc5f58fdd05d21b9c3a58713221a373c6918d49195a361c1c691d31b7535261198beb0e1601c469181ad00de36bc7ee86ef0ec20ba414680f5019a005c83780b09a4701c40368d51021e01bc6d78fdd0dd21c3401d813909da3764038844908b24ac46ea4d09873e0762385cd490e162fac119844900e201bc0368e891c8a35e473a8fdd051a0ba4760883717cd332e038806f253638b2385d0af0e1608cc09580dd019a34241e98cca9a1311241198beb1a92348c22c8d090e16367c6ce810f1b260f146c74d9f80e201bc5918eec9b3b01c40368acd1dd9364e079803b00e20794800821b069e1cdc751870f027213b49584d238e1635245f5823300e201bc0368e911c8a35e40878d8f078a0f4c69190009b1f04ac06e80cd199746cc196470b861e35245f58233025601c4037806d00d601840c58ccb1d1239146bc8d9f21be079408780f300761c8c38f86eb0e1e3f0c8188137221a2054198870a99972fac11984491d1220d4038806f1c8a332c17a82ef1d4e0e347314ccb80da01c46bc806f1c8a03cc01d8017004a2f9c8188e1104aa0ad416a82c7199647847314be783ca043c079803b00c21b9c37487130fb61c34402813909da15a45f34d4997d608cc07980cd00e201bc0368017035a06d40d78d491c8a35e46658d9f03ca02c415a8d8f1fb20b2c7088e63206208ac17790489b1f01b40388d7900de391473a8d8f1fba0a3482986e71d4e1d2c1c691d11cc5352611980db035a008c5f584591a9206ac0da8d0900e2364c54b8f509b3715642514d939a122fac6c980db004606ac2ac807109324b343604d9381b6008c0d585590892127c89a86c09b1f01c417482f505de39bc1c68e589a9306bc079807100de01b40308ae11b0e363c6ca8d491b36079424e84991b3a109c04784a91b263f741748fb89a132fac119812b215e37dc6848099036a0754744806f00e2391442292b9051a315c1698e749a1342bc03890db1bee1afc35e8beb0466342474492b980e201bc7228d9f1c2206bc144839f108937de03881cb1bee436e7448ccaa15f08cc095806d00d606226fbc233036a01c4744839f073a0e244248df71cc5072e066801703964ae26fbc2b9057637da851cfc3021e205413086d2a11742bc8904df78d7e1af40388c57186237da833c0dd019a419a75ac071002e009412d8b0c98af005c8514c3181ba0334876832c97d701ac0388c3118ae2fac62a8e898b1201d268ac1b51a2935060668017059e02c269cc08d045e1b42693c0411a2b03b404f4c5780e201ac0c28c569a13005c01282d904a92eae0768baa9753189c8a545eb8ad6084a119c5eb046601c40358ba91d6a30c25d4c2330bd62ea25f4c07100d62fa45f7844b17d53406038806b1a02311c62a845718b534065d78c51089631925d4d2db175133962258c1097332e742258b98984b30942258c26988b01b40358bbd08962f0a5d7c45118892ea60358ba917592e962b085068bd72e9422c85eb175e01c4748817f1a611ffe1a787fe99b70af40504ba580e208cc2f58e89175e05fc69345eb88a608cc0388cc3175e08cc227845302fe34a2119d2d7175e05fc5d292dd0bd601b4119850f19b508ce5d285eb25ba12dc96b8449226a2ebc037806d25c2115469f8cdb1a1207cc1198c8b093a126469c84271a2a023c03092d0884f037406690ed21b60cb2119c449226a00e407584271a2a08cc876806f1a1203740668061065a191415a8d4105ee1c5a119c06f1a1201b466d80db00c2008c2b08559030a06ac67a823319c9109e075803900de34240308017004a0a3417484270e2e422c68052e180d62eb25d2cbaf25ae4b7403584530bd616240c28ba4a5bb4b5c5d785eb00e24b746988589030a33ca96fc4fd0d814b7696b92db82fe2eba96cc0db00460e7c0d5423381e608ca96bcbaf00e201ac96b84ff174e34742298d1ea5af112495852cb8d0e1a92119c11304652ebe2f58071256a2ebc0bb92cb25ae3b02965c17700de01b401292cb08a6393c6bf8d990a1e385c1448878a5af16246ed52d58d424b4e7bb8344a5a303d414682e90fb63f04373800300f14b3e3738078975f01c45d78d3308a634f25d7c06b175d4ad603892b51d26114c74d52c9a58e4b22966cb6908b22d82965c06b17e2162463052c980e201ac7928c6aa58f114c22a8ecca58b08bc7d351cb85de472a961d13516c93efe1778fbea1f30a2487c52c1904e3fca95ac06b186d109e174822b057a1c5c05084270dee1d0413852a9850e4a4a89ac027002e19fc20e50ff83460ce41c9508d8bda24827d4c54d244d3b3e6e484531b8d37566e984531ba93ad6617844b186939e61448e069cb7114c75c4e2398ae368675984591d8135164048d378ece48ba691c34f1d4d344e038806f1c8d30ae760845d1d8d08ce0d88da0846308cc11886d68bd701ac2f58c2b1f522ec2683c7991f9e3c647e9800902a931162268c4a985717ac6224c179856305a667c869042e23a2622c07500d63184035807502fe30d22f5c5eb188a05fc6674c45988a17bc2f58075004a344c7f9881110261f643c585910b16154c6cc806f1a0e348a697c1431095348e079806f00da35fc7278e1703ca00f41158079211a1b9c1e28fb11a460f24692c2f520a5348e0378e4f00da) (ReplayFast.packedGroup 6 0x40745cc429d8e2a0a7438043d9826e0f5438781851d122fa21a6c7370e6a3f0c3ed829d884a055200ac13707aa1c3c0c2870b04662fa468086ad002a01ac35e86bf07b2419c618834d1731005603581370e1e0f540c28be9002a0a7243fc3d307850056385806b026e1c3c1ea8d010c8a223c1ed86ad175e06145f4830f089629e43608b95002a21fa5cac06b0112023c5ce849b18b9005611980490e160fac25c82f703ca04dc030801521463f4c10a856110d1223e633844b18a50a767448c4a802b043c1f580491fe6203c3a4829d0456005478c8b9487b701bc0358ce5181504de3858453089e08cc01d83d50e1e061422483db111e2ee40798137173e2f6403c8427253237aa5ecc453089e01bc71f810f01be036c37387130f1a2fac4028e510842109424c857d1c9a148c23f4b9f81e61124227845307b601845cf929917ce2f642138e7097cf40c42138df897b301845cf8449089e114c1ed803b021e1b9c3898805084212642138e7b1bf2023c8ff4b9f83ca03cc0878fdd051a0ba437386eb0e263ec44028429084a44da09bd29901e61154229803b021e01bc0308bd9026e394c5cf8e1897b303cc22980df01b601bc65d8cb520621b9c3898beb0b06334a09bc6ad01e61124227845307b600ec08781b5026e2f6403c86e90e1a41425eccbd91bd504de35680f30892113c22983db0076043c0308b9f026e3f746fc8bd98d820f64618834d856a422a09bc1b501120794079803b021e018437386e90dda2f9c389870d0e720ba417a8815026e0d3410d4b9f81122e7a5dcc449089e114c1ed803b021e01c403780611baa36c45dc8caf011203ac94c8da9173f08ac5cf9031084247525dccbb9253236a25dcc06f1b6200ec030822b0932109c6ef8dc1011e0fcc8ea8fdc973f08ac144808901d640c437387131f6247fc0aa8423018609c2447c3d50892223c44ec4fd2561223e385845508a6113c1ea870f08923aec356855d0a410f6e89a8b6287ab08cc1ea870b089e00ec087870f0256112406d80cd00de01b40358027002e223c1ed850f17d61c54492818b0e1a0df411388d9035a04e485e84ed083a39021edc70b111e11241ea844f258608cc229870f025601b40358213031608342c887dd0f160f6c44e8cad0d8122760378e4f07ba39f4146888a87b7083406d80cd07b623a411383a5113a400c4454b9597d64434960488f84660f54385845508a600ec087812b00da01ac7f9818b102208343ec85910b262fac2a8855321921c5243bc3ab118920ee4058ff287ab08cc095806d00d6062c387870b2592223c119810f00d6318425583d501be036c0668061044e06b441d8877172a03247e08fb50a1e4a5486f8f0103462f625cac06b18c207cc637488f80de01ac60982e905ee30a43228c6c90ef01ac53d80f101fa2e7c6148cad084d20ee044808b173e070c5ec43d580de01ac609806107ba0f546148c4105d203f41a781f10db20ddc41d470f8e1608cc036806b002e00943878bb9021e30d4255888f03e6143c43b8c23198601040238b951c2a2fea661c06b0e1e1124119806d1772043c61a870b0956112c617888f03e6143c43b8c2319861c5438690af256201ac0368bb9021e01bc60480db019a13b409c81ad044e0f5c1b58c2d069e231243bc06b00da2ee40378c0905d203f443b488f8e1e01ac385888f1869330e387806b0e1630d4119806d1772043c5f5888e84d30104044810f03ca345407686f70de63f0c36987db04d2054a387c70f01ea1c2c2298e670e1e03cc075870b08a60334038801719862d4c6628ecf093a1b0416b81d28e1f1c2c229806f0e1e38c481892991c0d1c3e374870f215e332c119870b08a6112489a86f50076125c24c8cc5013e06b49128efe999708cc385845300da35bc087806f1c624ad4374870d0dce00ec22480611d32023c1f991ff1a72381c72e92b109da13f409c81ad1a82128a5f5c1f30a1e0552387c70b089e114c745470b80e22fac387870b25563a42385cbeb0e1e01c4119806d1ada3a4407b806f1c5a01846898e9503e612b43858e6519960ba47ee923b0dcd1c2e3878beb046601b40388d6d021e11243858cdb1d2203dc6898e9503e612b46a48b4f01b603341eb8227073e4b7c9584d4980da01c46b6806f1c5a01841b58e8105ea0d3c41d86d89a271c3c0388e910ac601d266dc23300da1c3c035812b031d1c3e3858beb00e21c3c6bc8e771af211246a491350e1608cc5f5803b00e2033400b8cdb1a260a347ee86e90e764a64709822b093a094c15a8fcb0161336e07a803b00e2344c7ee86e70dd21c4c37a9299199a01c404f80a10366336c15c8d511b160e346f94d79830a1c2a04ec2bd01393546038806d1ab6383c087910c9a931c2c5f58071030a3682387c44900e21c3c1ee80dd01b6033465686c123fa0e941134d238cda187a656c0db019a1584113470fa26a4b32385cbeb046601c43858dc71a4636fc387807115ea109c24e8d788e1f01c401d8cad01d635248628d4900e201b46a8810f00761124387813909da4ac46bccdd308b237626a4c071195a03ac0368d51021e01bc6d780dd019a361c6bc8dcf03e20bd41a7910d20a61c6c144877d1b4e0ecc1e2832d056a0b1c6a48dba9af30374066807107a60e346dd90271a9301bc0388daf045e0bbc07590e10541)) (q (ReplayFast.packedGroup 6 0x33b42c48d209ccb04cc27a9223068d23be00a88ee9cc704cc72c8f4f09e9396610b81b89ca702140c54de5842e3792720c1331c81393604281889c8b0c1c3244e41842e164c8d281b89c7f04cc10b8aa29c2b04cc10b8cec9c2304640a44e0f86fe06326fcc1f7044d37de2fe90749bb30bd438b42d185a21564244848d012e0ad41ce81a9071e0e3415486c11bb236fc6f9c0351bd7129402f832905c5377e57e8b870b122dea6ecc65f002e01b4037814906ea01c4037806d00d601842529135089222c46ec8ddf1bd604cc4864deb80de01b4035881b109a29c4534834f14c1377e55c8ab5155a2a9c52f84ad01e207d417a925a9bb32a4c52e8a83152e2a6454e8a85151a07d407b84b7021e143c17a8fc085a3156424480a905a136fe15381a701cd0b4616882cb1b7d37562788dd38cb60d126e7c80b0e5d36fe04b86c1071a193c32583070c8617f46df867d034e089c1ec8dc19b622dda6dfc3e303ee039c00a88f89b771a1c8a54db195f216245c04daf86fe2d526d4c54f24cd368625a8ffc8df30bac37c409d81f202726cfc0f720b1367607e831c9b27019c8fa4d8f81ee44926c5c1f32245361e25c91109af30bd488045db898a176a36dc0f70db530c60848c309aef07bc93c4d6d897247ea6b4c2ff23dd358e020911c9abb152c8b74d53873e46326a8c0f121c5352e17882a0905303e4414482589622092410c2f310412076034881c903700e440d458f8a96163a66dc55b19b5325e2ab8c96988b08fc6224bc380be2f0a5d5c4a9175535261018b8e8e6b080c39a4d15808234526a0c561231d34e61d58f6a9a4f08248484d138aa246ba40ac06510292036083880c8fef03ac3fb470b8b8e1c2a680c04d24d514e6101853899cb16e43674cdb8346150a669c1a31997150433883969987131c65dc30701cd32d6261912c995f3cf41a24cad82560d1a64bc1a3177131be11a827c98db0ce41b64c5d85fa0a0a62bc02f0036096a3cbc797000200348894c5385060c2c82541d38202074a622c357050130c61ee8226985708d41404273a24e09ca614c66f0bd1309e07a86ce984b19c41b84c1f9f4a01ea608c2b721091b3e89386ce97ff1ebc2674bef898e429a5f6c22f24e12fa602d814897bb2f747924be7872e0b1c7944be397ba31aa5efc9e9144e04cc4bc4bdda58e30aa5ecc133234d2f2611582f504dd2f0e163901a977313842a04bb58ce60ff42d08034975f1a0c7c786c497570fb423f4b9f87860e6c1cb4b9d8b964a125ccc23d1e692e56025845708192e3e25f889d8a761602447c5a3091e187241ec95912c2093c4b5470f855a0b6a385c6670cc219b47c2842785fa09fa211c1130ad6159c936902503390f6e02c80b0839716e4943401580da1c2c00a81cb07b6114c6bf43db80da01ac5e241cb80da01ac00a870f0e16072c1ed818517690f6e229806d030a354a0e5c1cb002a1c2c2248423089e20f4360855d08924ac41ed4423802a01b40358422846715840ef41cb8e1e0614036806b002a1c2c11981cb176a108e7448bc28397061435f86bd00da01bc01d84531ac64a646ae82891aa603cc81886e70dd21bd40e58d69084e30c464b82b52239072e7d8806d00de358c11582e904e2108c04e8c970396352c045811123fd02760da809c907b01b489a8aca89fb0a341748fba87b701b4622844f08a635da1eac55d0a0d09a62a684d509dd04de3628edf0d4901d611592a8802b0f542248015113a0f6c82b870b04661c3c1ea8137002a0f6c134818500de01ac03a8e8917bd0a7636f8ff280eb1c2c119870f07aa04dc00a83db04d212ac2249135030a043c035829d17da2e3c047849d00ea13340f9850f1f820ba42138be2853b08cc385870f07aa04dc00a83db1d1209a62249135030a01ac0138017083a13f4134888f18ba2fbc5ce829d01f220f214ec10f00d620f40f283f30962023c06f80db00d60184174834d053a143c3d08c63220a11fa447c06f00d63042134c0170892009c20e84ed021e01bc035804104d22eac5ef426980d601845f780410112043c0f280ed04d2345241ec427184d0f6e00a8497107a0f6a134c6f70dea3f0c14e8155018e1084134483d8892005489a870f21da037406686c1073a0cb21edc01509320f5409b870f030a01ac1ed8089173a3a245c743db802a126424b83d5026e1c3c0c2870b046604ac06d806b00460f6c5f78be3171e12ac07e883d03e607ac5f98bc90a764b640ef81aa907b0104035806f17be0ba40308717057a4a645ee43db802a126409b806b07b63a245ce47358a7606aa1edc1e5026e08cc087870b00de01ac03081b501da349c37a8e89053a30441748c2687b319fc290434d83ca03e47e04015826e1c2c035834d002a02240458b9903962f5c2258bd2802b0d34385813707b601ac00a8c2505d20f54387818517d203e40f28233021e018414e83d918961cd41f580491a711cd603580611896307c1f580490da208ac5ff82cd18ad0d36385813707b601ac00a8c2505d20f54387818517d203e40f28233021e01841ec8c4b07d6012439a883d069a0a7410d8d390da206b40da8c1f04562e646a08bfe907b01ac046808b107a307c5eb838d07c51cd61ed82e901f201ac1e38c3f24ee01ac625804907d607941ed810f00c20a7437a8d390da2307c1158bff1a2a) (q (ReplayFast.packedGroup 6 0x108e168847d1f8a108c24384c112ce1aec24d84970c96191c18785ef17c6337c370c6e1195e290c675897e995f33a410b8987195e263a674cce919db295426a83cf23be498a370ca17144a25d450f86e11fe5338e671880899d7085c674d0171fe51b8626a81330dc1337e2f789eb13e632bc4fd4cd789aa498a657c4d524c61a0c7ee4be3861e038c069822709820aa41538f2708fa17ec2ff85a7241e335c6578cdf19d2289c4bf8a3d147e2f8c51c4ce999de1a9c3568ce918da33b467884d50ace498c67587c90f8e1a343db87c10faa33ce27785130896162a677cced19d615ac7628ecb08963af2675ca45130629242b38cea99db28ac51889790ad633ae3158de499bf285c677904b06721a647818672995f288c65786a70d5a337c674c38b078619cc1b8812309d5337e6368f48995f28cc5298a4b14ae159c6574cd793ca27a44f9896b13da27dc5f1c567042e10a46ee49678982121c07180d301be192c16584a5061e0e748558fc508fa089c66b896721092f765ee8be292cf10244b38ff90682337c94583a71d9e1a0c79283c899bf0654731898709aa337c2984967942e0d0400d896719d24a2a4b3c3a712ce25d2674ce112095339e76e8fe899bf3d342774cd7859612947e282a91e4e025c01a81ab00ba105c02982a7073a42ac36086470cca197c3308601251617b41e1835906ce0622657c4291d89259e09991a7143525962b392c088470b447e2809708fa12540138031003e052480e8caf061e0b2c19482c720b6361435d8ce912ca108c1e0926506fe33ac6798ced130e263c68c89728847078424a8031003e05241fc82a9054e3c9c23e82b5251e09f44b3820d03f2335c2118cde92cf33ac6738cf292cb11f44b383c112c9259e15482a708fa4a2c947832f19ea08344b34cf58416052c8484ce9892a101c1638027012e416c19482cb061e00c400f8149080a0a9c6e68e15092a00c400f814907f20aa41538f27251e33a450b8cf3947a3bb45004ce985520a9c13e81e108fa0ad467481f919de108e6788ffd0266159c21181851a8533c65048a450ad64a9a677c975143e27f450d8133245e414476a4ce9a096339e6738ffd130d339e099821719de339c6788c7719f233d46798ce9009603c425680691bb1412e4ba8a1f20ce04cc2b38cf90362323a7a4ca53141a3bb62b392a69b9b12542028407065200c400f8149004e0a9c793809713d627e46e68e15871643c4339869720ea191c2ff86a9010a49940c44dcd85520a9c945928f065e19ac13e8dcd0c8e17a483a4dcd8bde17ec33c899d13e627dc4ef84d50b2e1a2c315924c9b0b12541fc82cb094932be15482d1092a007c12d847d05a23c9c7e28495004e101420383f90062007c0a4901d073a0aa484582e3012e0a9c0548caf01cd25be76e8d3892cb2794825896912de258c4b28d1989aa3b647a4926299d7285c4ba813313fa35145124caf873a0b8c054809919d60834932928b065e259c6578cdf9472481451e4caf995e261c9028982995f04cc65781be99af287c9028a1a8847348466b8cdf1a320eac211496793ca412c4b4920512cd33ae0f082a9054e361410583a707160f0413e837f1b9a38548518eed0d0233ac4c3898f12e6159c8da4ceb8266085c67c8cf319e233ac6748cf5095a01a422582e9214f03f47ba4eed8ce638fc77684d5130d37364f289f31b9a25aa6c2c2a9054e052c102928b251e0cbc1bf90911b0a385650b897f147a373610b85671b9936168518e15131e36144b950a392ea33b60998ceca12327944fd89df1b0b0eac6c2508ba156126c12d82e2a03b0b4424a803107f2101c2028fc51e4e11f415a8195071e0e340d580cf03c207fc0fb901d05960b1c7298cfba116129435d867319f6406e50b8ff992fe28f410b9205147133ee3408031003e05247fc830f19f6191c80d9075130e47247fec567254e25ca67dc5ef0c8a33ec4c38ffd131d3fe683389749c830f3c7fc86a099f704cc10b8e411cc631dc6798cf919f633bc67380f1009601a425b82f90e2d406e099901b1cb1422e23e908593ca412c4b54e53892a00c400f8149080e101433e86730d2e41d432385ff0d4e394a80ec2d105520e7480e9059a0b20b8a833c13322d6287a82cd0250929415e7a587d2a0a33cec3e4504b93e627b4813c2172409409600f825aa03b0b4424a8031035607dc0ff80cf071a0e3c00f81491f8a0e7424d8704a0371cbc395880b1e9614c43528a549f9725d450b8fcb143d1c16325864f0d8241d433e865f0e0a17341ba900186fe06227fec5311fbb3d243504fcb9aba1f148ab4da993d627cc4f2896b09aa085c2b38da89f8b0e7415383271f7212540138031003e3f147e582e30552096a7e5c3271f72025c054849b01ce3c741dc866525153f161c681ab03ee0f8a7dcc4c10c950b461688ef78ab2068c77b8540904f209c35245bb885216ea30cc5970c5618627c7cfe923524aea7a7c1331a250b461688f3d8ab21504331915c9e6b1a1c8b64f29882e1292792d13b0f093bb67678eed13063a044b94eed8266469c2788ea714053b3e4c78bd9149935166a28ed89d4f1eec3b7922e9d470cc409992d31db13a268ad8ed89d033fa476f8ed89be703340548df29cf707dc0734e7780ca3f1273ac5b1175d39c61bb836a9cdf00544524ced9a3e) (ReplayFast.packedGroup 6 0xd1c1a28659230e0a7c15d82b722ae3be40ca83a707313bde09985551dee3c7679d87b71ba93bde10b87d713a215ac95d4ee98d4e37cc708ce1113f13a0610683ce9c23384423e8e810aaa19e42ac8489012e22c44df89df13ca189c347839b244a42ac331866513f615040d387ef10063ce441587ed1dd218a430a91bd0d8d3ba633c86490bde48e2740c5550cf226fc4ef83ab0c4e3e2440087ef13ee202c4158f250c523b644fd85fb0c8d394e1bb8c6c9c23155433c847d137e189c40187ed194627dc34d8e1113f638fe2fd8e1586f61ac2708c69f0aaa19e44fd89bf17531a0c5d44df3826615545c84deb8d062b7a6e9c6290c9536fe187864c9b5317f43234d8586620d0a669c55b073e334a67dc40524e533c640187ed1945332e4e389d9194f0e6c8554ca58d6217ec2ff8a309303039406989809947165c315861099430e7c0d18541193f198c3604c9587360ce41da839293030cb47dc485582662e42353c6a70a920e7442a8ccb0346217e2a8855312fd2156244848d0d4e1524570839d2156025c15382a91dee37cc64a8553130221540738dbf10be0e9c1e0897b1d0225c264ac5510d4d2e4632a8cf08ed30eac3b443cd8e661e2c10b839d1e460e440ca83a722860f3404c830f05bd2b8e2fe85e68b4f101c2d34ae189d206a42a044f39ba613ca51bc5fb146d2b7e33d914a95b715ac95e8d12921b15ac8ee485f8a821c16338928a8dc311cc02984788d4f0e742ac82d119a60b621aec35d03110b6616886a705b20e74370849b05be0b841908c570e0a21040718201092a3cac812484183564362382c391072a0cfc85e825a8dc31b841ce82d10e0a08044204705873a1c141c846e1873a0b443708841872e1c16332915c8dc30e7416886a705b211f40ca90bd03560d041c883a7203611f41688841005e217c382830f04b60b8404c86e107921e0c4c387c70a61217e12d82e101323f2a420c02f0e0a0c3c12d82e1013227944b586e1842e450c37083cc8e0b315c16d42d9873a0c9c16d82df1f72126c16c84950cca00c47918391040206aa353c2d1073a156466581a703520654244848d0e0a1a9c486839d012e416c42082db05be08e404c8391074e25fc50b8f5922861b8639687828d4f0b442ac839d19961c1442f86a7002e384477f86e10d811a9e04b82d1091215641ce8ccb034e06a4246905b10820b6c11c86a70721259e1988b9091bf06141b846a7a0b63fc4353485f91620b441ce8097091a12242ac90ab199606a40d3870510be0e440ca905b0d4e0b7c18680990c9a17bc4f288df228625aa46fc72f10163fcc4fd485f873a0cfc19c90511083416c01a80ad05bd1c162ac8489073a025c78e8327238e198c33282db05be15041c880ad034e0edc94b80e68dc3217c71f88de8d4f416c8e280e685a3210435382d11c2a3ba47bf890e8d4f1a9c4208f2705a21b84059800d017e022c044849b092e32846518ca7193e112c26787af1f9e1bac217850f194a32540598001011602240b9807b17191b8635388411e4e0b44059800d017e02ec05e808b12ce361424a83f9094a0b3c325864f22ba41d42e68adf15c22b8c56b8adb0b522b642258287227210c2353c8411bd6210485e8e111e7a436c1c782d10116022423e87050d7633ec0188127023e1254260864b0c8e0c3c2f786a70dc236a2353c5fb0bfe3cdc04286730d4e062a67dc70509363cf442090db217a0e341c7802705520b4405d808b012e0ad40d5803501c607fc7e282c71ca6101c202849709363c9c23e8cfa9f8b038c154839d20b11c1642090bd1c223cf486d838d071e009c1ce82a7012e259c24a80e707f207fc25282cb0e093cf64208fc49bd7033c86448419e7a06a42ac8489091a0aa41ce82d1012e210401a8dbf015a37aa2f8c5f70be226e2892c2171bc5448e67186a4a23b196430b413f812e1394280850307f204fc01a5111812e0fe427f8035034207727bbcf771fe5440634685730dc9409e813898ca1c71fbc4158fe8a1c3038c1e150db83ee089c864c1ab01a600c424a50c58ad62912813ca23204e292a85ec01b003e06ac0718494a15f0fe484550a38aba106c8af5091874242aa845c51d0a01421633b89fa9f0315747c05067802a240a469c01511a5414642588a11172227c825c2171d130eac7444901802a240280ec6770cf622e280bc51b0eed3ff60d482a90aba36fc01a80a91ff3106c2524f4d9cc63fca75ec12b0689009e0138ebc88470e9c36442d185a2108c70a8ee91e9a3f7634180af074a158423e85670d4a202440887c70fb235742c68195041a076a7a6c3a50ac242ac7bf8a429dd33ba47ee8a3d0d0602bc1d28a1f1e921a9412488091026398c17187670f16196c18783451e9a0f3a774cee9229d3f761d28561215629527bfc4d508fa159c93187c90f8e1edc3ea858d09e23d36106812b23653d2635288091cc61d9c32d83429e4b1a3c1d586c69ddb08740734ee9898212541fc8d409d9f08840ed4ebd81be1252731c56110121ed47bf4e15815e11f44f58de593e613542b08cd70f921edc7bf4dd98d0644fc66b4dcd875a1c5a68cc36f19eb07fc08f81aa99e31a94677c8090ece1ed46ea4ceb9daa3d3468947698ed248ba674d16919ad337e7748cd6995f1ab45f24be387820dba51bc6970bc5121e2b3856b146d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae4767839f14a2029c2ae802708fa3d2420d8499027e0cfc5d4868313a63f7689d82d89e930e7c2ae867708fa406c33891651012202c3f782d90c4e274a767c0a70aba19fc8ae8f4914a3029c7c08fdd14a2152c50f4a518d6e15740138f2708fa152c767841b07f2126424a813f0d0613043528a37101228243f48ca314a2168434d90189d9f152c35b855d1e4e11f4811829f17321a0c76786690cda138c24a8a45098215ac2f68dd514a13b3e35b850702561a947678808a0470e7c34190230ce20e441d386a5100e204c76e878b0d92161c1e550238aba406e0a18506a03309e42f6413f873e444409f4e4b8d4a141c404812b1c953f762a589868d4719dc3514f7d874e0e5235cc4070d71390610b8e408d73029c33f855d22ba1ae26e7c66f07211ae62a9847d0d72189c7bf89d3042e48144e84ced9e621a92203c0a70cfe155c912840690a739646e78f7c880f029c2038ced10a53d6678685e699db325c449c553131d214e0538ced080e27ec4ec8627144a325c4c7867b042e2434526440799da224c7ac80a71fba459464b84e110a61adc404883d0fd21d9c2ab8ae1192e138433f809708fa0d1c6c28343025625cc19785070836328c203898a9fbb154c4494f59814e325c458c55312d5224e67680a71162224c0538c971e9337ac6e6c62712c1224e4498f7f19e719dc8c248939bd613842ab8541032a189c4498cf1842e1a0c35288091022204c39687d90f1639648a1858d0b263d6409884ad0ae203c46e648b1814e325c4b58ced1942029c4f28677103e1cc4400880b09c2155c2a0819515c219fc04b8e590256141c20d84151db222c44f489df1efa0ce420389f690a7005480b885299db3e04053407581f201d251bc3ab1db23a2440385871dba3daa203c69b17690ee602f805b0a0d0b662b387c9105a3574168cf79032a4602053c2d1148233b416c82d1014e009c79380971e9228dc67885fb0c8e33cc26084950066101c1dc4cf1873642ac2a4847d19e128de7a48ced05b20b440538f27130212540198405080e3f147ee85fb0d2e28dc2f4863f04f93fc631383131df13f7633e8f6708fa25f4678c9cd0c4e33c2676cced05b133c633d8cf1147d3f1633e83390d3219ca1dcc2b3236e193c1958ff7077219ac2f443b98736039c15983b90721272e2a589ca92fb152c2a9897c8dbf1b7c3504f9f8c523f927c7cf331fe53e2619c839885b3029c1688f49147a290c2a58deb0c4e27347ee82d89d030c3c7404f4985a227aa6eacca31f3e337a674c6bf09490b461688dd50cfa33a47b3898c9bab0b440538dd49bcb11f46ec4dd588fa294c6ec8a5a85a30b4467480a71baa19f47b3847d0cf2261c4b085511f1137561688ced8cfa45742a4856105b1337e315868b0d8932b619887fd22c10b4616880a708fa32b466f854d1bb23e3a66fc47d0aa23e3c5d489d2995b15446568ca10cf2337a656c551194219e48c289f485a332b4193855105b20b449304cad9baa37941ce80a708fa154416c82d1015e4984170830f0492289452a8ced19ae08343e491b31e7632b26f2c683073a154416c82d1015e0b8412485511e9137562a880a708fa0b640578de499d337540538ce913f1332e6658a2299d31554099847d19d13cde2ff86b499d333a45294dd59e6e15540d680a705b23f1431385550cf220043db8f3b026637527e5c19507293f16099847d13a633ac4e84f8f8cf2276452a8f898c4e337a7bfc627138d3cf632f86610bc53cde0538555035a0b64650867908fa20647a58f36908306ac4204f378aaa27cc26a852b0ae627b2420c84107293cae2878c8e9e3b093c4d74ef78bfe147c35a4ce78ad61b12650c627137d1a9e1c986a5074e339c40340a7814e1a9c2ac8ca112fd3b3e3b387e9223a0d122ddc5970c5616ea708c6270d731a0c92b46a7814e1564353847d1c2219f49128a1713d6154c520867b139a189c40187ed19461ae43c58a3f0bf6085c7f383ce9c231a9c0538e111d9d2ea633d8ba89d9f029c4f54e118aa629044e686271bd6290a679d0190c9d334e811864e994f1f643e187b90d1a134c2b58cf28c5f0ce434d8370869b3a9c68942bb8ad63e3a053c0a7057615641a68ca112ea329c4c7434d814e0aec2ac834d14b6466c4c6434d814e0aec2ac86a708fa0d321a9c6991c290d3633c834d073e068c8558541149a2764338868d0ad615443138393074e1b921a6c67912d6263c43089610aa2189c35c880310321e2c3b786e30fda3b74651898b0bf61a5c358837b12e60cc434783ab24be3c941a9834507923fa4317862d021e0d32053c2bb014e1564669496792ce3b62669c98d0d060e7c0d186a50a82292c40386710ad63b741c983a71ef1029e70882bb0d4e12242ac8ecf0346334c2a08671073e0e4c18282b3004a029c93281d902563ba62a88b909d9f19e44b085511751384615d8559194225aa053c0a71d9d0aee3538e11057637cc2ac8ee914b6329c5114ee98266332e4eb82171376093c80191b9068d0aee3538e111dd20aec09985550cf2156466586271e3a2002665c9c31996251610b8768857704cc2aa86790ab2122404b82bb1996189c40086b91e761ccc77b839b192a0ed48558195034e25140dc8f39228d3bde4d3824f068d0aee19c847d1dee19e42aa86270d721ccc4008f3b0266) (ReplayFast.packedGroup 6 0x2802053c519073e029c6798627139a270c4e889d309a6474476c492b86720cbc338855f23c225a4528854b21461a24497892b215e104c72551e1930214a45708a02930326044df45298cee36ea28cc5290d723d8c4ec89fb0cf6189c51291e10672283c34783ab2362295482c8518a3c33d8c4ec89fb0cf6189c294839f0c26295482c85671efa29328efc4af05e60322880c415093d3df626c881f22021f341d38f7d0a5947462b982d08a0f104c2834feb9fd614528e4c4d9238b0b4435251bd89aa0b4640488070f8e3b74168852ca37703ec7ba48278d06209a8dac1952281394e8db8b991ca6197c7b34d67a30e198c6b351799fd245e44164ff5a36a461a56fc55115bd195e92a8806814f0e7c0d1855b22d2195c05346538ac64772309c4e1230d14a67fa8f63148619e452d89d90c4e15441cf87ef105646ec52a86530c26182c2948a4ca3770e7c0d18393074e3fa452651b986621a3c3f951b58cc63d9a8d8c671230d3fd63328f66930319dc3138ff513be260450151af862626f28d2c0fd099d32b63448caca3431a5c2fd86b0931313644c4852ca0330ce480c8c6ca3371a3426c857323ca1b22055c0ab0465410e04b9042a31f157c9124ffd8bfe3ff27e5c19503b138fe8d586c88d970df490a45298a9620647a587ef10561a347f490090d9614a23f3c6971c7d1b2e1d38195065e0e4a309c5670cf21fbc309882b2375184e2b3854b0fde20644158f4b0fce1b2c8a58613074e3f2a8c6d1b10b19272e2a889ca939f159c4e74f559a723d546c240a7814e150a871d0e31471461e0d1839f225e45f424486570b0546162a8854b1479338e67187fc8b7b099c2de49899312145267dc4c119f6125284bc071212d460612789baa2f7361412789a8a2e7100c2234ee19dc21a928a0c687228145b63f7882b22d945be7a5852ca2db1a342b591729ffb147c7fe516ba1b615128b4c39723420e4a516c68b1459454e0c29152a2c30c4c953515f81a6160a8adc7ef10561b12799cf330d49452e26a9218a28f093c92c513f86621a241a8513b86260f2289bcd010311195e06a8656a24f15ec750511d812600848645111a15e0e42297c54b0b16415c29750db897e160a86cc677247143261c98395012a42ba862c093012a0e52857c33f068200d2845c09301220772813cdab078e37ea7a9c67b1ea5406e17d82b29ffb0df435a4fc980ca3f227e5c29f1f953f762af81430a361422671c4d10cb6338a7bec19507253dbe95286c69ca70ed47294f3f849e0d0a75ec57323f139662f485e51007131421f465781c2082479f46538a9620647a588030fda159c6ae9263032a195c32986170dca0a7c7be4deb825648d2678c56b175d338e75e85068eaf0e7c3ab878507920f3c1d3820d0722077c14f80990589332e2ad81dd03b212248994ca3825608340ec4c97849e3612570c68915bd295e3c183ce93830af41a349898f821f224c0c68715bd25be02a80b09137338c7f945198ace1b920dec027014e06f428c86b908fa226c8138a529137154c2a589888a33146452d839f0d7211f43418a531446226c2b383390d4a2834480c96f100d226e3418fdd14a506f601389f9037a029c64b8027131a1ae42ab867f22ba332c095851d2329214e33d917a8c23154c72c41bd804e029c35c84e10aae325c2a09017120212242468097037a126430889f90aae13842a08195080e296c511898d0d06085c6f586a51012204c396878b22860f3c160889b19e118460d3839d20b63ff416f41bd814e009c64b855715c213842a08097091a405c4808507094a015401a833f09c2155c28384a5013204ac0ca867f0c2216843398681131a154c0de872f10161a9452d46118d7206542038a2314b6263452b88531465101e2a9898c804f009c05384070a31169e2b390c48a3319fc2ae8519092a10148574519a44a45744c04407814e155c01384e10a8242bc570867f012e1464360915d070e101c31389f50b4e1a5c33985a1006a106c84545a7939246744ea89d10ad610a428e8ec4880f029c27085570a8219fc01386c1070e146457080970b4e101c34b908b083639bc5da44078b4e11f44fb840713d9169e33d80a709c2155c2a0867f004e1b041c3847d1382200c3f685a70bf61a5c339859522e218422d3c0a7004e155c33d89c110061fb43f7882b09c2150457085a70cce1a6433f86c107120e1c8ae90af012e27d4845841b006a095c62982468b4f19fc360838707061ae423e86730b4e0904651837b18d9328e6518a211492282c669c3ab1fd127c666986469383029c01384e1192e155c57085410cfe1b041c389f10836138433f809713ea270434b8bb4938311f44e04dd58d3214747b749f5842615ac48f49f18aae138484549c18aa6262c4c184078ad63752013c0a70aba19fc8ae80272036101c4e0862713ea152c23e908510323d2c76a89f0a17b159c69c50598a962952828c0e501a60cb4325502380aa040c058501b814e3e0433d8027080e11f452a89d90a96189c40c8f4b1daa2932013c0a70aba19fc8ae80a71ff2009a80ccb9907213fe633f8f669e9315740558ff89d9f0e5c1c98305056525a62a589f2804f009c2038ca119e6152c2a98968804f029c35c802697530cc491a4a518a96282235cc67f0aba489209fc6772295009e0538f81080e)) (q (ReplayFast.packedGroup 6 0x22de2698512914b17ac45480df01b6160c2b588a500de01c4724806d1afa209c74a834f06ee227a452c8a90ad6037c06d85830bd61a7c037806d00d622dc72a8c151aca229472b8baf097201bc0368d6500d630544548e6f24ee11ac1bb8e511c861a7407b85a922292296454850d0d3e17bc22a88a5115215ac28d919f114d22de3408e75116e1a6c44f92c309a6143496488a6a59b18a409b52c980da360428d8e6e9ceb16e473a52c3904e0d3c32b92caa2a701b41a78d728bd7454c45c85eb11514af6036806b025604cc0c4822310d14ad609981351fc303cc10d8fe100f54a664028c14a2a74a6495a89251226134c2a88843078a1a0406f80db00de01ac0308023002e160c94b92bd126e240c2908449233e11ac8a986c90d8a0be469687d50fae1ed43e387c11a26452c93185150a2604d40f584b1258e305472880f71f31454e2a8806d00d620ac41887b50f8e1f64689914b0b1a04ac0998195041a21a40c483a30ac2454a481c4d30aa201c4037806d00d639546c08ec5258e20ac41887b5194e13bc481840908e94af694c92b5252e037c06d858312262494334807100de01b495e8e551b023b1496192c78d021b24362834f0b72233c34d894ca57b4a6495a929701be036c2c189251226134c42183c50d0219a403580610046005c290919f08d64b0c36486c51a5a4af43ea4d2d85f215442c5858d095e03ec0f380c90fb61ce4373821b035a04cc0a48bb1100a34b2961c82b257b1ed4689813322fa21a28cfc55100e201ac95c882b0f6a467c27752b98d0201c4037806d0d921b141d386290bce39c434e52b584264ac6954865f0ab24892954c56b0ace2462952c01525354a6694c82130ad6197c2b389190aae489294dc56b11e14a6600a89030cd2405a94bc56b12494a3e2b588c499db154467648919266455444852878322063c1118148a4f3155427a527780e201bc716850f1c69442601e91ff221147568ea807ca4e7143c1615271864e193a935c80924cf1ed479652658d3647943378374a2a30e748a8525ba2aa0ab46e752598dd601ea8cfc40908ed444e1839207251d44062ef8e4a813b010404e4d9d85da3672842c55d220125f62a8897c8e1f0e743874d6381da358a82fc557233d367e33d90849a0f019c82f46d980ca1b6252bc0651a0d27060f2916e900b116401f807a8587367c2298f19100a004400191128583270416082c314ad27063f788010f063cec4e083cea4ab162c8d486c8a49b0c9418f80e6a4770c048f65239842e154c2c652238ace3daa90cc093012e1512768ced11d8a115463452058c7e19328fdc6690cd604a288ec39f0126025406a80d721ae447237cc0ef0df147d639086e8a3df177433951e58d3617a24d5c5b11355478601a81a12191403e2b5900ea3a318dc30f51c9812602541cb4e5f9cbe39a415c8cc6a303025c8c051c58b0235248d8c2090725463e2c18542a30f03948c3518985f60c0430f4fab81c23eaa8c3c0d3065946061fc8034a2df043c0aa50e3864e0b8a86acfe50791428e851837e92571a3449550bd86da428e0ba83749feb0c2413f4f7d861a190a79ac68f23112e5e2878b9699b7040c66d4eed891a127a770c5b92229067e0cf83c1043a057c1054e9f8d360cec3394981807601ea47fc98117f623fc6f44e83849e0a6a729c1230ce5336e93f864a9997336c74e433b8676394a4c0cccb1301394e19e80349c970c2c13f4d678d063b8209bc683026d356603392d099b73a7c3618e8299970a4c1438c08994730ec611ce6d051a38da529c4d90ae63dc24e7c0af2481260671088ff18451e5e0348796823b1dd4416411b82360474339422184423bb2497c92f1c420a44611496984ce3cba052c0a503b524be147829918110ede1db90d48ca713542a6865292571a2c527489581a2033c1e1481997f635646f48df51c021ffc6d2475785fe0f0a353c3ab0791194e8b788188c271a347f586c48a531a342b984d923ca1b12053c0a70a52152c2a88a530c262902294cff91ec6029c52d868314820e7c52584d30ad614a419c8653238a294a329c5290672029c5208a4b09a63d8c52d839f0346156c1c983a70576328c79a45299ec6029c52d89d7141a27e428cd18112cd029e05385190cca3bba28cc5190cfe463c05345198a323fd48c24519814e394c32985190cee1a9c313852919411a9e32985190b4e19dc1cf87570d4e1a0c1cf89eb13da134c8e2475794122b844f946a795c23df450146539ace029e28c80a723620ce433886530abe24ac31388951132428c0a18507215d194e33b918519e626043138529939a270c4e889d309a637643038cac814f146405386b70a92152c2948613143e274c34186a51016050c3ab8313136d14a62a8839f230a28e40d186830d4d029e28c839f014e184c294862713a2274c4e78683239114a66798518814f14641cf80a719e6189c4e689d113a6134c34189cf2389029e1cf81a30ab60e4c1d380a70c4e27344e891a719460aea053c39f03463b3c01280a707260f041df83a7230e13442ad85190cee207c87187b909e204ac0ec8ccb041a194c66d40a78a32029c309852914a2152c51b8a1e8a53029c3098519073e14a431389c313a2274c2b584d905a23b62294c6770fde14a44158a45143642f450140a78a32029c2a88a17146e) (q (ReplayFast.packedGroup 6 0x36c038806f00460e9c43b839b028606ac43c922f07261d943b7866f1dba204c8fc86a10c5217cc84643ad80de01b41d683a71a1d0eb600a88f100e201ac96085ef08f10cd619992a90426407406f80db0b060cd41d6893701be036c2c18ea109b21a34109812b0286108c4678331245e1d9476e8f4b0dae1b1476a85950c1618a423e861d12a1108e10980df01b6160c0bb8377199e378a1d6c335252a1a3409580db00e201bc03680231d8a39546c0850d25860eb40d681ab1b463ecc38d8fa1104e448c1448bc8875b1a340378e5500da36040388ec50a1a4b0c06d8023028606ac6d181eb02263ecc38a8721032d0cd6346821300de22e445584d91caa4b0c44f8d2f01b6008c0d681ab192a108a199c0df01b6160c038806f00da13841d6821306661a3419a88b91d8a39546c0850d2586227c8ac884b25ae108e77f912511410cd627082d1066a084c3bb9066866b1a3427085570a820654095807100de01b47628e551b0214349618423085a48d4413833505ea07c488690810765108e03784e100da4564426833925b20dd2199c21309c20b4449288350d06138445485570a820654095806f00da4ab446c82170c221da4199872b118a0cbc76e842306e910b68a48610875b138400a877725350cce1a288350eda1cc430842d1909217ac1688591108a084c421868100c221641998863122614842a884d30892144c3e187c110621f5c36486c50b1a162c1d683af095e08647ba435d8a36419a199c5eb05a2211442488590426419c28d8849108a084c16885eb0b22037c06d85830666219434d894d085a0d24037806d1aca216445c884300d6244c1ae83a7075a0ebc1b5818502fe36d46868219025e1b621aec2bb234e38f4106812b06b9219606e80db00de233c1e191768667037c42480db0b06211410982d10bd6164445c8843203a1a0406e806d00d6218c48985510666233c1e183ab254e3d546218d750576495414682e90b6f12ac784433389a61544421868100c20d2434d894d085616e42db86c50c2620ac41887b50ffa1f646898e570666163409a924290c717ac168884504262124833851b10b3037c06d858304261644334807100de01b44818ec51caa360448992c710621f6491c915910d12126168884504262492422c5eb05a2164406e80db00e201bc2b589250d321a5c1e1928f12420eac00a929b0a3e3a147548e3b0d5216c4757459191d2211410942d18bd6164416888458ad623622c8c59125520b422c8c2d10b22085c2b1856b1091164616885630b22154c42288498cd220d2422c56b05a120d68be88588b231a0435288130f160f3c40887d90b2603f403083cb05d607d425686690ac620243968591002a3dd22c8d14510690b462f586810cce037c06d86a51012201c3e38edd11de0b4434d85830b22239466f813711ce18a430e847d1daa124446d45918d021a9445f859110221f6491c869b0692201c76e866701ba033400b8025104e04dc1d783ad0c52230c43d889110c6211466f886522aa231c42448918cd245f243dc0dd019a005c012893110f6337c499889122aa231e189824f065a09546fe48c38d4a20443ec88070f7a20243e3854b09b2450476a858b0a2a022c2548fc8917f1a0435288110fb248e433586691096209c1d3839f22fa0e4c8da88aa85a31a0435288071dba22fc1688d39113d0b4606f88ef01b6160c34086a510221f6445f9239002a17ac335866911aa230442688d311861544269839f22fa0b4446348d5917e1a0448086a48b23204c3c588110fb208642c880fd079d137608784dd0a29234e036806b0a36456477f884d03160cc46f548bf91de17ac340866900da01ac45088bf11a60cc447988d50a36456477f8f7b246923ce34f86a510121ed4036806b1a2633b409588f291df17ac47786810d4a20443ec869f0cd201b403588a9118a0cc491a812b1ca2241495d88f3841a4002477c6810d4a20443ec80150bd6199c33480df01b61a6c49088d90b0623c409b862b24724b74314892310b2146c8be89050c3a379448c487790ee2362452c1a3107f0e7c1c9469d88fa18722f5c8ef01be036c2c192b1114a17ac34f83c50d0201ac0308023002e23cc6a685211ce21a742d486a5100e204476e87d9104e04dc95c846b121220fc696890492130f14340866b0e3224242a584d907360b42738d2d91ce13536036806b0046005c8cf8d4d06ee4a1a6a6c8c325a62312479c0df01b6160c33492df202e037c06d85830d3e1a04037806d00d600543528137104e23cc404880710220be41d3854b09b245043e387bd0fb239c46a68ed50a2a144c2c5869d118216a41a786db18294b7e96e851b002a23c296ec07100de39547628e7512421a6c462919fa5b6209a8acc55f22b123be4778557233d4b6e037806d1caa0d3c6c052d9874e209a477d2b1114a17ac47792d7876a39c2477c69f00e201bc34e92d911de4b5c09b52d98d3e1a74038806f25a6005409b88f125af18a457152d38d3e1a742d483c50d021a9438cc4d30aa2202440388110f6a3b743de87d9194e344c7968f7923f2144c2c5858d02660fac0f384b901f6086c38c84309ce301bc0368e70a5a301c40358c590b7231c2964c133245d467e32f9224906b45f441a4e57822a043c2784e51802a405c4784e43826604ac482851b2329) (ReplayFast.packedGroup 6 0x46c2481c5590a7d24064808c1718052406480828d051237fa480cdef0526389a47cc06300ca01a45df48f3806600ac012801d073e444218bc87705260c5a478c67f0aae1b02477c56723f123a63468feb0d91239e269868d1fd215ac7f5479187da12043c8840c91cb017428048db9e5a23562698f40917f16748e848b991aa22e445f48d98c6e445a0ecc6bd0d76076246ac1b5117d234e2d8884c919f12e467248cd81d601f2463c8c71c1a39b41438e36918f231c14a828b1c41231e6fa828f1bd123162ae850891874a8c92f48c18cf215543f748bf995206bc64d48b98366360a455c24f13f522a64ef824f1385229e92280e690ef00f443b48a18532020244fc03d00f52246089815491173c3c6cc487b83ca3f8243cc52303550c5e816831690ef0a4c03c486987e612c42184865807201ea431c23d060609f242cc4bd07fe111a426d1390862212e00680131f4d212625d84af0b150d56032806706a921167e186d309b645ba421c491225d20e61858282906b15948cb482f900e4b2a413c67b19591ffe25484ce8fa740a46c247978aa647723b4d2130d911c662ae84a48bcb16742f246118fc220ba2f5c629229d16de2a787ee8b230e84817456f80be46022add26b22c91376039892f184510b61748c268847018c82043f59f0a0a021e8c5d321e90eb607e8319099e1ec43b1435d807604440d780f3033247d403d4335988a111c8b9803306c20a02199c3ff1e4e4764188c59d088d0b4625883f3085d098608f873484330f44360421383e642a20e0cd15223e2052097c5571771037e719834f1d09018607a807c802f0a24884401581be036c2c18017025e247c00a92cb100e3b747f4856b026e0be4737883910221f643de88090f6a1a1c037806b00c2146c453855109a6344c7968ced0b16145428984dd03ca03ec2558fd30db21bac9619298802b0b4400b812f123e070410c92cb100e3b7400a869f00de15ac7f48137074e18a410983c504c20dfa10cc219002e04bc48f81c101be036c2c1817f030a15ac966801500de01b4035856b026e0c446b28db5182a08c4686431180e201b42dc92d11bba35f469a823181e6205401d8c1e8433005c097891f2596201c76e80150d0e19dc06f80db0b0601c403683310ad63fa466981370c52084c10c834f0b7235f210cc07100de01b47248d650b66143436b42138ad61a1c38c88f900e201bc28d8ae31221070696588071dba037c06d85830382037c06d85832596201c76e801500e201bc036856b1fd204dc74a8e35074e18a473a836b119a2b8c46041c180de15ac2c88fe8829f16748aa412f825e27d4492412f802e037c06d858305a201bc036812f02fe053c109901d11720704467833906e107060bf812b066a154419991a7075a0d3c93b414f802e08c494b412f802e037c06d858305a20d7400a92b3002a061406e80db00e201bc036806b00c2407494b88431172419c346851b122615440e083ad029e07944748219025e0c441a483ab1eaa4a9c1e19255050e0ba475585b718850c4647490670a36244c26985510d1a210c467888b07ea3fa492a882b105a20cc3da87c10f160f241888e570a2612ac36c43f580de0e9c130c339214504be474806f00d6219460a8d0d069200ec03d812f2415053e2a883ad10860054038806f00d601841e28377119e222c0a8814f069e305495a8d0c829f053c19884d30aa22f648d3813504c10eb6269868d00e201bc036806b0a2a184c5e38d651afa1efc25c85b901e61ed488a8f2c84c305447f08c59182a0544346834f04c609847f49255105603ec25587fd07ea3eb20e0cbf319f236d46ee8d57007604bc0e0435d802e037c06d858300da01ac0c4820d13ea407494b88b906660cd61ae891286671a34421806f00da01842a884d30b1a1f543eb87d30f6a1f0476e8f2d1a2614542898fe900924af426e83a711d207041b588648463147c9524017802e037c06d858300e201bc03683330cee1a0c8b288071dba0cd42b58fe91d8a39546c08d4325b60bd42868e75021e07c40a98231216d0cd6199801701be036c2c188a9066a4aa48ca89050aa20054478916510121ed4038806b1722390c23a840909de134441a4335802a01c4037806d1d8a39546c08d43026e209c73a84b9086a043c0f887991e320552199c01701be036c2c182d10666249400a8f4311e10cce038806f00da01ac030856b0d1a084c94a8ec51caa36046a18b7f108600ec286810f031608340e08913232a24dc2a5858d0faa1f4c3e38edd04623b548048fe907e642cc80541c18a1a1a342b585510b1a1f543e987b51dba08c47968fe907d642cc88640178256037c06d858300de01b40118017004a0ccc0a481ad038215ac94a82131caa36047508177002a378c079833525b60bd43ff90f91cfe386c12a82b505aa206c66a43358ad6209c8d389128383008c00b8333029204ac06f80db0b060b444548905075a0cd42b8856f1dd24a5c7c180dd01b601c4037806b03820dec0bb8015118a0f0c43b88791ba23aa471d8c4104c603cc3cb41c18ab6037406d806f00da01ac0c881c10a8219c41b883c310ee3a1219ac55106690eb62a892a9066b084c5c8892486670b4419992a904260cd44548925075a2314211842c8b23454c71a442d82563de469b882a88470eb446286830256)))) (q (q (ReplayFast.packedGroup 6 0x1da43078d3a90df21b40488029003202540498d91197e06cc0a48d10908f025c04892408fa7025c04886bf09451ac601080d9005a1ac422347a585e21b62358c02101b2025c0488f47225a12820cdc39b2391021e335866f0bc50086043819b00421a6461640218f4a035c06a85ef0d621f4c43a8873111a211c01083c30756024404a80930732327433581850d5d0086095887310ea008406a80d90196035c45385ef10de0cc41a287651dba1dc47928f2f0c5216bc2f38886911b00b400c911c8fa7008406a80d90196035c45387a5003200ac1e18751065a095426e46b181aa035c3d28095012617bc1e186b10cd60e623d2c0d501ae17bc76480950126355c5cf866b0f4913761488299052e379a0cdc087111a0a5c14c829101ae032c00c80950056024c49f819b1f12207419682551bce0d646fa419b810e22341488297127e036406b80d50042032c2f788a706fe137419687d303361d4249fc8bd012632546ab88d1074e0cc4347903292531364296491d81d6485a476c3392391207604a809306723c8a3e9c091012a23444a7888d117a1a4c13383310ea20e741d382e106a209243e9419b81ae035404a80930f4e2e7a043c087033625223d3c66b1851066e06580190bde02147b2851f247e350c32340878336021c5cd80d700320254015809306723c8c12e893f0b622264914827f17ed066e0438b9b033616c449f47a586fa1ac20cdc0d701b2035404a80930336190c1b1866f0a49066e06b802b050a025c6078095033630642d68621129514965cf839886c7025c04a8622833730143068c18810f035c06a80950126066c043866b0d362e7a043c7a718361e940cd83a71736035c06a8095012617bc1b1866f173e38542ce85a9012e02440438095012624ec4a989290a22143c62f8ba117b6308425883f30c1a07ac2928c710bae3054177891d24a90d8e0cd80d7005617bc2f483630bde17a40cd8c0d0d621e9c60d893b0ace30e23d3c19b074e025c04985ef244235f42a3924b0cd219b433885e9181a1ac4494891710da2f6445e47a581b203542c1819b012e025404985ef0f4a2f3460e8bb71842149c40e47a58f4a066c06a80290f4e058c04b835b1865207606a802902c6025c049869b06b60d9c8f2866d0a8e1ac449d47a797360fcc258819b0b52035401487a7103a11fc3d18fcf0e8210c4226816306920d9c5f68c0a903b0fcc25885a901aa00a40498163103a1d1c3ce8431089a2f4c2938c4e8f4f2e6c0cd85a90f4e066c2d48b9b01aa00a404988ed0f363e8440e816291db0fcc25885a901aa00a421b816306b615ac61c481d86920d9c5f68bcb0a4e30523d3c3f3096203540168029003211fc3d18fcf0e8210c42248163083a0d241b3922117da304c28e893a8f4b16a45cd8097012200b400c809317662e2c5e38bc10a4e12dc0f783f308fe1e8c3d28fcf1f6a10c493e8449089a2e8c5e28bbd09fe10720cdcb9b00d2025c0488087012a024c4768d65243e2eec6be8d47103a2ecc5c58bb7178e2f0429384b707e611fc17885270f4e1e943d487531f6a1c246bb819b0136003c6a5491d80d203c47e8481d9aca35d490f8bbb03e216a403480970122021c04a8093103a317c5d08bdb184212c4178891d0f2a3f3c3908fd321be03b40d98bf302ee2ec248ec09718be0fcc258802d003217bc2188449089a3b44627851d083920762d48097005a006425b850f103a2e3421b843507d61124624841d244224725c6c093012e2f5408987991e322faa40ec5a90122024c40e87950e422f5c5e88b8d022635da5ebc09501262f340898d4c97a316a440e8fcf096e07c4034808701260bc45f08fd301e22f5a5ddc5a9012e024c61e8bd11afa2eec5f08c429afb036406a858297c30fcc258852717c220726bac6970bde1ac26b2c697185b17bc70a48ed91da024c04a8f8891db23b46ab837e91db02540498f8911a230b46ab88ec985b0eac6164d57812a024c6ab4751812a024c3a84d5787360e526a6c09501262f345db8c2118b320748308d769737355c5cd8c589837036406a8584981b035c06a809501260d645cf4b9b8bde1a5c358837b0b52035c015827d181a00646a6809518360a2c5cd8fd71f7d2e6e04a8c1b0122472c5cd4d5781ae00640158d571105316606c80d50b0631642b589289aaf09fc606828b1a9b096c5fe4d4381b2035c7a386429a6f0e7416582ff072e08040734d35873a34bc15491109a5f00d40d490c89a5b483c385861e967f19fc59f90931681339653f8ce516f5343e80687f696ff116c22e845516c62dfc5b44d0d88a62c3267cc6650d7a4722676c13312a933962298b6e99c305bc1b74cd588a62daa667c53b1e0132b635d84a4993703dc07a8b44988b40b418e4c41969e309e25584ce984712fc263861c982f1a246708d849807017c85f841c97930b5412b4bbf80a2096c11b82570d7a340477d82de97731af4234880d1a020b7a5bfc05f12652b8e11582e904e127d637a8d1492a302a4171494da0c601fa49bc0f7100924ce33f904e926304ac35d86bd0cfa19fc845924f122d249635d86bd20c9248e35d866301b248642be49218d360dd248fc55d215516f634985bc923320e462e8648922715547a94405880a14dc24a411b823600d2488c2a91e450d8e1b1827c9213131c91d49058406) (ReplayFast.packedGroup 6 0x234462b802f0642253c0ae816f02ea047c13e8aef03b22b745838aab164206bc1448958929f315c4688b87004600a482d8b8b094e253c5888aa500762e6c1ecc67d07b1253e4688b87004600a482d8b8b0cfa19fc4a78ba18a42234401e84a7173711245c6d03700f5253e468803d021a2e1c19080230052416c5c58031003600bc1948acf171a1b9c3898b9b17422da45f58b79129e12fc2fe8b7304fe023c1f991ff16492e8626284650c8d2e6e25380630cfa19fc20e8b63241a2dec322860116fa16a488a8b69097a130c2e98b7316f22c940f982f709652e364688031003619f433f889f206211244768b25083a18042e98b63089e2da25c5c0f701e62bdc0c28b52970f23440398c57021a0c9c589803d11be0d240ae818f15a22ce40a98f190dda2dfc03d80f716ed2dfe4688031003619fc224841d16ca11645bb4b398692030c05a81f121f22d7c1ac8b2691bf19f46d748d18036008c014802f06520c8419388d1010a237c322880d0bfa11c413f8b3920b6129c5aa810d0cfa0dfc0c0817106922ddc5b58ad1170a2c9c57c85b905ee03ec0f2893d0db12ce632f86650cfa198c0ad8b5506fe05ec5bf837491bf0ca400d88d1010a0c9c01180290cc2197c33e83210c8e237c31e80e702b62e1c2f48b3908ce36ba5c3c15b005e197c3328ff7170e2e2c1b7817b0302253c6e04b8b805e3fdc1ac8b54970f056c32f86650cc6061c0be836f16ff08040944b398cbe1994331892106e208040bd812891bf0c9c19088d1005e197c332827f11be24cc0ae8371030e2e0a46fc8df064200bc13f832711a2197c3328b3916e22dfc0ae818706e12dfe190802f04fe237c59c8b6b0b622c9a5b8c67d06fe2d3c2d88b209673191c0188afa91bf191c01888df15f7131422348df91a2315c46f8afb030e2c1a57dcc571626237e19488d111be061c0b9817d129e2d5c5638b4f0a1e292246fc321005e09fc46f4a2d82e22d524a5c94b0b5e16c45b8494b965616b459148df93720a2c59348d194f2006c018867f11be1074468846b14f523464688a2d064e0ca455c815d14c20d2408680230052191c4848a7d095a07cc0a9871d0f62133c0788a5d14f602bc0bc894a91bf2344516832706522ae40ae8a6100ca0d2462b8a67021a008c014802f06420ad4539804b11be29fc323890914fa07cc0a987150dea1cec0228a5d059629ac046822d0da2094c1f5828b14ea440453448df94e62ae40ae802f0cbe19943228a81095e237c2fe827f15f5237e55c815d14c20d2433e86010b52237c53a83eb08621e543cc86f51e3201147d98a5d14c6070c6fc48df82ba197c33288de95f70dc453bc18514f52346516832700362ae40ae80310cbe199433e867f0892234420e860114e6112c53a88df94f6174c46f4a2d864e006c55c815d14c20d2462b8a67021a00c433e867f14ca28b422488d1083a180432281e502a629cc2d48a810e36112c7d08a750ba629a417b822b04ed28b653b8a2c957319f41bf8a6e94ef29ec0bf8a6e945b299407d8c5714ce0ca41908a2d129e191454084af14ee1eb42674a779502297c0188023005219843328663056a3f5437a8d6314ba0b2c30f8a6b05e608b4151860d14ee12fc78580e70a76056c0944a2d94ca254e2c48a7c9277315c4a9803d1275254e07b8c57056a254c03d86e90de21bd439d87b1145a2e1c57d8b151ac60a5c54e82cb167208b41294a2d895a133a4a9caa30b122ae24a7c023005219943318f07040e080c094494b8cca198c11381f903ee04a24a0cfff099d24ee01d8aa491db0ca422488d1127623b45bd8b6316d211543588a789203483c90482e091db250401088ed1276234422486bb0d7a0ca4190864714f22d8c5bf891305c22404251494191a22dea49dc8d11276116c5bd493f89763c2249dc8d111da29e2499c67d06fe2d62497c033003e487248bc6f50fed23b64688b77030e2d4a468c8d108ae11645c18a7f030e2d62468c44911a23404476891316ce1174539491380b224ca476cce508a2117453a48d18c8e112435d86650d7a0ca446888c709460b8430d9135098223b482e49018c36199435e8071098a039c476c905037923465b3845d14e62d940c38b4c918f1aec33f805f0946230e1fc841c917b1a5c2f2c6370bc9229e008842e913322647068e37051230ea44cc89905220a2c5fd48999bd20a5c604488d98ba218c45f4875895a49ca437cf2304020e423b4c92f194516062c0876901cd1376480887509ba21bc480887509ba2fe243ac901052a0a5c1458c0690df0a3c5fb486d8d1a28b242bc1070d63014c042460f88ae3b0206bc01d00661072010c8b500420254441860f0bee22fc47e80d7128232ac44c86270cee029c0cd86b1065e451a06bc0950c1e22fc4a08021110617dc47e86770126238c06b881d014e3e2444c86b1074e3fc206bc02111060064015825b0d3e035c0658091012a17bc13e837f118e0cb4423c39d05c10e5604b809501260e541cc86bf0ce215123e9c13312251ac604b90850aa6154442b460fa4560082188c8c31a71008692980210c1e0364016831106c5183e358860f0ab21da606c80d5012e024c8c7460f92a6036406a893b0b02245c26a85670fa6211c437886d122e19e404b80290032025404988ed072a0e5c45e814911a20e9c19781330d1e)) (q (ReplayFast.packedGroup 6 0x66415a8b3715a208b40878b3902a61c547ea80af186207ec6a58b5e839f33545bb41c38cfe056c39f881b039e0b2c0cc8321064e0ad4597822d1556089c0d681c3043a2b7408890d71696352c39290dc844f206c19483270e9a07e4113474d8cfe056c39f881b039e0b2c597819906520c9c039818f045a023403182b516a62e2c11381e103fa07ec5ab8b4b095a0bc43a68d4a839f073c02a481b95de03cc0cc873f05962cbc116806310ea0a5c1448b59164219140378b5316b612bc46386e7113e2014224845310362d32463c2f3011a0ad43a587db054607840f4860d03b22d5c25f8b5090eb2bbc07981990e7e0b2c597822d007a0ad403c86e90e76094a40dc913169d1cfe0cc803d064e1cfc40d80f700f61b9c3898875152219f41bf88c706922a0c54d818502ea2a2440a8a84918f05fc54d4875903603dc39f8a8a9037247439fc6bd03320924170815b0d7619f415a844911da191430085a910362a645be873f164a01bc2e9823d10c62da41a4844f16c62ddc251918100ba2ad45a9835f030a2b3c0e08af68e7f0a2494489170e7d206e33e844911da180432286bd033209241708327056a03dc229881b10ea19f43009031118e174c4318b6b169e0d241af817f030a2b3455881c115e9231e33e8b21164e0dfc0bf8175030a0d245538ac322422baa43ac2b51a1d206e2d48aa1152e174c546828920623e8c94441999036231c43a892f01ee206c463901103320c844c08a8f152a201437887b1099e129c25684ab153a3ad48f64a8f9036231c497898101ee19fc02f825b046a2a345478aa10c8e12bc84984cf152e1ebc2dc8fcf0dd62a4e81f87f8951f206c463805f04b608d4546892f0d76128c01280f72022066419483210c8a130454f907903b235a41488a8503c234945494981925e0ad407b9216925f26044974a8b856a485a4c0c8c7103621d2497c81b123b2a6415a891c918f206c15a8a8b01d6485c40d8a8b01d6022435e82e100c61aec33e8329056a112447686010c8a2c4458c8453095e2c3475a85d309462c043fb84bd05ee1bcc82e81e10fb5206e16a88c7125e206c224845912262c2a40dc0ad125e01c4463881b05aa0b2c581808d0332018c35d867f0642260458b864521262c6424f84af05e612f47ba81e1226526064978071118e206c16a80910332056c2f789810c8e12b44848b14925f231c40d82d500e6056c33f8b0d08a624bc3228a8f08ee2b5c5798aa500ab01540a44af38cfe2f7a56bc199059619940e18f22951f114c25582d500b2260633f80af099e05243d78aa50dd62602497c8c705aa2c3422984ab10360b2c5818b19125e1264587860d07e62a1e54384ce925f0b541658b0316320bcc330861f118e2c3422984ab10360234048819906422c2c01f83eb151e2c3c497806f1dc22c02497c92f097e47b2547c7ff0c1a2a1e3d687a1090124be58a892f161235a40de84c8925f018c0fa8f98918f0b54588481b85aa03dc588419986420c9c0cc80f301d62ba47fd8a888333066440d8449118e0b545858b1112263432463c4490d7621d4588845309463c34586487588921aec46384a490370c8419382b510362c447fd92171531206e0cc815b0cfe0ad443a8ad7125e2bcc54a881b035a06d45f48aae925f1aec15a84a3125e485c544492f80be096c11a8229004a19fc163892f02b60ad45c38be9242e2a3c5468a8305de00ec03d86e70de21d2c3d882a30b12133c5bf8603153a03145438f0b0a460d725c3c67f0d761af433e8327056a06b40ed881b151e2a345bf87af0dd61d040408291153e2a44322909306fe2a8454b834910412dfe2c484cf153a129c10181d895af19fc5748b0b1516206c0d681b5154a24ee02e814890eb066416a8b0b0932066416a8b0b00b2056c33f8b0f0e6a01ec01d8aa5015e052239ac4a9206d06661908327056a102401f819910ea0b54588845900f61bac3d787350ffe2c3a39ac2d500f61b9c38f8b1102b619fc2c48b151a8202b40a48735154a422456b48d18b622c0243ac4091959066601f8ae915ee3fec22c8a89033201120ecc6bd0652416c82e80912421066692c86f682b7315c0ad819902fe2c4c468819902b605dc0ec80f701e62bda0ecc3270cfa06641bf834902b605fc08c811711a22b945bf8ad12072227a0ccc8d1033203dc5a9419982b6045c46883270652315c5838199004600a482d81d900e619f433f819117422d4a0ecc13b044d0666071815b022e2b1c08c8add18ae2c1c4688073004600a401786bb0cc60c840ec82091ad22d5c2a08aef01e6064443a8b4d12760664373822b0e262c847d983491fed21d60798031003619fc20e845f169e21d45a9419991a2008c0148321005e056c08b8c57160e046456e81d91ad22bbc0798ac7011600f4031810d006224ec37386ed0e261b340cc8beb07da06c45a78b511522111c79382cb117d24ee4028b52833307ac78c8fb502aa15940cc41d9958e197c332836f169609f45908289045635e20adc8d118ae0764552803b02b50766468803d02b70764332866302b604a4193867d11a201cc0fb818906fe0d240f08b87021a19fc5c58521089224ec03d920b159d253e880906892770c8401781d90cca198c0ad81290402197c193867d11a201cc0fb818906fe0dd413f8203089217f449d41d9970e) (q (ReplayFast.packedGroup 6 0x1e962188fcf0f491e7e22884ab0f3e1e963d791a48f3f16b422887e30bf11d8e3cf87ab23491d3622884ab0ec61ec48d2473b990205d464646fd8956322a2e1c16d18ee078c1ecd1bf18e90dce0b88c80851717242e1422788c22e720ecc1d91cb631320ecc44b089e31820e1c8b9246d06661ce886e8313158424f405581ee426c3ff404d8332013402a8a6514ee066402a8a6e82b718043234055809a01540c0818715f101560268aef03062d52026c199064e01541a48ab9009a05f446f404d864e19f402a834906fe2aac15a804d1522066455c8b531ac61bf43d880ed0cfa0dfc33f88df0a42119c2248c40809b0c9c33e805506920dfc5558199157201ac19482cb05aa34040268b2f160e0234116804711be05cc233846d158e1cec5a98b4f169a01940f2810f169603ec25583eb05e23eb202ac20d03320c9c15a81c306e61d3455c8a6100aa062452f8359224220545388a5d0e2a0b2c16a8fd514d60a2c5334055864e06643a6837314c229e455c8227038601bc0ad865f0cca1af4194832102fe0dbc0ec83d9120209fc02a8033094e111a1ecc279129d076632f866506e60c9c0cc874d1572089c0bf836f14c229e40e1806f02b60ca453a84ab00aa070c19381990e9a2ae435e8901044e01bc0ec86470bfa0f6202ac1e501f619fc04882cb00aa071c5358a63011a044c36c82f315023c144a9474d844e05f40e18463044e061c1b986bd0e9a218c7fb8ac7160e2aac1708b2f045201940878815008e3404046871508ce11b43688b4f07d62d323a6c1c3044e061c1b9806f0d76197c332832906de1cec026873f80a612920ecc63d0782076239dc187010a11c4323873b16a616245ab473b9e0a0824491446380a241da1b9c227033205cc151422796aa066453d817b156e05ec33e832703860dfc1ac835f056a2b441138b5f102a0b2c16a8715166e2c4c7ea828b845a352a12fc4c52202177c0198446838706640e18a69164e061c59041c38332070c12f828b054705d4537428b833229ea12fc1c302e628b20e1c2b50386097c14582a3030e2b1c890817d030e2aaa151c18715210a2e12f81c3064e0ad432f866511be089c0bd837084bf070c0cc865f0cca0c9c15a8ab914c229741b891210546297a113ca9b15a2448455b41c38332197c33283270386089c12f8371157234042338b5484bf199433082d50596091c32f867d064e0dfc1ba864703320b5412f80710596056c26281d90402118c5308a6b14fe298c145837288c701c404886bb009a3404231803507fe127a12fca671a02119c5894227838623b4332866105aa0b2c123819902b60c9c113825f0e760a2c533818716251cee39d8a6114d629e453a81e505de03ec25588d28e770244035804d1a02061c01a840f08e5097e53f8b3b15a62dec5b7817b011a0bbc0f280fb0956094c55d42278cbe19842f4866506e224cc5b88b07051626920e1c1c30332197c332832706e22ae4680821d88e22d520e1c1c30596191439d819904be443c113821c84bf097c151c17f14f5089e0268bb8843b1cec330865f0cfa17b4300821d04be11c4113425f94c229ac53c8a5f03ca023407d84af04a7043c36c422780ce2cdc5b58b7715a2023441084ab01f6079412f421d82f605fc23a41c38c8a06645408d0108e22e120ccc15b0cfa0c9c0cc873f0596070c1bf8349044e0d641ad821d01e6094c32282a321f21cee17782f716790a8e079806316362b0c1518b25165602340f28f1923bd094e10e80f303860c9c33e837f044e0d6c1ac83490e7e066401e815b056a23b444f86e70dd21c4c39d82a3051208ac12942a38cfe2b0c40a8fb3154e2b640e38054843b070c193867d06fe089c1ac821d06921cfc165819915da2bac17790f901ee2bda113c21d064e19f40e1837f0692066401e822702ea05fc1518af115462afc0f8810f02a63c64376874d11da2bf414b807e8e9b08740e1867d064e089c0ba82a3157e05fc551810f15e207c43a6837f0692191457b8b8b15fe12bc39242a38e9a02340e1822702ea1cfc0cc803d00c603cc1518ac903ce0bc43d28645159e2b542578fd30dd601ec402844908a62b2c4898acc8f4b1d340e1822702ea0a8c56480f3033208b415a88ed113e1b9c3a58d4a854703cc0cc874d045a070c113817f0e7e0ad40f287a5155a0bc415188ed2092227a151c08d00c6191455a8abd095e1c047e98fd50dd60a8c402860d155e126455947a583ca03cc0cc874d045a0234332865f064e19f40e1837f044e05d41ba806f06921cfc048803d00c6056c08788150e2a3c6436886ed07d201ec22488ed0c02191413c85d3006a01643d28b5d16fa2da425c87248f4b20142298b608e9b199432f83270cfa070c1bf822702ea0dd40bf821d06921cfc1658199007a2b145548aed102a03cc78c86ed00f6112447686010ba62cd42298b30844f1cfc1658b370e7e19f419381c3043a0664165837f0e9a1e945af8199045a1cfc039867d064e070c10e818b0cfe056c02a81c706fe0d2415a8ad115ca089c7d947a58692059c1af8aa315522ab455380f305e243e23a6c21d064e19f40e1837f06921cfc165819900e604ac0c5835f15f22cdc59380f305de43e2392c08d0f4908760e1818502ee087455b42278e2a3f546a5421d838619f4193816d030a0dfc1a4873f0596) (ReplayFast.packedGroup 6 0x298c64385d3151e10ec64890f1031a2a548778a9094c700740428449047a31f464982f3011a09e411a8309005e16a425c8a63086a2c3c4d58c72961f254c63b81e514ae03ec6454a63805e26ac6398b0f0a1e0824647414d847a31f4046823518f231cc53183090a1e323c10482290b522c3c5b78c89029a322a5b7c279047a08fc18482091e4214ec5cf4b638c3e1012587cc7918e632342878c8f045200ac01280e7097e322c644814d151723b45c4414d87e601a401e90450db61e540a686d0824308f463e823518f200ac0128b0f0bbe04845458c86961f08f463e823518f200cc015802515f6321c2878c8f098e3c14587907f0215298e11e8c7d046a31e4019802b004a0bcc6498a631e0a323c2878c8716c3177c57d4a6385e6324c1738c7f02422c3a4d5c20502c509ce5318c7c84ab0d240398069095603dc12a86e70dd63ebc7d88b63135631cc1398c7b06b2483c6418b6118f909ce22a82910b6209ca4d5c07304aa1b9c7d78b6308aa17bc20f835f02ea31ec23c82911355095622980f71142020444f8c7f052231e463d82351f260d7c12a8c7296c712ac5c480f70b52114c3fc800717191c960a98c8d03ca061463b425581ee0bf4228802100de12ac1a4835906c20d5c13f8c830b5207c488a8c8504aa31e444f86e71f5e1c4c3fc801102a509560f88a831572017c12a810d058e1c9463e4b6183e22b22206c78f08192d7617e920905062af463c4b5185d22cf63228c7e9677112422d844107ee321256ccad918fd2ce62d4877f99160c0c63e808d05fa31fc1858c9300ca0b9407280e101fa12bc38487010efe1c8431a860d0d86322464785850a4614ec63a91d703391aae0f88065069e1aac7e98fdf0e82003c13b46ab8012002c3554993861224bc63d47e58526264a1b9cc7306ce320a090c08d0bbe321c03485cd192203a406980cf01a2032c0908b89020a2b5c6458c7718fe12ac17382b7052a0dcc7cd41218bbe321c2e68c9101d200f422a829700fa1b9c37781210ec231fc2fcc2e7056e0c62090cc8b024212ac2578c870bbe324a090c10918ee322c07480d3019e00f42d4808d150617e46438d8f0fca0bc41798c831926175c2ee8121167231ca090c36702c6048472947e580c63c243ed8c7303c6079c63a8c8306ce46fa2fccc8b007a174c648845d151216a437386ef1f621f945978c7b0ba6324414b845d0bf12cbe11682ef051209c2587cc8b165603a40838b891916042463b8b0f18f6034459d8c87165e09fa59dc10918ee041c5c48c8b01d2034c06782c31673143c59bc583191d2cbe01980d3088d2cae25484ab191221646434b0f811a0794177828921f23c246928349095a12bc6408c83191e324c57fc3d31a4d2bd617382b705412bce2878a9a82d707cc0f48c7318ee05ac1ec8b8895e33ebc52f8ee51dae321c2d485cd086a11546484aeb8412160a572cc811f6e31e256ec10708d2193a56cc64519212b5e035810701cd2b560f382eb0fb52b2604682f11fa52b168f18ac3895612b464383e9191d2afe1378fa301012af61448c8106be31ea55cc3fd23992ace640835f18e50dce0f2837318e52ac63228c92955f44145d54aad898e2aa66478aa192a612ce2c48c7687b32a140348c7f01fa0a4c01e807d0dce3ec45508c7b05d208ac46f826f19260d2426384c1191e322425981f303de0f646394aa1950a31fc07e8293007a01f437787610dce3ebc55085a91546324c26384c1191e3224168850f18e62a9e0b78c8c954731fc14980fd05da483c18c82b718f92a868228c89098208646494a9f820a478c5c48a85052600f45444a9d87a6320254dc16318e52a662c48c8e952f13143234a95847a08d416e907104be191a548cc7d18f231fc16e82b7052a2652547c467151b10fc069808495173c147954a8981ee01f2542c4531503254c5c44a79856e420a3f8c92f18f608d407e87f11f9e1f4425c8069043216a4907920118fa0c249018c8303e231cc140879f86be320210cc45309721fe482284350f3e32242b68219191d2976224845114b91d56179875494e30bec538832c94ef1b0c6414a71855a06f4532c4bf0809298e4318a5f86b2320252ecf0d190d28b67d98c74930302349624953830232024a7cc8b125f237c491c917171124760c38c8c922f3234476c1871901237e07e82f7051a234e22988ce8feb0a1c15b87f4918f14ec79348b9895e322a43ac5af051e206c437c08d011631f4410c38d18e9206e17480671f4e1c1c7cd8229045e1f4415a8c7d0c6a0e041c6860307163b3a3d2c0010016440a3b1c08f09521bfa1f4c1fd0986160a1e1c081171109868298c7281872a0c0618c8303da07c463a8c731ece0982061c4bf016a030c7be86030c36133c63e8fbd0f590866255876305da12ac31a86030f4a078454183e91e16156429d8c7503da078c0f58c8318ee31cc184821906ce0f0a3f1c5c319011e7e00682ed01fa12ac0348f748e9b483c63e431b85da03f4255806908a21d343cf8d9d05320a3c14a8b89190231ec63c81811f6e31dc64181e70636470c0068f7486371d343cf8d9d052a31e414c8b891902060463b828f18f63edc64181e701fa0bb418d82b5095601a43cd8fcf0fa23f4c6c3808d0c062e6463e479f8f3e0a6414782951712320463d8c7903023edc63b83c71905)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x322436a8c87191a119c78640b7991607dc63b80b71906082454c40b79916036c05b81ff171207dc63b82730f3e31ca139c07718f6019c64580db04e6078417a8fd30e820d3c13b800f0db109ce36a8c8701c6023c64483ff04da10fa0ffcc8b01b601dc63d8273011600040048c7503fe08046398c83183e4432139c1f718ee322c06d807718f609cc6488291062e2a62139c07718f609cc6498b5104e6324c64580db016e01dc63d81e10dfe0a3459e42739916036c36a8c8700ee31ec03381e101c60bdc7e986eb100a3214132c3f7217507de64580db00ee31ec0f081f903ee07ec1e38c7281b703dc07d80da816f16a436a8c87016e2e24132826d88ce3232132c6d5190e038c22240b78b521b546438c8b00ee31ec03381e1016e09cc8ce8c89011e3dd205bc07718f60bd41368265190610cc05b42738b52323436a8c8700ee31ec0f0846508be32446428291007e108c0478272896712cc64748238896434a36acc8b0daa31cc0fc8c770f3f081c54c46d5991612ac03b8c7b03c21b5463b80fb0f3e143c647820904060f1e6418c7523ae0bd41a783c68f3f322c36a8c77095603ec16189228dab322c255807718f6254c0fb81fd03f62e2463a8c8f190603dc287882288673e940404335a25a321218bc07718f60784103820918e63494641427390b232220abc45d02ad081607c80f501b72a0463b40d581ea21da05bc205040228b463940779246035405b81f918ee03cc0318207191e0814641807703c201e437580db10c631f45648161895a322a06dc79f016d035605b80e101b60354541803d007e31e4642823504fe09f434d836502c22ae205bc917016d082e52f8c828243174c13f40b798e602dc0904157895a108a090cc7703f6320c0fe8c8f00ee048421981558d86324a090cc7703f607dc11f823d073102de5c4807701e6055c6498433046a08f463c8c7d007a01e437386ef0e261d840908c83016e304456c412183c2080409091d702a9055e5c480f300ee078445c833502ae0004001803d0db231e4176820b161e31fa0abc077066a03cc0f0815700f20024905415780c601dc0f080f3066a40ec7dd8c7505f208046414077922e07840708b8900ee4804907828318f21b5463e8349157a324c04682f318e632041ac8317191631dc59580f703ee475c36c407791da32442e68c9300ee31cc102820716f6320a03bc8ed1922173464985d3190e12e45c4827300ee323c10481fd02ad09ce4768c9101c209f411a8c79190209cc2fd837e84e72e24640829318fe0f741e98157862e31da03bcc870a1e324c2d481e10692055c38e879d080a10dc03b800d00221b6417c82f304e6320a476cb8903c2038454188ed052e0a646478c79190231fc637920106be0d641ab834906c231cc64180b718ee07dc8fe8c7523ae0b1c7d988bf0e2a1c846bb819d0d8632242918cfb192510ce070827f0b9a44046438433191923b6103820903fa31cc05b8c7688673244070827d02be31cc219850f191e08240fe8c7711da02da219c0e104fa057c6398c91069209fc2d481e102ae1c7478c879d0dda23b45c4845500fe001c21946d598f20a5c1498ad8880b143c21a43358c520d2406780e104fa218c141823518fa31e404682f3066a24fc5318b88866b0d244318c7d05e60234070827d046a31e41418c81123a2e2405b8f09192212e42e98c86862f02dc6488b8901e6320c0f080e100c60c5c1a48c6f10c60a0c63c8c7d0ba617346438c9309722b24375889f08a6322a18bc0b719222e240798c8301c62a0c1058c79052631fc640864519260c5c64385d306690c5e0f082f909720c5c2878c8f040631d48eb83c781161b6218bca571cee02340068c7d086e16a4907420b816e32445c480f301c208d49419201190e16a42e68c93097244548e78c84816f2e2407980e1016e324c18b83c7052e31e463792090daa0d242d48c8708aa082c647820318ea3ecc38e8f190f3a1bb403d80070ff2322a1e3c317016e324c5c480f31906078407180e100c62a0c1e383491f2631e401e883904fa218c03c85a90bba177c1148c7d0dce1bac7c28c8705e22b243a59129096e322464784050c060a921e3cb8901e6078407183c718f200f481d807918ea1b9c37482030e261e3c647815702a6143c0088c87191a44b46428b9519150f1e05b8c93171203cc36a8c8708aa082c0408c8f0dce080c3898a2c862f02dc6498b8901e6320c0f080e118fe0bac1e38299062e0d248508fc6862f2e2414c8c83078e0bac0798c6f18f200f418b82b5056e31f411e8ee51dae0acc64385a90c3644a464440b7971203cc64180b718ea080c5bdc6c3191d2dc67848b6390c6023463e46d581c2177c900420b81e6143c25b82c3191502de05b81e11712022c1058c870b5a12e422a86d516e20a5c11a8c78841708340a581950416022c05b80e30c522e245418b7b0066090411a823d18f2111c14b85e11e123e1425a8b6319112dee05b8b8911722dc6089808b03c2038438140b781c22e2405b82f305f20bb463e8c8318fe08f4102820118e631d45878c79007a0a5c81d8b6f869209f2587c3c11f252a567d387db000a4b3a548c2f70522130c25e8c8f1916322422e80f70ae21d8a547c02f06ce26aa49fc1fb041231dc49f8c8e94c708f411a8309006600ac00e8953010a) (ReplayFast.packedGroup 6 0x20145c4406180c2130c647873b18e6129c0f98c8b01b6043405e84bd1912023c36c4061806210fc22481231e321bb41368b8900c231ec0928c7f1916081440288a1190a0d9e1e88c9083ff12bc1b38c92824b00bc09282fd0ae901861368b8902463c64376871b1f42112405e806103fe31fc05c812483ff112405e83330522324423081ff19150cce199807c80c30a340308333800a09ba091c73b18e60ccc0f98123191d0cce39d8c73021a054a093c5df0c99049639d8c7300ca02f4018812505fa0bfc17d8c7b190631f40f8808d07d2082c7e941258e7631cc05e810d0062008c01480771506039c56b80e90212322c5c48c7703ca054c36c8f19011600043768c7500f60494093844908ba3c5c64842a1811a1cec63980bd021a00bc0f882a118fe0ccc63d82fd07661b642bac8b91926177c13f43b385fa0cd60178b6e86670ecc39d8c73069e08bc1508c7f03e2023403280bd006200a41f4874f1fa60a94301862d19260c0419a86431712172c648828f0e890a8639d8c7303e2023403280bd00620a84644833318f60d3c1d983e91fa612a4645433386660ece26184c502aa323a199ca83066631d40928127023e1eaa150c33318ea049c0928031150612f4150872918f50a8625e833318ea1cec63981f1011a019405e810d006208bc1a783e90e9e1de47e982a505420ecc3018313118e3e7464787430aee3c6493643e98e82427c5f64333821a1cec63981f1101a067405e808d0a4617641998c7b069e15d46478031088e16a45f6874307d21dec88d8c768bb3130c25e8c8f0a4e3222199c0bd0e7631cc0f88065053e0ccc90187d10062233c64987ab0b5217648ec8c890c1a18d2476c34905010cce01884a70666233e2ef84468667129c64984b506663222406c73b18e607c40468065017a3ed4064872718f6129c01884470bbe1df645c8c928e4f1c9c3be87530e461d04117834f1a9609bc189908e8f5700c42234729823e111a36ac081089210fa2f0cc890b522162242ca85119e2e221b4c4bf19110a3e03b828f052231fc56b8b888417036c645412380ee160a08fc5d90bc219ca05ec2e5005e02f413e83691926082c643811f017a031c086807715060d2419e84850b52173432085c31922048c2748c730b0a323c109871d0f3a10142288c8a890b02f4172802f04fd0da605e82e5005e09f417c836919050d9e0188b60841702f41b3820b017a00c417c8b6119250da652f80bc86cf02f4172802f04f9047e05e82e5005e09f405e811f19260be4105415986ce056208fc0bd05ca04340178485098a131c2608c8b190e323c6448729050a0d243ca811f18e6143c10983679e360b4208fc02f017a0b9439482851506047c091836906ce320c88986d48f2b114c4914729890a131464384c119120fcc2638c8f191602f4063810d0062006c0118029150616a42e68c9108a210c43ca8721215e35dc2e1812718e91b4e6c58c72890b00a41728023017a00c400d802f150642bc242827f0b87175c8f74485806202f4172810d00ee048c274812718e6125463a8c890c8616a42ef8c8718b2120e2c28c8e81834a2c5cc8398817b0b940118029005e01dc63d82e905de31fc63e80bd0182416c15940c198f60bd464180bd01822bac64740c198f60bbc63e82f71926186c644860305ea320c1c68c75018e04342938d770e521ea424140bd98f60bdc64984c11912131464383f3098e323c01182ef18fa0ba463f82f51906031c06080bd021a00c400d8029215e0e341c08c750a4e35dc39187290f5212143018be718f208ac369803d12450d6e0fa85c306b6320a0abc033088e216457d844309863224649808f0f5631ec3a6823d18fa0bcc11a8c79191e036c6488aa917120a5c01e815703e607d46398a8f19051eae2618c8f0e9a32443cf8aa117111e7e2d78a908e9b119464647478c1a31f2012c02f00ee2a6c25780db0b520194012874718f608f42e98c7d1922023417987070fb61f443d586350c1a322452e84ce8e8f009406d8229005601dc17b8747011a023c63e8c8905f608dc25e8c7915ae2e2414482711f621b9c818474785ee019425780db045201dc7e9874104ee0d3c6408c8305fe21fa012c02b004a07cc0f281f1191e31dc64184c31ad11b561788c7c802307c403280db0daa0ff437386eb1f5e1c4c0a98009002210cc649825f190e12ac3fc8ac90b521d321fec0db1506201464283fd00f61124229845d190e32442e984428dab07c403280db0002001c001803d02a631e438e8fc324121e742d487f9190e177c6498433895e0be47e943c7990607c463981e702da31da030c28d00c10cd6262807706022b5c00c8021101a324203fc7471f621e743738431000e01fa139c273062f07cc0f48c73154e31da139c45301b612e403482f3011a03243ed87091e321b9c3ce8273062e16e463d920918ba31e41a4803d00fa2d74639850f114e084a18bc08d05e612e403480db0e121e743ed86e708a62a4a139c06901b61c243ce87db0dce114c2d48a9283ef023415b8f9a816f431c1ff83f7094101de491807719161b5464380e308b20cd464640779916036c36a8c8700ee31ec05b84af095a12a46498c8f1912081c104820307fe31cc6418c75069e07dc5c483171f660a4478c8c910dda089c0ffc805190907de64580b70952)) (q (ReplayFast.packedGroup 6 0x324c182820b016a1cec63980bd021a07947e040b982aa323c05c820b016a0184643873b18e602f4086802900ee054463f8c8b024631dc0f282c317122b5c25f8c89011e3f02091c12301720554647802302a231fc64580b50e7631cc05b8c7b041602f40308c870b721aac641802912a647b41eb8a85171212fc8c38d6d051232243cd8c790fa20b1c3a386348247322c0308c87016e31ec2dc820b016a1cec63980bd0246079463b8953090905460308c87016e253c63d40b9816a02dc63d8061190e1cec63980bd041602e464985b90d56320c17f8c7f1326322a05cc0b5016e31ec39d8c73017a04341868307190631f40f8834f20d502d61058061190e1cec63980b718f6055464780b518ea043405c81e502a231dc4a9833d17120cd46498c890b720fcc64587f90f323c643928c80817302dc63d8061190e0c0c64180b905fe0c3463f894f192502e6109873b18e602dc63d80b919020d241818c8300c2321c6468065017a01dc7e986eb07660fa41e8828d03fd0fa605b8c7b016a31d405e898102490ece133842901022a2a181c73b18e602dc63d834f017302e439d8c73017a043436c821382aa323c05a8c75004600a403b808f191212fc29d8f2101cd02e60aa8c8f016a31d403b80e50172023c44e8c8881731cec05c8c72816f055464780b7060631f41858c93011a02f417e8c7f040a1cec63980650612320c0f887090f52084c07280770af9084e05a8c7500c2321c291853b104a322205bc9230e7631cc10580bd021a00bc109870303e2320c01780b6867b131c83f4335897e333a109c155191e02d463a8077011e2e3c6444155805e084c63d815506122dbc0aa873b18e607cc0308c870a1e02d463a80bd021a082c7ef808d024905561058c8300c2321c086873b18e60cd40f9850f017a3f7c1828154866b084c63d83490e7631cc0f9802f05022ce413e421380c2321c19a8c930b721cec639850f016a31d405e8213011a02cc63e86ab071a320a109c20b04250cd639d8c7303e60184643850f017a04341058fc1060b02d463a8031011a023c63e8c890982186c0d4849484271cec63980bd03e60184643850f021a3f02091d139109610da05ac061190e1cec63980bd011602d463f82050246323c25b8b968247018464386fd005202d463f8123004601dc102821301ce1cec63981eb0116019405e810d0e021c840ce85231e4107fe0c38b88816b07fc64980b518f61cec63981eb0116018464380bd021a082c64584ab19022e5c36c8c8f06920d3c57f8c82842707fc649873b18e607ac0458061190e019405e84a70982131c3848c89191e322c3ce83f30a1e1e542174123840a07fc64980b518f61cec63981eb00c2321c05e810d00ee03941868307190631f41a787270246067425b8523090507fe05a8c7b00c2321c1828213016a31ec39d8c7305fe320c1a7820b03fd084e1058061190e02d463d8213060b253c63f42138e7631cc05a8c7b03fe32041a78c8304260a8603b887e83ff01840ff8c868427018464384b90e7631cc0f5808b017a04341a4820b0db102d601780b5042608142138c7e8427065405a8213005e23b4091421380c2321c39d8023005200bc03b84a7097212dc6498c8f06160a14073833d025213a479040b794be09f205ac20b016a32442e385cd016e01846438c9303ff12e4091c73b18e6022c0f580b9821a02f436c40b780c2321c64984b90e7631cc0f5808b00ca02f40868031005e01dc1a483b318fe081413e88630e020394390819d0a46187c24a8c891aee120a05ac061190e1bf439d8061032a17bc05a830b0416175c63981eb0116321c03280bd021a00c400d8023005200bc03b8a8301923c6419a8213191e131c2c284e91d3e09f205ad1fb010e178c336812880c302e45c481230b52018439d8c73017a00c4011802903fe31ec1a78c83016e02d40f981e503d6323c63b8c7509860e346b48c7d18fe08bc14682711f621b9c36a40b78e7631cc03081ff18f632041a78c8301722e2405b81230b520d2405e807705420c141e8c87f18fd0c1605c8b89016e048c2d480bd006208141468305098a10fc22487a50dfd0c1605e8205016e048c2d480b917120a344c08c7d0e7631cc030834f1906324c40d808b10410a8617f830518fe31f4102828d130107fe0308349005e3fdc431827d18fe31f418482050542320a05cc1230b5201841a4873b18e600bc4a98c7703ca07fc05c8c8283ff07fc39d8c7312a631dc0f280b70246008c0148077087611a456e8c8b1922039c06d830d05fe0c246498c7f10ea31ea0ffc03100362a3205bc1ff016e320a0ffc0c5024616a403083490e7631cc01780b9869e31ec3bf827c816f02e45c484a7004600a403b80b701ce0c343be40b795ba02dc64584ad191d02e605c84a7024601841a48029005e01dc1e880d103fe324414c829118fe415463d43d184fa31ec1488c9103ff172c3be40b983fe02e425380310da907fe03984a7024601841a4873b18e61b9c7d88c8b095e12b45618c93191e07fc2e58c7b19220d3c14883d11906320457f810a87a3048c2d480610e7631cc0118077069e3efc64191db18f9048e0188123088d09b606d84ce824b0e3463e41239916036c39d8c7300ca129c2618c8f03e602f425e8c89011e1f6c37380310886323422f8467190a) (ReplayFast.packedGroup 6 0xbfc06e8c82842731fc016806118fa0bbc64580db122e2e24031821304ab089c0308c7d045e320463f801100e200b40128c9100ee03141e382ff07a6039c322832d012e324c15a8c890c1a1d52113c06118fa0bbc48b8b891902322c06d8c7f002200b403184a7098612f42628c8f1912324c109835b03e631ca109c60d011a48b2030c9171712084c640828918f2322c63f801100e201dc82e806109860f7425942139916036c63f801100e200b403b8c81044e417410984a7098612f42628c79191e3224649822b011e4a2417b8fa104c23e9a113cc811916036c63f801100e200b40128c91122e2e24031807718fa02341778fbf0e823e8412a822701ce129c2618707191e09861ad927518e5089e63e8097110e089c644425598fa023406d89171712018c18082ff1926320c1e38432844f17142e58625192618344444213991631fc0088071122e2e2403b905d178612f46428c89007e0152008cc87005a245c5c48c8b01b6114c255801104c23222105c3490fc631ca06ec34f153500460088077012e415463d8c87122e2e240128c910c8a324c64582f704aa0a2463c8a8301ba1b04169825681bb245c5c484ab01b600b424b91151909018617d8db68023321c01680251922245c5c48a83094e037435f8011044e19146498c8b041631ec38589010426174414a8c89097e323c1398c7d14e201843394295922e2e2422980db04c31e4c822420b856a129c48b8b8905ee09541448c79058e31f4139822f0415095648b8b8901b6234a113c3270021084e4318f9305c10046012802d1922191464989171712322c22980db230e129c031821318f6095c63c8c8107ba0f4c63b8c830022079c4318c7d113e1bac5644213922e2e2417b8c8107ba0f4c63b8c8303ce1b6c64484bf16f503766438a83042603748c34213856a009401684a71922245c5c48a830c8a324c64586c105920b4c63e8c79045a09cc105c755191e18341b440dda1da3202043c4531511015622c8054805b322c0128c91005a1914649808718f616e464385a90416467464484b5011e01c417b89171712018c03b80db01ba0bec82e832d09860b1c6478c79051200f46468fbb03d207cc63b816f18e5037606d802519221914649808718f616e464385a9041646746448917171231f406e8f8d1909037625a80dc841700943a68c9081bb0fb430684810f461bac402402d810e31ec2d48025192219141918c930b72321c3a68077005a130c6478a9d14ed00b603880e7005a1102043c5a901b9009648b8b89004a16a4043830481bb245c0618b88810f009401080770b5e16c46498c870602425a012c917171200940378c7b0522221401280870d3601c403785ef0f4e01b41b88c87122e2e2412a8c8a810f3204012808701ba0a82043c917171201bc63d829100da082c64182f5016d009601089171712008c03b8a83004a0a4414b8c7b18f2320482a8f93046a0d84253835704162ae46428087222a321a043c4bd094100961098c93004217bc48b8b8900ee089c0128c7b0bce098482e80e718fa082c17f808d1f7e320c3a08fb10dce020448b8b8908b632146468cb51172364c6474025844e084c64980210bde01dc82a8025190e021c64589171712115401080231506036c14a8c791f2608d434d8ab9190a05ac01f879d0de22a22012c4a7004610f46458333006e3c4c13c80248667245c5c48c8b08ba036c81b8a88844f245c5c48227060b030c63d43039f0a09fa14ac9171712115401e84a7004601dc894807d19121b9c25f8faf191e10d42028ab315e5089e1098c93122e2e2403b82f704c2417463e820b1f7e3ec43738295190e12e41134295922e2e2459d89170785098617b89171712129c10582270f3e321a113c4550d9d084e0108917171201dc1808c8b01ce036c22e84c50982321c64490450f3a1bc41138261225200f463c9209042631ea130c91717120a4414b8c7b241231e2113c0211916245c5c484c11912131464390450f3a1bc42638c8f08ba036c1098c7b0bba01ec48b8b8900462a0c001803f007a321463c8f93046a2ae41a483650da5084e48b8b89052202020ffc0770b122cda0fbc2ed1fa505ae255844b2131055e6438c7b02d631e40ab892f192505ae174806901b6129c069802300ee24bc64984c1098e3224647808f07e61e5418b884d0e0e1f6c7e985b11f421b9c7e78c91085e2bcc1a48c8d0666442c5c4415785d20c3c2608c89098e323c3ca808f01b6129c5568b89007a0f6421181e918ed05561878c93098e323c03480db094e08d411e8c7918fa0b9c0b581f682a331fc10284c5097a324c644827f046a08f463c8c7d052a1d72091c1f303ea0dca090c157024104366468cb5021a4334642885908ca00fc6448c91018631fc14c8054821b112422e8c910ba64332061cc5d191602f6640801186920d7c1ac836106ae31cc0088c8281730a3410286eb010102de63981f104c102d61fb822680c30d5c640402380c2321c37e8c8b0046043463b40238246082c0308c8712a62a145c480230f3a1bc4040402380c2321c05b8c7b150a00a401180b919260554647890918fe048c4a98b89085a16a439d8c73017a019405a820b060a42b4168842f1912004c06141238172324c05b8c7b02aa323c0118029021a31dc4a9890917120a3463f410d8172))) (q (q (ReplayFast.packedGroup 6 0x478c01b86e70de23ec43d8802d190e237c6498d2706923e74092402d80221cec63981e518ee478c13680110e7631cc0f28c7723c607cc6478917171211640168c84806f004439d8c7303ca31dc8f181f3191e03a448b8b89100a02046428a85190e00b665a8c8c804b003c63f80070e7631cc00880e901a6245c5c480630fb63f4c7dd8d590dce1d04002808104e2112421485a9088a321a007c007001221bc005c73b18e600440848c7703ca322c07480d3122e2e2403187db1f761b9c01f800b0101001e004873b18e6004407480d301a2032c48b8b8900c60a341478c7f192204246458c7703ca21bc3ed8fd30dce3f3c402800f190a001c00186d904ce1fe41328c86801f004407480d3122e2e24402807b001732142298c8d225a321a004c73b18e6004407480d3122e2e240318c8303e2002c63f8c8b001231ec1a78d25052243e4648800f18f1002639d8c73122e2e24008800b18fe042463b800919063e4c63c8b71122e2e247c98c79007a0044061873b18e6322c0f880e900c60a5c7fb8863192208fc63e85d115921bac1fe400b8012245c5c4800b05260a340168c79046a31ea005c01101d2245c5c4873b18e6320c0f8800b1a4a31ea005c009122e2e24005803d18f2008e11a801101a209f2005c73b18e6320c0f889171712018c00880e91f760024641873b18e60044068808d0002002c63e802318f208dc01680250dce3ec401b8c6f18f500de1a7826e805b0044068891717120a3413e8c7a804b0044074891700f22e22011c0090e7631cc641891717120a4c0118c7b069e21c2011cb630013320c0128c7b006e01546428c8b0046023463e823d011e322400880cd0ade31e400483490e7631cc0f880e9122e2e240168c7f02a63e9443b4055806e002400083490e7631cc0f8801101d2245c5c48c8b08b2482c03d40378e7631cc0f8801101d2034448b8b8900c61f6c7e986e71f9e322c016803718fe321403791190526324463c92832402321c2d4816a806f1cec63981f1122e2e24031801101d21f6c37380d3019a032c0118a83005a31fc0858c8106ae0d8401b8c79007a0a4c54f8423190e11741b34037846a2ae2016c917017a2e22012c3490e7631cc64181f1002203a406989171712018c69290f905220a3463c8c9118fe322c007c0250fb63f4c36c86e70e82000c007880500f609dc64284530b5243d464340258022322c39d8c7301d2245c5c4808d001231f40a98bc31e3232143768804802300b464380370022130c18b8c8e802300b46438917171200440128c7b051a00dc02a8c7303e2320c03b807123b631f4174820500da1b9c3778fb10ec23efc18c8a790b520ad463c8f8b088d0156645802d190e00440128c7b05d2245c5c4828d004601dc0b1834900da1b9c7d8826f04ea00142d48859214a322402a8c8480db322c0168c87122e2e24008802518f60a34102806f0102321422490b0806f322c01b802d190e00440128c7b05d2245c5c4828d040a01b4642803f08b2108c3d2808f0bc101b605b8c7d012a00dc0168c8700e200440128c7b05d2245c5c4828d040a018c03b83f700da3f4c0478c89097a039c1838c93010e16a43d284491e19021e0168c87011e322425e802518f643d449e85af192101b60168c87010e10fc043802d190e12f4644808f088616a403640b7991600dc0168c870022009463d82e9122e2e24146820500c60234117898124063f4c2d487530dd601bc64283f7010e46749428c89192618341524087922e2e24008802518f6112405c406f807e1164544406d806e00440128c7b05d2245c5c4828d040a018c54a4037991605846478011004a31ec1748205122e2e24146873b016e320c0168c8700e212bc2548c931912025c782402d9916107c008802518f60ba448b8b89051a081403b88df02ae114c2558c93005a31f404a830701ce01b4639806f106e00da037c1f100de320a016c02518f6245c5c48011051a0ba4255820508a61b3c2d488df1926107c0ab822f005a320c7be80b90c061d3c152406f804601dc54181eb03e6079463a8c8f18ee0e0c36081c500c314cc0d5403780c640aa016c02518f608bc04684ab122e2e24229801105d20a3410280632056245c5c484530022009463d82e9051a081455f81f104150096008802506163f92012cc8b00de00441878917171201dc0128c9100420a6422e80e7005a0544643831b1926055426384c1050a323c644834902462acc287815905a2000c3ce86f1010d00b66488011061e00b40938c86805b16a448b8b8908ba0044102831b1926130464490450f3a1bc445040258022245c5c480771506009464384ab005a16a42e685d10b8e324c1768061006e0a4c63c8c810fe23edc637835f0c6a320c1ab8c730c061b0c33981f1191e1b6c64484bf0a6e410a01bc205122e2e240438037000e00f43fc8c790f3608d43b0906f04b1018648b8b890dce3ebc10c402d804a321c008830f122e2e2403b920118f200f414980870dde1d84551827f02aa49a2012c5d30241004648b8b8918fe00946488011005a31ec2e980c2805b322c63f801100e201dc113802d095e12a46498c890602025c073402d98fe00946488ab118fe00b40308c7d05de322c06d89171712018c12a808d1fa61d045f68349044e0044038802300ee084c644809701ce) (ReplayFast.packedGroup 6 0x540b540bd802a02f2063c015018d15be00a856e80470054011474f802a34da3a6c0151a691d2e00a8e9e8e8f00546974581802a16023a2c01512491d0e00a91108e7700549264729802a24221b0c01506c1088600a82208e4f00548c043b7802a0eda19dc01506751c9600a90ae8e4300545da471b802a4172385c01523b51c2600a8d688e0f005482d4703802a44ca37fc0151e091bf600a8f3881cf00540734035802a00d2272c01509c91be61d18f608ddb005442181a922fe12441c6816b0c423c140518d9a8dab0ab46e780368da70e7c7ae402d802a210c0d4802c8d9f19cc35fc015210d08be209822e880b3f34202452d8a1e14b20eec015015e4a8419083290ac246cc0ee85df139e122c25f81bc8d570fac205421989a6086232ec24912cd195e099834c8ca7369470585891c0d18ee1438a688c6b2f9461c8589186909862a8856704c118b62ab91908c4b0e7c87f443d866210f206fc0df1ae1183e34b86b28c1b432c336917e844b0a4c60940a5844a02921c7c38f0ce517b64de8a590bea28d22f1c5ef24e117862b084a48bbf024c73d40ef81de331407e8cc081df03bc0788e668bbb159c52a45d9889a183a2e9cebf1d8e112c76645d1949a469c5214373895e0dca2e3c39d0721103620687148b0b19e4521457d89d2139c01a457780a2096a2bac4fb1e05130601b84c122a9015e02b825a8a6f1694155861e8a670e7415682de8a5b0f4489580448a5702546614507811640f2216c45308590a46148845d0ec5141633f909c89fb0e6c1c8411b9db23b7c792406b80d6013c08d44cf898e192a1abc40f06ad12ce04682e71fa50f6e25183db093d125e4ec862714b512160ab85ec80ef146c03b44838d16159c364421384260f2a240c18b010a041c73e443d8d124b5221bc6850be61a82184ce091cd20a1c71942e1934e17dc5094087810e0c24170443580be424a217c0eb2185089e3378226884f25ac10b89e485e30bd41788e1e80e30cfc038442389b215cc28940718a3610fc03880d90832036433880c5215d106609e81450069101617491d286bb078c1ae44038d1a339a1fec55522ad0fa62a9914283db07b437c43d9851a47da1eac4b1172509be28d826e8587198416143d18956208a1e3c5fb11790f0e2ae8506876703ac43241d7864e075a1c1c03911990dce07c8bfe86d319e46dd43678cf219721b2c4bf23890d861cf91e086b719ec8dc43578ab23bb219ec3a121c50cce2a6914a804f180c013431b81463ca218bc56b14510c1678684a28607187431184c519750c061cd90c883d707ac448411980ca07c43834061840604640e4806085f714ec78542ef860e186c8a642e18cd230920ecc1d91c450b4e95f8e908587199c3378122854b0c2414142a18a5611f40c442998eea0d4214bc56b19a646a491c42958ad645d2147c5fb06fa4922142c4290ad6236a13ec3272042438a13bc51b234509d62a88ca682a30e8c0a84273842e0c42137c14508321412136c65906a1099632b86a084c31354913852d02563f2a12cc7d10c6901e61d0807884ab04cc93c423f83d2079c960423d8cf2289a117c55d0a0108b625790a6844f0dbc1b883090605086633c916684271e041a8420b8d121a8a102c7df0b7907fe012866d108507de41986c8838b157c1cf81de82d7421c311416189560b0a0acc5cd1071055e201843e82ab1554732415380b2433a0a8c3772429053e02d805703b9053603184fc824f0e844784125823206aa091c403088504862b3918c821b163482b852a8217169401240dd855a211a06dc15f06722f8a066c637029d031e31d90d0818b106c1ea40c38c6e36a205ec097097e47aa05cc39b07c102de35f83e0810f19a4338836e80f30c9c1ef4077882a2312037cf11192d01561cf805480db0eac89d4055a2fa464c48290da806f0ab4311402d806a169415880258922188a011c03509ca104c5d240118cf2194a007c66f0cce0db2005c0f903ed00261d183e2800f03ec87940038002218c16582fd02060ce4001869b1fda0cb2001c23d084d00060008c770022322c06981fe80030004008810918fe0bac64182e718fa0bb464982e918f6031c39d8c73122e2e240018c87000e1b9c578850f067a323a003c011021231fc0018c8700020bac64182e918f62a7c572400380020bac64182e718fa0bb464982e918f6297c77240018022000456289170006042c0084003800e000437e8c87018a1cec639801101d2034c06880cb122e2e2445c8c8b192612b42548003191e322463d83ff19022bfc64180091a49001e00086fd190e031439d8c73002203a406980d10196245c5c48349000e31ec64584af0952324c64483ff0e8a002614790b91921001e64580038dfa321c48b8b89095a12bc6478c930bbe0432000c009000231ec0018a5f0e7631cc00880e901a2245c5c4827d05063e5463c8293052e31fc64881090ba6322c63b8c87029a0b0a001c003006e1b9c3a5873b18e607ac63a8009000231ec437800b18fe0e3463e8ae5045a2bd2001c009000231ec437873b18e6004407489171712018c7dd8003007a1b6463c834900450006003801101d2003c63f802d078a3114003801101d2245c5c48079006e0004012402d801e31fc00380090e7631cc0088917171221bc01281eb03e6079463a8c8f18ee)) (q (ReplayFast.packedGroup 6 0x27c412680210bde055c383827882af1a0c35288071dba167c7cb86290d8e0e9c12691f90ac6151c0ab459f849a0e747c3824d009a18a42cf86c08a8f06f40d387050a8d167e34186a5100e3b748fc855902ad145e4829168877b0ef406086a5100e3b743b887ab0be6145c4d145798aa2285a28cc567148d145e1d58f250c5616bc89f89f8849b029c12641578ad6055a26ec9c30c4e283225dcf7f1445121e6e6898c8877146c82f4427939a189c520424d849a109c2a98960884f109c21d8ed910121d9c64b88b08877030421cc55312e5109e2a98958849b01d46798821049a109c34489611752215409580771399093631385190499109e06089c286d3105484291a3087109360608a0c80eb09ec060807513fe093434486a5100e3b743d18a12827f27243138a328237486c89f407580ea178c053824d01820da408d89c72096258208dc0c106d216a421d811b13ca109c744411b8d1217dc4b382bf027e259c34486a510261e2c40387711dba154c08d443b81820da434486a510261e2c21d86a713c910ee06083690bee16a44b386890d4a204c3c588070ee23b74353811b14463dfc92b4369938628347088972849b1ae412642e18eca1dc4797424d81821a0c2f7824d05c227fc2f18a130d4a204c3c584dc85c309342f180758b52121c2fb8074849b030412689ff139226a44f4875512cd09361b485a901821a0c28b85f7014e1a94404824d13d6208421d424d8d4a204c3c588070ee23b74404876712ce2ea408d92c91482273450b862723ce06dc744411b8662260c4b0886112ea093408d8e891a721a9c79784bb01f215e4949407580ea0b8228bc68313be270c5008a0d0c4e2b7a1b4c5f70d06265424389af133a26ec4da8627066248d43e98369025625642a68223253e26da26ec11b0c5236fc3534075a2ca201c76e8d39023612ec1d588130f161dc44048767133a22046c28f35227e3a241e481e500e9121e06089a30bee27fa21dc8c112d508860bc817f07c1077e11081de88733c9c23944118ad648e215dd1a711ce0aec095814b256d0ef651085f3134d09f6907920105b503067c38629018209f219dca491a2628fa13ec7d1136a17cc524427b8be21de44d440c1818217bc13e83bd04f509f634d80c106ee17bc938811f0736406213dd005004217bc37e864e84f34814073426f819e457a12ac3a104f9055e4778a448183055c13780c1041209546d440c182ae03046d48637037a4212137c1570182146c01085ef1f0e0cec0af826f0dc211cc932841104f2175c13d433b82ae03047c3863d0c7e146c01085ef01ce020c20a847a84df10e412f89210ce209bc19d43c1804217bc383864e8637203401a427b8cfe13943a542558c7a160a060c5ef0182158c8ba40c184aa03020fad267105506962ce86372195067e31e8f86818307d413c827b02ae008419c80c1033e06f418d8838833f17bc08f40c1867207d413c827b02ae17bc0cf80c1023f18dc32340c18d061a9401085ef037a0304243831b0782103c20b8035034a065408f843a87831284898839124de193a08fc8071dba00842f780e71db6020c08f84090ab645c41e0411f893e11dc35d811e887720443ec88090f8e286c5228567066648e44bd431b8c7a10ec264419f8d3600842f7854912fa067c24386410c6e223c073831b06c1121e0de89cf014d09561d385ef04a90a46839836c83eb17bc0fa83a704ab191c3148d6683eb17bc34d85e5037a0ce40ab85e70d0616a40108c6d06ea42f40b8816d02ce05740af86a508f211ec7c38809100e10e420486290c7e1ed43de80e701d207d42ea84eb0a2e4a7c50d8d670ab2105c251874d0206095c81384dd107a26b412a899a83eb2d7c5c08b2716ea29ec5bb81f505ea0a421e0c48723f10efe1df83c101cd055e19c8f870c7a18a4412867f0d36055c2cf81371ace169c1d384e10b8642f22cfc825004217bc2cf91e504f216862ae85a10a06140420984188b43157427185a109c9167e010855d0b3d055e33f81568b43106420d85088b3f16842cf48478b06080c2a2459f8cda167c20c8502904b0ce47c38629026e169c31b8d67074e158c31f863d0042209413c8839837a03040d380e7106f15646cd853f014615f2412c69f0a423e1c3148d67074e04dc2b186370c7a1a6c2f7836d06ea05c40de85630d3620948f28bdd0cda240c18b48259006055c1fb86bb093d015e16d805705bd054e24f81530945208e0268faa904332844fc481b835e20f2406c8e50a05179e31e843b0bcd201610480e68ff30ce41da8d19192902e61da80b88fe315cc26c836d06e20e9c0a588e88a2f1a6c268866d0ce247941ba841f0296145a3f1c3bd01cd1f462b581368f5728fc4fb8df313151ea61ce925a8f4f3c947cf86a68f4b4a844e78d4100be230a3d1ccd314551e7e8bd89c88f37488c8cc8591874e08342c84799866646640d78fa8862f159c18b4797a2f228aa0edc0af0ac2076a3cac56706211e4e4318f588c83190494084bd222d1e0616f8f0f00ad1dfe2b287968efb0e84282477b8aa61a8a3bcc5f314611d8e27285028ebb034477e4755849e27a2295c2490a551d4e6c2922f049204ac295d1b31d024a82242c66d0ce2121200ac0150a55177e00a85de8afb00542be4419802a1062180c01506010c0e00a830282d7) (q (ReplayFast.packedGroup 6 0x13e41fd84748e8f03047c847438c36190a39fc5fd0bd11c6622291e920a11c5e2b589828e23483c7fa83908e0b156484846eda3323d6c7d445bb8ad616ea370c62b0c4e456a308c9d10c4e292a2ddc68d19be18442dd42a188120a8236ac68b1c7d0c0e25e83028c1b19e433d89ea846b08d430646cf818e191a363c6dd008d0dae1b5869b0ff102e619c83b519c202e235fc3a3044605020fac1f508051a9e19c9150850b1a2c142469d89a615ac7b84025a2fe432c012884304de080c00a4693835e40222cdc5510b351a160a380a68cef340439f80848cbb34042524655855223ca306ce4b2412192a247c04d1de9104e05783a520424a820c4c39f1e920374209848f03110976029841c846f097411b90948b37152c50a4561830a05fc8d941478ac20e7c64f859a8157051c05544e589ca1b3a07ac0fd01ea30d22f2c88f0c3e0ac401a4141828202aa2cdc4912325163e5ab8aef0b122d4a26dc033204903762f28360815b0f3c116858e805b0f0c27080c5005902461ce82ad0e1e03742088091015a1c9426d841b0b35179615884da8aeb158c30644c191de17949314037892200dc2ba866d0dd90ede15691510982471c1db46418a96154c4af45a38bd623ba2cac26713ed138e2ca869c885b0a3421644118b461042117c4e3045d18fe2a691bc8bc701942f141dfa116077a31ec0cb106d10b6255842c8b37040c2cd462d94f62d1c1498b128c0f0ddc1da80788be30ddc05c45ed920a160a2f3c3a70c521ea22a1c17b0a11068689e91988013088c004413b8482187a049c093012e150a094c39f0672068409d815d1dc604a22f2c6290d39089e336822686d746dc64a920f19ea0daa267c4cf0b051766099865519de1a822ebce09186e0a4c734442f9eee4b220fccd0f085d063e0c9818f03f2058a2e9c46b0a4116f690788fe84cb1a1c13245b1a33a4a1431045af8bfa19322d6c5ad140e1a4450845ad8d261a54527459f931e085c5124597842e1dfa296c553132102c600e80b08a571a343458a488a2f031c30f44bb812e032c1ed449389760d8a0b5c035092605aa265c6870d0a292225dc66d2431011e023849e8873105438c4201872208041cb441b81ca438214cc68f0d8e0a6441644198ba6176475c84511d6510462478622880f12fc31043c1a2d615021dec2fd24f50d56018841c8497092c1aa845708b231aa1aacc6108b63b32169c63711b21e4c45f426384c6302213bc2770b5e16c474b42779c5a16b471c42639c5a114c718424d8c3e188404b86be84973afc75c845d18990896112929d18020a346fd42259c4a08946f6423380ba10720b2c9ab02c908567438d73069e38d20abc15707c1084672f8d711d42331c7498e9b0a5a3a32000c03b00720002105c2d304161c4461a420ba556112c617412f97ea32bc5f84027825e009c03a8ff31012029c2f3412f825e009c03a86b70872103c0a18d5314a104be097802700ea19dc7f9880910261d9c3f7878b09ba27f44ef824d140217945c8865b025614ac1a1412f804e01d486c84dd13fa280c7f988110fb204bc2088972825f02bc0a183a5046608348c54027804e04bc10889f900ea1a2460b80a7131a275c2038e41057e082a108c027144504be01389f9066204bc344807525aa3e044c681331481077668082e2825f009c3448075025e1a8440488130ece1e2c3a989f8825f009c50e80270d1201d435080af025e286426985d6825f050c0ee865d13f104b62cb862b0b79049609787170779009e344802700ea1a84409878b100e3b743d3411b82860e748e481250831011e42c8474804f009c2cf827713ca1a2402386b724ae25d2023c0750d121a844048767097648bc09583c31b0a011c403877106620d542ae88110fb21f1c33b87ef143623844ba8a13025a269c12585ed083615ac2c68f33042a08440d784cb2012287c08d83c11f59046e344826302360e9c28b45ed8ece48bc09587c70bda18b43038ed5143d009e2cf802704ef17c44f240278a3609dc3bb908509c63c2c01345f1942e37cc4ba4125867e0aa41cb8199024912ee344807509761a8a2cfc0750d1217c435088090c7a167a2f2c0af0bc9167e03a86890d4220243b38a1713ca167c6c28f7f0492077231ec7b5025635144f08d1313c517c603a86890d4220443ec8143014e46cc6a9820d2332287a21cc43921b117b63b3833119c5179e33b84dd08721fba200c443080214020eec3a503b902961d080a484f709ec2f644238d1a108a0b0c0f302c115d61ce86d487f70fec2ba45858cee16121e1c4e307850a862a582a08bcb15447a645e3822a2112160c67b0581175e2a88e628bab018c7dd45c380c647521e6c5530799053607a814c821b152c08641218a9604822cfc5510d4508b6176822c8b3702443a7454781f22b52003c1e9000d0e561ca87468a2f1d443a644dba18a1d0a242c6690909105e2a58553130d103e2a88a008783166c26d882682af06440ab89aa877b06540dd424d9402277c42a897282af064c08b819080eb055c03a85ef0a360da20abc07502ae09346a08417081e273c2f79271018200841d28725037a0bec28b419f8756265a0abc24d02ae033c06983c082af09342f7927102ae1a0c1de4157833e055a2a2c1a70a8a150c33889048a8b069c2a242798e0e0b1c0cc41578bde) (ReplayFast.packedGroup 6 0x1b9c3898fb3007e00e417280611c52162471a84c31009018601c83a905e221ec0d681b119720b2c4b7405d82f236b40b48d6103ca05f460480631c6203ec0a78449095605842878e3500c211ac71b8021038e363404580810dee3f4c0cb8e2100ba43ac65c41978072002c1758e390dfe38a202ec17d1812018c0bc8dad02d235840f28e3101f6053c0b0850f1c6a018423581c71b1a022c255844901023f4c0898e3708121434288851f032e029458f81a30ef21b9c7d787131f6601746f4803d03361264717419b814a0fcc43485c30b560cdc1b386d7105e26ca02ec4490ef21b9c3898fb3061e01740f28fd905aa06b424c819b046e0ea477c8075092d020660486eb0766020465c81a30ed1071e71b8c09029e11246a482031c5e07bc37583b3010232e43b48899038e3f620f7c02100721ebc3b882e501ce131c81a8e3880c305a46b081791b5a38c40be8c0902c2143c71a84ab083e03ec0a78b1f1c5611dc01f893707d644542f786e70dd21bac38981ef1b1a01846a4849e83df0584286851103ca018c07d808b02263ecc36883370b321ff43fd877308660d420d1cbc91131053e719814f02f236b20a7ce3302fa30240d18e2b1c62053c7158e31126e1bc43d880f3184e38b4786822c83b70cc4170922e834738cc0cb81791b5a05a46b0817d181203cc0d18e2d1c62098c25581610a1e38d411983f90af638bc29182a707a9068e02e904f032f38cc28d8e3109fe38ac0a784ed02fa302401f89370dd21e3c355840b1c5a0fb47868e2e829f11640be8c0882231c24326409f81e2250404f40a182de3582022c4af095a38e43948e34807309bc71a803905de36b201cc26f1c6a034c06780d10e06042465c8e21008a34140a7872300720ae46c681ef036604440cb4039829e1bdc06780d101a61c0c65c8105181200e407480a0829f033c06880d30e0632e408281db181101160d18045029e08e412d414f819e03440698703197204146048039021238840a780e911fe37a41c182bd208e1ba2022c1091c42033c06880d30e0632e40828c09029e38c402d805d11fe37a47158383057a403402242ef8b1238c215cc1a30cde19ac3388b2105720e3c70f41a384de068a168c7550de108b63ff8e2e834738c406980cf01a22c8471a84ad0b1236b471981050e0604246048cb91c4208b471681a308ca172c22284851e29068e0a78e3101d240dc0d1422d9c6a0b4471780cf01a2034c71885891b5a1c0c65c8089020a302403181091c42053c18582b5057a0ae46f48e1f05de38e42b8822c8617033c06880d31c6216246d687031972041460484ad029e03a44a087f685a338c42c48dad0212388406780d101a61c0c65c8105181212b40a783f306161fdc37b86f31f9e1e34168856508fd0c2e718814f01d2034415a82bd057237a470f914d0c062a1a153c78d1ee5076e0a786eb0765068e1ec8382829f38cc71880d30346053c71b845703b5053e0d184490b96068c0698e39029e076e8968e2a829f053c71a8e3108b2076c604414f9c6212bc0d1844901d232d47868e2b1c5e11640478c090306041c07f81731b5a388465c8d61029e0bb403281e50e79068e71880e904c638b408380ff020a01a425584511c4232e46d68e370112053c37a81a31c720bb418541a3820e38840348e31095604146d680ff197202240a786f30a8e38a43c686f5054e38d40d18e2f07aa148c5f741a3820e38840828dad01fe32e404485471c5203a459081a31c3e0b9c185c70103ca05cc6b042a79c62076e08285891b59068e30d838b14ca0a2c93f414f9a2a05f4682414795761b02052c0a5056a217c3429184814b461442f81a30a92217c1da81470746076c052814f06160c7c1539260861702f44e7414f828e217c2a48ef10a81051e18583b510be12e48c2814f028e009a0a7c85f097215e48c2840f029e4a84187829d074e18920a7c85f029e123c209414f90be46141d285490346053a207c40f09731544521440f90be152403a840f0b3602bc24884a2881f030451b840e876b217c34289ca86cb0304960430b8cfa217c2a4830b1de6217c7ae89ca86170e7c42f42c1a25e4a442be41bf858206fc397873110a63cec3c48347057e0f3a157cbef06ca18820e5c04d0f4905ae0d4816a802717341859200800b12e42dc807f0396004c002894d0861066e07990130ef10546291857a801f32548db82af001e186c0a8864b0656177c2f841518916003e1da8151073646dc158833911b21c441da819b06ee003a0cdc39b236e0ce4157819b192a0ed430e863906d6069c37e83e30e06366a1b5c3b506ee0daa3e9c257162e1eae4de88ab13b10de66cd8f2081731a641bc80b91ed91e9e2b58a2a823b1a3c1a8811d1ed50ede1d386a684770e6c156832703ae015c11d833f076d1e8e2ac90aa8f2704142bf4001800201ea3bfc72507311de607980808eef1ffc1f691628ee301a404784b11fa51d563d8874c8ea7269c4f2824f138d1d464e68f1d13d5184e6198c390a4e2f3a289c07521b110ae37f864a881b134c34585510ad6100c0fa8613105620b441887b50f821f6468985130b1a012440a842b0819130640488070f8e3b7426045cb8b9647a23a7c0ff09411d362258c26896f1c4c7d7850f096e229c5f5474b8a3e44da1aac01b06a913e62218e9287f7))))) (q (q (q (ReplayFast.packedGroup 6 0x102436e85630a7202c436080a9074e02f441e87ab00fe14140a4407f80fe2dcc5a28b3515ee2ad459287f5036e18247ed407f818e2cfc5a18b2d163a29b4258828908a601fc59740c7818e2c6c5918a69056e114c3f240c7850e08ac17482710e821d7c18e85f915da29ac5988b33041e1b6a05ecb1114ce2c14586842d160102c635e83870e4102a636086650721028e2ac8491092607fc08586230c4205ac0d3866d018e14fc0518378812f128c66d83da812b08bc18d40938d7a19941cb4081812e0e6c1c286bd0102124404a81bd0126005424480a91f56160a054c49109122994325828b20e9025e2ac808109221b040de8489012d02662aa85d8812f19942f640958a7606f2049c015010212442ac848d037a29942b18093048600745cc848908fa191c4f88629012a0f045758905040e0c0435e8921240e009c3408697092e405c052860d22b502561228243002a2e6414f8583002a1a142b189050412081c1cd89211cb2009c3408697092e367c362915b105614b43f4861481270acc80d8e448103366c2ac801501021b4c1ed80810ab21b041c4912f09c213a42738669070a025406981030146193c325803502a60ac46fb40819b36198c8c9912f035200542ac867d012a0f6c24f80d101a6040c051864f01022364158809700690206327864b0cfe0acc0198df7083900562ac839d012602042a286c1009a026417182db015200543254099810215641ce86c1012602641678d9a81330134332839d24620b7c2e380a90855025e1ab86008103024c1ce85590a76122404b86c1073a1994026890525160e5c38580a90101025e049848d091214ec04b839d005e006c1a08395120a0e5c38587070152315c17140938ab2024c01b81bd0ab20e7464f853e81030e7416f82e3094a0aa42b7407b8d1a15ac2698679121a0864807881f22b61b940f380fb0f8612bc17c82530a2901c629e8eda80df030c169405f8ae6287a027c6b50bfe021400d804f13560632022c67b00dd00ee18983ab1edd00e62308f8c804301c460480210892001c682803b1c6203dc03d86f10f62000411640219c62000471780211c5601c460489370dce1ba43c680391756159c71a40219c6601141fb843f10063e340108dad02de01142618e3500e2302471880f71c72129c2d480071a0a00ec0008e2f011e35840f980990102388417686c30baa38a447f838d00be0e0487d409980e2302407b8e39000238bc0478e1f24ba0bcc12c9274810338e402284c31c6a00846d680810d8638a2040c3d70c5e106a022c04500e3008404c8dac80c3131c7be40459812098c0038d05007600047178e2d096238c407b8b8c80430bbc7198e35008a008403080710102098a050c8290a8e1d6a040cd011971018671a80011c5e011471684b107e601843d68e3101f61ffa030c7a1000238bc0a8847e80731e840a88baa8043018422480011c5e011471683f3096201a40038d05007211b42358e31181238dc07d803b00f6008404086e70e463ebc21882770dfe38a40f38ac91c3e005410190891b1901860228060813f0b4449b40619c56112471680011c5e38c407d80071a0a1d3402483f322c5011610680011c5e32d47158e3101f60114224846718121cd449b405d908e15ea022c4c3087e001c65a800109420f0c290849f0ab23c7c3a54001800e34140228dad0002017465c40019c6201146d6809f000238b40228dad1c66001c6828f0d00c211242338d8d181205441ae406184060182000c0451b5a38c40008e2b01e2363404581e30222053c05e80a1012e00e417280e7041238a417c82f105d638e4710861b059602c4159414f800e0114078849b1a11044622584ab00d246ea078c0a1017a080c44e40bd9c6201140b040a19c6201146d684bf013d01160008e2b1c66025c01c8e310132302403180f7126e1b9c38f80a101e238b425e83ff008a039c05e85df03c207ec71a8d8d1c5212b428382f905e238e430d819d0a461252022c0971c6638c404c80f11c5a12f442c8f0d08ca05bc6b080011c56302449b86eb01c238c460480f700c600e40888e2903e24814022871b1592387a088c30d022103c60008e2b0132302449b86f10f6203dc000874d1c5502860038d05021e028204cc1831c65010622584ab17d6143c38e879d21a5000671980071a0a126465c814f1c5a38c402080f1036a06cc6d68d8d0306302413180010dce05bc6b084b7066a38d2038c0071a0a01760da80419c6601747188099008238b40388183196a05866d6809f8b1238d2038c4671e1a1282020ce31000e341402084ab00e238ac225809e80e3017401c846d0d6101760038d0500823024038805c829f117c78640719c6230246a88e2b16421124131845d1c6e3e342e785c50bf60fdc29084f700e219ca089c9c113ea1c52075c0f920d90186261889c80bb0ecc0758fe2800f38cc718814f089200e40bc817d02d236b46048d6100ba38b422f84651c5638dc49b80210dce1bbc375878d0ec2162471a80611b1a001c7108769105238a41b986ff1c7101862618d4904062abc7174007926e1ba43c786e70e26008401f8e2d03ca018c07d803916422c7c045811303d63ecc34a8061000e1f6c71a84af095238e471786ff0bb60ffc714834b02c21b44114803500b62e546f4416187de0fc483d4061926e) (ReplayFast.packedGroup 6 0x2fc05d80890a521a346758f2d0a5e20d42118989089622ec1fe821b0e6e3f3c7e18431102a16cc1ad41a18002000c49c8565124d000e0d088ad000e1474485851f11ea246c1be867d011202342bd856b04ea20c47f483a7073602e47b383df07c20884464885d02de085409980031a210686003851d0cfa022c04481a70f9e1ccc45981a1120e0ff47b3885a83430df4003851d034e0e6c3e387d5014a022c0d0919a834f022c04785311daa241a0d1c4211b41066e0dc87c51251065e1dd87e283271e0416d4191a03e0b8a01ac0350e4a24420c7c3b904b505e632a80a682d72aac36041578a12014c3b1400786fa001a06fc6910d2a269205bc15313d9028e5ee8f8d049500965ce914e800f1ad42ff80070bde183c7b680ab004a02dc06f80a302ad037e06f89b4804b1acc3348667247e08ec0ab89b50ad60094893415784ae001c7b68157033601620abc6b50bfe001c3078f6d033602ac50184290ad6384c8668e1a81bf16ec4dd40b7940616ec50640b587420f7c16384fc809f0e9c71f40078c1e3db450580b7000e013c3078a490ad63a842bd905f1d4e0cea003c60f000e275430789b9016e001c12b824f1c11001e1d0860f0d6a3db433e81a303261df40ab90910e0a3bd424e80b50af6146449d819118ae0b8c00383d701be26920abc77d0d6a17fc35a83a103263db41aa818e800f001c7058289187102de30789f6809f013c2b58001224d013e027812b0c1e02dc0cb8a3a816f183c02789ef0266055c4c2404f82d61acc335860f1eda02dc0278179135a099c0d3802082f31acc09581788327443c3c983e6809f1acc0958669218202dc0b586b30cd6199c30786b51eda069c0108267009e18a431585b9136217fc30e8f0d1d25013e1cd804f07c20294106856b2356100a027c39b02560e9c027820d014a15ac36a404f9eda013c0c941a79dae0a9427e41a3854a31741ef419b8c1e1ad47b6826700423b5c1528c2b05060a0462e80d101c2039400e802f00660f9483e83df0bae15fc2c1844702c642440e98210816f02dc4f68133016e260c0abcf6d02ad02de35a85ff015604ac27680a5016d055e1d182230d96055c027c3e7020e013a05bc56b050a09d434e840910621f047f487d7074e16341068193016e19720b5c12b0d6619a4860816a832f1acc0bcc669218105ae7b68a011eda1be40b2c9df026625ca0b0c6ff07c5054e12789d0829f0da421c85fd0d8d04fe73c8c34822f0cc47aa83ab254e0a1c08e4029805e00a42d0835482231a4c41a410b81821a82081c60505b103c634386a110221f648c58cf10ad608fc31986312376162a075cd530d0900ee347803a81cf079c07540ad8cce02b2063c3630a2d02d608b816481631a0c2d640ad8cc2089a055c0b1139202b450989e9016a02e44ff917b0eda1ee405a80ad142602ac51386f900022f7c7d48a2e816b28d4341923313d202d44ff80b10f3d02d60568a13016a02c4007813f01cd02b605a80ab144e02c44e480ad13fe0ce400087a7145e031c51a8683018202043518baf101218fc31387670f6a1f1c1cf90fd13d22f7c25a834709e609443c840c78162272405689ff13520c4c34c8001145e1e9c19c80b5015608f4513837b0fce0d4c652886d145615ec370840d1cd628cc3f886291a5902d60558a270a9a02d2056c7a7016227248b089a881571ae450980ab13fe0eac0568979073e247c07840ad800202ac4ff86b9018e284a055c0ab1baa28d2055c0b10d72284c47b88fd11f61a0c0608ff3100e20444098edd0fb21e2c0008a2f0a9623bc18b90d90c521b2409f888f074e0ebc056820d042e25e41cf80ab01b9039e00780b90a2628d2058c39d01ce28d4058891f144d02c64f480b113fe039c51a8f6312f24b243b687b902663ea405a40e781ce284c1ce810300ea3fcc0858ff9144e3d9c33287a7100e3b747bc863f074e2294517410b81ce284c08180751fe620243b389e9016227fc91786b917bd040e066869f0c0249c2073c0b113fe0eac07380f18f2e28d2073c0b113fe0e740008f6112f2031e18b82728163181c50980b1018e28c41ce90ab0672039c156915123060e9c07888330f160f341e48979061e073429940f1a3e2120c3148a2f0a6a1882073c349146618ac48f8a27081a28aa063c7e7016328d43cb83a7251a065406386b70161031e060839d21b2152400085050d82072c4be40bd864e0cf40eb8d010b7902c606086830d4220243e380b0816b000451740b1800228bc8038a2a8147099c03c82a50041024e1df86a6810303047f9407f9a3e1ab469e406b8bf618dc1e3888d0c91005634586e08003005412b800080b322a44d140018102028c02c8489037a160c2ac8081014601640de848d05f6024c9128a650912005405380b101c2082410381fd1f563e241cc80270cd619bc19f927b0c9e192c32185fb06fe1eac00086dd1031000600080b500d620f46c48e011be237d40f68cb080d7070c03f806b103102d66e28da51b72353c6de8ca9069e0a1c2024059802a020405180a700b202c62ac84ba81531eac5834097907a01fe10b875280b3156425180150102028c05383db0206192c32780970b9a016429f92910c7901662ac84a3093e016404080150146029c1ed81030c96193c04b85cd058206a42fd85c90bfa16a405a810101d2)) (q (ReplayFast.packedGroup 6 0x5e0018a6d160a0a2458e4005807a29cc0258a668007000c04780550006005c78686bb000a0c1200bc0030cfa19fc00b8003015619f433f84530a422dda01ec03f007a2c2a047c10703d90156001867d0cfe01362908a7a802f14845b540059226127a001ccf9002e023c2f880550006029c2fe8282800703cc0478055089201343228257028e119400183770009000e02a808f01e6051c232804d04ae19142248003000b29bc0108b4f16b62c1c14480048007047c33e80b100aa005c04780f3028e119402682570c8a17bc22483d302ea23e405486a1101220443b387b50f8e1f64001800103d5000e5888a6716022ba45848b1901ee000a054c2570cfa1eac0548b0116120d3c5604147809a19140a381b081e701542388b5500aa013412b847108d2005c2f7867d01e62c4c3d5823f15f1051e1bb8b54823f17f402a40f3811e0f4c00b805502e211c40bd80b595a22be45bb8b2716be2dac55b834f01f60bd425581b2814f0c8c047c055011e0bf402685fd0c8a0784696827f241e00bc053408f809a0154047867d1046005c2f7830f04ae07841969187202a09bc05a83a701e61d4c14e87aa81e72ba458a8589162102d635d865f0cca1af41b68375072605740b381df000206aa047c0170892197c33282ff009a095c0f08349217a0a440798a7a802f005c04782ff05fa078c32f86652099005e1ee8055043a29bc1eb83dd0cca005c58380b504ad005e1eb83dd00aa112435d865f0cca1af433e867f16aa174c232822102de2d345a78b5302d62b1c1b783eb095603dc0878017222a00842d48c5c811f01347a240558892047c02a808f020e042423c832b03c60d2402680a98cfa095c3d580a914ce2ba40bf817503a5023e02a811f0cc2197c33e8185032e023c02682570f5607bc5868147111a17a40eb408f80aa023a0ebc67d14b22464468419780aa07ea0c2c055023e19f4411808f009a461c87390551e7a252c52c408f809a075a02ac185023e015420486bb0cc21af423b8473011e061c5ac8aef16a601d42c4918916ae07dc575858107c2208a02ac1970cfe1a0c35288090f6a029433286630ab609a427a89ed148a04cc02a8982832f19fc14a8a38830b19fc08f80d1019e034c083826f08ee029420486830d4a20243da8185032e28e44d787d10be618a479e8a3e832f156c27a89ed025604cc3a28982830b04246ef41478d7a0ddc05483250e76065c10f83e0823f051c0f786bb023e2164852849e828f112435d86bd0cc607ec03a8b5917060614233845f02fe05d457e8a7f16ce051c569803f046207941a48933078a3f840d78ddf15ce130c463805c83f719f4526867f014a19f402684970cea45b20fbc661184507be07180d30d9d073633286bd120a2d5a079caf9164e2d7c58980f305ea0732054c67d04ae02a20f6c6bb0ced07ae35d86bd0cfe01643a881eb1f520ccc8cc8261103507ae4db89f3192e274a0f1c04d03c3208c33e837f04ae2c1c3a980590eae0eac5a541d78cfa1f4a0e6c22b051243dc883400385ee079c00141b184ae2ddc5aa8b13164e29ec5c280f7095e0f4c02c8289007a0bdc0d883b116bd029e33286bd236e029c10081cc83a72b041188aa4839b000442041cb89aa159c1508268801b0334495800c838f01d441084dd090e10bc21341c39ff612820ddc32912a106e6680833c81cf0c1c7dc874281bb0e7c06e40bf83ce0bac0738739017d000e00190e481e3000c07840a1800602820dbc003216906ce001825280f7000c03d4119800604620a6c0030299002e001800a8363000c2ea41ad8006178a00bc003002d06a60018d068343000c36c413b800647fa085c0031ced032e0018fc08193000c7ba40c580061b3205fc003019102ee0018f9a8167032c358408f88ee060c239408d8a3a001a045c1910aed0226907813b050100368a882ad074e0f340fb4003800602244048081001a21c404488091db2000a006c0030112202421b893d001a030c05d406f8ce20cbc1a2812b07860314392400d801a022c0378003078a009c04088090f8e023c0008d5d126900360018075001a20ec3f5400d800601bc1e28027001a1944085880901131f1c045808f000206b2006c00300de0f14013808f011a185c3138897001a2024040400d8116023c3e3839d00020032037c0b3000602247f985ef00ea01bc49e85f3110102ee00186830102000c35084370bde01d4169893c8167022404080028113238400088090f8e0e6c045808f001b24b42988505121d000e00188e1001a225c44080b3011602240468313017e02ec16286b703761cc43c49002817f085c05940bb8eb21e1c80140b381762182006c1a1017e02ec001808d0352214442e839d0ace02cc42783390362219c1569151055e00320d8c003017621440d0885d0166213c045808f1aba1f2c3f680bf011a18643f3893c83530684045808f035245143958f4b035b357449641a9873a0684001808b011e022445188dd1aba1f3c39983fd11ae247c05f41a7855a460c8a88535074e48f431041a1873a1e8c05fc00311d602ec435808b228a1cac7a580011272402449340bb9ec6251a059c3ab0116023c6ae8fef244500361bd8e608007000400189270002000c0d0808f011624e435c89150a621f1c3ea87cf0e661f243e087b709aa152c1e280b3001a) (q (ReplayFast.packedGroup 6 0x125c35c80470b3e02ac526856509b204342c6847d0fae23643e08f7114b104de94f8040826b416452684d91fd220ac3e3856b23363b4c0ca81350abe3d5a09aca4d1fd220c43ec882b0f6a15ac52185d104ea04d427787770b15049e4a483a707560e7c50783390c4a20fc1c8804120b206540938d9f149a14a480486290f9e1f343c5881f079e018424b820d0562223c0a08360824f01840934045a00626f2008c05d131e224c00080410bba1ae452185850022003c507868f13b226f44fd804525920cc409b87648023135452d8497002243a47758195192a283c347915b0c160d6c4fd41379e963b7424b80010d7201042ee8a430d8a135466b862909c61b5a093d1af13b1048e17682f70535047e0ec84750155046e2458639099103f6000804081ef130402040f381020022001c003032503ae00192468193000c09140bb80060ef205ac003111502c600183f48153000c78740a7800619ca03bc0030d81011e00184150aba146c7ee8077027a14040a286690cda19c4058836309ca10e424f80a70c360aac36e90230b5e011a053c0b1087201dc0a2851b045e157420a8501027a10ec7ee824d01521b741fd80a708f502c605484151fba146c2ae814e8153146c20a855d0a0219c411780770876046a047c81d0d4e0ab404986ff080d01f62ac8040801301f40048a1b00fa00244fe868901561a9440387bd10121f1c00b808f004e050c05480eb008102a62b284d91daa3dc423e88d914410026004807d011e280c96588110fb2201c76e88cb004e3fa42b583a7247206244b9409f900e3b740138fe90bce1f42047c07d00ba005c4b989df1be62802046c0f9017501f60008083011a1ae403e8a01007a3ba203ec08d0d72020c341897d0082159c34f808f1a8a2b843528137038e202440886290f8e1f6403e847d222e056a047c0ab011a027c04780a9024e0102054d165100e3b742d1408f80060e840548a01011e459440887d9100e3b743cd40a9a2ca20446f982751305027e05786bf04a9023604680aa811f3d44020408d933a17dc7f988090f6a020c4b588110fb21f1c00086b900821e644f5408380063bba03ecdd9233235740d7897e80c7082c055406180063bd202ec0031ecd01060018f670081015613381da8097000c8ae404193e60104025898700aa28242d3827280ab085c6ea8a3d148a01360998ada8097012c020c041143d012e52a804b130e020440887d90aa6085c8c58a448097010400b8a0880830dac0208a550d7227cc4c38df3147901064f98041148a282432b89868083023451e402d8b8216fc361826c802f0d240048a1b12ea238c01389e51d46285c9658d451012204409587c70fb204440168a1e80271694017801d0bc900261d58013061e00246e98f9080270eac34486df001317bc32386290bde0eac3448fe71edd001607c81e90175000e0258005001201840b881870006005c234846f16d601345688b7716ca2e0408780408007001400486bd0026095c028825b02f6000c0c8817101fe40440c0846300c2197c33286ff06ea0172009c061000a000c00984710c9d004e031801300aa24c409580610012001400186bd0cfa2c4c5c1846908de2ddc5b58b650f560b8c16d80ff030205c41838af915a20794087804117021bfc05a85cd04f9018e2f7801680c3001400186bd00c607740304063977e0012030c0050012061c58980130cfa1eaa009c009000a0604009405d800a020c0048171030e000c35e867d1c1e33e40b040138026158c966405580120136002818702f62ada009c009000a061c6e0400980060024327821d0009002633e867f0a422d52002c6bb0cc6001400480030c96131c02e400580aa000c325804d000a198432f80130e7e0024031849100c1018e00480030c96131c00985630cbe199435e867d20fe133c1f1820706ea0dfc0e640558af60022025c0030c95004e002804d089200242b180030d7a193c32585ef0bfa004c3148c53241e0b6c0258a6716222c1458691f316062c1c03184ab05ce0d7c1ac8ac1161207c4064404b8cfa2ebc3d54005800a013400b846514f5005e001864e800b0134001864f08c211942fe8c9b0c961124053825f10b2136c002801700fa1bc43d8804d08922ddc3ff8b7480130024001864f009a015464d804b159e2b44232846b159a027c565404b809605d40b7858e80972ddc0258b5480ab002453082a314f50136001864b0c9e19f433f85cb009a02ac33e867f0a42073a004c0030c96193c2f7808f04ae004c02a80090cfa2932004c14b0c52000c32f86650cfe27b451c80991ace260c1d3915106ea002401340558006193c325808f09b6029c12b82b5002601545bc8a7d16922db459482e908a612ac14683ac80ab01940f9850f00a9029e26290b880ab000c5b48b4114ea2c8c02a84ad05d20a3405d408f8006192c314864f0d7a19f404780a7002e1734907825f05b602a43d581370a1e2d041498a7481532c542878b0c814f000c32586290c9e17bc33e8cf11379023e001864b0c9e023c2e680171369023e4da80030c9e19f430080650c961af400b920f04be0b6c047846b016e299c5888b15160a2c0c5868b0b193607cc25684b31f9e0f42047c0030c5901560018c9b01fa29b2025c16d1b6100f60b28a00802f005c01e8a67051a2c0201ec2930c75) (ReplayFast.packedGroup 6 0x28fa003c0011ffa028c04180150d72003405e8025000e10247c683551c0a24ec67e80c3011e262c0aa8a3e800f000400680a31ffa001c70180790306381c0788e050046194a012c001002a1ae412781530ea200941a680b9138501e60948e02804b005435c80a6801b000435c80a51ffa020c12b8c571806136c0068be9004a03f403c80c282532fec0548e06817b028c05e4111a4e2095c70640c3802a1ae4061410d9e9e256200ac083029e00541478000802b005435c89ed014a00041be8078802b1ae44f5810d081227b44b589f7137e14ac047855509a619e42b588b7002a1efc3e089f90f6a1f1c3eb84f1022204a2086c55113da27dc295856b021901e69578079041a0e9c8d6414f9ffa0002066cba7017e3472051d1a10001024e048809318a902560a780a3012a0334623414f829e31440788c5a81833b0c0608c64829f02a405f8eb68297110c031414785060a04070802f02c504b6133812c828b15ac52441438bf600020a0cf470001017e4ac89a7134625144ce401b8bfe000200cc01d0032006c02f413d80021abc34b803681030024040413581c23da2098c0fb0c2602fc74a8d950a4e3a3a096c573149103f607e8d1a825301f4020849e824f0cc43478212824b2eb469f809f1a61048e3a98059012e1e52090ce8b186a046e0608e90821b023c46d40fb81f63a62081c0e301a6036418140fd974e030468e40c5818a1bca07dce9d0a4e365a040c081021903e600480810a0503de5058099134503ce02081bc8157109405540f1889602aa066c4510155030622780aa817f114c05540a988b202aa051c45d0155027e22a80aa813317d4055409588ae02aa049c44d0155024622d80aa811f10a4055408b8a4613aa020c491008102062ab804080f70a1c571407580ca06da037c55100f5017e2ae809480af15440fa404f9b8e1ab46ed404588e610640554037814602aa011c4672199005e054818e80230e740dd808f0121003e32584c5023d00361d0801103710006000800c80131384020400180ba002403a8023001e00045248a030be610f402780c28003000400b85eb0fa1009e07c80be801f005c0078026802f009c00b80010d4e0e9c1ce8339055a0204409878b100e3b7403a84cb0e8e0d94314853700ae0c3c1e48a1b00be069c03b4017802e0004501809f00ea008c21b8a0a8023340477d808a8013009c00081210002009c00488b5006d0026020896b0012011c04989ea800300444b580450012011c4f5800101810116008896b00ea27dc457804513da01bc224804713d61554078406f802227b404088070f7a01d44fb80ab14a603f2022c01100ea008c2f989f6802301d4011806f002217cc4c58df3147d00460118099049e01bc01380a51fe6305c44d8809101e204401e87670e921f6479f80110cb601140f380c30fa215ac132812310923e3c07d81b28187260c0998a38808b01bc02280010b4d02660378075004627544b089cd0be60262037c0c3008e1a7c03a827b004e000435c804701e620443ec88070f7a3b7440487c70156180c03740c384ae011c34f80750c0209ec011824f0002169c2bd8e1c8183024c020407580ea009c0618008814f1d44099883c80eb0ce4013859d0d36029c2688081034a03da027c0470011009e03a805d004e013c24380c0809f009c06680ab001203f4040854f00ea436430888071dba20243e38103009d0336023802700ba01d40668487084e026441040cd80ea217c86c402780ba03344c680751fe620443ec8027149615ac91c86071445040e2b98ed30c0a3af2066c0cd00ea3fcc4038edd10161a0c1ce80270672000402088ef05b218143bd402780ea3fcc4038edd004e00042d18040819b01d47f9880f0fc2017401180cd0012009c4b98327025a262c2fe864e819b01d47f988071dba202c066839d06720004020810311dd033602e80750183436400084168127459440887d910121f1c3da87988047459440488110f6a1f1c3ec8093134e008c4d780010082159c0e5923912b1008e04989a710221f6402380090182157444180010082159c8cc8965247208341d389590252050c0c481791e92008a049c8110fb220243e387b500ba000435c895900821e644d7408f903a03341568093011e10442d8811a82430edc008c081100e3b7406087471ef225943148010821b14fc020404f900e1ef476e88090f8e3af42b9804f05f23de2037c6410082169c7bc8baf05f2013c4ae92391389013e26c84231ee2068c7694045814a3cc404040118aea0102006c045001a00445124045800227ec526800d144a010402e898f0d72290c0998bd90b221bb2006c9fb00de263c0228a43026600344ec80010082153c1e2859f037d011600689d900020104037898f0cf60f142cf813d0b6e0112006c06f131e19ec0008041149a013c0068596809f01bc4c783c5149a000402085dd052e283c2cf868d0a9e066c0ca804f251901be1cf8001008229342ee868d024e1b24419878b07960f2410680f9026901163c18044801b263c0998a43026204ac15a8217001a1d943b687671e961cc43ec878307960f3c175806f00820444526406f8d6e250c8ca851b149a16342c980ab0ac615b42b484cd024900360008041131e04cc5218217129201bc2ee8a4d0d1a003426c812114b61814086413d8d6e)))) (q (q (ReplayFast.packedGroup 6 0x33b44cb4035804200f41338a490ad600d4072829712d900d608b8036803b0a0c14080d102ba0074726402b824a007a013c983069a25ca012cee700a2000412d401f8282009409d80b70222007c734864b0b96056401f8e930956009c03480f11d1a15fc02987930002053c12d8dcb1d0a0c24050401f8276009401f8027020e215c0428e8d003e03c427c40278056009c01c8e9280573a340548c36804f02fc61b40018066034406980e9006a003c08380ff0282193c220807f029e0a0c02d817b02e200ac12e8041004e0194000402b801e00740a0810700b605ec03f814f006603fc01a80cf005e00ac07c81c510f2494432580e70efd016e0a0800f020e034403f828301fe02dc335866700f61574928864b01ce016c123407b806a00bc067807f02c601ec0c6407f822204a405b407b805e00740a4814f006600ac00e808280cb019466e8c991af6024c6b5406580ca01ec7128d0b197a0244723407b869e01ec66681c11a6501ee1a782f503ce03c4255809f023206a40d98c031f42023c681807b1a2d00060008dc319ee35546d984ab05d607c4087834f0341009e01a8de1001e03fc668807f003a00d40da80a71d8212040558069004d029e0898d7e813f3ae46958eb31ce6375c664809380d2024625581b5004d01067548ead01e23a9201bc0f7026603f2007c141006e05040698033088201040ad800e8083035c08f400f819e05040698583005e058c0198441006a062c095800f0082162402fc5ef025e02fc00040358066034c21f8105023e00d406b40419d9631a405f8ec4806b0504080810901a60344017850524a2192c321861b008200d48608669016e04a40a0802f0202141492880d101a6042432586430c36010401a90c10aba0a0c948805b8096095a01ac0cf01a205dc0e880b710f219ac0888524802b005404980c0802b312c75d809f1d61003e01f80a7012205ec0bf813d023600540948c61001e3ae401a84fb016a385c14982891cfa02ec727400f812200fc0bf8409001e005201acc031c2e0a4c1448e7d1c9e035c7fb4015807e04a402e8006801f029c048800f007e05ec08f81410029003e053803f012205ec08f8141088a00fc094814118a605ec09e85ef023e036426184c502c2003c0a9803500b630fc63386c318c5016e66c805e806b0e7402d84db18ae2fa401a81c900ed029e09181250036029a091c09102f600fa02fc03f1c3202e470b4007800e017a027c007024500060278000825f04bc000416786a60002008c007002101ae035800082cb001c3ab4161800e106a0aec0070eb9056e6ea800082ab001c3a94153800e461a0a7c007112905367b2800082973d7c000413f9f8a000209dc6b5000104a61bd8000824b147c00041218d5e000208dc6a90001044634c8000821b001c51140fd800e25da07dc007134d03de0038a1681eb001c47140ef800e25d2072c00713cd037e003899881bb001c4f240d5800e2882062c00713b5030e00389fc817b001c19640b98d5a000205bc6b3000102be00389c6814f11ec23c83f700022a5c40b40a58b2a277a048c00100fe147c69e407f8002024403f8d3e812300fc04885ef014a0fdc4018646814b17bc01f80a5024902466948091175a02960c38d3c801b00344bf409d801a255a04bc00d12e1020e06e81788093001c50d4043800e067c4cc403f80023bdc01f809d1d2100fe00380011d363c3405280830042010c28e804901ca034c25384c31dce3a7461a8353086a3a2c01f8097029a070c73340979d3607cc0f48096814b001c024809d1d22130c262841b1995027600080430092034c7738e9b0a3a107c601812080930004041802100ce010c74d851d1806136c12b8e8b087e0ad4748806307d605cc0be8d01030601446b78d1f198a372412d810f0092358c11480c4812f35bc0b78dc88107000402191a10469010e7038043012e30d404e89b50002001c74d851d014a020c2b1858b0faa26bc3da8f2d23421c6408d409d800e381c0218097186a04fc05b82930042399c17e832d04de020a04bc001000e3a6c28e8d010306372404b85e100a60d5406b87272481010e7038e9b056a010c73380a7198a03bc16e80af186a05cc0be81831ade347c6e49121013a0d2437d88630ec200841749082815f0a4c0fc40a7856a34040008c3501aa1bbc3b0829301ea46842fc83191cba0ba490780208087010c6628d01000202bc16b91a1215603ac03e849b00c60544222844301f6038c01888788087000415a8e071d36010c8d083290642029c0b9817d0306215c0428d6f1a3e3724745801d003e043c6b1827f08861bcc0108e9107d604ea053c0011d36147461a81f9027e008413f803301ae052a041c56b1d3901e605f8e12804b3cdc00040238a3a000200ac55d1f1a1002006ca39001a001c50b8297140100364d78007000228e450b82170d320dec3f3856b24721f743c5900307960e9c19c8c6d241e171c4e6400780020df400389b5000e1ae44d780070106008c000800d0d2a001c7fe80a3010600543d987bb0f7a1dbc964895b0ad6023c45b400d800200340038ffd0146020c00a86b9004a267c4d2895501be15ac04788d51e9d009605c80008047043400a400d8002001c05c89a0800f00047fe80a30106005435c80071d9249c40128111013203dc524898b0cae) (ReplayFast.packedGroup 5 0x3840638a04805b11141618102800b2fdc2dc8bfc8007000c00280dc8007002c002800322e217bc4ce868b22c201b4133878513da1dd43ef808f0059000e002862b0c520d244fc88b5000626fa005c6290295001631480050016191c15a83310bde055407d834304ce1dac3a48fe51d05002e1d58005066219ec31886330d16010c2da826b00823cd40268f3b0fe63614917825100164a9c1e487830e5a142c0f98115035a45bc06580750e461c5426b84df033a1c3409c809b07d1002e002868b0c6618c4021804d1e76361412880670b6a09ac0208f35066219ec3f98115245e0c54005831103e6142c065400b83ca06b4005404d8d1618cc31880050b6a010479a83ab066219ec3c2882d07960f2469c81e9062a161c40082bf06861d9436b850b022a032a020c3ab0cf61dcc37187750ece20cc3c28d851a7201041e5404387560cc433d8f2f024e04743b987750ece1e146c2804187920afc2c387ee800b0cc43158629000a01041d589690eea1e1486a4041869203d408680af00071ea48aa839d055a00fc0b0866d0cde199c13c8002807f1c3c3d49155055a05943378198800b03ec4da83ab0c6218cc345887d000a3cd42b58311254e079404640058dc61dd441987850d920f2c00283c8803b158400e403d82e2007201ac17b003900ce0c0801c806304a400e402f82360072013c0b90039008600e80ef025225cc38b8116803f0074011855d08de150a00ac01d023e02e404a8014803b028c00f81250042007c017801d02be04940138063006600c40a884bf00fa133c25180eb02a500c600f8031005d00ce00e802f02be160c00f8031804e05bc00e801f024a059c01f805f006202fc31a40318b123a52017c01d003e0494013802302220ce4064837106de018c06b8ff4804f007c0118125003a04440b981831a0205f4056833901b604fc1b8836f010e47049078ff524d200bc019808b026e09743a78ce900e20e5a010c01d02220ce4064401d803e0494051801d003e051c0b9816f02d2008c01880410042009c09b8034804f033401f40218082028c00e801f028e00848df816f02d205cc011803102a200f40ea80351a4204b401340418086010400e801f02de05a409b4043803a007c0118173013a001c4ac81331336010c15d4041803e054400e91bf02de05a40b980a30062075401ec063093204c2018c443088a00c40718162803b017400f8023014600740038027001a00e41a6804900aa292201cc96b01ba0a5c4f64027812e009c4ee8963018a085c56d4027804e00de50180c30057085c026401d8056028c095801d006a027401b89590266266c14b80de806f)) (q (ReplayFast.packedGroup 4 0x107c02240079e4a0a644168659040900060038001004600d48604001808e0004011813c800f0004334802302410006013855d000e007c01a800101661422003c0270aba00c401781410096095c7fc800f00160024008826f026a02f400380b10449001e0958031000d004607980808017095c01380310015003e7fc80270aba012c12b803101f2002e0a8804f0ace386a000c0230aba00d40ab850900021ac2002c005028645c2002c005000627dc4dc80d5028a045a002c003141601ac0a080c313be008c5018a0100de00ac26e806112e5000e8b8801b0c56000c0188a0d22e216a40018031000a002c0178629011200442ae80770026003c12b8017059a348a007c0270aba01dc0398225002a003c01480590592187c126866d0031004e013887300261682008c00322e200c4002800b004e01cc00a8c0300220164007c0791c2d002e2d4800b0c56000c018800e800b45c400d85a90c56000c0188005001f00b450640058062000c3158a0d000a0924018800300b218a401f4005a2e2001400d9171001e095c00a8f811805003e0138024800b00c48b8802f000618ac3188633029a009c0028035006600f4680800f011e36ac6af8cb701da042a007ccff1b4e356c659810f01da07940d040058b5200145fe8ed705020a0c0478241001e) (q (ReplayFast.packedGroup 2 0x844ac4001806200040068003026600144a2803700050016000805d0062000c00680c301de195c0244003933a000c4fb81410062001400540038012026406e85a9000600c44ef80a50756001a005c0dd13be00ec01c801d137d002600085a913d6006c4f6852b000615ac2018057105a10243e08125116e) (ReplayFast.packedGroup 0 0x2e80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33761 : (runProg 6 (evenMask 217) (s33761,get4 s33761 0) p33761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h50 h63 h64 h76 h84 h90 h93 h102 h104 h107 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3839,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),(R (R Z5467 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z6802 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7522 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R Z166 u12 12),(R (R (R Z4167 u50 50) u84 84) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z967 u84 84),Z6026,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1894 u38 38),(R Z6891 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3018,(R Z7734 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4498,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z6350,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,(R Z7090 u104 104),Z2183,Z2183⟩,Z3384⟩,⟨⟨(R u76 Z589 76),Z5019,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1475 93),(R Z6690 u44 44),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7287 u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z795 76),(R (R Z5638 u50 50) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1767,Z6826,Z1767,Z1767⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7578 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4262 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1044 u29 29),Z6098,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6925,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7763 u28 28) u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4602 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),(R Z6410 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7134 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3443⟩,⟨⟨(R u93 Z631 93),(R (R Z5093 u84 84) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1541 126),Z6728,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z7380,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3951 u50 50) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R Z5775 u50 50) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z6852 u44 44),Z1814,Z1814⟩,⟨Z2863,(R Z7608 u44 44),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z312 7),Z4322,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1092,Z6178,Z1092,Z1092⟩,⟨(R u71 Z2019 71),(R Z6982 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z7823 u44 44) u104 104),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4680 u50 50) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6506,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2344 u125 125),(R Z7166 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3501⟩,⟨⟨Z679,(R Z5206 u90 90),Z679,Z679⟩,⟨(R u93 Z1591 93),Z6758,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2638,(R Z7439 u104 104),Z2638,Z2638⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R (R Z4099 u50 50) u114 114),Z88,Z88⟩,⟨Z919,Z5962,Z919,Z919⟩,⟨Z1847,(R (R Z6874 u44 44) u104 104),Z1847,Z1847⟩,⟨(R u121 Z2951 121),(R Z7649 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4447 u50 50) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u118 118),Z6266,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2115 121),Z7059,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337⟩,⟨⟨Z531,(R (R Z4931 u50 50) u114 114),Z531,Z531⟩,⟨Z1376,Z6602,Z1376,Z1376⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7217 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3550⟩,⟨⟨Z705,(R Z5342 u90 90),Z705,Z705⟩,⟨(R Z1655 u128 128),Z6781,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2659,(R (R Z7479 u44 44) u104 104),Z2659,Z2659⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),(R (R Z5482 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z6808 u28 28),Z1712,Z1712⟩,⟨Z2729,(R (R Z7527 u28 28) u44 44),Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,Z6042,Z973,Z973⟩,⟨(R u102 Z1899 102),Z6895,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3022 57),(R Z7741 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4558,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z6366,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,(R Z7102 u104 104),Z2188,Z2188⟩,Z3390⟩,⟨⟨(R u76 Z593 76),Z5032,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1481 93),Z6713,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u48 Z2463 48),(R Z7310 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R Z5672 u107 107),Z811,Z811⟩,⟨Z1773,(R Z6835 u44 44),Z1773,Z1773⟩,⟨Z2825,(R Z7588 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4278 u90 90) u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1054 93),Z6122,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),(R Z6936 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3106,(R Z7778 u44 44),Z3106,Z3106⟩⟩,⟨⟨Z436,(R Z4616 u107 107),Z436,Z436⟩,⟨(R u120 Z1224 120),Z6438,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2313,(R Z7147 u104 104),Z2313,Z2313⟩,Z3449⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1558,Z6740,Z1558,Z1558⟩,⟨Z2613,(R Z7406 u104 104),Z2613,Z2613⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R (R (R Z5802 u50 50) u107 107) u114 114),Z864,Z864⟩,⟨Z1818,Z6857,Z1818,Z1818⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7615,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4339,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,Z6198,Z1104,Z1104⟩,⟨(R Z2024 u104 104),(R Z7012 u44 44),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7830,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4688 u50 50) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1341,Z6522,Z1341,Z1341⟩,⟨Z2348,Z7181,Z2348,Z2348⟩,Z3512⟩,⟨⟨Z685,(R (R Z5252 u50 50) u114 114),Z685,Z685⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6764,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2644,(R (R Z7448 u28 28) u104 104),Z2644,Z2644⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z5978,Z928,Z928⟩,⟨Z1854,(R Z6878 u44 44),Z1854,Z1854⟩,⟨(R u121 Z2956 121),(R (R Z7693 u28 28) u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4462,Z334,Z334⟩,⟨(R u7 Z1135 7),Z6294,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z7069,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨(R u76 Z576 76),(R Z4944 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1387,(R Z6634 u104 104),Z1387,Z1387⟩,⟨(R u48 Z2406 48),(R Z7243 u104 104),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3566⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5357 u50 50) u90 90) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6785,Z1659,Z1659⟩,⟨Z2663,(R Z7491 u28 28),Z2663,Z2663⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 Z762 48),Z5501,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1740,(R Z6813 u104 104),Z1740,Z1740⟩,⟨(R Z2740 u61 61),(R Z7547 u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4222,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z980,(R Z6062 u28 28),Z980,Z980⟩,⟨(R u102 Z1905 102),Z6899,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3032 57),(R (R Z7749 u28 28) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4570,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1187,(R Z6382 u104 104),Z1187,Z1187⟩,⟨Z2209,Z7115,Z2209,Z2209⟩,Z3417⟩,⟨⟨(R u76 Z597 76),Z5052,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6718,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z7340,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R (R Z5693 u50 50) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R Z6841 u28 28),Z1788,Z1788⟩,⟨(R u63 Z2842 63),(R (R Z7592 u28 28) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z294,(R (R (R Z4290 u50 50) u90 90) u114 114),Z294,Z294⟩,⟨(R u93 Z1067 93),Z6142,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1990 7),(R Z6949 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3119 u128 128),(R Z7798 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z457,Z4630,Z457,Z457⟩,⟨(R u57 Z1239 57),Z6466,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u61 61),(R Z7153 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3456⟩,⟨⟨Z654,(R Z5153 u84 84),Z654,Z654⟩,⟨(R u63 Z1572 63),Z6745,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2623,(R Z7418 u104 104),Z2623,Z2623⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z881,(R (R Z5823 u50 50) u114 114),Z881,Z881⟩,⟨Z1824,Z6861,Z1824,Z1824⟩,⟨(R u57 Z2939 57),(R Z7624 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4364,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1110,(R Z6218 u44 44),Z1110,Z1110⟩,⟨Z2083,(R (R Z7027 u44 44) u104 104),Z2083,Z2083⟩,⟨Z3319,(R Z7849 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z512,Z4714,Z512,Z512⟩,⟨(R Z1363 u28 28),(R Z6546 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7195,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3522⟩,⟨⟨Z690,(R (R (R Z5279 u50 50) u107 107) u114 114),Z690,Z690⟩,⟨Z1635,Z6770,Z1635,Z1635⟩,⟨Z2648,(R Z7457 u44 44),Z2648,Z2648⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,Z5994,Z940,Z940⟩,⟨Z1864,Z6882,Z1864,Z1864⟩,⟨(R u121 Z2963 121),(R Z7707 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4478 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z6314,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u44 44),Z7074,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3359⟩,⟨⟨(R u76 Z580 76),Z4956,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1391,Z6650,Z1391,Z1391⟩,⟨(R u63 (R u48 Z2411 48) 63),(R (R Z7253 u28 28) u44 44),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3572⟩,⟨⟨(R u7 Z722 7),(R (R Z5388 u90 90) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1669 1),(R Z6789 u44 44),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2674,(R Z7502 u28 28),Z2674,Z2674⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 Z778 48),Z5613,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1753,Z6817,Z1753,Z1753⟩,⟨(R Z2745 u61 61),(R Z7559 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z247,(R (R Z4232 u50 50) u114 114),Z247,Z247⟩,⟨Z989,(R Z6082 u104 104),Z989,Z989⟩,⟨(R u102 Z1957 102),(R Z6913 u44 44),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3048 121),(R (R Z7754 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4590 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),Z6398,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2282,(R Z7128 u28 28),Z2282,Z2282⟩,Z3427⟩,⟨⟨Z621,(R (R Z5075 u84 84) u90 90),Z621,Z621⟩,⟨(R (R u93 Z1499 93) u125 125),Z6723,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2522 57),Z7367,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3911 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5755 u50 50) u107 107) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R Z6845 u28 28),Z1794,Z1794⟩,⟨(R u120 Z2854 120),(R Z7596 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4306 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z6158,Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z6961 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z7808 u44 44) u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4643,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6482,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2334,(R Z7158 u104 104),Z2334,Z2334⟩,Z3472⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5178 u50 50) u84 84) u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1582 93),(R Z6754 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2632,(R Z7424 u28 28),Z2632,Z2632⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4086 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5855 u50 50) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1831,Z6866,Z1831,Z1831⟩,⟨(R u57 Z2946 57),Z7636,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4434 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,Z6242,Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z7046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3324⟩,⟨⟨Z519,(R (R (R Z4915 u50 50) u84 84) u114 114),Z519,Z519⟩,⟨Z1372,(R Z6562 u28 28),Z1372,Z1372⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7205 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3531⟩,⟨⟨Z701,(R (R Z5301 u50 50) u114 114),Z701,Z701⟩,⟨Z1643,(R Z6775 u44 44),Z1643,Z1643⟩,⟨Z2655,(R Z7469 u104 104),Z2655,Z2655⟩,Z3762⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4154 u84 84) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z958,(R Z6010 u104 104),Z958,Z958⟩,⟨(R Z1869 u104 104),Z6887,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7715,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4490 u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z6334 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z7079,Z2166,Z2166⟩,Z3376⟩,⟨⟨(R u76 Z585 76),(R (R Z4996 u50 50) u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1427,(R Z6678 u104 104),Z1427,Z1427⟩,⟨(R u63 Z2420 63),(R Z7273 u104 104),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3609⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5404 u50 50) u90 90) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z6795,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2689 u50 50) u56 56),(R Z7517 u104 104),(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5475 u50 50) u107 107) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z6804,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,(R Z7523 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z4168 u50 50) u84 84) u114 114),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z968 u84 84),Z6030,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1895 u38 38),Z6892,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7736 u28 28) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4506,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z6354,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,(R Z7091 u44 44),Z2185,Z2185⟩,Z3385⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u93 Z1476 93),(R Z6694 u44 44),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7297 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z796 76),(R (R Z5639 u50 50) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1768,(R Z6829 u28 28),Z1768,Z1768⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7583 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4263 u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1046,Z6110,Z1046,Z1046⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6927 u104 104),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7769,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4606 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1217 120),Z6422,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2295,Z7138,Z2295,Z2295⟩,Z3445⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5096 u50 50) u84 84) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 Z1542 126),Z6731,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2550 121),(R Z7392 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3967,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R Z5777 u50 50) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),Z6853,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2877 u127 127),Z7609,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4330,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1095,Z6182,Z1095,Z1095⟩,⟨(R u71 Z2021 71),(R Z6994 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z3231 63),(R Z7825 u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4685 u50 50) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6510,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),(R Z7167 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3503⟩,⟨⟨Z680,(R (R Z5216 u50 50) u114 114),Z680,Z680⟩,⟨(R Z1604 u127 127),(R Z6759 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2640,(R Z7440 u44 44),Z2640,Z2640⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4102,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z922,Z5966,Z922,Z922⟩,⟨Z1848,(R Z6875 u104 104),Z1848,Z1848⟩,⟨(R u121 Z2952 121),(R Z7668 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4448 u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u118 118),(R Z6274 u104 104),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2117 121),Z7061,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3339⟩,⟨⟨(R Z545 u107 107),(R Z4937 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1378,(R Z6610 u104 104),Z1378,Z1378⟩,⟨Z2401,(R Z7222 u104 104),Z2401,Z2401⟩,Z3551⟩,⟨⟨(R u7 Z707 7),(R (R Z5343 u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u128 128),Z6782,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2660,(R Z7483 u44 44),Z2660,Z2660⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z754,(R (R Z5494 u50 50) u114 114),Z754,Z754⟩,⟨(R Z1734 u38 38),Z6810,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2731,(R Z7528 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z974,Z6046,Z974,Z974⟩,⟨(R u102 Z1900 102),(R Z6896 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7743 u28 28) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z386 u104 104),Z4559,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1174 71),Z6370,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2202,(R Z7103 u44 44),Z2202,Z2202⟩,Z3412⟩,⟨⟨(R u76 Z594 76),(R (R Z5042 u50 50) u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1484 93),Z6714,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z7313,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5674 u50 50) u107 107) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z6837,Z1779,Z1779⟩,⟨(R u63 Z2836 63),(R Z7589 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4282 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1056,(R Z6130 u28 28),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z6937,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3107,Z7779,Z3107,Z3107⟩⟩,⟨⟨Z440,(R (R Z4626 u50 50) u114 114),Z440,Z440⟩,⟨(R u120 Z1228 120),Z6446,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2316 u61 61),(R Z7148 u44 44),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3451⟩,⟨⟨Z647,(R Z5133 u84 84),Z647,Z647⟩,⟨(R u63 Z1560 63),Z6741,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2616,(R Z7407 u44 44),Z2616,Z2616⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4058 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z866,(R (R (R Z5803 u50 50) u107 107) u114 114),Z866,Z866⟩,⟨Z1819,(R Z6858 u104 104),Z1819,Z1819⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7616,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4348 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z6202,Z1105,Z1105⟩,⟨(R u48 Z2035 48),(R Z7017 u104 104),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7843 u44 44) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,Z4696,Z493,Z493⟩,⟨Z1353,(R Z6534 u28 28),Z1353,Z1353⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z7183 u104 104),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3517⟩,⟨⟨Z686,Z5269,Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6766,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R (R Z7449 u28 28) u44 44),Z2645,Z2645⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4115,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z932,Z5982,Z932,Z932⟩,⟨Z1858,(R Z6879 u44 44),Z1858,Z1858⟩,⟨(R u121 Z2957 121),(R Z7694 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4463,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z6298,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z7071,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3353⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4946 u50 50) u90 90) u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1388,(R Z6638 u44 44),Z1388,Z1388⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7244 u44 44),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3568⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5376 u50 50) u90 90) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z6786,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,(R Z7496 u104 104),Z2664,Z2664⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 Z768 48),(R (R Z5592 u50 50) u114 114),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u102 Z1743 102),(R Z6814 u44 44),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2741 u61 61),(R Z7548 u44 44),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4229 u50 50) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,Z6066,Z982,Z982⟩,⟨Z1914,Z6900,Z1914,Z1914⟩,⟨(R u57 Z3033 57),(R (R Z7750 u28 28) u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4582,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1193,(R Z6386 u44 44),Z1193,Z1193⟩,⟨(R Z2210 u44 44),Z7121,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3422⟩,⟨⟨(R u76 Z598 76),(R Z5061 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6719,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),Z7346,(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R (R Z5694 u50 50) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1789,(R Z6842 u28 28),Z1789,Z1789⟩,⟨(R u63 Z2843 63),(R (R Z7593 u28 28) u44 44),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1072,Z6146,Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z6952,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u128 128),(R Z7799 u44 44),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z459,Z4634,Z459,Z459⟩,⟨(R u57 Z1244 57),Z6470,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2325,(R Z7154 u44 44),Z2325,Z2325⟩,Z3458⟩,⟨⟨Z657,(R Z5155 u84 84),Z657,Z657⟩,⟨(R Z1574 u29 29),Z6748,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2625,(R Z7419 u44 44),Z2625,Z2625⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z887 u50 50),(R (R Z5824 u50 50) u114 114),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1825,Z6862,Z1825,Z1825⟩,⟨(R u57 Z2940 57),(R Z7625 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4422,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,Z6226,Z1113,Z1113⟩,⟨(R u57 Z2086 57),(R Z7028 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3321⟩,⟨⟨(R Z514 u12 12),Z4716,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1364 u28 28),(R (R Z6550 u28 28) u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7197 u104 104),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3524⟩,⟨⟨Z692,(R (R Z5286 u50 50) u114 114),Z692,Z692⟩,⟨Z1637,Z6771,Z1637,Z1637⟩,⟨Z2649,Z7461,Z2649,Z2649⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R Z4132 u84 84),Z141,Z141⟩,⟨Z941,Z5998,Z941,Z941⟩,⟨(R Z1865 u104 104),Z6884,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7708 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4482,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z6318,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,Z7075,Z2161,Z2161⟩,Z3372⟩,⟨⟨(R u76 Z581 76),(R (R Z4960 u50 50) u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1392,(R Z6654 u104 104),Z1392,Z1392⟩,⟨(R u63 Z2413 63),(R Z7254 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3574⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z6790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2675,Z7505,Z2675,Z2675⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u12 12),(R (R (R Z5619 u50 50) u107 107) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u102 Z1756 102),Z6822,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2761,(R Z7561 u44 44),Z2761,Z2761⟩⟩,⟨⟨Z261,Z4237,Z261,Z261⟩,⟨(R Z992 u28 28),(R Z6086 u44 44),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1959 102),(R Z6922 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z3059 121),(R (R (R Z7759 u28 28) u44 44) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4591 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u56 56),Z6402,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2283 76),(R Z7129 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3428⟩,⟨⟨(R Z623 u29 29),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6724,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u57 Z2524 57),Z7370,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3915,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z5756 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,(R Z6846 u28 28),Z1797,Z1797⟩,⟨(R u120 Z2855 120),(R Z7601 u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4307 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z6162,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6966 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),(R Z7810 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4644,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),Z6486,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z7160,Z2336,Z2336⟩,Z3489⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5179 u50 50) u84 84) u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1584,Z6755,Z1584,Z1584⟩,⟨Z2634,Z7427,Z2634,Z2634⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4087 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5858 u50 50) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1834,Z6867,Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z7645 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4438,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u118 118),Z6250,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2097 57),(R Z7048 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3326⟩,⟨⟨(R u76 Z520 76),(R Z4916 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1373,(R Z6566 u28 28),Z1373,Z1373⟩,⟨(R u126 Z2384 126),Z7208,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩,⟨⟨Z702,(R Z5314 u90 90),Z702,Z702⟩,⟨Z1644,Z6776,Z1644,Z1644⟩,⟨Z2656,(R Z7470 u44 44),Z2656,Z2656⟩,Z3763⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4158 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z961,(R Z6014 u44 44),Z961,Z961⟩,⟨(R Z1870 u104 104),Z6888,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7718 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4491 u50 50) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z6338,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z7081,Z2171,Z2171⟩,Z3378⟩,⟨⟨(R u76 Z586 76),(R Z5012 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1430 76),(R Z6682 u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7274 u44 44),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3610⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5406 u50 50) u90 90) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R Z6796 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2697 120),(R Z7518 u44 44),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R Z5477 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z6806,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2722,(R Z7524 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R Z190 u84 84),(R Z4170 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z969,Z6034,Z969,Z969⟩,⟨Z1897,Z6893,Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R (R Z7737 u28 28) u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4554 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z6358,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,(R Z7097 u28 28),Z2186,Z2186⟩,Z3386⟩,⟨⟨(R u76 Z591 76),(R Z5024 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u93 Z1478 93),(R Z6698 u44 44),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7298,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R (R Z5641 u50 50) u114 114),Z798,Z798⟩,⟨Z1770,Z6831,Z1770,Z1770⟩,⟨(R Z2771 u125 125),(R Z7584 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z287,(R Z4266 u90 90),Z287,Z287⟩,⟨(R Z1049 u29 29),Z6114,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6928 u44 44),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7772 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4614 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R Z6430 u104 104),Z1222,Z1222⟩,⟨Z2304,(R Z7140 u104 104),Z2304,Z2304⟩,Z3446⟩,⟨⟨(R u93 Z637 93),(R Z5097 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u126 Z1546 126),Z6733,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2551 121),(R Z7401 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4050 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),Z6854,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2911 120),(R Z7613 u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4334 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1100 u30 30),Z6186,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2022 71),(R (R Z6996 u28 28) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7827 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4686 u50 50) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6514 u104 104),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),Z7170,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3505⟩,⟨⟨Z682,(R Z5238 u107 107),Z682,Z682⟩,⟨Z1606,(R Z6760 u44 44),Z1606,Z1606⟩,⟨Z2642,(R Z7444 u28 28),Z2642,Z2642⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4106,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z5970,Z924,Z924⟩,⟨Z1852,(R Z6876 u104 104),Z1852,Z1852⟩,⟨(R u121 Z2953 121),(R Z7690 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4450,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z6278 u44 44),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z7063 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341⟩,⟨⟨(R u76 Z573 76),(R Z4942 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1381,(R Z6614 u44 44),Z1381,Z1381⟩,⟨(R u48 Z2402 48),Z7224,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3563⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5346 u50 50) u90 90) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u128 128),(R Z6783 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2661,Z7487,Z2661,Z2661⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,(R (R Z5495 u50 50) u114 114),Z758,Z758⟩,⟨(R (R Z1735 u38 38) u50 50),Z6811,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2735,(R Z7529 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z6050,Z976,Z976⟩,⟨(R u102 Z1902 102),(R Z6897 u44 44),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7744 u28 28) u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z387,(R (R Z4566 u50 50) u114 114),Z387,Z387⟩,⟨(R u71 Z1175 71),Z6374,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,Z7104,Z2204,Z2204⟩,Z3413⟩,⟨⟨(R u76 Z595 76),(R (R Z5043 u50 50) u114 114),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1487 93),Z6715,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R Z7322 u28 28),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z5675 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1782,(R Z6839 u28 28),Z1782,Z1782⟩,⟨(R u63 Z2839 63),(R Z7590 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4283 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1058 93),Z6134,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1986 7),Z6939,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3117,(R (R Z7787 u44 44) u104 104),Z3117,Z3117⟩⟩,⟨⟨Z446,(R (R Z4627 u50 50) u114 114),Z446,Z446⟩,⟨(R Z1229 u84 84),Z6450,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2318 u61 61),Z7149,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3452⟩,⟨⟨Z652,(R (R Z5148 u84 84) u107 107),Z652,Z652⟩,⟨(R u63 Z1562 63),(R Z6743 u104 104),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2619,(R Z7413 u28 28),Z2619,Z2619⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z869,(R (R (R Z5805 u50 50) u107 107) u114 114),Z869,Z869⟩,⟨Z1821,(R Z6859 u44 44),Z1821,Z1821⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7618 u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4350,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,Z6206,Z1107,Z1107⟩,⟨(R u48 Z2048 48),(R Z7018 u44 44),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3317,(R (R Z7844 u44 44) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z506,Z4702,Z506,Z506⟩,⟨Z1355,(R Z6538 u28 28),Z1355,Z1355⟩,⟨(R u62 Z2354 62),Z7185,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3519⟩,⟨⟨Z687,(R (R Z5271 u50 50) u114 114),Z687,Z687⟩,⟨(R (R Z1630 u30 30) u64 64),Z6767,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2646,(R Z7450 u28 28),Z2646,Z2646⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z5986,Z935,Z935⟩,⟨Z1859,(R Z6880 u44 44),Z1859,Z1859⟩,⟨(R u121 Z2961 121),(R Z7695 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4464,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z6302,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z7072 u28 28),Z2136,Z2136⟩,Z3355⟩,⟨⟨(R u76 Z578 76),(R Z4947 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1389,Z6642,Z1389,Z1389⟩,⟨(R u48 Z2408 48),(R Z7250 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3569⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6787,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z7497 u44 44),Z2665,Z2665⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 Z773 48),Z5609,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u102 Z1749 102),Z6815,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2743 u61 61),Z7549,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4230 u50 50) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z983,Z6070,Z983,Z983⟩,⟨Z1923,Z6901,Z1923,Z1923⟩,⟨(R u57 Z3034 57),(R Z7751 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4583,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,Z6390,Z1196,Z1196⟩,⟨(R Z2212 u44 44),(R Z7123 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3424⟩,⟨⟨Z599,(R (R (R Z5067 u50 50) u84 84) u114 114),Z599,Z599⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6721 u28 28),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2507,(R Z7355 u28 28),Z2507,Z2507⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3899,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R Z5696 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z6843 u28 28) u104 104),Z1790,Z1790⟩,⟨(R Z2848 u56 56),(R Z7594 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4292 u50 50) u90 90) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z6150 u104 104),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z6954 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3123 u128 128),Z7800,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z460,Z4635,Z460,Z460⟩,⟨(R u57 Z1245 57),(R Z6474 u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2330,Z7155,Z2330,Z2330⟩,Z3469⟩,⟨⟨Z663,(R (R (R (R Z5159 u50 50) u84 84) u107 107) u114 114),Z663,Z663⟩,⟨(R u93 Z1580 93),Z6749,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,Z7420,Z2626,Z2626⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4082,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5826 u50 50) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,(R Z6864 u104 104),Z1828,Z1828⟩,⟨(R u57 Z2941 57),(R Z7627 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4430,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z6230,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z7031 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3322⟩,⟨⟨(R Z515 u12 12),(R Z4906 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1365 u28 28),(R (R Z6554 u28 28) u44 44),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2367 62),(R Z7198 u44 44),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3525⟩,⟨⟨Z699,(R (R Z5298 u50 50) u114 114),Z699,Z699⟩,⟨Z1638,Z6773,Z1638,Z1638⟩,⟨Z2651,(R Z7463 u104 104),Z2651,Z2651⟩,Z3759⟩⟩,⟨⟨⟨Z157,(R Z4140 u84 84),Z157,Z157⟩,⟨Z942,Z6002,Z942,Z942⟩,⟨(R Z1866 u104 104),Z6885,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2965,(R Z7713 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z340 7),Z4483,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z6322,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u44 44),(R Z7077 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3373⟩,⟨⟨(R u76 Z582 76),(R (R Z4985 u50 50) u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1393,(R Z6658 u44 44),Z1393,Z1393⟩,⟨(R u63 Z2415 63),Z7262,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3575⟩,⟨⟨(R u7 Z725 7),(R Z5395 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),Z6791,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2676,(R Z7512 u28 28),Z2676,Z2676⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),(R Z5621 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1762 u114 114),Z6823,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7564,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z268,Z4246,Z268,Z268⟩,⟨(R Z996 u28 28),Z6090,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u102 Z1968 102),Z6923,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7760 u28 28) u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4592 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u56 56),Z6406,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2284 76),(R Z7130 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3430⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6726 u104 104),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2544 121),Z7377,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z5762 u50 50) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z6850,Z1803,Z1803⟩,⟨(R u120 Z2857 120),Z7602,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4308 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z6166,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z6967 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),(R Z7812 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4675 u50 50) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),Z6490,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,(R (R Z7163 u44 44) u104 104),Z2339,Z2339⟩,Z3498⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5181 u50 50) u84 84) u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1585,Z6756,Z1585,Z1585⟩,⟨Z2635,(R Z7434 u28 28),Z2635,Z2635⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4091,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z5954,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1837,(R Z6869 u104 104),Z1837,Z1837⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7647 u28 28) u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4439,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1125 u118 118),(R Z6254 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2099 57),(R Z7049 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3328⟩,⟨⟨(R u76 Z522 76),(R Z4928 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1374,(R Z6582 u104 104),Z1374,Z1374⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7210 u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3546⟩,⟨⟨Z703,(R (R Z5318 u90 90) u107 107),Z703,Z703⟩,⟨Z1649,Z6779,Z1649,Z1649⟩,⟨Z2657,Z7471,Z2657,Z2657⟩,Z3764⟩⟩,⟨⟨⟨Z164,(R (R (R Z4165 u50 50) u84 84) u114 114),Z164,Z164⟩,⟨(R Z964 u84 84),Z6018,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z6889,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7723 u44 44) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4492 u50 50) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z6342,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,(R Z7085 u28 28),Z2173,Z2173⟩,Z3380⟩,⟨⟨(R u76 Z587 76),Z5013,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1439 76),(R Z6686 u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7275,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3611⟩,⟨⟨(R u71 Z740 71),(R (R Z5437 u50 50) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z6799,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2698 120),Z7519,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R Z5479 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z6807,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2725,(R (R Z7526 u28 28) u104 104),Z2725,Z2725⟩⟩,⟨⟨Z194,(R Z4172 u84 84),Z194,Z194⟩,⟨Z971,Z6038,Z971,Z971⟩,⟨(R u102 Z1898 102),Z6894,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z3021 57),(R Z7738 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4555 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z6362 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z7100,Z2187,Z2187⟩,Z3388⟩,⟨⟨(R u76 Z592 76),(R (R Z5030 u50 50) u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1479 93),Z6702,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u48 Z2458 48),Z7300,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z808 u112 112),(R (R Z5666 u50 50) u114 114),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1771,(R Z6834 u104 104),Z1771,Z1771⟩,⟨(R u62 Z2781 62),Z7586,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4274 u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1051 93),Z6118,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,Z6929,Z1977,Z1977⟩,⟨Z3105,(R Z7777 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z431 65),(R Z4615 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1223 120),(R Z6434 u44 44),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,Z7145,Z2310,Z2310⟩,Z3447⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5121 u50 50) u84 84) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1553,(R Z6738 u28 28),Z1553,Z1553⟩,⟨(R Z2556 u114 114),Z7404,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4052 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R Z5791 u107 107),Z859,Z859⟩,⟨(R Z1817 u107 107),Z6856,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7614 u44 44),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4338,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z6194 u28 28),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R (R Z6997 u28 28) u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7828 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4687 u50 50) u114 114),Z484,Z484⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6518 u44 44),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),Z7179,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3506⟩,⟨⟨Z683,(R (R Z5241 u50 50) u114 114),Z683,Z683⟩,⟨Z1614,Z6761,Z1614,Z1614⟩,⟨Z2643,(R Z7446 u28 28),Z2643,Z2643⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z5974,Z926,Z926⟩,⟨Z1853,(R Z6877 u104 104),Z1853,Z1853⟩,⟨(R u121 Z2955 121),(R (R Z7692 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4454,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),Z6286,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z7068,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨(R u76 Z575 76),(R (R Z4943 u90 90) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1384,Z6622,Z1384,Z1384⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7225,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3564⟩,⟨⟨(R u7 Z713 7),(R Z5347 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u128 128),Z6784,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2662,Z7490,Z2662,Z2662⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z761,(R (R Z5497 u50 50) u114 114),Z761,Z761⟩,⟨(R u102 Z1739 102),Z6812,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2738,Z7532,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4202,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,Z6054,Z977,Z977⟩,⟨(R u102 Z1903 102),Z6898,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7748 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4567 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z6378,Z1182,Z1182⟩,⟨Z2207,Z7105,Z2207,Z2207⟩,Z3415⟩,⟨⟨(R u76 Z596 76),(R (R Z5045 u50 50) u114 114),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1490 93),Z6716,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u48 Z2478 48) u64 64),Z7325,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z5681 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z6840 u28 28),Z1787,Z1787⟩,⟨(R u63 Z2840 63),(R Z7591 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z4289 u50 50) u90 90) u114 114),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1064 93),Z6138,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1987 7),(R Z6941 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3118 u128 128),(R Z7792 u44 44),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z450,(R (R Z4628 u50 50) u114 114),Z450,Z450⟩,⟨Z1235,(R Z6454 u28 28),Z1235,Z1235⟩,⟨(R Z2319 u61 61),Z7152,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3454⟩,⟨⟨Z653,(R (R (R Z5151 u50 50) u84 84) u114 114),Z653,Z653⟩,⟨(R u63 Z1563 63),(R Z6744 u44 44),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2620,Z7416,Z2620,Z2620⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4063,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z875,(R Z5809 u107 107),Z875,Z875⟩,⟨Z1822,Z6860,Z1822,Z1822⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z7623 u44 44) u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z6214 u104 104),Z1108,Z1108⟩,⟨(R (R Z2053 u38 38) u56 56),Z7019,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3318,(R (R Z7845 u44 44) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z509,Z4704,Z509,Z509⟩,⟨Z1358,(R Z6542 u28 28),Z1358,Z1358⟩,⟨(R u62 Z2358 62),(R Z7192 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3521⟩,⟨⟨Z689,(R Z5277 u107 107),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6769 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2647,Z7454,Z2647,Z2647⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,(R Z5990 u28 28),Z938,Z938⟩,⟨Z1860,Z6881,Z1860,Z1860⟩,⟨(R u121 Z2962 121),Z7698,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4474,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z6310 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u44 44),Z7073,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3357⟩,⟨⟨(R u76 Z579 76),(R Z4950 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1390,Z6646,Z1390,Z1390⟩,⟨(R u63 (R u48 Z2409 48) 63),(R (R Z7252 u28 28) u104 104),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3570⟩,⟨⟨(R u7 Z720 7),(R (R Z5385 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R Z6788 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,Z7499,Z2666,Z2666⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z774 48),(R (R Z5611 u50 50) u114 114),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u102 Z1751 102),Z6816,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2744 u61 61),(R (R Z7557 u44 44) u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4231 u50 50) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z986,Z6074,Z986,Z986⟩,⟨(R u102 Z1955 102),(R Z6912 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z3046 121),(R Z7753 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4584,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,Z6394,Z1203,Z1203⟩,⟨(R Z2213 u44 44),(R Z7124 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3425⟩,⟨⟨(R Z620 u29 29),(R (R Z5073 u84 84) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6722,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2518 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩⟩,⟨⟨⟨Z35,(R Z3903 u84 84),Z35,Z35⟩,⟨(R u65 Z843 65),(R Z5753 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R (R Z6844 u28 28) u44 44),Z1791,Z1791⟩,⟨(R u120 Z2852 120),(R Z7595 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4294 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z6154 u44 44),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z6955 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3191 62),Z7801,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z461 u12 12),Z4642,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1250 57),(R Z6478 u44 44),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2332,Z7157,Z2332,Z2332⟩,Z3471⟩,⟨⟨Z665,(R (R (R Z5166 u50 50) u84 84) u114 114),Z665,Z665⟩,⟨(R u93 Z1581 93),Z6752,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2629,Z7421,Z2629,Z2629⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5853 u50 50) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1830,(R Z6865 u44 44),Z1830,Z1830⟩,⟨(R u57 Z2945 57),Z7630,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4431,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,Z6238,Z1116,Z1116⟩,⟨(R u57 Z2091 57),(R Z7043 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3323⟩,⟨⟨(R Z518 u12 12),(R Z4911 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,(R Z6558 u28 28),Z1369,Z1369⟩,⟨(R u126 Z2380 126),Z7199,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3530⟩,⟨⟨Z700,(R (R Z5299 u50 50) u114 114),Z700,Z700⟩,⟨Z1640,(R Z6774 u104 104),Z1640,Z1640⟩,⟨Z2652,(R Z7464 u44 44),Z2652,Z2652⟩,Z3760⟩⟩,⟨⟨⟨Z160,(R Z4142 u84 84),Z160,Z160⟩,⟨Z943,Z6006,Z943,Z943⟩,⟨(R Z1867 u104 104),Z6886,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7714 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4489 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z6330 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,(R Z7078 u44 44),Z2164,Z2164⟩,Z3375⟩,⟨⟨(R u76 Z584 76),Z4986,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1426 76),(R (R Z6674 u44 44) u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2418 63),(R Z7267 u104 104),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3579⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5403 u50 50) u90 90) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z6793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2686,Z7515,Z2686,Z2686⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),(R (R Z5626 u50 50) u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1765,(R Z6824 u104 104),Z1765,Z1765⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7568 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4254 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1023,Z6094,Z1023,Z1023⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6924,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z3071,(R (R Z7762 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4598 u50 50) u107 107) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R Z6409 u28 28),Z1210,Z1210⟩,⟨(R u76 Z2288 76),(R (R Z7132 u28 28) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3441⟩,⟨⟨(R u93 Z628 93),(R Z5092 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6727 u44 44),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2547 121),(R Z7378 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3939 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z5774 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R Z6851 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2858 120),(R Z7607 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4318,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1089,Z6174,Z1089,Z1089⟩,⟨(R u71 Z2018 71),Z6979,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),(R Z7813 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z473,(R (R Z4676 u50 50) u114 114),Z473,Z473⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6502,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2342 u125 125),(R Z7165 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3500⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5202 u50 50) u90 90) u114 114),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u93 Z1590 93),Z6757,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2637,Z7437,Z2637,Z2637⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4098 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5958,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1846,Z6871,Z1846,Z1846⟩,⟨(R u121 Z2949 121),(R (R Z7648 u28 28) u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4446 u50 50) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u118 118),Z6262,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2100 57),(R Z7058 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3333⟩,⟨⟨(R u76 Z525 76),Z4929,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1375,(R Z6586 u44 44),Z1375,Z1375⟩,⟨(R u126 Z2393 126),(R Z7211 u44 44),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3547⟩,⟨⟨Z704,(R (R (R Z5321 u50 50) u90 90) u114 114),Z704,Z704⟩,⟨(R Z1654 u128 128),Z6780,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2658,(R Z7474 u104 104),Z2658,Z2658⟩,Z3787⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4166 u50 50) u84 84) u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z966 u84 84),Z6022,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1893 u38 38),Z6890,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7727 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4494,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z6346,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z7088,Z2177,Z2177⟩,Z3382⟩,⟨⟨(R u76 Z588 76),(R (R Z5015 u50 50) u114 114),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6689 u44 44),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z7283 u44 44) u104 104),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3613⟩,⟨⟨(R u71 Z742 71),(R (R Z5448 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z6801 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2709 120),Z7520,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33761 ok33761)
